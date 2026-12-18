#!/usr/bin/env python3
"""Replay the project and check its public interfaces. No third-party Python packages."""
import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "Audit"
PIN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
STANDARD = ["propext", "Classical.choice", "Quot.sound"]
ENV = dict(os.environ, NO_COLOR="1", TERM="dumb", LEAN_ABORT_ON_PANIC="1")
FATAL = re.compile(r"(?i)(panic|fatal error|internal error|sorryAx|native_decide|implementedBy|unreachable code was reached)")
DIAGNOSTIC = re.compile(r"(^|\s)(warning|error)(\([^)]+\))?:", re.M)


def require(value, message):
    if not value:
        raise RuntimeError(message)


def command(args, *, negative=False):
    start = time.monotonic()
    p = subprocess.run(args, cwd=ROOT, env=ENV, capture_output=True, text=True)
    text = p.stdout + p.stderr
    print(f"exit={p.returncode} {time.monotonic()-start:.2f}s  {' '.join(map(str,args))}", flush=True)
    if FATAL.search(text) or (not negative and (p.returncode != 0 or DIAGNOSTIC.search(text))):
        raise RuntimeError(text or "no diagnostic returned")
    return p.returncode, text


def verify_sources():
    pending = [ROOT / "LocalChoice.lean"]
    seen = set()
    while pending:
        f = pending.pop()
        if f in seen:
            continue
        require(f.is_file() and not f.is_symlink(), "missing module " + str(f))
        seen.add(f)
        s = f.read_text()
        # A source check supplements, and cannot replace, the dependency checks below.
        require(not re.search(r"\b(sorry|admit|native_decide|sorryAx|unsafe|implemented_by|extern)\b", s),
                "unapproved proof token in " + str(f))
        require(not re.search(r"^\s*(?:public\s+)?(?:axiom|constant|opaque)\s", s, re.M),
                "unapproved declaration in " + str(f))
        for name in re.findall(r"^(?:public )?import LocalChoice\.([A-Za-z0-9_.]+)", s, re.M):
            pending.append(ROOT / "LocalChoice" / (name.replace(".", "/")+".lean"))
    actual = set((ROOT / "LocalChoice").rglob("*.lean")) | {ROOT / "LocalChoice.lean"}
    require(seen == actual, "unexpected modules outside the root dependency closure")
    return len(seen)


def exact_types(text):
    want = (AUDIT / "expected-signatures.txt").read_text()
    require(not FATAL.search(text) and not DIAGNOSTIC.search(text), "bad type log")
    if want != text:
        delta = list(difflib.unified_diff(want.splitlines(), text.splitlines(), n=1))
        raise RuntimeError("signature drift\n" + "\n".join(delta[:15]))
    headers = re.findall(r"^@?(LocalChoice\.[A-Za-z0-9_.]+) :", text, re.M)
    require(headers == names(), "missing, repeated or reordered declaration types")


def names():
    data = (AUDIT / "targets.txt").read_text().splitlines()
    require(len(data) == 40 and len(set(data)) == 40, "wrong target list")
    return data


def axiom_log(text):
    require(not FATAL.search(text) and not DIAGNOSTIC.search(text), "bad axiom log")
    seen = []
    for line in text.splitlines():
        m = re.fullmatch(r"'(LocalChoice\.[A-Za-z0-9_.]+)' depends on axioms: \[([^\]]+)\]", line)
        require(m is not None, "unparsed axiom line: " + line)
        require(m.group(2).split(", ") == STANDARD, "nonstandard dependency of " + m.group(1))
        seen.append(m.group(1))
    require(seen == names(), "wrong declaration names, answer count or order")


def reject(fn, text, expected):
    try:
        fn(text)
    except RuntimeError as e:
        require(expected in str(e), "negative control rejected for a different reason")
    else:
        raise RuntimeError("negative control did not fail")


def negative_tests(types, axioms):
    labels = names()
    reject(exact_types, types.replace(" : ", " : False → ", 1), "signature drift")
    reject(axiom_log, axioms.replace("'" + labels[1] + "'", "'" + labels[0] + "'", 1),
           "wrong declaration names")
    reject(axiom_log, axioms.replace("Quot.sound", "Quot.sound, Extra.assumption", 1),
           "nonstandard dependency")
    reject(axiom_log, axioms + "PANIC at test\n", "bad axiom log")
    source = (AUDIT / "ExtraPremise.lean.fail").read_text()
    line = next(i for i,s in enumerate(source.splitlines(),1) if s.startswith("example : Required := @weakened"))
    with tempfile.TemporaryDirectory(dir=ROOT/".lake") as temp:
        bad = Path(temp) / "ExtraPremise.lean"
        bad.write_text(source)
        result, text = command(["lake","--no-build","env","lean",str(bad.relative_to(ROOT))],
                               negative=True)
        require(bad.read_text() == source, "negative input changed")
    clean = re.sub(r"\s+", " ", text).strip()
    require(result == 1 and len(DIAGNOSTIC.findall(text))==1 and
            f"ExtraPremise.lean:{line}:22: error: Type mismatch" in clean and
            "weakened has type False → Required but is expected to have type Required" in clean and
            "'Regression.weakened' depends on axioms: ["+", ".join(STANDARD)+"]" in clean,
            "unexpected extra-premise result\n" + text)
    print("negative controls passed (signature, duplicate, extra axiom, panic, Lean extra premise)")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--skip-replay", action="store_true", help="quick checks only, no fresh replay")
    args = parser.parse_args()
    for line in (AUDIT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ",1)
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT) and not path.is_symlink(), "invalid input path")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, "digest mismatch: " + name)
    modules = verify_sources()
    _, version = command(["lake","--no-build","env","lean","--version"])
    require("version 4.36.0," in version and PIN in version, version)
    print(version.strip())
    packages=json.loads((ROOT/"lake-manifest.json").read_text())["packages"]
    for p in packages:
        folder = ROOT/".lake"/"packages"/p["name"]
        _, rev = command(["git","-C",str(folder.relative_to(ROOT)),"rev-parse","HEAD"])
        require(rev.strip()==p["rev"], "dependency mismatch: " + p["name"])
    print(f"pinned checkouts={len(packages)} import closure={modules}")
    _, built = command(["lake","build","LocalChoice"])
    require("Build completed successfully" in built, "missing build result\n" + built)
    print(built.splitlines()[-1])
    for name, prompt in [("Signatures","#check @"),("Axioms","#print axioms ")]:
        script = (AUDIT/(name+".lean")).read_text()
        require(script=="import LocalChoice\n\n"+"".join(prompt+s+"\n" for s in names()),
                "incorrect check script " + name)
    _, literal = command(["lake","--no-build","env","lean","Audit/Contract.lean"])
    require(not literal.strip(), "unexpected literal-interface output\n" + literal)
    _, types = command(["lake","--no-build","env","lean","Audit/Signatures.lean"])
    _, axioms = command(["lake","--no-build","env","lean","Audit/Axioms.lean"])
    exact_types(types)
    axiom_log(axioms)
    print(f"{len(names())} exact signatures, all axiom sets = {', '.join(STANDARD)}")
    negative_tests(types,axioms)
    if not args.skip_replay:
        _, replay = command(["lake","--no-build","env","leanchecker","--fresh","--verbose","LocalChoice"])
        require("replaying LocalChoice with --fresh" in replay, "no fresh replay report\n"+replay)
        print(replay.strip())
        print("PASS including fresh replay")
    else:
        print("PARTIAL PASS without fresh replay")


if __name__ == "__main__":
    main()
