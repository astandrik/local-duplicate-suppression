# Local Duplicate Suppression in Vector Search with Overlapping Lists

**[Anton Standrik](https://orcid.org/0009-0004-3091-4951)** · 18 December 2026 · [Preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.local-duplicate-suppression) · [DOI 10.83249/s0vy-y368](https://doi.org/10.83249/s0vy-y368)

[Software archive on Zenodo](https://zenodo.org/records/25370893) · version 1.0.0 · DOI `10.5281/zenodo.25370893`

When an index places a record in several inverted lists, a query may find more than one copy. Each posting must decide locally whether to score the record. Exactly one matching posting must say yes whenever there is a match. How many bits are needed per copy?

This repository contains Lean 4 proofs and two independent finite checks for the preprint *Local Duplicate Suppression in Vector Search with Overlapping Lists*. Start with the [proof guide](THEOREMS.md) for a map from the paper to the Lean declarations and their hypotheses. The study measures information in local states. It gives no latency, recall or physical storage measurements for a deployed database.

## Reproduce the proofs

Use an unpacked copy of this directory, Git, Python 3.11 or newer, and Lean through elan. The project pins Lean 4.36.0 and Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The lock file specifies all nine dependency revisions. Sources and caches of these dependencies are external to this archive.

From this directory, with an internet connection for the toolchain, dependencies and Mathlib cache if they are absent, run

```sh
cd lean
lake exe cache get
python3 -IB verify.py
```

Use a fresh extraction to exclude old project outputs. Lake reads `lake-manifest.json`. Retain the pinned revisions. If the dependency sources and their build products are already available at the pinned revisions in `lean/.lake/packages`, the cache step is unnecessary. This is the setup used in the local clean test. The first cache download can be large.

The verifier checks the source digests, local import closure, compiler commit, package commits, and project build. It runs the literal contract, compares complete printed types, and parses exactly 40 named axiom reports. The allowed dependencies actually observed are `propext`, `Classical.choice` and `Quot.sound`. Five negative controls check a modified signature, duplicate axiom report, unexpected axiom, panic text and a provider with an extra hypothesis. The last control intentionally invokes Lean once with an input that must exit 1 with the expected type error. The verifier itself must exit 0.

The default final step runs

```sh
lake --no-build env leanchecker --fresh --verbose LocalChoice
```

Look for `PASS including fresh replay`. The optional `--skip-replay` switch reports a partial pass only. For direct inspection use

```sh
lake --no-build env lean Audit/Contract.lean
lake --no-build env lean Audit/Signatures.lean
lake --no-build env lean Audit/Axioms.lean
```

The contract uses fresh definitions for the scores, quantifiers, winning rule, girth, costs and observations. It also checks how a bit table implements the walk hypothesis. The printed signatures are pinned to the stated compiler. The digest lists detect drift against this copy. They do not authenticate the author.

## What is proved

The five-dimensional transfer is conditional on two explicit finite planar incidence hypotheses. The cited planar construction is external mathematics. Lean checks neither the literature assessment nor practical assumptions about an implementation.

## Independent finite checks

From the repository root run

```sh
python3 -IB verification/coordinates.py
python3 -IB verification/evaluation.py
```

These programs have no third-party Python dependencies. Both raise an exception on a failed comparison. They perform no database operations. The expected summaries are in `verification/expected`. Exact integer counts should agree. Floating-point drift in the last digits of the polygon scores can vary with the system math library.

* `coordinates.py` constructs the polygon centroids and routing vectors. It sorts scores, computes margins, checks the permutations numerically, and computes binary column ranks. A deliberately shifted interval must fail the rank test. The script also checks line incidences against the five-coordinate formula.
* `evaluation.py` uses integer arithmetic to test the stereographic construction on finite evaluation grids. It clears all denominators and compares actual inner products by cross multiplication. The direction vectors need no unit rescaling for ranking. It uses a small coefficient alphabet, compresses away unused addresses and checks a sample of larger probe families, including probes internal to a single cluster. These checks can take several minutes. The correction-sign control reverses the node displacement.

## Integrity and license

From the repository root run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. The manifest covers all distributed files except itself. The Lean verifier separately checks the digests of its own inputs.

The software, proofs and accompanying instructions are available under the [MIT License](LICENSE). Third-party dependencies retain their own licenses. See [CITATION.cff](CITATION.cff) for the software citation.

## AI assistance

Anton Standrik directed the study. GPT-6 in OpenAI Codex developed algorithms and proofs, wrote the text and ran computational and Lean checks. AI reviews using GPT-6.3 Astra in OpenResearch contributed constructions and proof ideas described in the manuscript. No external human peer review is claimed.
