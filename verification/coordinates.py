"""Independent finite checks for the polygon and line constructions (standard library)."""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import cos, fsum, hypot, pi, sin, sqrt

counts = Counter()
min_ratio = float("inf")
max_drift = 0.0


def check(condition, *case):
    if not condition:
        raise ArithmeticError(case)


def allocate(k, t):
    groups = [0] * t
    for i in range(k):
        groups[i % t] += 1
    return tuple(groups)


def normal(v):
    length = hypot(*v)
    return tuple(x / length for x in v)


class Polygons:
    def __init__(self, n, t):
        self.n, self.t = n, t
        sizes = [2 * k for k in allocate(n // 2, t)]
        sizes[0] += n % 2
        self.sizes = tuple(sizes)
        self.offsets = tuple(sum(sizes[:i]) for i in range(t))
        self.xy = []
        for j, size in enumerate(sizes):
            self.xy.extend((j, cos(2*pi*i/size), sin(2*pi*i/size)) for i in range(size))
        check(len(self.xy) == n, n, sizes)

    def evaluate(self, lengths, starts, complement=False):
        global min_ratio
        raw, intended = [], set()
        for N, off, a, length in zip(self.sizes, self.offsets, starts, lengths, strict=True):
            check(1 <= length <= N//2 and 0 <= a <= N-length, self.sizes, lengths, starts)
            angle = (a + (length-1)/2)*2*pi/N
            cutoff = (cos((length-1)*pi/N) + max(0, cos((length+1)*pi/N))) / 2
            raw.extend((cos(angle)/cutoff, sin(angle)/cutoff))
            intended.update(range(off+a, off+a+length))
        scale = (-1 if complement else 1)/hypot(*raw)
        v = [x*scale for x in raw]
        check(abs(hypot(*v)-1) < 1e-13, "unit norm")
        scores = [v[2*j]*x+v[2*j+1]*y for j,x,y in self.xy]
        if complement:
            intended = set(range(self.n)) - intended
        ranked = sorted(range(self.n), key=scores.__getitem__, reverse=True)
        actual = set(ranked[:len(intended)])
        check(actual == intended, self.sizes, starts, lengths, complement, "routes")
        gap = min(min(scores[i] for i in actual)-scale,
                  scale-max(scores[i] for i in range(self.n) if i not in actual))
        ratio = gap * 48 * self.t * self.n**2
        check(ratio > 1-1e-10, ratio, self.sizes, lengths, starts)
        min_ratio = min(min_ratio, ratio)
        counts["direct_dot_routes"] += 1
        return sum(1 << i for i in actual), sorted(scores)


def all_offsets(n, t):
    global max_drift
    case = Polygons(n, t)
    for p in range(t, n//2+1):
        lengths = allocate(p, t)
        _, reference = case.evaluate(lengths, (0,)*t)
        for j, (size, length) in enumerate(zip(case.sizes, lengths, strict=True)):
            for a in range(1, size-length+1):
                starts = [0]*t
                starts[j] = a
                _, shifted = case.evaluate(lengths, starts)
                delta = max(abs(x-y) for x, y in zip(reference, shifted, strict=True))
                check(delta < 1e-12, "symmetry", n, t, p, j, a, delta)
                max_drift = max(max_drift, delta)
                counts["multiset_comparisons"] += 1


def rank(vectors):
    basis = {}
    for col in vectors:
        while col:
            pivot = col.bit_length()-1
            if pivot not in basis:
                basis[pivot] = col
                break
            col ^= basis[pivot]
    return len(basis)


def direct_matrix(n, t, r, m):
    case = Polygons(n, t)
    R = allocate(r,t)
    rows = list(product(range(m), repeat=t))
    records = [case.evaluate(R, row)[0] for row in rows]
    check(len(set(records)) == m**t, "distinct placements")
    for s in range(t, n-r+1):
        rev = s > n//2
        P = allocate(min(s,n-s), t)
        anchors = tuple(m+i-1 for i in R)

        @lru_cache(maxsize=None)
        def column(start):
            query, _ = case.evaluate(P, start, rev)
            check(query.bit_count() == s, n, s)
            return sum(1 << j for j,x in enumerate(records) if x & query)

        columns, reduced = [], []
        for b in rows:
            z = 0
            for toggles in product((False, True), repeat=t):
                a = tuple(anchors[i] if u else b[i]+(0 if rev else R[i]-1)
                          for i,u in enumerate(toggles))
                v = column(a)
                columns.append(v)
                z ^= v
            reduced.append(z)
        size = len(rows)
        check(rank(columns) == rank(reduced) == size, "rank", t,r,n,s,m)
        check(all((z & ((1 << (j+1))-1)) == (1 << j) for j,z in enumerate(reduced)),
              "unit diagonal", t,r,n,s,m)
        counts["binary_matrices"] += 1
        counts["matrix_entries"] += size*len(columns)
        # A one-step right shift in all short probe intervals destroys the first row.
        if not rev:
            shifted = [column(tuple(b[i]+R[i] for i in range(t))) for b in rows]
            check(rank(shifted) < size and all(z & 1 == 0 for z in shifted), "control")
            counts["broken_interval_controls"] += 1
        if s*2 == n:
            counts["balanced_half"] += 1
        if s+r == n:
            counts["omits_exactly_r"] += 1
        if rev:
            counts["complement_cases"] += 1


def check_lines():
    # Points, homogeneous line normals and 5D projections.
    for side in range(2, 7):
        points = list(product(range(side), repeat=2))
        lines = set()
        for (x,y), (u,v) in combinations(points,2):
            a,b = y-v,u-x
            lines.add((a,b,-a*x-b*y))

        def veronese(p):
            x,y,z = normal(p)
            return (sqrt(3)/2*(x*x-y*y),sqrt(3)*x*y,sqrt(3)*x*z,sqrt(3)*y*z,(x*x+y*y-2*z*z)/2)

        codes = [veronese((*p,1)) for p in points]
        check(len(set(codes)) == side*side, "point injection")
        for a,b,c in lines:
            direction = veronese((a,b,c))
            for (x,y),centroid in zip(points,codes,strict=True):
                score = -fsum(u*v for u,v in zip(direction,centroid,strict=True))
                if a*x+b*y+c == 0:
                    check(abs(score-0.5)<1e-13)
                else:
                    check(score<0.5-1e-12)
                counts["line_tests"] += 1


def main():
    for t in range(1, 9):
        for n in sorted({8*t, 8*t+1, 10*t-1, 12*t+3}):
            all_offsets(n,t)
    for r in range(1,7):
        for t in range(1,min(4,r)+1):
            for n in (8*r,8*r+1):
                direct_matrix(n,t,r,2)
            if t <= 3:
                direct_matrix(8*r+3,t,r,3)
    for n,t,r in ((32,4,4), (35,4,4), (41,4,5), (29,3,3), (53,3,6), (47,2,4)):
        direct_matrix(n,t,r,n//(2*t)-r//t)
        counts["full_grid_instances"] += 1
    check_lines()
    print(json.dumps(dict(counts=counts, min_margin_ratio=round(min_ratio, 6),
                          max_sorted_score_drift=max_drift), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
