# Proof guide for the preprint

Lean names below have the prefix `LocalChoice.`. Sources are under `lean/LocalChoice/`. The root module imports the complete release closure. The shortest way to inspect the public interface is `lean/Audit/Contract.lean`.

| Manuscript claim | Entry points | Scope |
|---|---|---|
| Theorem 1 | `Geometry.dimension_law` | One upper scheme for all sizes, one lower codebook before the exact size is chosen. Basic finite statement at n ≥ 2r. |
| Theorem 1 with more observations | `Regular.strong_lower`, `Regular.strong_upper` | n ≥ 8r, t = min(r, floor(D/2)), all t ≤ s ≤ n-r, margin 1/(48tn²), lower inequality n^(t-1) ≤ (4t)^t r² B. |
| Lemmas 5–7 | `Shallow.encode`, `Shallow.count_strict`, `Shallow.trace_bound`, `Regular.capacity` | Elimination, signs of affine comparisons, tracing, and a binary factorization proof of the required rank bound. The text also explains why the rank argument works over every field. |
| Theorem 2 | `Near.arbitrary`, `Near.independent`, `Blocks.dim_four`, `Lines.five` | Perfect hashing, odd binary combinations, paired blocks, and the conditional planar reduction. The external incidence result is Keller and Smorodinsky, Proposition 3.4. |
| Table 1 and Proposition 8 | `Ends.one`, `Ends.all`, `Ends.no_one`, `Pair.pairs`, `Geometry.fixed_codebook`, `Boundary.common_book` | The high-dimensional basic-model examples can use a common polynomial codebook. The robust middle-range construction is a different codebook. |
| Theorems 3–4 and 13 | `Paper.triples`, `Paper.quadruples_sharp`, `Paper.exactly_four`, `Walk.System.quadratic` | The individual finite estimates use exactly three, at most four and exactly four names, respectively. The exact-four lower statement uses 2r+4 < n. The walk theorem bounds degeneracy. |
| Limits and conjectures | `Paper.triples_limit`, `Paper.quadruples_limit`, `Paper.triangle_iff`, `Paper.four_iff` | Explicit real limits for exactly three and at most four. The printed finite estimate implies the same leading exponent for exactly four. The equivalences do not resolve Caccetta–Häggkvist. |
| Lemma 15 | `Evaluation.restricted_count`, `Evaluation.few`, `Evaluation.pack_four`, `Evaluation.four` | A recovery property limits the number of possible records. Averaging is explicitly over the retained family. The fallback alphabet enters only the logarithmic bound on the number of tables. |
| Theorem 16 | `Extension.extend` | Each old response is preserved. The extra table is fixed at preprocessing. All legal probes must work on all placements, including pairs with absent names. |
| Corollary 17 | `Transversal.scheme`, `Transversal.together` | The polygon witnesses work for small probes and the entire middle range on the same codebook, including the stronger numerical observations. |
| Theorem 18 | `Evaluation.codebook`, `Evaluation.transfer`, `Evaluation.reduced`, `Boundary.dimension_nine` | An integer polynomial evaluation design in dimension r+k. Setting k=h+1 gives 2r-d_s(r). The proof is for strict rankings in the basic model. No dimensional minimality is claimed. |

## Quantifier checks

In the basic vector model the record tag is a function of the record vector, its placement and the local list. The decision sees the list, tag, whole query vector and all probe names. In the strong version the supplemental r-valued advice is fixed before a query and the numerical multiset carries no list identities. The record and query have separate threshold witnesses. Only the actual intersection of the placement and probe is counted.

The upper costs are independent of the placement. The lower codebooks are fixed before taking a candidate alphabet and encoding functions. For the partial-domain extension, `Extension.Works` requires the full Cartesian product of placements and legal probes. In `Evaluation.pack_four` only true record labels are counted at the end. `Audit/Contract.lean` spells out the planar hypothesis using ordinary points (x,y), lifted to (x,y,1) in an affine incidence equation.

## Proof boundary

The geometric and graph-theoretic finite statements are checked by Lean in the form described above. The external planar existence theorem, the fixed-coloring discussion for one omission, the sharp example with a prescribed sign, the finite blind-assignment refinement, and the earlier arbitrary-family normalization from exactly three probes are text arguments. The extension theorem has its own proof with explicit legal-subset hypotheses. No numerical experiment is an assumption of any Lean declaration. The source and dependency checks do not establish literature priority or certify the physical behavior of a search index.
