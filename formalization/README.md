# Lean 4 proof guide

The formalization uses Lean 4.33.1 and Mathlib `0df444a` (see [lake-manifest.json](lake-manifest.json)), the same toolchain as the companion formalization `ppadfoot/riemann-curve-dimension`. The entry point [Okamoto.lean](Okamoto.lean) imports the project. [Audit.lean](Audit.lean) prints the axioms of 34 declarations and displays selected theorem statements.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [recorded run](verified.log) lists only `propext`, `Classical.choice` and `Quot.sound` as dependencies for the 34 audited declarations.

## Correspondence with the paper

| Mathematical content | Lean source |
| --- | --- |
| Ternary coding, graph, continuity, full coordinate projections | [Graph](Okamoto/Graph.lean) |
| The monotone range | [Monotone](Okamoto/Monotone.lean) |
| Box dimension by square covers | [Box](Okamoto/Box.lean), [Continuity](Okamoto/Continuity.lean) |
| Finite row counts in the formula | [Rows](Okamoto/Rows.lean) |
| Theorem 1, limit and one-sided finite error | [Limit](Okamoto/Limit.lean), [Error](Okamoto/Error.lean) |
| Lower semicontinuity and continuity at equality in Corollary 8 | [Stability](Okamoto/Stability.lean), [Continuity](Okamoto/Continuity.lean) |
| Theorem 9, strict golden drop | [Exception](Okamoto/Exception.lean) |

The declarations `Okamoto.okamoto_dimension` and `Okamoto.golden_exception` are the two main results. They use Mathlib's `dimH`. At the golden parameter the formal result establishes a strict gap. The numerical estimates of Theorem 10 are separate [integer interval computations](../checks/).

## Proof strategy and scope

The Lean proof specializes to the Okamoto system. For the upper bound it constructs covers by descending through finitely many levels. A fine row meets only a bounded number of relevant coarser rows of a fixed type. Missing a cover forces a fixed increase in a normalized logarithm of the row count, so this cannot persist. The lower bound uses separated selections and finite samples. For the golden example a seven-state recursion gives an explicit affinity loss and a uniform gap.

The paper also treats general planar systems, an entropy-rate theorem, the infinite Pisot family, exact dimensions of measures, Assouad dimension, restrictions and permutations. Those extensions are outside the current Lean development.
