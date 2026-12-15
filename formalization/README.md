# Lean 4 proof guide

The formalization uses Lean 4.33.1 and Mathlib `0df444a` (see [lake-manifest.json](lake-manifest.json)), the same toolchain as the companion formalization `ppadfoot/riemann-curve-dimension`. The entry point [Okamoto.lean](Okamoto.lean) imports the project. [Audit.lean](Audit.lean) prints the axioms of 228 declarations and displays selected theorem statements.

~~~sh
lake exe cache get
bash verify.sh
~~~

The [recorded run](verified.log) lists only `propext`, `Classical.choice` and `Quot.sound` as dependencies for the 228 audited declarations.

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
| Shannon entropy of finite random variables: Gibbs inequality, subadditivity, submodularity, concavity | [Entropy](Okamoto/Entropy.lean) |
| Hausdorff dimension bounds from counts and from finite weighted samples | [DimTools](Okamoto/DimTools.lean) |
| Theorem 16: multiplicities `L_n`, their growth constant `ρ`, the slice bound and a slice of largest dimension | [Slices](Okamoto/Slices.lean), [SliceLower](Okamoto/SliceLower.lean) |
| Theorem 16: `dim_A G_a = 1 + log ρ / log 3 = 1 + max_y dim_H f_a^{-1}(y)` | [Assouad](Okamoto/Assouad.lean) |
| Independent letters: product weights, additivity of entropy, conditional counts | [Iid](Okamoto/Iid.lean) |
| Exact map entropy `h_N`, its subadditivity, and Theorem 16's bound `dim_A G_a ≥ D_B(a) + (χ - h_N/N)/log 3` | [ExactMap](Okamoto/ExactMap.lean) |
| Section 3, grids and information: averaged grid entropy `𝓗_s`, its invariance under affine maps, mutual information and data processing | [GridEntropy](Okamoto/GridEntropy.lean), [EntropyCond](Okamoto/EntropyCond.lean) |
| Section 3, meshes (3.3): `∫_0^t ⌊(x+b)/t⌋ db = x`, `J_t ≤ J_s + (s/t) log 2`, `J_{Ms} ≤ J_s`, bounds for `𝓗_s - 𝓗_t` | [GridMesh](Okamoto/GridMesh.lean), [GridInfo](Okamoto/GridInfo.lean) |
| Section 3, mixtures: conditional laws, `𝓗_s` of a mixture, concavity of `𝓗_s - 𝓗_{Ms}` | [GridMix](Okamoto/GridMix.lean) |
| Section 3, the error flag `|𝓗_s U - 𝓗_s V| ≤ h_3(e/s)` | [GridError](Okamoto/GridError.lean) |
| Section 3, affine systems, the coded height `T` and `𝓗_s(T) = lim 𝓗_s(T_m)` | [RateSetup](Okamoto/RateSetup.lean) |
| Theorem 4: the first-letter information `f`, its mesh inequalities and `f(s) → I_* = sup f` | [RateF](Okamoto/RateF.lean) |
| Theorem 4: (3.4), `𝓗_s(T)/log(1/s) → I_*/χ`, `I_* ≤ χ` | [RateStop](Okamoto/RateStop.lean) |
| Theorem 4: `I_* ≤ h` by grouping by the exact map | [RateUpper](Okamoto/RateUpper.lean) |
| Theorem 4, the deficit: a fair bit gives `𝓗_v(U+vB) = log 2 + 𝓗_{2v}(U)`, the Hellinger bounds `L/4 ≤ I ≤ L`, `D_{2v}(U,2v) ≤ 16 D_v(U,v)`, and (3.5) `D_v(T,v) ≥ δ > 0` when `d < 1` | [BitInfo](Okamoto/BitInfo.lean), [Hellinger](Okamoto/Hellinger.lean), [Deficit](Okamoto/Deficit.lean) |
| Theorem 4, (3.6): coarse bit information `D_t(U,v) ≤ (v/t) log 2`, the gain of a bit in `𝓖_{s/M,Ms}` | [Gain](Okamoto/Gain.lean) |
| Theorem 4, (3.8): `𝓖_{s/M,Ms}` depends only on the law and is concave in it; the cost of a pair `G(s,A+U) - G(s,U) ≥ η e` | [PairCost](Okamoto/PairCost.lean) |
| Theorem 4, (3.7): adaptive cells, independent copies, `h₂(q) ≤ 3√q`, the cost of one stage given the sum, and the chain rule over the stages | [PairTools](Okamoto/PairTools.lean), [PairStage](Okamoto/PairStage.lean), [PairRefine](Okamoto/PairRefine.lean), [PairChain](Okamoto/PairChain.lean) |
| Theorem 4, the telescoping sum: concavity of `𝓗_s` in the law, fixed against shifted grids, Chebyshev's bound, the cancellation of `2l` pairs | [TeleTools](Okamoto/TeleTools.lean) |
| Theorem 4: block letter counts fix the slope, carry `≤ N m log(b+1)` nats, and give `|kF| ≤ (k+1)^{N m^b}`; the deficit at finite depth | [TeleBlocks](Okamoto/TeleBlocks.lean) |
| Theorem 4, (3.9): the telescoping inequality at finite depth and after the depth limit | [TeleIneq](Okamoto/TeleIneq.lean), [TeleLimit](Okamoto/TeleLimit.lean) |
| **Theorem 4**: `I_* = min(χ, h)`, `f(s) → min(χ, h)` and `𝓗_s(T)/log(1/s) → min(χ, h)/χ` | [RateMain](Okamoto/RateMain.lean) |
| Section 4: the block system of a law on words, and the Gibbs inequality on a type, `H(W)/X + (1/Y-1/X)H(J) ≤ log Σ_j M_j^{Y/X}/Y` | [BlockSys](Okamoto/BlockSys.lean) |
| Lemma 5, lower bound: the grid bound `𝓗_s(T) ≤ H(K,J) + E log(2e^{-S}/s+2)`, typical types, and `F(P, I_*) ≤ dim_H G_a`, `I_* ≤ Y` | [InfoGrid](Okamoto/InfoGrid.lean), [InfoLower](Okamoto/InfoLower.lean), [InfoLemma5](Okamoto/InfoLemma5.lean) |
| Theorem 6, converse: `h_N ≥ Nχ` for all `N` gives `dim_H G_a = D_B(a)`; Theorem 16: a strict drop gives `dim_A G_a > D_B(a)` | [CritIf](Okamoto/CritIf.lean) |
| Lemma 5, upper bound: subadditivity over blocks, concavity of pushforward entropy, the Gibbs law on a type, and `dim_H G_a ≤ U_N = max(1, max_P F(P, H_e(P)))` with the maximum attained | [UpperTools](Okamoto/UpperTools.lean), [UpperGibbs](Okamoto/UpperGibbs.lean), [UpperBlocks](Okamoto/UpperBlocks.lean), [UpperMain](Okamoto/UpperMain.lean) |
| **Theorem 6**: `dim_H G_a = D_B(a)` iff `h_N ≥ Nχ` for every `N ≥ 1` (strict Gibbs inequality) | [Crit](Okamoto/Crit.lean) |
| **Corollary 7**: an exact overlap gives an integer polynomial with unit leading coefficient at `z = 2a`; a strict drop makes `2a` an algebraic integer; rational and transcendental parameters keep the box formula | [AlgPoly](Okamoto/AlgPoly.lean), [Alg](Okamoto/Alg.lean) |
| **Corollary 8**: lower semicontinuity, the discontinuities are exactly the strict drops, they form a countable set, and the golden parameter is a discontinuity | [Cor8](Okamoto/Cor8.lean) |
| **Corollary 8**, packing dimension: upper box dimension by closed squares, packing dimension by countable covers; closures keep covering numbers, Baire's theorem gives a ternary copy in one closure, and `dim_P G_a = \overline{dim}_B G_a = D_B(a)` (one for `a ≤ 1/2`) | [Packing](Okamoto/Packing.lean) |
| (supremum): `dim_H G_a = sup_{N,P} F(P, I_*)`; the uniform law on a selection has `f(R) ≥ log|S| - log(6L)`, and `I_*` may be replaced by the exact-map entropy rate | [Supremum](Okamoto/Supremum.lean) |
| **Theorem 10**, error bound: `H_e - I_* ≤ E` gives `0 ≤ U_N - dim_H G_a ≤ E/(N log(1/a))`; at the golden parameter translations lie in `ℤ[g]`, conjugates are bounded by `β^{ℓ+3}`, the norm `x² - xy - y²` separates them, a cell sees at most `9(N+1)` exact maps, and `0 ≤ U_N - dim_H G_g ≤ log(9(N+1))/(Nλ)` | [GoldError](Okamoto/GoldError.lean) |
| **Theorem 12**: counting algebraic integers with bounded conjugates by volume in the mixed embedding, `(2R+1)^d`; at most `(L+1)(1+4LT)^d` pairs of exact maps compose to a given map; doubling the exact entropy gives `H_e - h ≤ log(1+4T)^d + (d+1) log(2(N+1))`, hence the two-sided error. Stated for `a = ι α` with `α` integral in any number field `K` of degree `d` (for `K = ℚ(a)` this is the paper's statement) | [NumCount](Okamoto/NumCount.lean), [SplitRate](Okamoto/SplitRate.lean), [Split](Okamoto/Split.lean) |
| **Theorem 11**, error bound: for `β` Pisot (real under `ι`, all other conjugates `< 1`) with `a = β^{-u}`, `2a-1 = β^{-v}`, `0<u<v`: `β^ℓ t_w ∈ ℤ[β]` with conjugates `≤ B_σ`, translations of cost `ℓ` are `Δβ^{-ℓ}` apart, a cell meets `≤ C_β(N+1)` exact maps, `C_β = 1 + 2/Δ`, and `0 ≤ U_N - dim_H G_a ≤ log(C_β(N+1))/(Nu log β)` | [PisotError](Okamoto/PisotError.lean) |
| **Theorem 11**, the family `a_m + ⋯ + a_m^m = 1`: `a_m ∈ (1/2,1)` is unique, `2a_m - 1 = a_m^{m+1}`, the `a_m` decrease strictly to `1/2`; every root `z ≠ 1` of `z^{m+1} - 2z^m + 1` with `|z| ≥ 1` is `β_m = 1/a_m`, so `β_m` is Pisot in `ℚ(β_m)` and the two-sided error holds at every `a_m` | [PisotFamily](Okamoto/PisotFamily.lean) |
| **Lemma 3** (finite tree): dyadic node weights `min(2^{-ns}, Σ children)` are costs of covers, so the root weights stay bounded below when `s < dim_H K`; distributing the root mass downwards gives finitely supported probabilities on `K` with `μ(B(z,r)) ≤ C r^s` for `2^{-D} ≤ r ≤ 1`, `C` independent of `D` | [TreeLemma](Okamoto/TreeLemma.lean) |
| **Theorem 18**, intervals: for every interval `J` with `[c,d] ⊆ J ⊆ [0,1]`, `c < d`, the graph over `J` has the Hausdorff, upper box, packing and Assouad dimensions and the box-counting limit of the full graph, and `f_a(J)` is a nondegenerate interval unless `a = 1/2` and `f_a` is constant on `J` (the affine copy `(x,y) ↦ (H_w x, V_w y)` over a ternary subinterval and a Baire argument) | [Ranges](Okamoto/Ranges.lean) |
| **Theorem 18**, measures (`restrG_exact`, `restrV_exact`, `dimH_ge_natural`, `minima_attained`): normalized length on a measurable `E ⊆ [0,1]` of positive length induces exact dimensional measures of dimensions `d_G`, `d_V` on graph and image (Besicovitch differentiation); `dim_H G(E) ≥ d_G` and `dim_H V(E) ≥ d_V` (mass distribution with a uniform threshold); both minima are attained on a full-length set and on a compact set of positive length (maximal separated sets bound a full-mass set) | [Range1](Okamoto/Range1.lean)–[Range3](Okamoto/Range3.lean) |
| **Theorem 18**, ranges (`graph_range_full`, `image_range`): `{dim_H G(E) : |E| > 0} = [d_G, D]` and `{dim_H V(E) : |E| > 0} = [d_V, 1]`, compact sets sufficing. Heights use Cantor sets `C_s` (two maps of ratio `2^{-1/s}`, natural measure of exact dimension `s`, level covers). Graphs use block laws: `I_*` is continuous in the law (lower semicontinuous as `sup_s f(s)` with `f(s)` continuous by the uniform error-flag approximation, upper semicontinuous as `min(Y, h)`), so interpolation towards a point mass hits every value below `D` (`exists_famF_eq`) | [Cont1](Okamoto/Cont1.lean), [Cont2](Okamoto/Cont2.lean), [Range4](Okamoto/Range4.lean), [Range5](Okamoto/Range5.lean) |
| **Theorem 19**: `1 < dim_H G_a` for every `1/2 < a < 1` (a Lasota–Yorke inequality for the random threshold map with a fair coin on a switching window, a uniform variation bound, frequent visits to the window via a positive interval that would otherwise expand forever, linear growth of the mean logarithmic count of outer words, and the weighted AM–GM bound on the row pressure in the counting limit of Theorem 1) | [Growth1](Okamoto/Growth1.lean)–[Growth6](Okamoto/Growth6.lean) |
| Theorem 13, foundations: the law of independent letters (`Measure.infinitePi`), the coded output and the stationary measure `ν`, shift invariance and the cylinder product formula, strong laws for windows with linearly moving starts, and the upper bound `limsup -log ν(B(T_{j+1}, e^{-nu}))/n ≤ u I_*/Y` a.s. (light grid cells by Borel–Cantelli, groups of letters with the observed exact maps) | [Meas1](Okamoto/Meas1.lean)–[Meas3](Okamoto/Meas3.lean) |
| Theorem 13, lower tail: `liminf -log ν(B(T_{j+1}, e^{-nu}))/n ≥ u I_*/Y` a.s. A prediction rule built from finite-block laws only (no boundary-null assumption) splits cells by the predicted next letter; its cost is compared with the window costs, light cells and heavy neighbours are excluded by Borel–Cantelli, and the strong laws give the rate | [Meas4](Okamoto/Meas4.lean)–[Meas7](Okamoto/Meas7.lean) |
| **Theorem 13** (`theorem13`, and `graph_measure_exact` for every `0 < a < 1`, `a ≠ 1/2`): the image of independent `N`-blocks of law `P` under ternary coding and `x ↦ (x, f_a(x))` is exact dimensional, `log μ(B(z,r))/log r → F(P, I_*)` for μ-a.e. `z`. Also the stationary measure `ν` is exact dimensional of dimension `I_*/Y` (`nu_exact`). The proof passes from radii `e^{-nX}` to all radii by monotonicity, uses the cylinder of the first `n` blocks for the lower mass bound, and for the upper bound the `⌊bn⌋`-prefix interval outside the summable event of long runs of the zero block or the block of twos | [VSys](Okamoto/VSys.lean), [MeasG1](Okamoto/MeasG1.lean)–[MeasG5](Okamoto/MeasG5.lean) |
| **Corollary 14** (`natural_dims`, `h0_eq_log3`, `natural_half`): normalized length on `[0,1]` is the law of the ternary coding of uniform digits (`lebesgue_eq`); for `0 < a < 1`, `a ≠ 1/2`, its images under `f_a` and `x ↦ (x, f_a(x))` are exact dimensional with `d_V = min(1, h_0/Y_0)` and `d_G = 1 + (1 - Y_0/log 3)_+ d_V`; `h_0 = log 3` below `1/2` and above `1/2` when `2a` is not an algebraic integer; at `a = 1/2`, `(d_V, d_G) = (0, 1)` | [Natural1](Okamoto/Natural1.lean)–[Natural3](Okamoto/Natural3.lean) |
| **Corollary 14, threshold** (`natural_threshold`) and **Theorem 19, in particular** (`growth_natural`): `h_0 > 0` for every `a ≠ 1/2` (`h0_pos`, from two words `0^L`, `2^L` with disjoint images, which add `P(u)log((P(u)+P(v))/P(u)) + P(v)log((P(u)+P(v))/P(v))` of exact-map entropy per block); for `1/2 < a < 1`, `d_G(a) > 1` exactly when `a²(2a-1) > 1/27`, and when `a²(2a-1) ≤ 1/27` every interval graph has Hausdorff dimension above `d_G(a)` | [HZero](Okamoto/HZero.lean) |
| **Theorem 16** for `0 < a ≤ 1/2`: a staircase count gives `dim_A G_a = 1`; below `1/2` the function is strictly increasing and every level set is a point, at `1/2` the middle third is a level set of dimension one | [AssouadLow](Okamoto/AssouadLow.lean) |
| **Corollary 17**: the three-branch multiplicity recursion, `L_n ≤ 20uⁿ`, `m_n(1/2) ≥ u^{n-2}` with `u³ = u² + 2`, so `dim_H f_g^{-1}(1/2) = max_y dim_H f_g^{-1}(y) = log u/log 3` and `dim_A G_g = 1 + log u/log 3` | [GoldA](Okamoto/GoldA.lean) |

The declarations `Okamoto.okamoto_dimension`, `Okamoto.golden_exception` and `Okamoto.assouad_slices` are the main results. They use Mathlib's `dimH`. At the golden parameter the formal result establishes a strict gap. The numerical estimates of Theorem 10 are separate [integer interval computations](../checks/).

## Proof strategy and scope

The Lean proof specializes to the Okamoto system. For the upper bound it constructs covers by descending through finitely many levels. A fine row meets only a bounded number of relevant coarser rows of a fixed type. Missing a cover forces a fixed increase in a normalized logarithm of the row count, so this cannot persist. The lower bound uses separated selections and finite samples. For the golden example a seven-state recursion gives an explicit affinity loss and a uniform gap.

For Theorem 16 the Assouad dimension is defined by covering numbers with closed squares, as in the paper. The upper bound covers a ball by at most four columns and uses the multiplicity bound `L_n`; the lower bound counts squares over the `L_n` descendants of an all-left column. A slice of largest dimension is obtained from record lengths of `L_n e^{-sn}` and a limit height, using the mass distribution principle with finite samples.

The entropy-rate theorem (Theorem 4) is proved in full for an arbitrary affine system with positive probabilities. The formalization of the remaining results (general planar systems, the criterion, the Pisot family, exact dimensions of measures, restrictions and permutations) is in progress.
