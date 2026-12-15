import Okamoto.Pis4
import Okamoto.Hellinger
/-!
# Theorem 11, strict drop: nearly uniform dyadic cells

For a probability measure `μ` on `[0,1]`, let `H_n` be its entropy on the dyadic cells of depth
`n`.  For a cell `P` of depth `n` the relative entropy of its conditional law at depth `n + k`
with respect to the uniform law is `KL(P,k)`; it increases with `k`, and
`Σ_P μ(P) KL(P,k) = k log 2 + H_n − H_{n+k}`.  If `H_n ≥ n log 2 − o(n)`, some cell of large
depth has `KL(P,j)` small.  Relative entropy bounds the Hellinger distance, hence the total
variation, so `μ` restricted to such a cell gives every subinterval nearly its proportional
mass.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology Set MeasureTheory Metric
open scoped ENNReal

/-- The dyadic cell `[m 2^{-n}, (m+1) 2^{-n})`. -/
def dyc (n m : ℕ) : Set ℝ := Ico ((m:ℝ) / 2 ^ n) (((m:ℝ) + 1) / 2 ^ n)

lemma measurableSet_dyc (n m : ℕ) : MeasurableSet (dyc n m) := measurableSet_Ico

lemma mem_dyc_floor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ∈ dyc n ⌊x * 2 ^ n⌋₊ := by
  have hp : (0:ℝ) < 2 ^ n := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hp]; exact Nat.floor_le (by positivity)
  · rw [lt_div_iff₀ hp]; exact Nat.lt_floor_add_one _

lemma mem_dyc_iff {n m : ℕ} {x : ℝ} :
    x ∈ dyc n m ↔ (m:ℝ) ≤ x * 2 ^ n ∧ x * 2 ^ n < m + 1 := by
  have hp : (0:ℝ) < 2 ^ n := by positivity
  simp only [dyc, mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp]

lemma dyc_child (n m k c : ℕ) (hc : c < 2 ^ k) : dyc (n + k) (2 ^ k * m + c) ⊆ dyc n m := by
  intro x hx
  rw [mem_dyc_iff] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  have hk : (0:ℝ) < 2 ^ k := by positivity
  have hck : (c:ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hc
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  push_cast at h1 h2
  rw [pow_add] at h1 h2
  constructor
  · nlinarith
  · nlinarith

lemma dyc_disjoint (n : ℕ) {m m' : ℕ} (h : m ≠ m') : Disjoint (dyc n m) (dyc n m') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_dyc_iff] at hx hx'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (m:ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    linarith [hx.2, hx'.1]
  · have : (m':ℝ) + 1 ≤ m := by exact_mod_cast hlt
    linarith [hx.1, hx'.2]

lemma dyc_union (n m k : ℕ) :
    dyc n m = ⋃ c ∈ Finset.range (2 ^ k), dyc (n + k) (2 ^ k * m + c) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun c hc =>
    dyc_child n m k c (Finset.mem_range.mp hc))
  have hx' := (mem_dyc_iff.mp hx)
  have hx0 : 0 ≤ x := by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hp : (0:ℝ) < 2 ^ n := by positivity
    nlinarith [hx'.1]
  set F := ⌊x * 2 ^ (n + k)⌋₊
  have hF := mem_dyc_floor (n + k) hx0
  have hk : (0:ℝ) < 2 ^ k := by positivity
  have e : x * 2 ^ (n + k) = x * 2 ^ n * 2 ^ k := by rw [pow_add]; ring
  have hge : 2 ^ k * m ≤ F := by
    refine Nat.le_floor ?_
    push_cast; rw [e]; nlinarith [hx'.1]
  have hlt : F < 2 ^ k * m + 2 ^ k := by
    have : x * 2 ^ (n + k) < ((2 ^ k * m + 2 ^ k : ℕ) : ℝ) := by
      push_cast; rw [e]; nlinarith [hx'.2]
    exact (Nat.floor_lt (by positivity)).mpr this
  refine mem_iUnion₂.mpr ⟨F - 2 ^ k * m, Finset.mem_range.mpr (by omega), ?_⟩
  rw [show 2 ^ k * m + (F - 2 ^ k * m) = F by omega]; exact hF

lemma dyc_cover (n : ℕ) : Ico (0:ℝ) 2 = ⋃ m ∈ Finset.range (2 ^ (n + 1)), dyc n m := by
  have hp : (0:ℝ) < 2 ^ n := by positivity
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun m hm => fun x hx => ?_)
  · refine mem_iUnion₂.mpr ⟨⌊x * 2 ^ n⌋₊, Finset.mem_range.mpr ?_, mem_dyc_floor n hx.1⟩
    have : x * 2 ^ n < ((2 ^ (n + 1) : ℕ) : ℝ) := by push_cast; rw [pow_succ]; nlinarith [hx.2]
    exact (Nat.floor_lt (by nlinarith [hx.1])).mpr this
  · rw [mem_dyc_iff] at hx
    have hm' : (m:ℝ) + 1 ≤ 2 ^ (n + 1) := by exact_mod_cast Finset.mem_range.mp hm
    rw [pow_succ] at hm'
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    constructor <;> nlinarith [hx.1, hx.2]

lemma pairwise_dyc (n : ℕ) (T : Finset ℕ) :
    Set.PairwiseDisjoint (↑T : Set ℕ) (dyc n) := fun _ _ _ _ h => dyc_disjoint n h

section prob

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0)
include hμ

lemma sum_dyc (n : ℕ) : ∑ m ∈ Finset.range (2 ^ (n + 1)), μ.real (dyc n m) = 1 := by
  rw [← measureReal_biUnion_finset (pairwise_dyc n _) fun m _ => measurableSet_dyc n m,
    ← dyc_cover]
  have : μ (Ico (0:ℝ) 2) = 1 := by
    refine le_antisymm prob_le_one ?_
    have h1 : μ (Icc (0:ℝ) 1) = 1 := (prob_compl_eq_zero_iff measurableSet_Icc).mp hμ
    rw [← h1]
    exact measure_mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  simp [measureReal_def, this]

end prob

/-! ### Reindexing dyadic children -/

lemma sum_range_mul_pow {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a k : ℕ) :
    ∑ j ∈ Finset.range (2 ^ k * a), f j = ∑ m ∈ Finset.range a, ∑ c ∈ Finset.range (2 ^ k), f (2 ^ k * m + c) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-! ### Entropy on the dyadic grid -/

/-- Entropy of `μ` on the dyadic cells of depth `n`. -/
def Hd (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ (n + 1)), negMulLog (μ.real (dyc n m))

/-- Relative entropy of the conditional law of a cell at depth `n + k` to the uniform law. -/
def KLc (μ : Measure ℝ) (n m k : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (2 ^ k), μ.real (dyc (n + k) (2 ^ k * m + c)) / μ.real (dyc n m) *
    log (μ.real (dyc (n + k) (2 ^ k * m + c)) / μ.real (dyc n m) * 2 ^ k)

lemma sum_children (μ : Measure ℝ) [IsFiniteMeasure μ] (n m k : ℕ) :
    ∑ c ∈ Finset.range (2 ^ k), μ.real (dyc (n + k) (2 ^ k * m + c)) = μ.real (dyc n m) := by
  rw [dyc_union n m k, measureReal_biUnion_finset]
  · intro c _ c' _ h
    exact dyc_disjoint _ (by omega)
  · exact fun c _ => measurableSet_dyc _ _

lemma negMulLog_le_log_card {N : ℕ} (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i ∈ Finset.range N, p i = 1) : ∑ i ∈ Finset.range N, negMulLog (p i) ≤ log N := by
  have hN : (0:ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at h1
    · exact_mod_cast h
  have key : ∀ i, negMulLog (p i) ≤ p i * log N + (1 / N - p i) := by
    intro i
    rcases (hp i).eq_or_lt with h | h
    · rw [← h]; simp
    · have := log_le_sub_one_of_pos (show 0 < 1 / (N * p i) by positivity)
      rw [one_div, log_inv, log_mul hN.ne' h.ne'] at this
      have e : (N * p i)⁻¹ - 1 = (1 / N - p i) / p i := by field_simp
      rw [e] at this
      unfold negMulLog
      have := mul_le_mul_of_nonneg_left this h.le
      rw [mul_div_cancel₀ _ h.ne'] at this
      nlinarith
  calc ∑ i ∈ Finset.range N, negMulLog (p i)
      ≤ ∑ i ∈ Finset.range N, (p i * log N + (1 / N - p i)) := Finset.sum_le_sum fun i _ => key i
    _ = log N := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, Finset.sum_sub_distrib, h1,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp; ring

lemma split_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (x + y) * log ((x + y) * 2 ^ k) ≤ x * log (x * 2 ^ (k+1)) + y * log (y * 2 ^ (k+1)) := by
  have h2 : (0:ℝ) < 2 := two_pos
  have hmono : ∀ z : ℝ, 0 ≤ z → z * log (z * 2 ^ k) ≤ z * log (z * 2 ^ (k+1)) := by
    intro z hz
    rcases hz.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
        (by rw [pow_succ]; nlinarith [pow_pos h2 k])) hz
  rcases hx.eq_or_lt with h0 | hxp
  · rw [← h0]; simp only [zero_add, zero_mul, add_zero]; exact (hmono y hy).trans (by simp)
  rcases hy.eq_or_lt with h0 | hyp
  · rw [← h0]; simp only [add_zero, zero_mul]; exact (hmono x hx).trans (by simp)
  have hphi := Info.phiF_nonneg hx hy
  unfold Info.phiF at hphi
  have hs : 0 < x + y := by linarith
  have e : negMulLog ((x + y) / 2) = (negMulLog (x + y) + (x + y) * log 2) / 2 := by
    unfold negMulLog; rw [log_div hs.ne' two_ne_zero]; ring
  rw [e] at hphi
  rw [log_mul hs.ne' (by positivity), log_mul hxp.ne' (by positivity),
    log_mul hyp.ne' (by positivity), log_pow, log_pow]
  unfold negMulLog at hphi
  push_cast
  nlinarith

/-- **Refining increases relative entropy.** -/
lemma KLc_mono (μ : Measure ℝ) [IsFiniteMeasure μ] (n m k : ℕ) :
    KLc μ n m k ≤ KLc μ n m (k + 1) := by
  set P := μ.real (dyc n m)
  have hP : 0 ≤ P := measureReal_nonneg
  unfold KLc
  rw [show 2 ^ (k + 1) = 2 ^ 1 * 2 ^ k by ring, sum_range_mul_pow _ (2 ^ k) 1]
  refine Finset.sum_le_sum fun c _ => ?_
  have hch := sum_children μ (n + k) (2 ^ k * m + c) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one] at hch ⊢
  have i0 : 2 * (2 ^ k * m + c) + 0 = 2 * 2 ^ k * m + (2 * c + 0) := by ring
  have i1 : 2 * (2 ^ k * m + c) + 1 = 2 * 2 ^ k * m + (2 * c + 1) := by ring
  rw [i0, i1, show n + k + 1 = n + (k + 1) by ring] at hch
  rw [← hch]
  have hx : 0 ≤ μ.real (dyc (n + (k + 1)) (2 * 2 ^ k * m + (2 * c + 0))) := measureReal_nonneg
  have hy : 0 ≤ μ.real (dyc (n + (k + 1)) (2 * 2 ^ k * m + (2 * c + 1))) := measureReal_nonneg
  generalize μ.real (dyc (n + (k + 1)) (2 * 2 ^ k * m + (2 * c + 0))) = x at *
  generalize μ.real (dyc (n + (k + 1)) (2 * 2 ^ k * m + (2 * c + 1))) = y at *
  have := split_le (div_nonneg hx hP) (div_nonneg hy hP) k
  rw [← add_div] at this
  convert this using 2 <;> ring_nf

section prob2

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0)
include hμ

lemma Hd_le (n : ℕ) : Hd μ n ≤ (n + 1) * log 2 := by
  have := negMulLog_le_log_card (N := 2 ^ (n + 1)) (fun m => μ.real (dyc n m))
    (fun m => measureReal_nonneg) (sum_dyc μ hμ n)
  rw [Hd]; push_cast at this; rw [log_pow] at this; push_cast at this; exact this

/-- **The global identity for conditional relative entropies.** -/
theorem sum_KLc (n k : ℕ) :
    ∑ m ∈ Finset.range (2 ^ (n + 1)), μ.real (dyc n m) * KLc μ n m k =
      k * log 2 + Hd μ n - Hd μ (n + k) := by
  have hloc : ∀ m, μ.real (dyc n m) * KLc μ n m k =
      negMulLog (μ.real (dyc n m)) + k * log 2 * μ.real (dyc n m) -
        ∑ c ∈ Finset.range (2 ^ k), negMulLog (μ.real (dyc (n + k) (2 ^ k * m + c))) := by
    intro m
    set P := μ.real (dyc n m)
    set Q : ℕ → ℝ := fun c => μ.real (dyc (n + k) (2 ^ k * m + c))
    have hsum : ∑ c ∈ Finset.range (2 ^ k), Q c = P := sum_children μ n m k
    have hQ : ∀ c, 0 ≤ Q c := fun c => measureReal_nonneg
    rcases (measureReal_nonneg : 0 ≤ P).eq_or_lt with h0 | hP
    · have hz : ∀ c ∈ Finset.range (2 ^ k), Q c = 0 := by
        intro c hc
        have := Finset.single_le_sum (f := Q) (fun c _ => hQ c) hc
        rw [hsum, show P = 0 from h0.symm] at this
        exact le_antisymm this (hQ c)
      rw [show P = 0 from h0.symm, Finset.sum_eq_zero fun c hc => by
        show negMulLog (Q c) = 0; rw [hz c hc]; simp]
      simp
    · have hterm : ∀ c, P * (Q c / P * log (Q c / P * 2 ^ k)) =
          -negMulLog (Q c) + k * log 2 * Q c - Q c * log P := by
        intro c
        rcases (hQ c).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [← mul_assoc, mul_div_cancel₀ _ hP.ne', log_mul (by positivity) (by positivity),
            log_div h.ne' hP.ne', log_pow]
          unfold negMulLog; push_cast; ring
      unfold KLc
      rw [Finset.mul_sum]
      simp only [Q] at hterm
      rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [Q] at hsum
      rw [hsum, Finset.sum_neg_distrib]
      unfold negMulLog; ring
  rw [Finset.sum_congr rfl fun m _ => hloc m, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_dyc μ hμ n, mul_one,
    ← sum_range_mul_pow (fun j => negMulLog (μ.real (dyc (n + k) j))) (2 ^ (n + 1)) k]
  unfold Hd
  rw [show 2 ^ k * 2 ^ (n + 1) = 2 ^ (n + k + 1) by rw [← pow_add]; ring_nf]
  ring

end prob2

/-! ### Full local dimension gives nearly full entropy -/

lemma ball_le_rpow_of_tendsto (μ : Measure ℝ) {x : ℝ}
    (h : Tendsto (fun r => log (μ.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 1))
    {s : ℝ} (hs : s < 1) : ∀ᶠ r in 𝓝[>] (0:ℝ), μ.real (closedBall x r) ≤ r ^ s := by
  have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), s < log (μ.real (closedBall x r)) / log r :=
    h.eventually (lt_mem_nhds hs)
  have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [h1, h2] with r hr hr2
  have hlog : log r < 0 := log_neg hr2.1 hr2.2
  rcases (measureReal_nonneg : 0 ≤ μ.real (closedBall x r)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact (rpow_pos_of_pos hr2.1 s).le
  · rw [lt_div_iff_of_neg hlog] at hr
    rw [← exp_log hpos, rpow_def_of_pos hr2.1]
    exact exp_le_exp.mpr (by rw [mul_comm]; exact hr.le)

/-- Points of `[0,1]` whose dyadic balls from depth `m` on have mass at most `r^s`. -/
def goodS (μ : Measure ℝ) (s : ℝ) (m : ℕ) : Set ℝ :=
  {x | x ∈ Icc (0:ℝ) 1 ∧ ∀ k ≥ m, μ.real (closedBall x ((2:ℝ)⁻¹ ^ k)) ≤ ((2:ℝ)⁻¹ ^ k) ^ s}

lemma goodS_mono (μ : Measure ℝ) (s : ℝ) : Monotone (goodS μ s) :=
  fun _ _ h _ hx => ⟨hx.1, fun k hk => hx.2 k (h.trans hk)⟩

lemma tendsto_two_inv_pow : Tendsto (fun k : ℕ => (2:ℝ)⁻¹ ^ k) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    Eventually.of_forall fun k => Set.mem_Ioi.mpr (by positivity)⟩

lemma dyc_sub_ball {n i : ℕ} {x : ℝ} (hx : x ∈ dyc n i) :
    dyc n i ⊆ closedBall x ((2:ℝ)⁻¹ ^ n) := by
  intro y hy
  rw [mem_dyc_iff] at hx hy
  have hp : (0:ℝ) < 2 ^ n := by positivity
  rw [Metric.mem_closedBall, Real.dist_eq, inv_pow, abs_le]
  have e : (2 ^ n : ℝ)⁻¹ * 2 ^ n = 1 := inv_mul_cancel₀ hp.ne'
  constructor <;> nlinarith [inv_pos.mpr hp]

section lowerH

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0)

lemma Hd_ge_goodS {s : ℝ} (hs : 0 ≤ s) {m n : ℕ} (hmn : m ≤ n) :
    n * s * log 2 * μ.real (goodS μ s m) ≤ Hd μ n := by
  classical
  set T := (Finset.range (2 ^ (n + 1))).filter fun i => (dyc n i ∩ goodS μ s m).Nonempty
  have hcov : goodS μ s m ⊆ ⋃ i ∈ T, dyc n i := by
    intro x hx
    have hx2 : x ∈ Ico (0:ℝ) 2 := ⟨hx.1.1, by linarith [hx.1.2]⟩
    rw [dyc_cover n] at hx2
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx2
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, x, hxi, hx⟩, hxi⟩
  have hmass : μ.real (goodS μ s m) ≤ ∑ i ∈ T, μ.real (dyc n i) :=
    (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hcell : ∀ i ∈ T, n * s * log 2 * μ.real (dyc n i) ≤ negMulLog (μ.real (dyc n i)) := by
    intro i hi
    obtain ⟨x, hxi, hxg⟩ := (Finset.mem_filter.mp hi).2
    have hle : μ.real (dyc n i) ≤ ((2:ℝ)⁻¹ ^ n) ^ s :=
      (measureReal_mono (dyc_sub_ball hxi)).trans (hxg.2 n hmn)
    rcases (measureReal_nonneg : 0 ≤ μ.real (dyc n i)).eq_or_lt with h0 | hq
    · rw [← h0]; simp
    · unfold negMulLog
      have hlog : log (μ.real (dyc n i)) ≤ -(n * s * log 2) := by
        have := log_le_log hq hle
        rw [log_rpow (by positivity), log_pow, log_inv] at this
        linarith
      nlinarith
  calc n * s * log 2 * μ.real (goodS μ s m)
      ≤ n * s * log 2 * ∑ i ∈ T, μ.real (dyc n i) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = ∑ i ∈ T, n * s * log 2 * μ.real (dyc n i) := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ T, negMulLog (μ.real (dyc n i)) := Finset.sum_le_sum hcell
    _ ≤ Hd μ n := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => negMulLog_nonneg measureReal_nonneg measureReal_le_one

include hμ in
lemma tendsto_goodS
    (hloc : ∀ᵐ x ∂μ, Tendsto (fun r => log (μ.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 1))
    {s : ℝ} (hs : s < 1) : Tendsto (fun m => μ (goodS μ s m)) atTop (𝓝 1) := by
  have h := tendsto_measure_iUnion_atTop (μ := μ) (goodS_mono μ s)
  have hae : ∀ᵐ x ∂μ, x ∈ ⋃ m, goodS μ s m := by
    have hI : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := ae_iff.mpr hμ
    filter_upwards [hloc, hI] with x hx hx01
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_two_inv_pow.eventually
      (ball_le_rpow_of_tendsto μ hx hs))
    exact mem_iUnion.mpr ⟨m, hx01, fun k hk => hm k hk⟩
  have h1 : μ (⋃ m, goodS μ s m) = 1 := by
    refine le_antisymm prob_le_one ?_
    have h0 : μ (⋃ m, goodS μ s m)ᶜ = 0 := ae_iff.mp hae
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ (⋃ m, goodS μ s m) + μ (⋃ m, goodS μ s m)ᶜ := measure_univ_le_add_compl _
      _ = μ (⋃ m, goodS μ s m) := by rw [h0, add_zero]
  rw [h1] at h; exact h

include hμ in
/-- **Full local dimension gives nearly full dyadic entropy.** -/
theorem Hd_ge_eventually
    (hloc : ∀ᵐ x ∂μ, Tendsto (fun r => log (μ.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, (1 - ε) * n * log 2 ≤ Hd μ n := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  rcases le_or_gt 1 ε with h1 | h1
  · refine ⟨0, fun n _ => ?_⟩
    have : (1 - ε) * n * log 2 ≤ 0 := by
      have : (1 - ε) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)
      exact mul_nonpos_of_nonpos_of_nonneg this hl2.le
    exact this.trans (Finset.sum_nonneg fun i _ => negMulLog_nonneg measureReal_nonneg
      measureReal_le_one)
  set s := 1 - ε / 2
  have hs : s < 1 := by simp only [s]; linarith
  have hs0 : 0 ≤ s := by simp only [s]; linarith
  have ht := tendsto_goodS μ hμ hloc hs
  have hsp : 0 < s := by simp only [s]; linarith
  have hθ : (1 - ε) / s < 1 := by rw [div_lt_one hsp]; simp only [s]; linarith
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds
    (show ENNReal.ofReal ((1 - ε) / s) < 1 from by
      rw [ENNReal.ofReal_lt_one]; exact hθ)))
  refine ⟨m, fun n hn => ?_⟩
  have hg := hm m le_rfl
  have hreal : (1 - ε) / s ≤ μ.real (goodS μ s m) := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono (measure_ne_top μ _) hg.le
    rwa [ENNReal.toReal_ofReal (div_nonneg (by linarith) hs0)] at this
  have := Hd_ge_goodS μ hs0 hn
  calc (1 - ε) * n * log 2 = n * s * log 2 * ((1 - ε) / s) := by field_simp
    _ ≤ n * s * log 2 * μ.real (goodS μ s m) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ ≤ Hd μ n := this

end lowerH

/-! ### A nearly flat parent -/

lemma KLc_zero (μ : Measure ℝ) (n m : ℕ) : KLc μ n m 0 = 0 := by
  unfold KLc
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton, one_mul, add_zero, mul_one]
  rcases eq_or_ne (μ.real (dyc n m)) 0 with h | h
  · simp [h]
  · rw [div_self h]; simp

lemma KLc_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] (n m k : ℕ) : 0 ≤ KLc μ n m k := by
  have := monotone_nat_of_le_succ (KLc_mono μ n m) (Nat.zero_le k)
  rwa [KLc_zero] at this

lemma sum_deficit (μ : Measure ℝ) (N j T : ℕ) :
    ∑ i ∈ Finset.range T, ((j:ℝ) * log 2 + Hd μ (N + i * j) - Hd μ (N + i * j + j)) =
      T * j * log 2 + Hd μ N - Hd μ (N + T * j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, show N + (T + 1) * j = N + T * j + j by ring]
    push_cast; ring

section flat

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0)

include hμ in
/-- **Some parent is nearly uniform at depth `j` below it.** -/
theorem exists_flat_parent
    (hloc : ∀ᵐ x ∂μ, Tendsto (fun r => log (μ.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 1))
    (j : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ n m, 0 < μ.real (dyc n m) ∧ KLc μ n m j ≤ δ := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set ε := δ / (2 * ((j:ℝ) + 1) * log 2) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Hd_ge_eventually μ hμ hloc hε
  obtain ⟨T, hT⟩ := exists_nat_gt ((1 + ε * N) * log 2 / (δ / 2))
  have hpos : 0 < (1 + ε * N) * log 2 / (δ / 2) := by positivity
  have hT0 : 0 < (T:ℝ) := hpos.trans hT
  have hT1 : (1 + ε * N) * log 2 < T * (δ / 2) := by
    rwa [div_lt_iff₀ (by positivity)] at hT
  have hεj : ε * j * log 2 ≤ δ / 2 := by
    rw [hεdef]
    have : (j:ℝ) / ((j:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc δ / (2 * ((j:ℝ) + 1) * log 2) * j * log 2 = δ / 2 * ((j:ℝ) / ((j:ℝ) + 1)) := by
          field_simp
      _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = δ / 2 := mul_one _
  have hsum : ∑ i ∈ Finset.range T, ((j:ℝ) * log 2 + Hd μ (N + i * j) - Hd μ (N + i * j + j)) ≤
      ∑ i ∈ Finset.range T, δ := by
    rw [sum_deficit, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 := Hd_le μ hμ N
    have h2 := hN (N + T * j) (Nat.le_add_right _ _)
    push_cast at h2
    nlinarith
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by
    rintro rfl; simp at hT0)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hne hsum
  set n := N + i * j
  rw [← sum_KLc μ hμ n j] at hi
  by_contra H
  push Not at H
  obtain ⟨m0, hm0, hpos0⟩ : ∃ m ∈ Finset.range (2 ^ (n + 1)), 0 < μ.real (dyc n m) := by
    by_contra h; push Not at h
    have := Finset.sum_eq_zero fun m hm => le_antisymm (h m hm) measureReal_nonneg
    rw [sum_dyc μ hμ n] at this; norm_num at this
  have : δ < ∑ m ∈ Finset.range (2 ^ (n + 1)), μ.real (dyc n m) * KLc μ n m j := by
    calc δ = ∑ m ∈ Finset.range (2 ^ (n + 1)), μ.real (dyc n m) * δ := by
          rw [← Finset.sum_mul, sum_dyc μ hμ n, one_mul]
      _ < _ := by
        refine Finset.sum_lt_sum (fun m _ => ?_) ⟨m0, hm0, ?_⟩
        · rcases (measureReal_nonneg : 0 ≤ μ.real (dyc n m)).eq_or_lt with h0 | hp
          · rw [← h0]; simp
          · exact mul_le_mul_of_nonneg_left (H n m hp).le hp.le
        · exact mul_lt_mul_of_pos_left (H n m0 hpos0) hpos0
  linarith

end flat

/-! ### Relative entropy controls total variation -/

/-- Total variation of the conditional law of a cell from the uniform law. -/
def tvc (μ : Measure ℝ) (n m k : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (2 ^ k), |μ.real (dyc (n + k) (2 ^ k * m + c)) / μ.real (dyc n m) -
    (2:ℝ)⁻¹ ^ k|

lemma xlog_ge_hel {q u : ℝ} (hq : 0 ≤ q) (hu : 0 < u) :
    2 * q - 2 * (sqrt q * sqrt u) ≤ q * log (q / u) := by
  rcases hq.eq_or_lt with h0 | hq
  · rw [← h0]; simp
  · have ha := sqrt_pos.mpr hq
    have hb := sqrt_pos.mpr hu
    have e : q / u = (sqrt q / sqrt u) ^ 2 := by rw [div_pow, sq_sqrt hq.le, sq_sqrt hu.le]
    rw [e, log_pow]
    have h1 := one_sub_inv_le_log_of_pos (div_pos ha hb)
    rw [inv_div] at h1
    have hq' : q = sqrt q * sqrt q := (mul_self_sqrt hq.le).symm
    have h2 : sqrt q * sqrt q * (1 - sqrt u / sqrt q) = sqrt q * sqrt q - sqrt q * sqrt u := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_self_nonneg (sqrt q))
    rw [h2] at h3
    have h4 : q * log (sqrt q / sqrt u) = sqrt q * sqrt q * log (sqrt q / sqrt u) := by
      rw [← hq']
    push_cast
    linarith

lemma tvc_le (μ : Measure ℝ) [IsFiniteMeasure μ] {n m : ℕ} (hP : 0 < μ.real (dyc n m)) (k : ℕ) :
    tvc μ n m k ≤ 2 * sqrt (KLc μ n m k) := by
  set P := μ.real (dyc n m)
  set q : ℕ → ℝ := fun c => μ.real (dyc (n + k) (2 ^ k * m + c)) / P
  set u : ℝ := (2:ℝ)⁻¹ ^ k
  have hu : 0 < u := by positivity
  have hq0 : ∀ c, 0 ≤ q c := fun c => div_nonneg measureReal_nonneg hP.le
  have hq1 : ∑ c ∈ Finset.range (2 ^ k), q c = 1 := by
    simp only [q]; rw [← Finset.sum_div, sum_children μ n m k, div_self hP.ne']
  have hu1 : ∑ c ∈ Finset.range (2 ^ k), u = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp [u]
  have hlog : ∀ c, q c * log (q c * 2 ^ k) = q c * log (q c / u) := by
    intro c; congr 2; simp [u, div_eq_mul_inv]
  -- Hellinger lower bound
  have hKL : ∑ c ∈ Finset.range (2 ^ k), (sqrt (q c) - sqrt u) ^ 2 ≤ KLc μ n m k := by
    have e : ∀ c, (sqrt (q c) - sqrt u) ^ 2 = q c + u - 2 * (sqrt (q c) * sqrt u) := by
      intro c; rw [sub_sq, sq_sqrt (hq0 c), sq_sqrt hu.le]; ring
    have e2 : ∑ c ∈ Finset.range (2 ^ k), (sqrt (q c) - sqrt u) ^ 2 =
        ∑ c ∈ Finset.range (2 ^ k), (2 * q c - 2 * (sqrt (q c) * sqrt u)) := by
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, hq1, hu1, ← Finset.mul_sum]
      ring
    rw [e2]
    unfold KLc
    refine Finset.sum_le_sum fun c _ => ?_
    have := xlog_ge_hel (hq0 c) hu
    rw [← hlog c] at this
    exact this
  -- Cauchy–Schwarz
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ k))
    (fun c => |sqrt (q c) - sqrt u|) (fun c => sqrt (q c) + sqrt u)
  have htv : tvc μ n m k = ∑ c ∈ Finset.range (2 ^ k), |sqrt (q c) - sqrt u| * (sqrt (q c) + sqrt u) := by
    unfold tvc
    refine Finset.sum_congr rfl fun c _ => ?_
    have : q c - u = (sqrt (q c) - sqrt u) * (sqrt (q c) + sqrt u) := by
      rw [show (sqrt (q c) - sqrt u) * (sqrt (q c) + sqrt u) = sqrt (q c) ^ 2 - sqrt u ^ 2 by ring,
        sq_sqrt (hq0 c), sq_sqrt hu.le]
    show |q c - u| = _
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg (q c)) (sqrt_nonneg u))]
  have hsq : ∑ c ∈ Finset.range (2 ^ k), (sqrt (q c) + sqrt u) ^ 2 ≤ 4 := by
    calc ∑ c ∈ Finset.range (2 ^ k), (sqrt (q c) + sqrt u) ^ 2
        ≤ ∑ c ∈ Finset.range (2 ^ k), 2 * (q c + u) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h1 := sq_sqrt (hq0 c); have h2 := sq_sqrt hu.le
          nlinarith [sq_nonneg (sqrt (q c) - sqrt u)]
      _ = 4 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hq1, hu1]; norm_num
  simp only [sq_abs] at hCS
  rw [← htv] at hCS
  have h4 : tvc μ n m k ^ 2 ≤ 4 * KLc μ n m k := by
    calc tvc μ n m k ^ 2 ≤ (∑ c ∈ Finset.range (2 ^ k), (sqrt (q c) - sqrt u) ^ 2) *
          ∑ c ∈ Finset.range (2 ^ k), (sqrt (q c) + sqrt u) ^ 2 := hCS
      _ ≤ KLc μ n m k * 4 := mul_le_mul hKL hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (KLc_nonneg μ n m k)
      _ = 4 * KLc μ n m k := mul_comm _ _
  have := abs_le_sqrt h4
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_mul (by positivity), sqrt_sq (by norm_num)] at this
  exact (le_abs_self _).trans this

/-! ### Masses of subintervals of a nearly flat cell -/

lemma volume_dyc (N i : ℕ) : volume.real (dyc N i) = (2:ℝ)⁻¹ ^ N := by
  have hp : (0:ℝ) < 2 ^ N := by positivity
  rw [dyc, volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) hp.le), inv_pow,
    ← sub_div]
  ring

lemma volume_dyc_ne_top (N i : ℕ) : volume (dyc N i) ≠ ∞ := measure_Ico_lt_top.ne

lemma dyc_nonempty (N i : ℕ) : (dyc N i).Nonempty :=
  ⟨_, left_mem_Ico.mpr (div_lt_div_of_pos_right (by linarith) (by positivity))⟩

/-- **A nearly uniform cell gives every subinterval nearly its proportional mass.** -/
theorem interval_bound (μ : Measure ℝ) [IsFiniteMeasure μ] {n m : ℕ}
    (hP : 0 < μ.real (dyc n m)) (k : ℕ) {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ dyc n m) :
    |μ.real (Icc a b) / μ.real (dyc n m) - 2 ^ n * (b - a)| ≤
      tvc μ n m k + 2 * (2:ℝ)⁻¹ ^ k := by
  classical
  set P := μ.real (dyc n m)
  set ch : ℕ → Set ℝ := fun c => dyc (n + k) (2 ^ k * m + c)
  set u : ℝ := (2:ℝ)⁻¹ ^ k
  set R := Finset.range (2 ^ k)
  set A := R.filter fun c => ch c ⊆ Icc a b
  set B := R.filter fun c => (ch c ∩ Icc a b).Nonempty
  set q : ℕ → ℝ := fun c => μ.real (ch c) / P
  have hτ : tvc μ n m k = ∑ c ∈ R, |q c - u| := rfl
  have hJU : Icc a b = ⋃ c ∈ R, (ch c ∩ Icc a b) := by
    ext x; constructor
    · intro hx
      have := hJ hx
      rw [dyc_union n m k] at this
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp this
      exact mem_iUnion₂.mpr ⟨c, hc, hxc, hx⟩
    · intro hx; obtain ⟨c, _, hxc⟩ := mem_iUnion₂.mp hx; exact hxc.2
  have hdisj : Set.PairwiseDisjoint (↑R) fun c => ch c ∩ Icc a b := by
    intro c _ c' _ h
    exact (dyc_disjoint (n + k) (by omega : 2 ^ k * m + c ≠ 2 ^ k * m + c')).mono
      inter_subset_left inter_subset_left
  have hmeas : ∀ c ∈ R, MeasurableSet (ch c ∩ Icc a b) := fun c _ =>
    (measurableSet_dyc _ _).inter measurableSet_Icc
  have hμJ : μ.real (Icc a b) = ∑ c ∈ R, μ.real (ch c ∩ Icc a b) := by
    conv_lhs => rw [hJU]
    exact measureReal_biUnion_finset hdisj hmeas
  have hvJ : b - a = ∑ c ∈ R, volume.real (ch c ∩ Icc a b) := by
    rw [← volume_real_Icc_of_le hab]
    conv_lhs => rw [hJU]
    exact measureReal_biUnion_finset hdisj hmeas fun c _ =>
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
  have hAR : A ⊆ R := Finset.filter_subset _ _
  have hAB : A ⊆ B := by
    intro c hc
    obtain ⟨hcR, hsub⟩ := Finset.mem_filter.mp hc
    obtain ⟨x, hx⟩ := dyc_nonempty (n + k) (2 ^ k * m + c)
    exact Finset.mem_filter.mpr ⟨hcR, x, hx, hsub hx⟩
  -- the generic sandwich
  have hlow : ∀ (ν : Measure ℝ), (∀ c, ν (ch c) ≠ ∞) →
      ∑ c ∈ A, ν.real (ch c) ≤ ∑ c ∈ R, ν.real (ch c ∩ Icc a b) := by
    intro ν _
    calc ∑ c ∈ A, ν.real (ch c) = ∑ c ∈ A, ν.real (ch c ∩ Icc a b) :=
          Finset.sum_congr rfl fun c hc => by rw [inter_eq_left.mpr (Finset.mem_filter.mp hc).2]
      _ ≤ ∑ c ∈ R, ν.real (ch c ∩ Icc a b) :=
          Finset.sum_le_sum_of_subset_of_nonneg hAR fun _ _ _ => measureReal_nonneg
  have hup : ∀ (ν : Measure ℝ), (∀ c, ν (ch c) ≠ ∞) →
      ∑ c ∈ R, ν.real (ch c ∩ Icc a b) ≤ ∑ c ∈ B, ν.real (ch c) := by
    intro ν hν
    calc ∑ c ∈ R, ν.real (ch c ∩ Icc a b) = ∑ c ∈ B, ν.real (ch c ∩ Icc a b) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun c hcR hcB => ?_
          have : ch c ∩ Icc a b = ∅ := by
            by_contra h
            exact hcB (Finset.mem_filter.mpr ⟨hcR, nonempty_iff_ne_empty.mpr h⟩)
          rw [this]; simp
      _ ≤ ∑ c ∈ B, ν.real (ch c) :=
          Finset.sum_le_sum fun c _ => measureReal_mono inter_subset_left (hν c)
  have hvA := hlow volume fun c => volume_dyc_ne_top _ _
  have hvB := hup volume fun c => volume_dyc_ne_top _ _
  have hμA := hlow μ fun c => measure_ne_top _ _
  have hμB := hup μ fun c => measure_ne_top _ _
  simp only [ch, volume_dyc, Finset.sum_const, nsmul_eq_mul] at hvA hvB
  rw [← hvJ] at hvA hvB
  rw [← hμJ] at hμA hμB
  -- the number of boundary children
  have hcard : B.card ≤ A.card + 2 := by
    have hS : (B \ A).card ≤ 2 := by
      by_cases hne : (B \ A).Nonempty
      · set lo := (B \ A).min' hne
        set hi := (B \ A).max' hne
        have hsub : B \ A ⊆ {lo, hi} := by
          intro c hc
          by_contra hc'
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
          have hlo : lo < c := lt_of_le_of_ne (Finset.min'_le _ _ hc) (Ne.symm hc'.1)
          have hhi : c < hi := lt_of_le_of_ne (Finset.le_max' _ _ hc) hc'.2
          obtain ⟨x1, hx1, hx1J⟩ :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).1).2
          obtain ⟨x3, hx3, hx3J⟩ :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.max'_mem _ hne)).1).2
          have hcA : c ∈ A := by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).1, ?_⟩
            intro y hy
            simp only [ch] at hx1 hx3 hy
            rw [mem_dyc_iff] at hx1 hx3 hy
            have hp : (0:ℝ) < 2 ^ (n + k) := by positivity
            have hlo' : (lo:ℝ) + 1 ≤ c := by exact_mod_cast hlo
            have hhi' : (c:ℝ) + 1 ≤ hi := by exact_mod_cast hhi
            push_cast at hx1 hx3 hy
            have h1 : x1 * 2 ^ (n + k) < y * 2 ^ (n + k) := by linarith [hx1.2, hy.1]
            have h3 : y * 2 ^ (n + k) < x3 * 2 ^ (n + k) := by linarith [hx3.1, hy.2]
            exact ⟨hx1J.1.trans (lt_of_mul_lt_mul_right h1 hp.le).le,
              (lt_of_mul_lt_mul_right h3 hp.le).le.trans hx3J.2⟩
          exact (Finset.mem_sdiff.mp hc).2 hcA
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have := Finset.card_sdiff_add_card_eq_card hAB
    omega
  -- conditional probabilities
  have hqA : (A.card : ℝ) * u - tvc μ n m k ≤ ∑ c ∈ A, q c := by
    have : ∑ c ∈ A, (u - q c) ≤ ∑ c ∈ R, |q c - u| :=
      (Finset.sum_le_sum fun c _ => by rw [abs_sub_comm]; exact le_abs_self _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hAR fun _ _ _ => abs_nonneg _)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hqB : ∑ c ∈ B, q c ≤ B.card * u + tvc μ n m k := by
    have : ∑ c ∈ B, (q c - u) ≤ ∑ c ∈ R, |q c - u| :=
      (Finset.sum_le_sum fun c _ => le_abs_self _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => abs_nonneg _)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hsA : ∑ c ∈ A, q c ≤ μ.real (Icc a b) / P := by
    rw [le_div_iff₀ hP, Finset.sum_mul]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ => ?_) hμA
    simp only [q]; field_simp
  have hsB : μ.real (Icc a b) / P ≤ ∑ c ∈ B, q c := by
    rw [div_le_iff₀ hP, Finset.sum_mul]
    refine hμB.trans_eq (Finset.sum_congr rfl fun c _ => ?_)
    simp only [q]; field_simp
  have hu2 : (2:ℝ) ^ n * (2:ℝ)⁻¹ ^ (n + k) = u := by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (two_ne_zero), one_pow, one_mul]
  have hvA' : (A.card : ℝ) * u ≤ 2 ^ n * (b - a) := by
    rw [← hu2]; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) n]
  have hvB' : 2 ^ n * (b - a) ≤ (B.card : ℝ) * u := by
    rw [← hu2]; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) n]
  have hc' : (B.card : ℝ) ≤ A.card + 2 := by exact_mod_cast hcard
  have hu0 : 0 ≤ u := by positivity
  rw [abs_le]; constructor <;> nlinarith

section flat2

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0)

include hμ in
/-- **A dyadic cell on which `μ` is nearly proportional to length.** -/
theorem flat_interval
    (hloc : ∀ᵐ x ∂μ, Tendsto (fun r => log (μ.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 1))
    {η : ℝ} (hη : 0 < η) : ∃ n m, 0 < μ.real (dyc n m) ∧ ∀ a b, a ≤ b → Icc a b ⊆ dyc n m →
      |μ.real (Icc a b) / μ.real (dyc n m) - 2 ^ n * (b - a)| ≤ η := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  obtain ⟨n, m, hP, hKL⟩ := exists_flat_parent μ hμ hloc k (show 0 < (η / 4) ^ 2 by positivity)
  refine ⟨n, m, hP, fun a b hab hJ => (interval_bound μ hP k hab hJ).trans ?_⟩
  have := tvc_le μ hP k
  have h2 : sqrt (KLc μ n m k) ≤ η / 4 := by
    calc sqrt (KLc μ n m k) ≤ sqrt ((η / 4) ^ 2) := sqrt_le_sqrt hKL
      _ = η / 4 := sqrt_sq (by positivity)
  linarith

end flat2

end
end Okamoto
