import Okamoto.Meas5
/-!
# Lower bound for the local exponent of the stationary measure

Observe the grid cell `Z` of mesh `e^{-nu}` containing the output read from
position `j_n`, and the word `W` of the next `m_n ≈ n(u-η)/Y` letters.  The
conditional probability of `W` given `Z` is rarely much smaller than the
prediction `Q_Z(W)` built from the labels of the inverted cell corners, by the
Borel–Cantelli lemma.  The strong law for the prediction costs and for the
letter probabilities then bounds the mass of the cell, and hence of the ball.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Cells of the grid of mesh `δ`, indexed by naturals. -/
def cz (δ : ℝ) (z : ℕ) : Set ℝ := Ico (z * δ) ((z + 1) * δ)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma mem_cz {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) : y ∈ cz δ ⌊y / δ⌋₊ := by
  constructor
  · rw [← le_div_iff₀ hδ]; exact Nat.floor_le (div_nonneg hy hδ.le)
  · rw [← div_lt_iff₀ hδ]; exact Nat.lt_floor_add_one _

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma floor_eq_of_mem_cz {δ y : ℝ} (hδ : 0 < δ) {z : ℕ} (hy : y ∈ cz δ z) : ⌊y / δ⌋₊ = z := by
  rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) hy.1) hδ.le)]
  exact ⟨by rw [le_div_iff₀ hδ]; exact hy.1, by rw [div_lt_iff₀ hδ]; exact hy.2⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma cz_disjoint {δ : ℝ} (hδ : 0 < δ) {z z' : ℕ} (h : z ≠ z') : Disjoint (cz δ z) (cz δ z') := by
  refine Set.disjoint_left.mpr fun y h1 h2 => h ?_
  rw [← floor_eq_of_mem_cz hδ h1, ← floor_eq_of_mem_cz hδ h2]

lemma sum_nu_cz {δ : ℝ} (hδ : 0 < δ) (Z : Finset ℕ) : ∑ z ∈ Z, S.nu (cz δ z) ≤ 1 := by
  rw [← measure_biUnion_finset (fun z _ z' _ h => cz_disjoint hδ h) (fun z _ => measurableSet_Ico)]
  exact prob_le_one

lemma seqM_floor_eq (j : ℕ) {δ : ℝ} (hδ : 0 < δ) (z : ℕ) :
    S.seqM {ω | ⌊S.Tout (sh j ω) / δ⌋₊ = z} = S.nu (cz δ z) := by
  have : {ω | ⌊S.Tout (sh j ω) / δ⌋₊ = z} = {ω | S.Tout (sh j ω) ∈ cz δ z} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · intro h; rw [← h]; exact mem_cz hδ (S.Tout_mem _).1
    · exact floor_eq_of_mem_cz hδ
  rw [this]
  exact S.seqM_Tout_sh j (measurableSet_Ico (a := (z:ℝ) * δ) (b := ((z:ℝ) + 1) * δ))

lemma measurable_floorZ (j : ℕ) (δ : ℝ) : Measurable fun ω => ⌊S.Tout (sh j ω) / δ⌋₊ :=
  Nat.measurable_floor.comp ((S.measurable_Tout.comp (measurable_sh j)).div_const δ)

lemma nu_Iio : S.nu (Iio 0) = 0 := by
  rw [S.nu_apply measurableSet_Iio]
  have : S.Tout ⁻¹' Iio 0 = ∅ := by
    ext ω; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
    exact (S.Tout_mem ω).1
  rw [this, measure_empty]

/-- A closed ball of radius `δ` meets only three cells. -/
lemma nu_ball_le {δ T : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) :
    S.nu (closedBall T δ) ≤ S.nu (cz δ (⌊T / δ⌋₊ - 1)) + S.nu (cz δ ⌊T / δ⌋₊) +
      S.nu (cz δ (⌊T / δ⌋₊ + 1)) := by
  set Z := ⌊T / δ⌋₊
  have hTz := mem_cz hδ hT
  have hsub : closedBall T δ ⊆ Iio 0 ∪ (cz δ (Z - 1) ∪ cz δ Z ∪ cz δ (Z + 1)) := by
    intro y hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact Or.inl hy0
    right
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    have hyz := mem_cz hδ hy0
    have hT1 : (Z : ℝ) * δ ≤ T := hTz.1
    have hT2 : T < (Z + 1) * δ := hTz.2
    set w := ⌊y / δ⌋₊
    have hw1 : (w : ℝ) * δ ≤ y := hyz.1
    have hw2 : y < (w + 1) * δ := hyz.2
    have a1 : (w : ℝ) < Z + 2 := by
      by_contra h; push_neg at h
      have : (Z + 2 : ℝ) * δ ≤ w * δ := mul_le_mul_of_nonneg_right h hδ.le
      nlinarith
    have a2 : (Z : ℝ) < w + 2 := by
      by_contra h; push_neg at h
      have : (w + 2 : ℝ) * δ ≤ Z * δ := mul_le_mul_of_nonneg_right h hδ.le
      nlinarith
    have b1 : w < Z + 2 := by exact_mod_cast a1
    have b2 : Z < w + 2 := by exact_mod_cast a2
    rcases (show w = Z - 1 ∨ w = Z ∨ w = Z + 1 by omega) with h | h | h
    · exact Or.inl (Or.inl (h ▸ hyz))
    · exact Or.inl (Or.inr (h ▸ hyz))
    · exact Or.inr (h ▸ hyz)
  calc S.nu (closedBall T δ) ≤ S.nu (Iio 0 ∪ (cz δ (Z - 1) ∪ cz δ Z ∪ cz δ (Z + 1))) := measure_mono hsub
    _ ≤ S.nu (Iio 0) + S.nu (cz δ (Z - 1) ∪ cz δ Z ∪ cz δ (Z + 1)) := measure_union_le _ _
    _ ≤ 0 + (S.nu (cz δ (Z - 1)) + S.nu (cz δ Z) + S.nu (cz δ (Z + 1))) := by
        rw [S.nu_Iio]
        gcongr
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = _ := zero_add _

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma tendsto_floor_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n : ℕ => c - 1 / (n:ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn', sub_mul, one_div, inv_mul_cancel₀ hn'.ne']
    have := Nat.lt_floor_add_one (c * n)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    exact Nat.floor_le (by positivity)

lemma summable_exp_neg {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (C * exp (-(n * ε))) ≠ ⊤ := by
  have hs : Summable fun n : ℕ => exp (-(n * ε)) := by
    have h := summable_geometric_of_lt_one (exp_pos (-ε)).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine h.congr fun n => ?_
    rw [← exp_nat_mul]; ring_nf
  rcases le_or_gt C 0 with hC | hC
  · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hC (exp_pos _).le)]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs.mul_left C)]
    exact ENNReal.ofReal_ne_top

/-- The neighbouring cells are rarely much heavier. -/
theorem neighbours {ε : ℝ} (hε : 0 < ε) (j : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∀ᵐ ω ∂S.seqM, ∀ᶠ n : ℕ in atTop,
      S.nu (cz (δ n) (⌊S.Tout (sh (j n) ω) / δ n⌋₊ + 1)) +
        S.nu (cz (δ n) (⌊S.Tout (sh (j n) ω) / δ n⌋₊ - 1)) ≤
      ENNReal.ofReal (exp (n * ε)) * S.nu (cz (δ n) ⌊S.Tout (sh (j n) ω) / δ n⌋₊) := by
  classical
  set Zr : ℕ → Finset ℕ := fun n => Finset.range (⌊1 / δ n⌋₊ + 1)
  set bad : ℕ → ℕ → Prop := fun n z => ENNReal.ofReal (exp (n * ε)) * S.nu (cz (δ n) z) <
    S.nu (cz (δ n) (z + 1)) + S.nu (cz (δ n) (z - 1))
  set G : ℕ → Set (ℕ → ι) := fun n =>
    ⋃ z ∈ (Zr n).filter (bad n), {ω | ⌊S.Tout (sh (j n) ω) / δ n⌋₊ = z}
  have hG : ∀ n, S.seqM (G n) ≤ ENNReal.ofReal (3 * exp (-(n * ε))) := by
    intro n
    have he : ENNReal.ofReal (exp (n * ε)) * ENNReal.ofReal (exp (-(n * ε))) = 1 := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero, ENNReal.ofReal_one]
    calc S.seqM (G n) ≤ ∑ z ∈ (Zr n).filter (bad n), S.seqM {ω | ⌊S.Tout (sh (j n) ω) / δ n⌋₊ = z} :=
          measure_biUnion_finset_le _ _
      _ = ∑ z ∈ (Zr n).filter (bad n), S.nu (cz (δ n) z) :=
          Finset.sum_congr rfl fun z _ => S.seqM_floor_eq (j n) (hδ n) z
      _ ≤ ∑ z ∈ (Zr n).filter (bad n), ENNReal.ofReal (exp (-(n * ε))) *
            (S.nu (cz (δ n) (z + 1)) + S.nu (cz (δ n) (z - 1))) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hb := (Finset.mem_filter.mp hz).2
          calc S.nu (cz (δ n) z) = ENNReal.ofReal (exp (-(n * ε))) *
                (ENNReal.ofReal (exp (n * ε)) * S.nu (cz (δ n) z)) := by
                rw [← mul_assoc, mul_comm (ENNReal.ofReal (exp (-(n * ε)))), he, one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left hb.le zero_le
      _ ≤ ∑ z ∈ Zr n, ENNReal.ofReal (exp (-(n * ε))) *
            (S.nu (cz (δ n) (z + 1)) + S.nu (cz (δ n) (z - 1))) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ENNReal.ofReal (exp (-(n * ε))) * (∑ z ∈ Zr n, S.nu (cz (δ n) (z + 1)) +
            ∑ z ∈ Zr n, S.nu (cz (δ n) (z - 1))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ENNReal.ofReal (exp (-(n * ε))) * (1 + 2) := by
          gcongr
          · have := S.sum_nu_cz (hδ n) ((Zr n).image (· + 1))
            rwa [Finset.sum_image (fun a _ b _ h => by simpa using h)] at this
          · · have hsplit : ∑ z ∈ Zr n, S.nu (cz (δ n) (z - 1)) =
                  S.nu (cz (δ n) 0) + ∑ z ∈ Finset.range ⌊1 / δ n⌋₊, S.nu (cz (δ n) z) := by
                simp only [Zr]
                rw [Finset.sum_range_succ']
                simp [add_comm]
              rw [hsplit]
              have h1 : S.nu (cz (δ n) 0) ≤ 1 := prob_le_one
              have h2 := S.sum_nu_cz (hδ n) (Finset.range ⌊1 / δ n⌋₊)
              calc _ ≤ (1:ℝ≥0∞) + 1 := add_le_add h1 h2
                _ = 2 := one_add_one_eq_two
      _ = ENNReal.ofReal (3 * exp (-(n * ε))) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num; ring
  have hsum : ∑' n, S.seqM (G n) ≠ ⊤ :=
    ne_top_of_le_ne_top (summable_exp_neg hε 3) (ENNReal.tsum_le_tsum hG)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  set z := ⌊S.Tout (sh (j n) ω) / δ n⌋₊
  have hz : z ∈ Zr n := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    exact div_le_div_of_nonneg_right (S.Tout_mem _).2 (hδ n).le
  by_contra hcon
  push_neg at hcon
  exact hn (mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hcon⟩, rfl⟩)

end AffSys
end
end Okamoto.Info
