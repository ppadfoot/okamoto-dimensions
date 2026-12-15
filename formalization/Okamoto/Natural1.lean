import Okamoto.MeasG5
/-!
# Corollary 14, part 1: normalized length is the law of uniform ternary digits

For independent uniform digits (blocks of length one with the uniform law), the law of
the ternary coding is Lebesgue measure on `[0,1]`. We compare distribution functions: the
event `{x ≤ t}` is squeezed between the events that the index of the first `n` digits is
below `⌊3^n t⌋` and below `⌊3^n t⌋ + 1`, whose probabilities are `⌊3^n t⌋/3^n` and
`(⌊3^n t⌋+1)/3^n` by counting.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal

/-- The uniform law on single digits. -/
def dunifP : (Fin 1 → Digit) → ℝ := fun _ => 1 / 3

lemma dunifP_nonneg : ∀ ω, 0 ≤ dunifP ω := fun _ => by unfold dunifP; norm_num

lemma dunifP_sum : ∑ ω, dunifP ω = 1 := by
  simp only [dunifP, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

lemma mem_bsupp_dunif (ω : Fin 1 → Digit) : ω ∈ bsupp dunifP :=
  mem_bsupp.mpr (by unfold dunifP; norm_num)

lemma card_BAlph_dunif : Fintype.card (BAlph dunifP) = 3 := by
  rw [Fintype.card_coe]
  have : bsupp dunifP = Finset.univ := Finset.eq_univ_of_forall mem_bsupp_dunif
  rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl

/-- The (parameter free) horizontal system of uniform digits. -/
abbrev hunif : AffSys (BAlph dunifP) := horSys le_rfl dunifP dunifP_nonneg dunifP_sum

instance : Nonempty (BAlph dunifP) := nonempty_BAlph dunifP_sum

lemma iidP_unif (n : ℕ) (v : Fin n → BAlph dunifP) : iidP hunif.p n v = (1 / 3) ^ n := by
  simp [iidP, hunif, horSys, dunifP, Finset.prod_const]

/-- Index of the first `n` digits. -/
def dIdx (ω : ℕ → BAlph dunifP) (n : ℕ) : ℕ := idx (bflat (pre ω n))

lemma pre_eq_win (ω : ℕ → BAlph dunifP) (n : ℕ) : pre ω n = List.ofFn (win n 0 ω) := by
  unfold pre win; congr 1; funext k; simp

lemma idx_inj_unif {n : ℕ} :
    Function.Injective fun v : Fin n → BAlph dunifP => idx (bflat (List.ofFn v)) := by
  intro v v' h
  have hl : (bflat (List.ofFn v)).length = (bflat (List.ofFn v')).length := by
    rw [length_bflat, length_bflat, List.length_ofFn, List.length_ofFn]
  exact bflat_injective (idx_inj hl h)

lemma idx_lt_unif {n : ℕ} (v : Fin n → BAlph dunifP) : idx (bflat (List.ofFn v)) < 3 ^ n := by
  have := idx_lt (bflat (List.ofFn v))
  rwa [length_bflat, List.length_ofFn, mul_one] at this

/-- Counting words by their index. -/
lemma card_idx_lt {n k : ℕ} (hk : k ≤ 3 ^ n) :
    (Finset.univ.filter fun v : Fin n → BAlph dunifP => idx (bflat (List.ofFn v)) < k).card = k := by
  classical
  set f := fun v : Fin n → BAlph dunifP => idx (bflat (List.ofFn v))
  have hinj : Function.Injective f := idx_inj_unif
  have himg : Finset.univ.image f = Finset.range (3 ^ n) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro m hm
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (idx_lt_unif v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_univ,
        Fintype.card_fun, card_BAlph_dunif, Fintype.card_fin]
  have h1 := congrArg Finset.card (congrArg (Finset.filter (· < k)) himg)
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj] at h1
  rw [h1]
  have : (Finset.range (3 ^ n)).filter (· < k) = Finset.range k := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

/-- Probability that the index of the first `n` digits is below `k`. -/
lemma seqM_dIdx_lt {n k : ℕ} (hk : k ≤ 3 ^ n) :
    hunif.seqM {ω | dIdx ω n < k} = ENNReal.ofReal (k / 3 ^ n) := by
  classical
  set T := Finset.univ.filter fun v : Fin n → BAlph dunifP => idx (bflat (List.ofFn v)) < k
  have hset : {ω | dIdx ω n < k} = win n 0 ⁻¹' (T : Set (Fin n → BAlph dunifP)) := by
    ext ω; simp [dIdx, T, pre_eq_win]
  rw [hset, ← Measure.map_apply (measurable_win n 0) (Finset.measurableSet _),
    ← sum_measure_singleton]
  have hterm : ∀ v ∈ T, (hunif.seqM.map (win n 0)) {v} = ENNReal.ofReal ((1 / 3) ^ n) := by
    intro v _
    rw [Measure.map_apply (measurable_win n 0) (measurableSet_singleton _)]
    have := hunif.seqM_win n 0 v
    rw [iidP_unif] at this
    exact this
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_idx_lt hk, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; rw [one_div_pow]; ring

/-- The coding in terms of the first `n` digits. -/
lemma tcode_split (ω : ℕ → BAlph dunifP) (n : ℕ) :
    tcode ω = (dIdx ω n + hunif.Tout (sh n ω)) * (1 / 3 ^ n) := by
  rw [tcode_eq le_rfl dunifP_nonneg dunifP_sum, horSys_Tout_split le_rfl dunifP_nonneg dunifP_sum ω n,
    mul_one]
  rfl

/-- The distribution function of the coding law. -/
lemma seqM_tcode_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    hunif.seqM {ω | tcode ω ≤ x} = ENNReal.ofReal x := by
  set G := hunif.seqM {ω | tcode ω ≤ x}
  have hG : G ≠ ⊤ := measure_ne_top _ _
  have key : ∀ n : ℕ, |G.toReal - x| ≤ 1 / 3 ^ n := by
    intro n
    have h3 : (0:ℝ) < 3 ^ n := by positivity
    set k := ⌊x * 3 ^ n⌋₊
    have hk1 : (k:ℝ) ≤ x * 3 ^ n := Nat.floor_le (by positivity)
    have hk2 : x * 3 ^ n < k + 1 := Nat.lt_floor_add_one _
    have hk3 : k + 1 ≤ 3 ^ n := by
      have : (k:ℝ) < 3 ^ n := by nlinarith
      exact_mod_cast this
    have hsub1 : {ω | dIdx ω n < k} ⊆ {ω | tcode ω ≤ x} := by
      intro ω hω
      simp only [mem_setOf_eq] at hω ⊢
      rw [tcode_split ω n]
      have hy := hunif.Tout_mem (sh n ω)
      have : ((dIdx ω n : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hω
      rw [mul_one_div, div_le_iff₀ h3]
      nlinarith [hy.2]
    have hsub2 : {ω | tcode ω ≤ x} ⊆ {ω | dIdx ω n < k + 1} := by
      intro ω hω
      simp only [mem_setOf_eq] at hω ⊢
      by_contra hlt
      push_neg at hlt
      have : ((k:ℝ) + 1) ≤ dIdx ω n := by exact_mod_cast hlt
      rw [tcode_split ω n] at hω
      have hy := hunif.Tout_mem (sh n ω)
      rw [mul_one_div, div_le_iff₀ h3] at hω
      nlinarith [hy.1]
    have e1 := (measure_mono hsub1).trans_eq (rfl : G = G)
    have e2 := measure_mono (μ := hunif.seqM) hsub2
    rw [seqM_dIdx_lt (by omega)] at e1
    rw [seqM_dIdx_lt hk3] at e2
    have l1 : (k:ℝ) / 3 ^ n ≤ G.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hG).mp e1
    have l2 : G.toReal ≤ ((k + 1 : ℕ) : ℝ) / 3 ^ n :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) e2
    push_cast at l2
    rw [abs_le]
    rw [le_div_iff₀ h3] at l2
    rw [div_le_iff₀ h3] at l1
    constructor
    · rw [show -(1 / 3 ^ n) = -1 / (3:ℝ) ^ n by ring, div_le_iff₀ h3]; nlinarith
    · rw [div_eq_mul_one_div 1, one_mul, le_div_iff₀ h3]; nlinarith
  have hlim : Tendsto (fun n : ℕ => (1:ℝ) / 3 ^ n) atTop (𝓝 0) := by
    simp_rw [← one_div_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzero : |G.toReal - x| = 0 :=
    le_antisymm (ge_of_tendsto' hlim key) (abs_nonneg _)
  rw [abs_eq_zero, sub_eq_zero] at hzero
  rw [← hzero, ENNReal.ofReal_toReal hG]

lemma tcode_mem (ω : ℕ → BAlph dunifP) : tcode ω ∈ Icc (0:ℝ) 1 := by
  rw [tcode_eq le_rfl dunifP_nonneg dunifP_sum]; exact hunif.Tout_mem ω

lemma measurable_tcode : Measurable (tcode : (ℕ → BAlph dunifP) → ℝ) := by
  have : (tcode : (ℕ → BAlph dunifP) → ℝ) = hunif.Tout :=
    funext fun ω => tcode_eq le_rfl dunifP_nonneg dunifP_sum ω
  rw [this]; exact hunif.measurable_Tout

/-- **Normalized length is the law of the ternary coding of uniform digits.** -/
theorem lebesgue_eq : hunif.seqM.map tcode = volume.restrict (Icc (0:ℝ) 1) := by
  haveI : IsProbabilityMeasure (hunif.seqM.map tcode) :=
    Measure.isProbabilityMeasure_map measurable_tcode.aemeasurable
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply measurable_tcode measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge x 0 with hx | hx
  · have h1 : tcode ⁻¹' Iic x = (∅ : Set (ℕ → BAlph dunifP)) := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hx (tcode_mem ω).1
    have h2 : Iic x ∩ Icc (0:ℝ) 1 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _⟩; linarith
    rw [h1, h2, measure_empty, measure_empty]
  rcases lt_or_ge x 1 with hx1 | hx1
  · have h2 : Iic x ∩ Icc (0:ℝ) 1 = Icc 0 x := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [h2, Real.volume_Icc, sub_zero]
    exact seqM_tcode_le hx hx1
  · have h1 : tcode ⁻¹' Iic x = (univ : Set (ℕ → BAlph dunifP)) := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (tcode_mem ω).2.trans hx1
    have h2 : Iic x ∩ Icc (0:ℝ) 1 = Icc 0 1 := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨_, h⟩; exact h
      · rintro h; exact ⟨h.2.trans hx1, h⟩
    rw [h1, h2, measure_univ, Real.volume_Icc]; simp

end
end Okamoto
