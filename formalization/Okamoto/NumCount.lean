import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

/-! # Counting algebraic integers with bounded conjugates

In a number field `K` of degree `d`, a finite set whose pairwise differences
are algebraic integers and whose points have all absolute values (at every
infinite place) at most `R` has at most `(2R+1)^d` elements.  The open boxes of
radius `1/2` around the mixed embeddings are disjoint, since a nonzero
algebraic integer has `|N(x)| ≥ 1`, and lie in the box of radius `R + 1/2`;
compare volumes. -/

namespace Okamoto
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory Metric
open scoped Classical NNReal ENNReal

variable {K : Type*} [Field K] [NumberField K]

lemma convexBodyLT_measurable (f : InfinitePlace K → ℝ≥0) : MeasurableSet (convexBodyLT K f) :=
  ((isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_ball)).prod
    (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_ball))).measurableSet

lemma mem_body_iff (f : InfinitePlace K → ℝ≥0) (z : mixedSpace K) :
    z ∈ convexBodyLT K f ↔
      (∀ w : {w : InfinitePlace K // IsReal w}, ‖z.1 w‖ < f w) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w}, ‖z.2 w‖ < f w) := by
  simp [convexBodyLT, Set.mem_prod, Set.mem_pi, mem_ball_zero_iff]

/-- A nonzero algebraic integer has absolute norm at least one. -/
lemma one_le_abs_norm {x : K} (hx : IsIntegral ℤ x) (hne : x ≠ 0) :
    1 ≤ |Algebra.norm ℚ x| := by
  let y : 𝓞 K := ⟨x, hx⟩
  have hy : y ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have h := Algebra.coe_norm_int y
  have hn : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  rw [show ((y : K)) = x from rfl] at h
  rw [← h]
  exact_mod_cast Int.one_le_abs hn

/-- The coordinate bound at a place, read off the mixed space. -/
lemma normAtPlace_le_of_mem {f : InfinitePlace K → ℝ≥0} {z : mixedSpace K}
    (hz : z ∈ convexBodyLT K f) (w : InfinitePlace K) : normAtPlace w z < f w := by
  obtain ⟨h1, h2⟩ := (mem_body_iff f z).mp hz
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw]; exact h1 ⟨w, hw⟩
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc]; exact h2 ⟨w, hc⟩

lemma mem_of_normAtPlace_lt {f : InfinitePlace K → ℝ≥0} {z : mixedSpace K}
    (h : ∀ w, normAtPlace w z < f w) : z ∈ convexBodyLT K f := by
  refine (mem_body_iff f z).mpr ⟨fun w => ?_, fun w => ?_⟩
  · have := h w.1; rwa [normAtPlace_apply_of_isReal w.2] at this
  · have := h w.1; rwa [normAtPlace_apply_of_isComplex w.2] at this

/-- **Counting by volume**: at most `(2R+1)^d` points. -/
theorem card_le_of_places_le (B : Finset K) {R : ℝ} (hR : 0 ≤ R)
    (hint : ∀ x ∈ B, ∀ y ∈ B, IsIntegral ℤ (x - y))
    (hbd : ∀ x ∈ B, ∀ w : InfinitePlace K, w x ≤ R) :
    (B.card : ℝ) ≤ (2*R + 1)^(Module.finrank ℚ K) := by
  set c0 : ℝ≥0 := 1/2 with hc0
  set f₀ : InfinitePlace K → ℝ≥0 := fun _ => c0 with hf₀
  set R' : ℝ≥0 := ⟨R + 1/2, by positivity⟩ with hR'
  set f₁ : InfinitePlace K → ℝ≥0 := fun _ => R' with hf₁
  set E : K → Set (mixedSpace K) :=
    fun x => (fun z => z + (-mixedEmbedding K x)) ⁻¹' convexBodyLT K f₀ with hEdef
  have hE : ∀ x, volume (E x) = volume (convexBodyLT K f₀) := fun x =>
    measure_preimage_add_right _ _ _
  have hEm : ∀ x, MeasurableSet (E x) := fun x =>
    (convexBodyLT_measurable f₀).preimage (measurable_add_const _)
  have hdisj : Set.PairwiseDisjoint (B : Set K) E := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have hw : ∀ w : InfinitePlace K, w (y - x) < 1 := by
      intro w
      rw [← normAtPlace_apply]
      have e : mixedEmbedding K (y - x) =
          (z + -mixedEmbedding K x) - (z + -mixedEmbedding K y) := by
        rw [map_sub]; abel
      rw [e]
      have h1 := normAtPlace_le_of_mem hzx w
      have h2 := normAtPlace_le_of_mem hzy w
      have h3 := normAtPlace_add_le w (z + -mixedEmbedding K x) (-(z + -mixedEmbedding K y))
      rw [normAtPlace_neg, ← sub_eq_add_neg] at h3
      have : ((f₀ w : ℝ≥0) : ℝ) = 1/2 := by simp [hf₀, hc0]
      linarith
    have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hN := one_le_abs_norm (hint y hy x hx) hne
    obtain ⟨w0⟩ : Nonempty (InfinitePlace K) := inferInstance
    have hprod : ∏ w, w (y - x) ^ mult w < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w0)]
      have hm : 0 < mult w0 := mult_pos
      have hlt : w0 (y - x) ^ mult w0 < 1 :=
        pow_lt_one₀ (apply_nonneg _ _) (hw w0) hm.ne'
      have hle : ∏ w ∈ Finset.univ.erase w0, w (y - x) ^ mult w ≤ 1 :=
        Finset.prod_le_one (fun w _ => pow_nonneg (apply_nonneg _ _) _)
          (fun w _ => pow_le_one₀ (apply_nonneg _ _) (hw w).le)
      have h0 : 0 ≤ w0 (y - x) ^ mult w0 := pow_nonneg (apply_nonneg _ _) _
      nlinarith
    rw [prod_eq_abs_norm] at hprod
    have : (1:ℝ) ≤ ((|Algebra.norm ℚ (y - x)| : ℚ) : ℝ) := by exact_mod_cast hN
    linarith
  have hsub : ∀ x ∈ B, E x ⊆ convexBodyLT K f₁ := by
    intro x hx z hz
    refine mem_of_normAtPlace_lt fun w => ?_
    have h1 := normAtPlace_le_of_mem hz w
    have h2 := normAtPlace_add_le w (z + -mixedEmbedding K x) (mixedEmbedding K x)
    rw [neg_add_cancel_right, normAtPlace_apply] at h2
    have h3 := hbd x hx w
    have : ((f₀ w : ℝ≥0) : ℝ) = 1/2 := by simp [hf₀, hc0]
    have : ((f₁ w : ℝ≥0) : ℝ) = R + 1/2 := rfl
    linarith
  have hsum : ∑ x ∈ B, volume (E x) ≤ volume (convexBodyLT K f₁) := by
    rw [← measure_biUnion_finset hdisj (fun x _ => hEm x)]
    exact measure_mono (Set.iUnion₂_subset hsub)
  simp only [hE, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [convexBodyLT_volume, convexBodyLT_volume] at hsum
  set d := Module.finrank ℚ K
  have hp0 : ∏ w : InfinitePlace K, f₀ w ^ w.mult = c0 ^ d := by
    simp only [hf₀]; rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hp1 : ∏ w : InfinitePlace K, f₁ w ^ w.mult = R' ^ d := by
    simp only [hf₁]; rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  rw [hp0, hp1] at hsum
  set F := convexBodyLTFactor K
  rw [show (B.card : ℝ≥0∞) = ((B.card : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_mul,
    ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at hsum
  have hr := NNReal.coe_le_coe.mpr hsum
  push_cast at hr
  have hFpos : (0:ℝ) < F := by
    have := one_le_convexBodyLTFactor K
    have : (1:ℝ) ≤ (F:ℝ) := by exact_mod_cast this
    linarith
  have hc : ((c0 : ℝ≥0) : ℝ) = 1/2 := by simp [hc0]
  have hR'' : ((R' : ℝ≥0) : ℝ) = R + 1/2 := rfl
  rw [hc, hR''] at hr
  have hr2 : (B.card : ℝ) * (1/2)^d ≤ (R + 1/2)^d := by
    have := hr
    rw [mul_left_comm] at this
    exact le_of_mul_le_mul_left this hFpos
  have e : (2*R + 1)^d = 2^d * (R + 1/2)^d := by rw [← mul_pow]; ring
  have e2 : (2:ℝ)^d * (1/2)^d = 1 := by rw [← mul_pow]; norm_num
  rw [e]
  have h2 : (0:ℝ) ≤ 2^d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hr2 h2]

end
end Okamoto
