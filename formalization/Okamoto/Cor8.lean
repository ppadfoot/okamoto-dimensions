import Okamoto.Alg
import Mathlib.Algebra.AlgebraicCard

/-! # Corollary 8: continuity and exceptional graphs

`a ↦ dim_H G_a` is lower semicontinuous on `(0,1)`; its discontinuities are exactly the
parameters with a strict drop; this set is at most countable; and it contains the golden
parameter. A drop is approached by rational parameters, which have the box formula. -/

namespace Okamoto
noncomputable section
open Real Set Filter Topology

variable {a : ℝ}

/-- A strict drop is a discontinuity. -/
theorem discontinuous_of_drop (ha12 : 1/2 < a) (ha1 : a < 1) (hdrop : hdim a < boxD a) :
    ¬ ContinuousAt hdim a := by
  intro hc
  -- rational parameters approaching `a` from the right, inside `(a, 1)`
  have hq : ∀ n : ℕ, ∃ q : ℚ, a < q ∧ (q : ℝ) < min 1 (a + 1 / (n + 1)) := fun n => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min ha1 (by
      have : (0:ℝ) < 1 / (n + 1) := by positivity
      linarith) : a < min 1 (a + 1 / (n + 1)))
    exact ⟨q, h1, h2⟩
  choose q hq1 hq2 using hq
  have hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 a) := by
    have hup : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (hq1 n).le) (fun n => (hq2 n).le.trans (min_le_right _ _))
  have hbox : ∀ n, hdim (q n) = boxD (q n) := fun n =>
    box_of_rat (q n) (lt_trans ha12 (hq1 n)) ((hq2 n).trans_le (min_le_left _ _))
  have h1 : Tendsto (fun n => hdim (q n)) atTop (𝓝 (hdim a)) := hc.tendsto.comp hlim
  have h2 : Tendsto (fun n => hdim (q n)) atTop (𝓝 (boxD a)) := by
    simp only [hbox]
    have : ContinuousAt boxD a := by
      have hl : ContinuousAt (fun t : ℝ => log (4*t-1)) a :=
        ContinuousAt.log (by fun_prop) (by show 4*a-1 ≠ 0; linarith)
      exact continuousAt_const.add (hl.div_const _)
    exact this.tendsto.comp hlim
  exact hdrop.ne (tendsto_nhds_unique h1 h2)

/-- The drops lie among the parameters with `2a` an algebraic integer. -/
lemma drop_set_subset : {a ∈ Ioo (0:ℝ) 1 | ¬ ContinuousAt hdim a} ⊆
    (fun x => x / 2) '' {x : ℝ | IsAlgebraic ℤ x} := by
  rintro a ⟨⟨ha0, ha1⟩, hd⟩
  have hdrop := discontinuity_implies_drop ha0 ha1 hd
  have ha12 : 1/2 < a := by
    by_contra h; push Not at h
    rw [fullBox_low h, hdim_eq_one ha0 h] at hdrop; exact lt_irrefl _ hdrop
  rw [fullBox_high ha12] at hdrop
  exact ⟨2 * a, (drop_integral ha12 ha1 hdrop).isAlgebraic, by ring⟩

/-- **Corollary 8.** Lower semicontinuity; the discontinuities on `(0,1)` are exactly the
strict drops `dim_H G_a < D_B(a)` (with `D_B = 1` for `a ≤ 1/2`); they form a countable set;
and the golden parameter is one of them. -/
theorem cor8 :
    LowerSemicontinuousOn hdim (Ioo 0 1) ∧
      (∀ a ∈ Ioo (0:ℝ) 1, ¬ ContinuousAt hdim a ↔ hdim a < fullBox a) ∧
      {a ∈ Ioo (0:ℝ) 1 | ¬ ContinuousAt hdim a}.Countable := by
  refine ⟨dimension_lower_semicontinuous, fun a ⟨ha0, ha1⟩ => ⟨discontinuity_implies_drop ha0 ha1,
    fun hdrop => ?_⟩, ?_⟩
  · have ha12 : 1/2 < a := by
      by_contra h; push Not at h
      rw [fullBox_low h, hdim_eq_one ha0 h] at hdrop; exact lt_irrefl _ hdrop
    rw [fullBox_high ha12] at hdrop
    exact discontinuous_of_drop ha12 ha1 hdrop
  · exact ((Algebraic.countable ℤ ℝ).image _).mono drop_set_subset

/-- The golden parameter is a discontinuity of `a ↦ dim_H G_a`. -/
theorem golden_discontinuous : ¬ ContinuousAt hdim ((√5 - 1) / 2) := by
  set g : ℝ := (√5 - 1) / 2
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h5 : (2:ℝ) < √5 := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : √5 < 3 := by
    rw [show (3:ℝ) = √9 by rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hg12 : 1/2 < g := by simp only [g]; linarith
  have hg1 : g < 1 := by simp only [g]; linarith
  have hex := golden_exception.1
  have hdrop : hdim g < boxD g := by
    rw [← hdim_eq hg12 hg1] at hex
    rw [boxD]
    exact (ENNReal.ofReal_lt_ofReal_iff (by
      have := boxD_pos hg12; unfold boxD at this; exact this)).mp hex
  exact discontinuous_of_drop hg12 hg1 hdrop

end
end Okamoto
