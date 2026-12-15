import Okamoto.HZero
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
/-!
# Theorem 18, measures: restriction, and dimensions of sets of positive mass

* A measure absolutely continuous with respect to an exact dimensional measure on a
  finite-dimensional normed space is exact dimensional with the same dimension
  (Besicovitch differentiation of the density).
* If `μ` is exact dimensional of dimension `d`, every closed set carrying a nonzero measure
  `ν ≤ μ` has Hausdorff dimension at least `d` (mass distribution principle with a uniform
  threshold on a set of positive mass).
* There is a measurable set of full `μ`-mass with Hausdorff dimension at most `d`
  (maximal separated sets at the scales `2^{-n}`).
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Restriction.** Absolutely continuous finite measures inherit exact dimension. -/
theorem exactDim_of_ac {μ σ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure σ] (hσμ : σ ≪ μ)
    {d : ℝ} (h : ExactDim μ d) : ExactDim σ d := by
  unfold ExactDim at h ⊢
  have hD := Besicovitch.ae_tendsto_rnDeriv σ μ
  filter_upwards [hσμ.ae_le h, hσμ.ae_le hD, Measure.rnDeriv_pos hσμ,
    hσμ.ae_le (Measure.rnDeriv_lt_top σ μ)] with z hz hzD hpos htop
  set c := σ.rnDeriv μ z
  have hc0 : c ≠ 0 := hpos.ne'
  have hct : c ≠ ⊤ := htop.ne
  -- the ratio stays in a compact range of positive reals
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), c / 2 < σ (closedBall z r) / μ (closedBall z r) ∧
      σ (closedBall z r) / μ (closedBall z r) < 2 * c := by
    refine (hzD.eventually (lt_mem_nhds ?_)).and (hzD.eventually (gt_mem_nhds ?_))
    · exact ENNReal.half_lt_self hc0 hct
    · simpa using ENNReal.mul_lt_mul_left hc0 hct (show (1:ℝ≥0∞) < 2 by norm_num)
  have hlogr : Tendsto (fun r : ℝ => log r) (𝓝[>] 0) atBot := tendsto_log_nhdsGT_zero
  -- the logarithm of the ratio is bounded
  set A : ℝ := |log (c / 2).toReal| + |log (2 * c).toReal|
  have hbound : ∀ᶠ r in 𝓝[>] (0:ℝ),
      |log (σ.real (closedBall z r)) - log (μ.real (closedBall z r))| ≤ A := by
    filter_upwards [hev] with r ⟨h1, h2⟩
    have hμ0 : μ (closedBall z r) ≠ 0 := by
      intro h0
      have h0' := hσμ h0
      rw [h0', ENNReal.zero_div] at h1; exact not_lt_zero' h1
    have hσ0 : σ (closedBall z r) ≠ 0 := by
      intro h0; rw [h0, ENNReal.zero_div] at h1; exact not_lt_zero' h1
    have hμt := measure_ne_top μ (closedBall z r)
    have hσt := measure_ne_top σ (closedBall z r)
    have hq : (σ (closedBall z r) / μ (closedBall z r)).toReal =
        σ.real (closedBall z r) / μ.real (closedBall z r) := by
      rw [ENNReal.toReal_div]; rfl
    have hc2t : c / 2 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
    have h2ct : 2 * c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hct
    have hc2 : 0 < (c / 2).toReal := ENNReal.toReal_pos (ENNReal.half_pos hc0).ne' hc2t
    have hl1 : (c / 2).toReal < σ.real (closedBall z r) / μ.real (closedBall z r) := by
      rw [← hq]; exact (ENNReal.toReal_lt_toReal hc2t (ENNReal.div_ne_top hσt hμ0)).mpr h1
    have hl2 : σ.real (closedBall z r) / μ.real (closedBall z r) < (2 * c).toReal := by
      rw [← hq]
      exact (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top hσt hμ0) h2ct).mpr h2
    have hpμ : 0 < μ.real (closedBall z r) := ENNReal.toReal_pos hμ0 hμt
    have hpσ : 0 < σ.real (closedBall z r) := ENNReal.toReal_pos hσ0 hσt
    rw [← log_div hpσ.ne' hpμ.ne', abs_le]
    have e1 := log_lt_log hc2 hl1
    have e2 := log_lt_log (div_pos hpσ hpμ) hl2
    constructor
    · linarith [neg_abs_le (log (c / 2).toReal), abs_nonneg (log (2 * c).toReal)]
    · linarith [le_abs_self (log (2 * c).toReal), abs_nonneg (log (c / 2).toReal)]
  have hsmall : Tendsto (fun r => (log (σ.real (closedBall z r)) - log (μ.real (closedBall z r))) /
      log r) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun r : ℝ => (log r)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp hlogr
    refine squeeze_zero_norm' (a := fun r => |A * (log r)⁻¹|) ?_ (by simpa using (hinv.const_mul A).abs)
    filter_upwards [hbound] with r hr
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hr.trans (le_abs_self A)) (inv_nonneg.mpr (abs_nonneg _))
  have := hz.add hsmall
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  ring

end
end Okamoto
