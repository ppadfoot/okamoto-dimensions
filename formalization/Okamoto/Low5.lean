import Okamoto.Low3
/-!
# Theorem 10, lower certificate: atoms and reflection symmetry of the coded output

If `I_* > 0` the coded output has no atoms, by the exact local dimension `I_*/χ`.  If an
involution of the letters preserves the weights and the slopes and conjugates each map by the
reflection `y ↦ 1 - y`, the coded output is reflection symmetric.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **No atoms.** -/
theorem nu_noatom (hI : 0 < S.Istar) (x0 : ℝ) : S.nu {x0} = 0 := by
  by_contra hne
  have hpos : 0 < S.nu.real {x0} := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hx0 : Tendsto (fun r => log (S.nu.real (closedBall x0 r)) / log r) (𝓝[>] 0)
      (𝓝 (S.Istar / S.chi)) := by
    by_contra hc
    have hnull := ae_iff.mp S.nu_exact
    exact hne (measure_mono_null (fun y hy => by rw [mem_singleton_iff.mp hy]; exact hc) hnull)
  have h0 : Tendsto (fun r => log (S.nu.real (closedBall x0 r)) / log r) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun r => log (S.nu.real {x0}) / log r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_const_nhds.div_atBot tendsto_log_nhdsGT_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      refine div_nonneg_of_nonpos (log_nonpos measureReal_nonneg ?_) (log_neg hr.1 hr.2).le
      exact measureReal_le_one
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      refine div_le_div_of_nonpos_of_le (log_neg hr.1 hr.2).le (log_le_log hpos ?_)
      exact measureReal_mono (singleton_subset_iff.mpr (mem_closedBall_self hr.1.le))
  have he := tendsto_nhds_unique hx0 h0
  have : 0 < S.Istar / S.chi := div_pos hI S.chi_pos
  linarith

section symm
variable (σ : ι → ι) (hσ : Function.Involutive σ) (hp : ∀ i, S.p (σ i) = S.p i)
  (hl : ∀ i, S.l (σ i) = S.l i) (hu : ∀ i, S.u (σ i) = 1 - S.l i - S.u i)

omit [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
include hl hu in
lemma trn_reflect (w : List ι) : S.trn (w.map σ) = 1 - S.trn w - S.slp w := by
  induction w with
  | nil => simp [trn, slp]
  | cons i w ih => simp only [List.map_cons, trn, slp, ih, hl, hu]; ring

include hl hu in
lemma Tout_map (ω : ℕ → ι) : S.Tout (fun k => σ (ω k)) = 1 - S.Tout ω := by
  have hpre : ∀ n, pre (fun k => σ (ω k)) n = (pre ω n).map σ := fun n => by
    simp [pre, List.map_ofFn]; rfl
  have hs : Tendsto (fun n => S.slp (pre ω n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one)
    have := S.abs_slp_le (pre ω n)
    rwa [pre, List.length_ofFn, ← Real.norm_eq_abs] at this
  have h2 : Tendsto (fun n => S.trn (pre (fun k => σ (ω k)) n)) atTop (𝓝 (1 - S.Tout ω)) := by
    simp_rw [hpre, S.trn_reflect σ hl hu]
    simpa using (tendsto_const_nhds.sub (S.tendsto_Tout ω)).sub hs
  exact tendsto_nhds_unique (S.tendsto_Tout _) h2

include hσ hp in
lemma letterM_map : S.letterM.map σ = S.letterM := by
  ext A hA
  rw [Measure.map_apply (measurable_of_finite σ) hA, letterM_apply, letterM_apply]
  calc ∑ i, ENNReal.ofReal (S.p i) * (σ ⁻¹' A).indicator 1 i
      = ∑ i, (fun j => ENNReal.ofReal (S.p j) * A.indicator 1 j) (hσ.toPerm σ i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Function.Involutive.coe_toPerm, hp]
        rfl
    _ = ∑ i, ENNReal.ofReal (S.p i) * A.indicator 1 i :=
        Equiv.sum_comp (hσ.toPerm σ) (fun j => ENNReal.ofReal (S.p j) * A.indicator 1 j)

include hσ hp in
lemma seqM_map : S.seqM.map (fun ω k => σ (ω k)) = S.seqM := by
  unfold seqM
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => S.letterM) (f := fun _ : ℕ => σ)
    fun _ => measurable_of_finite σ]
  simp only [S.letterM_map σ hσ hp]

include hσ hp hl hu in
/-- **Reflection symmetry of the coded output.** -/
theorem nu_reflect {E : Set ℝ} (hE : MeasurableSet E) :
    S.nu ((fun x => 1 - x) ⁻¹' E) = S.nu E := by
  have hm : Measurable fun ω : ℕ → ι => fun k => σ (ω k) :=
    measurable_pi_lambda _ fun k => (measurable_of_finite σ).comp (measurable_pi_apply k)
  have hr : Measurable fun x : ℝ => 1 - x := by fun_prop
  calc S.nu ((fun x => 1 - x) ⁻¹' E) = S.seqM (S.Tout ⁻¹' ((fun x => 1 - x) ⁻¹' E)) :=
        S.nu_apply (hr hE)
    _ = S.seqM ((fun ω k => σ (ω k)) ⁻¹' (S.Tout ⁻¹' E)) := by
        congr 1
        ext ω
        simp only [mem_preimage]
        rw [S.Tout_map σ hl hu]
    _ = (S.seqM.map (fun ω k => σ (ω k))) (S.Tout ⁻¹' E) :=
        (Measure.map_apply hm (S.measurable_Tout hE)).symm
    _ = S.nu E := by rw [S.seqM_map σ hσ hp, S.nu_apply hE]

end symm

end AffSys
end
end Okamoto.Info
