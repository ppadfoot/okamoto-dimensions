import Okamoto.Range2
/-!
# Theorem 18, measure part, for Okamoto graphs

For a Lebesgue measurable `E ⊆ [0,1]` of positive length, normalized length on `E` induces
exact dimensional measures of dimensions `d_G(a)` and `d_V(a)` on the graph and on the
image. Hence `dim_H G(E) ≥ d_G` and `dim_H V(E) ≥ d_V`, and both minima are attained
simultaneously on a set of full length and on a compact set of positive length.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)

/-- Continuous version of `x ↦ f_a(x)` (clamped to `[0,1]`). -/
def vcl (a x : ℝ) : ℝ := fn a (projIcc (0:ℝ) 1 zero_le_one x)

/-- Continuous version of `x ↦ (x, f_a(x))`. -/
def gcl (a x : ℝ) : ℝ × ℝ := (x, vcl a x)

include ha0 ha1 in
lemma continuous_vcl : Continuous (vcl a) :=
  (fn_cont ha0 ha1).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun x => (projIcc 0 1 zero_le_one x).2)

include ha0 ha1 in
lemma continuous_gcl : Continuous (gcl a) := continuous_id.prodMk (continuous_vcl ha0 ha1)

lemma vcl_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : vcl a x = fn a x := by
  unfold vcl; rw [projIcc_of_mem _ hx]

lemma gcl_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : gcl a x = (x, fn a x) := by
  unfold gcl; rw [vcl_eq hx]

/-- The measure induced by length on `E` on the graph (unnormalized). -/
def restrG (a : ℝ) (E : Set ℝ) : Measure (ℝ × ℝ) := (volume.restrict E).map (fun x => (x, fn a x))

/-- The measure induced by length on `E` on the image (unnormalized). -/
def restrV (a : ℝ) (E : Set ℝ) : Measure ℝ := (volume.restrict E).map (fn a)

lemma restrG_eq {E : Set ℝ} (hE : MeasurableSet E) (hE1 : E ⊆ Icc 0 1) :
    restrG a E = (volume.restrict E).map (gcl a) := by
  unfold restrG
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem hE] with x hx using (gcl_eq (hE1 hx)).symm

lemma restrV_eq {E : Set ℝ} (hE : MeasurableSet E) (hE1 : E ⊆ Icc 0 1) :
    restrV a E = (volume.restrict E).map (vcl a) := by
  unfold restrV
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem hE] with x hx using (vcl_eq (hE1 hx)).symm

lemma dGmeas_eq_restr : dGmeas a = restrG a (Icc 0 1) := rfl
lemma dVmeas_eq_restr : dVmeas a = restrV a (Icc 0 1) := rfl

lemma vol_Icc01 : volume (Icc (0:ℝ) 1) = 1 := by simp

instance : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) := by
  constructor; rw [Measure.restrict_apply_univ, vol_Icc01]; exact ENNReal.one_lt_top

/-- Exact dimensions of probability measures are nonnegative. -/
lemma exactDim_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {d : ℝ} (h : ExactDim μ d) : 0 ≤ d := by
  obtain ⟨z, hz⟩ := h.exists
  refine ge_of_tendsto hz ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
  exact div_nonneg_of_nonpos (log_nonpos measureReal_nonneg measureReal_le_one)
    (log_nonpos hr.1.le hr.2.le)

include ha0 ha1 in
lemma isProb_dGmeas : IsProbabilityMeasure (dGmeas a) := by
  rw [dGmeas_eq_restr, restrG_eq measurableSet_Icc subset_rfl]
  haveI : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, vol_Icc01]⟩
  exact Measure.isProbabilityMeasure_map (continuous_gcl ha0 ha1).measurable.aemeasurable

include ha0 ha1 in
lemma isProb_dVmeas : IsProbabilityMeasure (dVmeas a) := by
  rw [dVmeas_eq_restr, restrV_eq measurableSet_Icc subset_rfl]
  haveI : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, vol_Icc01]⟩
  exact Measure.isProbabilityMeasure_map (continuous_vcl ha0 ha1).measurable.aemeasurable

variable {E : Set ℝ} (hE : MeasurableSet E) (hE1 : E ⊆ Icc 0 1)

include ha0 ha1 hE hE1 in
/-- **Theorem 18, measures.** Normalized length on a set of positive length induces an exact
dimensional measure on the graph, of dimension `d_G(a)`. -/
theorem restrG_exact (hpos : 0 < volume E) {d : ℝ} (hd : ExactDim (dGmeas a) d) :
    ExactDim ((volume E)⁻¹ • restrG a E) d := by
  have hfin : IsFiniteMeasure (dGmeas a) := by
    have := isProb_dGmeas ha0 ha1; infer_instance
  have hle : volume.restrict E ≤ volume.restrict (Icc (0:ℝ) 1) := Measure.restrict_mono hE1 le_rfl
  have hac : (volume E)⁻¹ • restrG a E ≪ dGmeas a := by
    rw [restrG_eq hE hE1, dGmeas_eq_restr, restrG_eq measurableSet_Icc subset_rfl]
    refine (Measure.AbsolutelyContinuous.smul_left ?_ _)
    exact (Measure.absolutelyContinuous_of_le hle).map (continuous_gcl ha0 ha1).measurable
  have : IsFiniteMeasure ((volume E)⁻¹ • restrG a E) := by
    have : IsFiniteMeasure (volume.restrict E) := by
      constructor; rw [Measure.restrict_apply_univ]
      exact (measure_mono hE1).trans_lt (by rw [vol_Icc01]; exact ENNReal.one_lt_top)
    have : IsFiniteMeasure (restrG a E) := by unfold restrG; infer_instance
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) (measure_lt_top _ _)
  exact exactDim_of_ac hac hd

include ha0 ha1 hE hE1 in
/-- **Theorem 18, measures.** Normalized length on a set of positive length induces an exact
dimensional measure on the image, of dimension `d_V(a)`. -/
theorem restrV_exact (hpos : 0 < volume E) {d : ℝ} (hd : ExactDim (dVmeas a) d) :
    ExactDim ((volume E)⁻¹ • restrV a E) d := by
  have hfin : IsFiniteMeasure (dVmeas a) := by
    have := isProb_dVmeas ha0 ha1; infer_instance
  have hle : volume.restrict E ≤ volume.restrict (Icc (0:ℝ) 1) := Measure.restrict_mono hE1 le_rfl
  have hac : (volume E)⁻¹ • restrV a E ≪ dVmeas a := by
    rw [restrV_eq hE hE1, dVmeas_eq_restr, restrV_eq measurableSet_Icc subset_rfl]
    refine (Measure.AbsolutelyContinuous.smul_left ?_ _)
    exact (Measure.absolutelyContinuous_of_le hle).map (continuous_vcl ha0 ha1).measurable
  have : IsFiniteMeasure ((volume E)⁻¹ • restrV a E) := by
    have : IsFiniteMeasure (volume.restrict E) := by
      constructor; rw [Measure.restrict_apply_univ]
      exact (measure_mono hE1).trans_lt (by rw [vol_Icc01]; exact ENNReal.one_lt_top)
    have : IsFiniteMeasure (restrV a E) := by unfold restrV; infer_instance
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) (measure_lt_top _ _)
  exact exactDim_of_ac hac hd

lemma Gs_eq_image_gcl (hE1 : E ⊆ Icc 0 1) : Gs a E = gcl a '' E := by
  unfold Gs; refine image_congr fun x hx => (gcl_eq (hE1 hx)).symm

lemma V_eq_image_vcl (hE1 : E ⊆ Icc 0 1) : fn a '' E = vcl a '' E :=
  image_congr fun x hx => (vcl_eq (hE1 hx)).symm

include ha0 ha1 hE hE1 in
/-- **Theorem 18, lower bounds.** Graphs and images of sets of positive length have Hausdorff
dimension at least `d_G(a)` and `d_V(a)`. -/
theorem dimH_ge_natural (hpos : 0 < volume E) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) :
    ENNReal.ofReal dG ≤ dimH (Gs a E) ∧ ENNReal.ofReal dV ≤ dimH (fn a '' E) := by
  obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact_of_ne_top
    (ne_top_of_le_ne_top (by rw [vol_Icc01]; exact ENNReal.one_ne_top) (measure_mono hE1)) hpos
  have hK1 : K ⊆ Icc 0 1 := hKE.trans hE1
  have hKm : MeasurableSet K := hK.measurableSet
  have hle : volume.restrict K ≤ volume.restrict (Icc (0:ℝ) 1) := Measure.restrict_mono hK1 le_rfl
  have hfG : IsFiniteMeasure (dGmeas a) := by have := isProb_dGmeas ha0 ha1; infer_instance
  have hfV : IsFiniteMeasure (dVmeas a) := by have := isProb_dVmeas ha0 ha1; infer_instance
  constructor
  · set ν := (volume.restrict K).map (gcl a)
    have hgm := (continuous_gcl ha0 ha1).measurable
    have hνμ : ν ≤ dGmeas a := by
      rw [dGmeas_eq_restr, restrG_eq measurableSet_Icc subset_rfl]
      exact Measure.map_mono hle hgm
    have hν0 : ν ≠ 0 := by
      intro h0
      have := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) h0
      simp only [ν, Measure.map_apply hgm MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
      exact hKpos.ne' this
    have hF : IsClosed (gcl a '' K) := (hK.image (continuous_gcl ha0 ha1)).isClosed
    have hνF : ν (gcl a '' K)ᶜ = 0 := by
      rw [Measure.map_apply hgm hF.measurableSet.compl, Measure.restrict_apply
        (hgm hF.measurableSet.compl)]
      convert measure_empty (μ := volume)
      ext x; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_image, not_exists,
        not_and, mem_empty_iff_false, iff_false]
      exact fun h hx => h x hx rfl
    have := dimH_ge_of_exact hνμ hν0 hF hνF hdG
    exact this.trans (dimH_mono (by rw [Gs_eq_image_gcl hE1]; exact image_mono hKE))
  · set ν := (volume.restrict K).map (vcl a)
    have hgm := (continuous_vcl ha0 ha1).measurable
    have hνμ : ν ≤ dVmeas a := by
      rw [dVmeas_eq_restr, restrV_eq measurableSet_Icc subset_rfl]
      exact Measure.map_mono hle hgm
    have hν0 : ν ≠ 0 := by
      intro h0
      have := congrArg (fun μ : Measure ℝ => μ univ) h0
      simp only [ν, Measure.map_apply hgm MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
      exact hKpos.ne' this
    have hF : IsClosed (vcl a '' K) := (hK.image (continuous_vcl ha0 ha1)).isClosed
    have hνF : ν (vcl a '' K)ᶜ = 0 := by
      rw [Measure.map_apply hgm hF.measurableSet.compl, Measure.restrict_apply
        (hgm hF.measurableSet.compl)]
      convert measure_empty (μ := volume)
      ext x; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_image, not_exists,
        not_and, mem_empty_iff_false, iff_false]
      exact fun h hx => h x hx rfl
    have := dimH_ge_of_exact hνμ hν0 hF hνF hdV
    exact this.trans (dimH_mono (by rw [V_eq_image_vcl hE1]; exact image_mono hKE))

omit hE hE1 in
include ha0 ha1 in
/-- **Theorem 18, minima.** Both minima are attained simultaneously on a set of full length,
and on a compact set of positive length. -/
theorem minima_attained {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG) (hdV : ExactDim (dVmeas a) dV) :
    (∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc 0 1 ∧ volume E = 1 ∧
        dimH (Gs a E) = ENNReal.ofReal dG ∧ dimH (fn a '' E) = ENNReal.ofReal dV) ∧
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc 0 1 ∧ 0 < volume K ∧
        dimH (Gs a K) = ENNReal.ofReal dG ∧ dimH (fn a '' K) = ENNReal.ofReal dV) := by
  have hpG := isProb_dGmeas ha0 ha1
  have hpV := isProb_dVmeas ha0 ha1
  obtain ⟨SG, hSGm, hSG0, hSGd⟩ := exists_full_dimH_le (exactDim_nonneg hdG) hdG
  obtain ⟨SV, hSVm, hSV0, hSVd⟩ := exists_full_dimH_le (exactDim_nonneg hdV) hdV
  have hgm := (continuous_gcl ha0 ha1).measurable
  have hvm := (continuous_vcl ha0 ha1).measurable
  set N := (Icc (0:ℝ) 1 ∩ gcl a ⁻¹' SGᶜ) ∪ (Icc 0 1 ∩ vcl a ⁻¹' SVᶜ)
  have hN : volume N = 0 := by
    refine measure_union_null ?_ ?_
    · have e : (dGmeas a) SGᶜ = volume (gcl a ⁻¹' SGᶜ ∩ Icc 0 1) := by
        rw [dGmeas_eq_restr, restrG_eq measurableSet_Icc subset_rfl, Measure.map_apply hgm hSGm.compl,
          Measure.restrict_apply (hgm hSGm.compl)]
      rw [inter_comm, ← e]; exact hSG0
    · have e : (dVmeas a) SVᶜ = volume (vcl a ⁻¹' SVᶜ ∩ Icc 0 1) := by
        rw [dVmeas_eq_restr, restrV_eq measurableSet_Icc subset_rfl, Measure.map_apply hvm hSVm.compl,
          Measure.restrict_apply (hvm hSVm.compl)]
      rw [inter_comm, ← e]; exact hSV0
  set E := Icc (0:ℝ) 1 \ N
  have hEm : MeasurableSet E :=
    measurableSet_Icc.diff ((measurableSet_Icc.inter (hgm hSGm.compl)).union
      (measurableSet_Icc.inter (hvm hSVm.compl)))
  have hE1 : E ⊆ Icc 0 1 := diff_subset
  have hEvol : volume E = 1 := by rw [measure_diff_null hN, vol_Icc01]
  have hEG : gcl a '' E ⊆ SG := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hc
    exact hx.2 (Or.inl ⟨hx.1, hc⟩)
  have hEV : vcl a '' E ⊆ SV := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hc
    exact hx.2 (Or.inr ⟨hx.1, hc⟩)
  have key : ∀ F : Set ℝ, MeasurableSet F → F ⊆ E → 0 < volume F →
      dimH (Gs a F) = ENNReal.ofReal dG ∧ dimH (fn a '' F) = ENNReal.ofReal dV := by
    intro F hFm hFE hFpos
    have hF1 := hFE.trans hE1
    obtain ⟨h1, h2⟩ := dimH_ge_natural ha0 ha1 hFm hF1 hFpos hdG hdV
    refine ⟨le_antisymm ?_ h1, le_antisymm ?_ h2⟩
    · rw [Gs_eq_image_gcl hF1]
      exact (dimH_mono ((image_mono hFE).trans hEG)).trans hSGd
    · rw [V_eq_image_vcl hF1]
      exact (dimH_mono ((image_mono hFE).trans hEV)).trans hSVd
  refine ⟨⟨E, hEm, hE1, hEvol, key E hEm subset_rfl (by rw [hEvol]; exact one_pos)⟩, ?_⟩
  obtain ⟨K, hKE, hK, hKpos⟩ := hEm.exists_lt_isCompact_of_ne_top (by rw [hEvol]; simp)
    (show (0:ℝ≥0∞) < volume E by rw [hEvol]; exact one_pos)
  exact ⟨K, hK, hKE.trans hE1, hKpos, key K hK.measurableSet hKE hKpos⟩

end
end Okamoto
