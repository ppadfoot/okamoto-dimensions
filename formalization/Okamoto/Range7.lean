import Okamoto.Range6
/-!
# Theorem 18: a compact null set of dimension one with graph dimension `d_G`

* A compact set of positive length contains compact null subsets of dimension at least any
  `s < 1`: some translate of a Cantor set `C_s` meets it in positive natural mass (averaging
  translates against length).
* Pieces placed in shrinking balls around a point of the set, together with that point, form a
  compact null set of dimension one inside it.
* If `d_G > 1`, graph pieces of dimensions increasing to `d_G` (necessarily over null time sets)
  are inserted in the all-left columns, together with the origin.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal NNReal

/-- Compact sets shrinking to a point, with the point, form a compact set. -/
lemma isCompact_insert_iUnion {A : ℕ → Set ℝ} (hA : ∀ j, IsCompact (A j)) {z : ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hsub : ∀ j, A j ⊆ closedBall z (ε j)) :
    IsCompact (insert z (⋃ j, A j)) := by
  set S := insert z (⋃ j, A j)
  obtain ⟨R, hR⟩ := hε.bddAbove_range
  have hbd : Bornology.IsBounded S := by
    refine (isBounded_closedBall (x := z) (r := max R 0)).subset ?_
    rintro y (rfl | hy)
    · exact mem_closedBall_self (le_max_right _ _)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact closedBall_subset_closedBall ((hR ⟨j, rfl⟩).trans (le_max_left _ _)) (hsub j hj)
  refine Metric.isCompact_of_isClosed_isBounded ?_ hbd
  refine isClosed_of_closure_subset fun y hy => ?_
  by_cases hyz : y = z
  · exact Or.inl hyz
  have hδ : 0 < dist y z := dist_pos.mpr hyz
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hε.eventually (gt_mem_nhds (half_pos hδ)))
  set F := ⋃ j ∈ Finset.range J, A j
  have hF : IsClosed F := isClosed_biUnion_finset fun j _ => (hA j).isClosed
  have hyF : y ∈ closure F := by
    rw [Metric.mem_closure_iff] at hy ⊢
    intro η hη
    obtain ⟨w, hw, hdw⟩ := hy (min η (dist y z / 2)) (lt_min hη (half_pos hδ))
    have hd1 := hdw.trans_le (min_le_left _ _)
    have hd2 := hdw.trans_le (min_le_right _ _)
    rcases hw with rfl | hw
    · linarith
    obtain ⟨j, hj⟩ := mem_iUnion.mp hw
    by_cases hjJ : j < J
    · exact ⟨w, mem_biUnion (Finset.mem_range.mpr hjJ) hj, hd1⟩
    · have h1 := hJ j (not_lt.mp hjJ)
      have h2 := mem_closedBall.mp (hsub j hj)
      have := dist_triangle y w z
      linarith
  rw [hF.closure_eq] at hyF
  obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hyF
  exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)

/-- Sets of dimension below one are null. -/
lemma volume_zero_of_dimH_lt_one {C : Set ℝ} (h : dimH C < 1) : volume C = 0 := by
  rw [← hausdorffMeasure_real]
  have : μH[((1:ℝ≥0) : ℝ)] C = 0 := hausdorffMeasure_of_dimH_lt (by simpa using h)
  simpa using this

/-- Translation preserves exact dimension. -/
lemma exactDim_map_add {μ : Measure ℝ} {d : ℝ} (h : ExactDim μ d) (x : ℝ) :
    ExactDim (μ.map (· + x)) d := by
  unfold ExactDim at h ⊢
  have hemb : MeasurableEmbedding (· + x : ℝ → ℝ) := (Homeomorph.addRight x).measurableEmbedding
  rw [hemb.ae_map_iff]
  filter_upwards [h] with z hz
  refine hz.congr fun r => ?_
  congr 2
  rw [Measure.real, Measure.real, hemb.map_apply]
  congr 2
  ext w; simp [Real.dist_eq]

/-- **Null subsets of large dimension.** -/
theorem exists_null_sub {K : Set ℝ} (hK : IsCompact K) (hpos : 0 < volume K) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) : ∃ P ⊆ K, IsCompact P ∧ volume P = 0 ∧ ENNReal.ofReal s ≤ dimH P := by
  set ρ := (1/2:ℝ) ^ (1/s)
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ < 1/2 := by
    have : (1/2:ℝ) ^ (1/s) < (1/2) ^ (1:ℝ) :=
      rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by rw [lt_div_iff₀ hs0]; linarith)
    rw [rpow_one] at this; exact this
  set S := cantorSys hρ0 hρ
  set C := cantorSet hρ0 hρ
  have hCd : dimH C = ENNReal.ofReal s := by
    rw [dimH_cantorSet]; congr 1
    have e : log (1 / ρ) = log 2 / s := by
      simp only [ρ]
      rw [one_div ((1/2:ℝ) ^ (1/s)), log_inv, log_rpow (by norm_num), one_div (2:ℝ), log_inv]
      ring
    rw [e]; field_simp
  have hC0 : volume C = 0 := volume_zero_of_dimH_lt_one (by
    rw [hCd, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hs1)
  -- the natural measure and its exact dimension
  have hL : 0 < log (1 / ρ) := log_pos (by rw [one_div, one_lt_inv₀ hρ0]; linarith)
  have hl2 : log 2 < log (1 / ρ) :=
    log_lt_log (by norm_num) (by rw [one_div, lt_inv_comm₀ (by norm_num) hρ0]; linarith)
  have hex : ExactDim S.nu s := by
    have := S.nu_exact
    rw [S.Istar_eq_min, cantor_hrate, cantor_chi, min_eq_right hl2.le] at this
    have e : log 2 / log (1 / ρ) = s := by
      have e : log (1 / ρ) = log 2 / s := by
        simp only [ρ]
        rw [one_div ((1/2:ℝ) ^ (1/s)), log_inv, log_rpow (by norm_num), one_div (2:ℝ), log_inv]
        ring
      rw [e]; field_simp
    rw [e] at this; exact this
  have hνC : S.nu Cᶜ = 0 := by
    rw [S.nu_apply (isCompact_cantorSet hρ0 hρ).isClosed.measurableSet.compl]
    convert measure_empty (μ := S.seqM)
    ext ω; simp only [C, cantorSet, mem_preimage, mem_compl_iff, mem_range, mem_empty_iff_false,
      iff_false, not_not]
    exact ⟨ω, rfl⟩
  -- averaging translates
  have hKm := hK.measurableSet
  obtain ⟨x, hx⟩ : ∃ x : ℝ, S.nu {y | y + x ∈ K} ≠ 0 := by
    by_contra hall
    push_neg at hall
    set f : ℝ → ℝ → ℝ≥0∞ := fun x y => K.indicator 1 (y + x)
    have hf : Measurable (Function.uncurry f) :=
      (measurable_one.indicator hKm).comp (measurable_snd.add measurable_fst)
    have hin : ∀ x, ∫⁻ y, f x y ∂S.nu = S.nu {y | y + x ∈ K} := fun x => by
      have e1 : (fun y => f x y) = ((fun y => y + x) ⁻¹' K).indicator 1 := rfl
      have e2 : {y | y + x ∈ K} = (fun y => y + x) ⁻¹' K := rfl
      rw [e1, e2, lintegral_indicator_one (hKm.preimage (measurable_add_const x))]
    have hin2 : ∀ y, ∫⁻ x, f x y ∂volume = volume K := fun y => by
      have e1 : (fun x => f x y) = ((fun x => y + x) ⁻¹' K).indicator 1 := by
        funext x; rfl
      rw [e1, lintegral_indicator_one (hKm.preimage (measurable_const_add y)),
        measure_preimage_add]
    have h := lintegral_lintegral_swap (μ := volume) (ν := S.nu) hf.aemeasurable
    simp only [hin, hall, lintegral_zero, hin2, lintegral_const, measure_univ, mul_one] at h
    exact hpos.ne' h.symm
  set P := K ∩ (fun y => y - x) ⁻¹' C
  have hCc := (isCompact_cantorSet hρ0 hρ).isClosed
  have hP : IsCompact P := hK.inter_right (hCc.preimage (continuous_id.sub continuous_const))
  refine ⟨P, inter_subset_left, hP, ?_, ?_⟩
  · refine measure_mono_null inter_subset_right ?_
    have := measure_preimage_add_right volume (-x) C
    simp only [← sub_eq_add_neg] at this
    rw [this, hC0]
  · set μ := S.nu.map (· + x)
    have hμm : Measurable (· + x : ℝ → ℝ) := measurable_add_const x
    have hexμ : ExactDim μ s := exactDim_map_add hex x
    refine dimH_ge_of_exact (μ := μ) (ν := μ.restrict K) Measure.restrict_le_self ?_ hP.isClosed ?_ hexμ
    · intro h0
      have := congrArg (fun ν : Measure ℝ => ν univ) h0
      simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply, μ,
        Measure.map_apply hμm hKm] at this
      exact hx this
    · rw [Measure.restrict_apply hP.isClosed.measurableSet.compl]
      refine measure_mono_null (t := (fun y => y - x) ⁻¹' Cᶜ) ?_ ?_
      · rintro y ⟨hy1, hy2⟩
        simp only [P, mem_compl_iff, mem_inter_iff, not_and] at hy1
        exact hy1 hy2
      · simp only [μ]
        rw [Measure.map_apply hμm (hCc.measurableSet.compl.preimage (measurable_sub_const x))]
        have e : (fun y => y + x) ⁻¹' ((fun y => y - x) ⁻¹' Cᶜ) = Cᶜ := by
          ext y; simp only [mem_preimage, add_sub_cancel_right]
        rw [e]; exact hνC

/-- **A compact null subset of dimension one.** -/
theorem exists_null_dim_one {K : Set ℝ} (hK : IsCompact K) (hpos : 0 < volume K) :
    ∃ F ⊆ K, IsCompact F ∧ volume F = 0 ∧ dimH F = 1 := by
  have hKm := hK.measurableSet
  have : IsFiniteMeasure (volume.restrict K) := by
    constructor; rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top
  obtain ⟨z, hzK, hz⟩ : ∃ z ∈ K, ∀ r : ℝ, 0 < r → 0 < volume (K ∩ closedBall z r) := by
    have hne : volume.restrict K ≠ 0 := by
      intro h0
      have := congrArg (fun μ : Measure ℝ => μ univ) h0
      simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
      exact hpos.ne' this
    haveI : (ae (volume.restrict K)).NeBot := ae_neBot.mpr hne
    obtain ⟨z, hz1, hz2⟩ := ((ae_restrict_mem hKm).and (ae_ball_pos (volume.restrict K))).exists
    refine ⟨z, hz1, fun r hr => ?_⟩
    have := hz2 r hr
    rwa [Measure.restrict_apply measurableSet_closedBall, inter_comm] at this
  have hPj : ∀ j : ℕ, ∃ P ⊆ K ∩ closedBall z (1 / (j + 1)), IsCompact P ∧ volume P = 0 ∧
      ENNReal.ofReal (1 - 1 / (j + 2)) ≤ dimH P := by
    intro j
    have hs1 : (0:ℝ) < 1 - 1 / (j + 2) := by
      have : (1:ℝ) / (j + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    exact exists_null_sub (hK.inter_right isClosed_closedBall) (hz _ (by positivity)) hs1
      (by have : (0:ℝ) < 1 / (j + 2) := by positivity
          linarith)
  choose P hPsub hPc hP0 hPd using hPj
  refine ⟨insert z (⋃ j, P j), ?_, ?_, ?_, ?_⟩
  · refine insert_subset hzK (iUnion_subset fun j => (hPsub j).trans inter_subset_left)
  · refine isCompact_insert_iUnion hPc (ε := fun j => 1 / ((j:ℝ) + 1)) ?_
      fun j => (hPsub j).trans inter_subset_right
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [insert_eq]
    exact measure_union_null (Real.volume_singleton) (measure_iUnion_null hP0)
  · refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr1 : (r:ℝ) < 1 := by exact_mod_cast hr
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / (1 - (r:ℝ)))
    have hj' : (r:ℝ) < 1 - 1 / (j + 2) := by
      have h1 : 0 < 1 - (r:ℝ) := by linarith
      have : 1 / ((j:ℝ) + 2) < 1 - r := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ h1] at hj; nlinarith
      linarith
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (1 - 1 / (j + 2)) := ENNReal.ofReal_le_ofReal hj'.le
      _ ≤ dimH (P j) := hPd j
      _ ≤ dimH (insert z (⋃ j, P j)) := dimH_mono ((subset_iUnion P j).trans (subset_insert _ _))

end
end Okamoto
