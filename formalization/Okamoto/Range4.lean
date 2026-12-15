import Okamoto.Cont2
import Okamoto.Supremum
/-!
# Theorem 18, ranges for graphs

For `1/2 < a < 1` and `d_G < s < D = dim_H G_a`, the supremum formula gives a block law
with graph dimension above `s`; interpolating towards a point mass gives a block law of
graph dimension exactly `s`. A compact piece of positive mass of a full-mass set of
dimension `s` of its graph measure lies on the graph and has dimension `s`; adjoining its
horizontal projection to a compact set realizing `d_G` gives a compact time set of positive
length whose graph has dimension `s`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal NNReal

variable {a : ℝ}

lemma dimH_graph_ne_top : dimH (graph a) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (dimH_mono (subset_univ (graph a)))
  rw [Real.dimH_univ_eq_finrank (ℝ × ℝ)]; exact ENNReal.natCast_ne_top _

/-- The graph measure of a block law lives on the graph. -/
lemma gmeas_graph_compl {N : ℕ} (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (hN : 1 ≤ N)
    {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) :
    gmeas ha0 ha1 hh hN hP h1 (graph a)ᶜ = 0 := by
  haveI := nonempty_BAlph h1
  rw [gmeas_apply ha0 ha1 hh hN hP h1 (graph_compact ha0 ha1).isClosed.measurableSet.compl]
  convert measure_empty (μ := (vsys ha0 ha1 hh hN P hP h1).seqM)
  ext ω
  simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
  refine ⟨tcode ω, ?_, rfl⟩
  rw [tcode_eq hN hP h1]; exact (horSys hN P hP h1).Tout_mem ω

/-- **Compact graph pieces of prescribed dimension.** For `0 ≤ s` and a graph measure of
exact dimension `s`, there is a compact set `T ⊆ [0,1]` with `dim_H G(T) = s`. -/
theorem exists_compact_piece {N : ℕ} (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (hN : 1 ≤ N)
    {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 ≤ s)
    (hex : ExactDim (gmeas ha0 ha1 hh hN hP h1) s) :
    ∃ T : Set ℝ, IsCompact T ∧ T ⊆ Icc 0 1 ∧ dimH (Gs a T) = ENNReal.ofReal s := by
  set μ := gmeas ha0 ha1 hh hN hP h1
  have : IsProbabilityMeasure μ := isProb_gmeas ha0 ha1 hh hN hP h1
  obtain ⟨S, hSm, hS0, hSd⟩ := exists_full_dimH_le hs hex
  have hgc := (graph_compact ha0 ha1).isClosed
  set S' := S ∩ graph a
  have hS'm : MeasurableSet S' := hSm.inter hgc.measurableSet
  have hS'pos : 0 < μ S' := by
    have h0 : μ S'ᶜ = 0 := by
      rw [compl_inter]; exact measure_union_null hS0 (gmeas_graph_compl ha0 ha1 hh hN hP h1)
    have : μ S' = 1 := (prob_compl_eq_zero_iff hS'm).mp h0
    rw [this]; exact one_pos
  obtain ⟨C, hCS, hC, hCpos⟩ := hS'm.exists_lt_isCompact_of_ne_top (measure_ne_top μ _) hS'pos
  have hCg : C ⊆ graph a := hCS.trans inter_subset_right
  set T := Prod.fst '' C
  have hT : IsCompact T := hC.image continuous_fst
  have hT1 : T ⊆ Icc 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hCg hp
    exact hx
  have hGT : Gs a T = C := by
    ext p
    constructor
    · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨y, _, rfl⟩ := hCg hq
      exact hq
    · intro hp
      obtain ⟨x, _, rfl⟩ := hCg hp
      exact ⟨x, ⟨(x, fn a x), hp, rfl⟩, rfl⟩
  refine ⟨T, hT, hT1, ?_⟩
  rw [hGT]
  refine le_antisymm ((dimH_mono (hCS.trans inter_subset_left)).trans hSd) ?_
  refine dimH_ge_of_exact (ν := μ.restrict C) Measure.restrict_le_self ?_ hC.isClosed ?_ hex
  · intro h0
    have := congrArg (fun ν : Measure (ℝ × ℝ) => ν univ) h0
    simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
    exact hCpos.ne' this
  · rw [Measure.restrict_apply' hC.measurableSet, compl_inter_self, measure_empty]

/-- **Theorem 18, graph range.** For `1/2 < a < 1` and `d_G < s < D`, some compact set of
positive length has graph of Hausdorff dimension `s`. -/
theorem graph_range (ha12 : 1/2 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) {s : ℝ} (hs1 : dG < s) (hs2 : ENNReal.ofReal s < dimH (graph a)) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
      dimH (Gs a E) = ENNReal.ofReal s := by
  have ha0 : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  have hpG := isProb_dGmeas ha0 ha1
  have hdG0 := exactDim_nonneg hdG
  have hs0 : 0 < s := lt_of_le_of_lt hdG0 hs1
  -- a block law with dimension above `s`
  have hsD : s < hdim a := by
    unfold hdim; exact (ENNReal.ofReal_lt_iff_lt_toReal hs0.le dimH_graph_ne_top).mp hs2
  obtain ⟨v, ⟨N, hN, P, hP, h1, rfl⟩, hsv, -⟩ := (hdim_isLUB ha12 ha1).exists_between hsD
  haveI := nonempty_BAlph h1
  obtain ⟨w0, hw0⟩ : ∃ w0, 0 < P w0 := by
    obtain ⟨ω⟩ := nonempty_BAlph h1
    exact ⟨ω.1, pos_BAlph ω⟩
  rw [blockSys_eq_vsys ha1 hN hP h1 ha12] at hsv
  obtain ⟨t, ht⟩ := exists_famF_eq hP h1 hw0 ha0 ha1 hh hN hs0 hsv
  -- the interpolated law has graph dimension `s`
  have hP' := Pint_nonneg (w0 := w0) hP t.2.1.le t.2.2
  have h1' := Pint_sum (w0 := w0) h1 (t:ℝ)
  haveI := nonempty_BAlph h1'
  have hF : Ffun N (ent (Pint P w0 t) id) (vsys ha0 ha1 hh hN (Pint P w0 t) hP' h1').chi
      (vsys ha0 ha1 hh hN (Pint P w0 t) hP' h1').Istar = s := by
    rw [Ffun_Pint hP h1 hw0 ha0 ha1 hh hN t]; exact ht
  have hex := graph_measure_exact ha0 ha1 hh hN hP' h1'
  rw [hF] at hex
  obtain ⟨T, hT, hT1, hTd⟩ := exists_compact_piece ha0 ha1 hh hN hP' h1' hs0.le hex
  obtain ⟨-, K, hK, hK1, hKpos, hKG, -⟩ := minima_attained ha0 ha1 hdG hdV
  refine ⟨K ∪ T, hK.union hT, union_subset hK1 hT1,
    lt_of_lt_of_le hKpos (measure_mono subset_union_left), ?_⟩
  unfold Gs at hTd hKG ⊢
  rw [image_union, dimH_union, hKG, hTd]
  exact max_eq_right (ENNReal.ofReal_le_ofReal hs1.le)

end
end Okamoto
