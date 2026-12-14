import Okamoto.Cover
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

lemma small_extra (ε : ℝ) (hp : 0<ε) (hu : ε≤1) :
    ∃ e : ℕ → ℝ, (∀ i, 0<e i ∧ e i ≤ 1) ∧ (∀ t : Finset ℕ, ∑ i ∈ t, e i ≤ ε) := by
  let f (i : ℕ) := ε*(1/2:ℝ)^i
  let e (i : ℕ) := f i - f (i+1)
  have he (i : ℕ) : 0<e i := by
    unfold e f
    rw [pow_succ,← mul_assoc]
    linarith [show 0 < ε*(1/2:ℝ)^i by positivity]
  have hb (t : Finset ℕ) : ∑ i ∈ t, e i ≤ ε := by
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range t
    apply (Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => (he i).le)).trans
    unfold e
    rw [Finset.sum_range_sub' f n]
    simp only [f,pow_zero,mul_one]
    exact sub_le_self _ (by positivity)
  exact ⟨e,fun i => ⟨he i,by simpa using (hb {i}).trans hu⟩,hb⟩

lemma lower_from_balls {s c : ℝ} {K : Set Plane} (hk : IsCompact K)
    (hs : 1≤s) (hc : 0<c)
    (h : ∀ (t : Finset ℕ) (z : ℕ → Plane) (r : ℕ → ℝ), (∀ i, 0<r i) →
      K ⊆ ⋃ i ∈ t, ball (z i) (r i) → c ≤ ∑ i ∈ t, (r i)^s) :
    ENNReal.ofReal s ≤ dimH K := by
  classical
  have hs' : 0<s := by linarith
  let ε := min (c/2) 1
  have hp : 0<ε := by unfold ε; positivity
  obtain ⟨e,he,hb⟩ := small_extra ε hp (min_le_right _ _)
  have hm : ENNReal.ofReal ((c/2)/2^s) ≤ μH[s] K := by
    rw [Measure.hausdorffMeasure_apply]
    apply le_iSup_of_le 1
    apply le_iSup_of_le (by norm_num : (0:ℝ≥0∞)<1)
    apply le_iInf
    intro U
    apply le_iInf
    intro hU
    apply le_iInf
    intro hd
    have hu (i : ℕ) : EMetric.diam (U i) ≠ ∞ := ((hd i).trans_lt ENNReal.one_lt_top).ne
    let r (i : ℕ) := max (2*Metric.diam (U i)) (e i)
    have hr (i : ℕ) : 0 < r i := (he i).1.trans_le (le_max_right _ _)
    have hz (i : ℕ) : ∃ z, U i ⊆ ball z (r i) := by
      rcases (U i).eq_empty_or_nonempty with h0|⟨z,hz⟩
      · exact ⟨0,by simp [h0]⟩
      refine ⟨z,fun x hx => mem_ball.mpr ?_⟩
      apply lt_of_le_of_lt (Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr (hu i)) hx hz)
      have := (he i).1
      unfold r
      rcases lt_or_ge (Metric.diam (U i)) (e i) with h'|h'
      · exact h'.trans_le (le_max_right _ _)
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    choose z hz using hz
    obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun i => ball (z i) (r i)) (fun _ => isOpen_ball)
      (hU.trans (iUnion_mono hz))
    have hcost (i : ℕ) : (r i)^s ≤ 2^s * (Metric.diam (U i))^s + e i := by
      have hd' : 0 ≤ Metric.diam (U i) := Metric.diam_nonneg
      unfold r
      rcases le_total (2*Metric.diam (U i)) (e i) with h1|h1
      · rw [max_eq_right h1]
        exact (Real.rpow_le_self_of_le_one (he i).1.le (he i).2 hs).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [max_eq_left h1,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hd']
        exact le_add_of_nonneg_right (he i).1.le
    have hh := (h t z r hr ht).trans (Finset.sum_le_sum (fun i _ => hcost i))
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
    have hl : (c/2)/2^s ≤ ∑ i ∈ t, (Metric.diam (U i))^s := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(hb t).trans (min_le_left (c/2) 1)]
    apply (ENNReal.ofReal_le_ofReal hl).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg Metric.diam_nonneg _)]
    apply le_trans _ (ENNReal.sum_le_tsum t)
    apply Finset.sum_le_sum
    intro i _
    rw [← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs'.le]
    change ENNReal.ofReal (EMetric.diam (U i)).toReal ^ s ≤ _
    rw [ENNReal.ofReal_toReal (hu i)]
    rcases (U i).eq_empty_or_nonempty with h0|hne
    · simp only [h0]
      change Metric.ediam (∅ : Set Plane) ^ s ≤ _
      rw [Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs']
      exact zero_le'
    · exact le_iSup_of_le hne le_rfl
  let d : ℝ≥0 := ⟨s,hs'.le⟩
  have hn : μH[(d:ℝ)] K ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hm).ne'
  rw [show ENNReal.ofReal s = ↑d by rw [show s = (d:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]]
  exact le_dimH_of_hausdorffMeasure_ne_zero (d:=d) hn

lemma lower_from_samples {s C : ℝ} {K : Set Plane} (hk : IsCompact K)
    (hs : 1≤s) (hc : 0<C) {α : Type} (P : ℕ → Finset α) (z : α → Plane)
    (hp : ∀ m, 0 < (P m).card) (hz : ∀ m, ∀ w ∈ P m, z w ∈ K)
    (h : ∀ (x : Plane) (r : ℝ), 0<r → ∀ᶠ m in atTop,
      (((P m).filter (fun w => dist (z w) x < r)).card:ℝ) ≤ (P m).card * (C * r^s)) :
    ENNReal.ofReal s ≤ dimH K := by
  classical
  apply lower_from_balls hk hs (inv_pos.mpr hc)
  intro t x r hr ht
  have he := (t.eventually_all.mpr (fun i _ => h (x i) (r i) (hr i)))
  obtain ⟨m,hm⟩ := he.exists
  let T (i : ℕ) := (P m).filter (fun w => dist (z w) (x i) < r i)
  have hsub : P m ⊆ t.biUnion T := by
    intro w hw
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht (hz m w hw))
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hw,mem_ball.mp hx⟩⟩
  have hle : ((P m).card:ℝ) ≤ ∑ i ∈ t, ((T i).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have H := hle.trans (Finset.sum_le_sum hm)
  rw [← Finset.mul_sum,← Finset.mul_sum] at H
  have hpos : (0:ℝ) < (P m).card := by exact_mod_cast hp m
  rw [inv_le_iff_one_le_mul₀ hc,mul_comm]
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using H) hpos
end
end Okamoto
