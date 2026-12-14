import Okamoto.Mass

/-! # General Hausdorff dimension bounds in metric spaces

Upper bounds from counts of small sets and lower bounds from finite weighted
samples, for every positive exponent. -/

namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-- Small summable radii for an arbitrary positive exponent. -/
lemma small_extra_pow (ε s : ℝ) (hp : 0 < ε) (hs : 0 < s) :
    ∃ e : ℕ → ℝ, (∀ i, 0 < e i) ∧ (∀ t : Finset ℕ, ∑ i ∈ t, (e i)^s ≤ ε) := by
  obtain ⟨f, hf, hb⟩ := small_extra (min ε 1) (lt_min hp one_pos) (min_le_right _ _)
  refine ⟨fun i => (f i)^(1/s), fun i => rpow_pos_of_pos (hf i).1 _, fun t => ?_⟩
  have he : ∀ i, ((f i)^(1/s))^s = f i := fun i => by
    rw [← rpow_mul (hf i).1.le, one_div_mul_cancel hs.ne', rpow_one]
  simp only [he]
  exact (hb t).trans (min_le_left _ _)

/-- Lower bound from finite ball covers, in any metric space and for every
positive exponent. -/
lemma lower_from_balls_gen {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s c : ℝ} {K : Set X} (hk : IsCompact K) (hK : K.Nonempty) (hs : 0 < s) (hc : 0 < c)
    (h : ∀ (t : Finset ℕ) (z : ℕ → X) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      K ⊆ ⋃ i ∈ t, ball (z i) (r i) → c ≤ ∑ i ∈ t, (r i)^s) :
    ENNReal.ofReal s ≤ dimH K := by
  classical
  obtain ⟨e, he, hb⟩ := small_extra_pow (c/2) s (by positivity) hs
  have hm : ENNReal.ofReal ((c/2)/2^s) ≤ μH[s] K := by
    rw [Measure.hausdorffMeasure_apply]
    apply le_iSup_of_le 1
    apply le_iSup_of_le (by norm_num : (0:ℝ≥0∞)<1)
    apply le_iInf; intro U
    apply le_iInf; intro hU
    apply le_iInf; intro hd
    have hu (i : ℕ) : EMetric.diam (U i) ≠ ∞ := ((hd i).trans_lt ENNReal.one_lt_top).ne
    let r (i : ℕ) := max (2*Metric.diam (U i)) (e i)
    have hr (i : ℕ) : 0 < r i := (he i).trans_le (le_max_right _ _)
    have hz (i : ℕ) : ∃ z, U i ⊆ ball z (r i) := by
      rcases (U i).eq_empty_or_nonempty with h0|⟨z,hz⟩
      · exact ⟨hK.some, by simp [h0]⟩
      refine ⟨z,fun x hx => mem_ball.mpr ?_⟩
      apply lt_of_le_of_lt (Metric.dist_le_diam_of_mem
        (Metric.isBounded_iff_ediam_ne_top.mpr (hu i)) hx hz)
      have := he i
      rcases lt_or_ge (Metric.diam (U i)) (e i) with h'|h'
      · exact h'.trans_le (le_max_right _ _)
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    choose z hz using hz
    obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun i => ball (z i) (r i)) (fun _ => isOpen_ball)
      (hU.trans (iUnion_mono hz))
    have hcost (i : ℕ) : (r i)^s ≤ 2^s * (Metric.diam (U i))^s + (e i)^s := by
      have hd' : 0 ≤ Metric.diam (U i) := Metric.diam_nonneg
      rcases le_total (2*Metric.diam (U i)) (e i) with h1|h1
      · simp only [r, max_eq_right h1]
        exact le_add_of_nonneg_left (by positivity)
      · simp only [r, max_eq_left h1, Real.mul_rpow (by norm_num : (0:ℝ)≤2) hd']
        exact le_add_of_nonneg_right (rpow_nonneg (he i).le _)
    have hh := (h t z r hr ht).trans (Finset.sum_le_sum (fun i _ => hcost i))
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
    have hl : (c/2)/2^s ≤ ∑ i ∈ t, (Metric.diam (U i))^s := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hb t]
    apply (ENNReal.ofReal_le_ofReal hl).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg Metric.diam_nonneg _)]
    apply le_trans _ (ENNReal.sum_le_tsum t)
    apply Finset.sum_le_sum
    intro i _
    rw [← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs.le]
    change ENNReal.ofReal (EMetric.diam (U i)).toReal ^ s ≤ _
    rw [ENNReal.ofReal_toReal (hu i)]
    rcases (U i).eq_empty_or_nonempty with h0|hne
    · simp only [h0]
      change Metric.ediam (∅ : Set X) ^ s ≤ _
      rw [Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs]
      exact zero_le'
    · exact le_iSup_of_le hne le_rfl
  let d : ℝ≥0 := ⟨s,hs.le⟩
  have hn : μH[(d:ℝ)] K ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hm).ne'
  rw [show ENNReal.ofReal s = ↑d by rw [show s = (d:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]]
  exact le_dimH_of_hausdorffMeasure_ne_zero (d:=d) hn

/-- Mass distribution principle with finite weighted samples placed in any
neighbourhood of a compact set, with ball bounds above any positive scale. -/
theorem le_dimH_of_samples {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s C : ℝ} {K : Set X}
    (hk : IsCompact K) (hs : 0 < s) (hC : 0 < C)
    (h : ∀ V : Set X, IsOpen V → K ⊆ V → ∀ δ : ℝ, 0 < δ →
      ∃ (t : Finset X) (w : X → ℝ), (∀ x ∈ t, 0 ≤ w x) ∧ ∑ x ∈ t, w x = 1 ∧
        (∀ x ∈ t, x ∈ V) ∧
        ∀ z r, δ ≤ r → r ≤ 1 → ∑ x ∈ t.filter (fun x => dist x z < r), w x ≤ C * r^s) :
    ENNReal.ofReal s ≤ dimH K := by
  classical
  have hK : K.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨T, w, _, hw1, hV, _⟩ := h ∅ isOpen_empty (by simp [hne]) 1 one_pos
    have : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => hV x hx
    simp [this] at hw1
  refine lower_from_balls_gen hk hK hs (c := min 1 (1/C)) (by positivity) ?_
  intro t z r hr hcov
  by_cases hbig : ∃ i ∈ t, 1 < r i
  · obtain ⟨i, hi, h1⟩ := hbig
    calc min 1 (1/C) ≤ 1 := min_le_left _ _
      _ ≤ (r i)^s := one_le_rpow h1.le hs.le
      _ ≤ ∑ j ∈ t, (r j)^s :=
          Finset.single_le_sum (f := fun j => (r j)^s) (fun j _ => rpow_nonneg (hr j).le _) hi
  push_neg at hbig
  rcases t.eq_empty_or_nonempty with ht | ht
  · obtain ⟨T, w, _, hw1, hV, _⟩ := h ∅ isOpen_empty (by simpa [ht] using hcov) 1 one_pos
    have : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => hV x hx
    simp [this] at hw1
  set δ := t.inf' ht r
  have hδ : 0 < δ := (Finset.lt_inf'_iff ht).mpr fun i _ => hr i
  obtain ⟨T, w, hw0, hw1, hV, hball⟩ :=
    h (⋃ i ∈ t, ball (z i) (r i)) (isOpen_biUnion fun i _ => isOpen_ball) hcov δ hδ
  have hsum : (1:ℝ) ≤ C * ∑ i ∈ t, (r i)^s := by
    calc (1:ℝ) = ∑ x ∈ T, w x := hw1.symm
      _ ≤ ∑ x ∈ T, ∑ i ∈ t, (if dist x (z i) < r i then w x else 0) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hV x hx)
          calc w x = if dist x (z i) < r i then w x else 0 := by
                rw [if_pos (mem_ball.mp hxi)]
            _ ≤ _ := Finset.single_le_sum (f := fun j => if dist x (z j) < r j then w x else 0)
                (fun j _ => by split_ifs <;> simp [hw0 x hx]) hi
      _ = ∑ i ∈ t, ∑ x ∈ T.filter (fun x => dist x (z i) < r i), w x := by
          rw [Finset.sum_comm]; simp only [Finset.sum_filter]
      _ ≤ ∑ i ∈ t, C * (r i)^s := Finset.sum_le_sum fun i hi =>
          hball (z i) (r i) (Finset.inf'_le _ hi) (hbig i hi)
      _ = C * ∑ i ∈ t, (r i)^s := by rw [Finset.mul_sum]
  calc min 1 (1/C) ≤ 1/C := min_le_right _ _
    _ ≤ ∑ i ∈ t, (r i)^s := by rw [div_le_iff₀ hC]; linarith

/-- Upper bound from counts of sets of geometrically decreasing diameter. -/
theorem dimH_le_of_counts {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set X} {b q C : ℝ}
    (hb : 1 ≤ b) (hq0 : 0 < q) (hq1 : q < 1)
    (h : ∀ n : ℕ, ∃ (m : ℕ) (U : Fin m → Set X), E ⊆ ⋃ i, U i ∧ (m:ℝ) ≤ C * b^n ∧
      ∀ i, EMetric.diam (U i) ≤ ENNReal.ofReal (q^n)) :
    dimH E ≤ ENNReal.ofReal (log b / log (1/q)) := by
  have hlq : 0 < log (1/q) := log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩)
  have hd0 : 0 ≤ log b / log (1/q) := div_nonneg (log_nonneg hb) hlq.le
  have key : ∀ d : ℝ, log b / log (1/q) < d → dimH E ≤ ENNReal.ofReal d := by
    intro d hd
    have hdpos : 0 < d := hd0.trans_lt hd
    choose m U hcov hm hdiam using h
    have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (q^n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
    have hρ : b * q^d < 1 := by
      have : log b + d * log q < 0 := by
        rw [one_div, log_inv] at hlq hd
        rw [div_lt_iff₀ hlq] at hd
        nlinarith
      have hb0 : 0 < b := by linarith
      rw [← exp_log (mul_pos hb0 (rpow_pos_of_pos hq0 d)), log_mul hb0.ne'
        (rpow_pos_of_pos hq0 d).ne', log_rpow hq0]
      exact Real.exp_lt_one_iff.mpr this
    have hρ0 : 0 ≤ b * q^d := mul_nonneg (by linarith) (rpow_nonneg hq0.le _)
    have hμ : μH[d] E = 0 := by
      apply le_antisymm _ zero_le'
      apply (Measure.hausdorffMeasure_le_liminf_sum d E _ hr U
        (.of_forall hdiam) (.of_forall hcov)).trans
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (max C 0 * (b * q^d)^n)) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul (max C 0)
        simpa using ENNReal.tendsto_ofReal this
      refine (liminf_le_liminf (.of_forall fun n => ?_)).trans hlim.liminf_eq.le
      calc ∑ i, EMetric.diam (U n i) ^ d ≤ ∑ _i : Fin (m n), ENNReal.ofReal (q^n) ^ d :=
            Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hdiam n i) hdpos.le
        _ = ENNReal.ofReal ((m n : ℝ) * (q^n)^d) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hq0.le n) hdpos.le]
        _ ≤ ENNReal.ofReal (max C 0 * (b * q^d)^n) := by
            apply ENNReal.ofReal_le_ofReal
            have hq : (q^n)^d = (q^d)^n := by
              rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hq0.le, ← rpow_mul hq0.le, mul_comm]
            rw [hq, mul_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right ((hm n).trans (mul_le_mul_of_nonneg_right
              (le_max_left _ _) (pow_nonneg (by linarith) _))) (pow_nonneg (rpow_nonneg hq0.le _) _)
    let dd : ℝ≥0 := ⟨d, hdpos.le⟩
    rw [show ENNReal.ofReal d = ↑dd by rw [show d = (dd:ℝ) from rfl, ENNReal.ofReal_coe_nnreal]]
    have hμ' : μH[(dd:ℝ)] E ≠ ∞ := by
      change μH[d] E ≠ ∞
      rw [hμ]; exact ENNReal.zero_ne_top
    exact dimH_le_of_hausdorffMeasure_ne_top (d := dd) hμ'
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have := key (log b / log (1/q) + ε) (by linarith [show (0:ℝ) < ε from hε])
  rwa [ENNReal.ofReal_add hd0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at this

end
end Okamoto
