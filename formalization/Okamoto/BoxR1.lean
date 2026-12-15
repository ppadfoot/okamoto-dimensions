import Okamoto.Packing
/-!
# Theorem 20, foundations: lower box dimension and covering estimates

`lbox E` is the lower box dimension (liminf of `log N(E,r) / -log r`, with `N` the least
number of closed squares of side `r`), the companion of `ubox`.  This file collects the
elementary covering-number calculus used in the proof of Theorem 20:
monotonicity, unions, the inequalities `dim_H ≤ lbox ≤ ubox`, and the passage between
power bounds on covering numbers and box dimensions.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-- Lower box dimension by closed squares. -/
def lbox (E : Set Plane) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (log (coverNum E r) / -log r)) (𝓝[>] 0)

lemma lbox_le_ubox (E : Set Plane) : lbox E ≤ ubox E := liminf_le_limsup

lemma lbox_mono {E E' : Set Plane} (hE : E ⊆ E') (hE' : E' ⊆ USq) : lbox E ≤ lbox E' := by
  refine liminf_le_liminf ?_
  filter_upwards [eventually_Ioo] with r hr
  have hl : 0 < -log r := neg_pos.mpr (log_neg hr.1 hr.2)
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hl.le)
  obtain ⟨t0, ht0⟩ := usq_cover hr.1
  exact log_coverNum_mono (coverNum_mono hE ⟨t0, hE'.trans ht0⟩)

lemma usq_cov {E : Set Plane} (hE : E ⊆ USq) {r : ℝ} (hr : 0 < r) :
    ∃ t0 : Finset Plane, E ⊆ ⋃ p ∈ t0, square p.1 p.2 r := by
  obtain ⟨t0, ht0⟩ := usq_cover hr; exact ⟨t0, hE.trans ht0⟩

lemma square_mono' {u v r r' : ℝ} (h : r ≤ r') : square u v r ⊆ square u v r' :=
  prod_mono (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc le_rfl (by linarith))

lemma coverNum_empty (r : ℝ) : coverNum ∅ r = 0 :=
  Nat.le_zero.mp ((coverNum_le ∅ (empty_subset _)).trans (by simp))

lemma coverNum_le_one {E : Set Plane} {u v r : ℝ} (h : E ⊆ square u v r) : coverNum E r ≤ 1 :=
  (coverNum_le {(u, v)} (by simpa using h)).trans (by simp)

/-- Covering numbers decrease with the side length. -/
lemma coverNum_anti {E : Set Plane} {r r' : ℝ} (hrr : r ≤ r')
    (h0 : ∃ t0 : Finset Plane, E ⊆ ⋃ p ∈ t0, square p.1 p.2 r) :
    coverNum E r' ≤ coverNum E r := by
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 ht0
  exact (coverNum_le t (ht.trans (iUnion₂_mono fun p _ => square_mono' hrr))).trans htc

lemma coverNum_union_le {A B : Set Plane} {r : ℝ}
    (hA : ∃ t0 : Finset Plane, A ⊆ ⋃ p ∈ t0, square p.1 p.2 r)
    (hB : ∃ t0 : Finset Plane, B ⊆ ⋃ p ∈ t0, square p.1 p.2 r) :
    coverNum (A ∪ B) r ≤ coverNum A r + coverNum B r := by
  classical
  obtain ⟨tA0, hA0⟩ := hA
  obtain ⟨tB0, hB0⟩ := hB
  obtain ⟨tA, hAc, hAt⟩ := exists_cover_of_coverNum tA0 hA0
  obtain ⟨tB, hBc, hBt⟩ := exists_cover_of_coverNum tB0 hB0
  refine (coverNum_le (tA ∪ tB) ?_).trans ((Finset.card_union_le _ _).trans (add_le_add hAc hBc))
  rintro z (hz | hz)
  · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hAt hz)
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_union_left _ hp, hzp⟩
  · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hBt hz)
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_union_right _ hp, hzp⟩

lemma coverNum_union_usq {A B : Set Plane} (hA : A ⊆ USq) (hB : B ⊆ USq) {r : ℝ} (hr : 0 < r) :
    coverNum (A ∪ B) r ≤ coverNum A r + coverNum B r :=
  coverNum_union_le (usq_cov hA hr) (usq_cov hB hr)

lemma coverNum_biUnion_le {ι : Type*} (s : Finset ι) (A : ι → Set Plane) {r : ℝ} (hr : 0 < r)
    (hA : ∀ i ∈ s, A i ⊆ USq) :
    coverNum (⋃ i ∈ s, A i) r ≤ ∑ i ∈ s, coverNum (A i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coverNum_empty]
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    have hs : ∀ i ∈ s, A i ⊆ USq := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    refine (coverNum_union_usq (hA j (Finset.mem_insert_self _ _))
      (iUnion₂_subset hs) hr).trans ?_
    exact Nat.add_le_add_left (ih hs) _

/-- A square of side `2r` is covered by four squares of side `r`. -/
lemma coverNum_le_four {E : Set Plane} {r : ℝ} (hr : 0 < r) (hE : E ⊆ USq) :
    coverNum E r ≤ 4 * coverNum E (2 * r) := by
  classical
  obtain ⟨t0, ht0⟩ := usq_cov hE (by linarith : 0 < 2 * r)
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 ht0
  let f : Plane → Finset Plane := fun p =>
    {p, (p.1 + r, p.2), (p.1, p.2 + r), (p.1 + r, p.2 + r)}
  refine (coverNum_le (t.biUnion f) ?_).trans ?_
  · intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (ht hz)
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hzp
    have key : ∃ q ∈ f p, z ∈ square q.1 q.2 r := by
      rcases le_total z.1 (p.1 + r) with hx | hx <;> rcases le_total z.2 (p.2 + r) with hy | hy
      · exact ⟨p, by simp [f], ⟨h1, hx⟩, ⟨h3, hy⟩⟩
      · exact ⟨(p.1, p.2 + r), by simp [f], ⟨h1, hx⟩, ⟨hy, by linarith⟩⟩
      · exact ⟨(p.1 + r, p.2), by simp [f], ⟨hx, by linarith⟩, ⟨h3, hy⟩⟩
      · exact ⟨(p.1 + r, p.2 + r), by simp [f], ⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
    obtain ⟨q, hq, hzq⟩ := key
    exact mem_iUnion₂.mpr ⟨q, Finset.mem_biUnion.mpr ⟨p, hp, hq⟩, hzq⟩
  · refine Finset.card_biUnion_le.trans ?_
    calc ∑ p ∈ t, (f p).card ≤ ∑ _p ∈ t, 4 := Finset.sum_le_sum fun p _ => Finset.card_le_four
      _ = 4 * t.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * coverNum E (2 * r) := Nat.mul_le_mul_left _ htc

/-! ### From covering bounds to box dimensions -/

lemma tendsto_div_neg_log (c : ℝ) : Tendsto (fun r : ℝ => c / -log r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)

lemma log_le_of_bound {N C t r : ℝ} (hN : 0 ≤ N) (hC : 1 ≤ C) (ht : 0 ≤ t) (hr : 0 < r)
    (hr1 : r < 1) (h : N ≤ C * r ^ (-t)) : log N ≤ log C + t * -log r := by
  have hl : 0 ≤ -log r := (neg_pos.mpr (log_neg hr hr1)).le
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0, log_zero]; exact add_nonneg (log_nonneg hC) (mul_nonneg ht hl)
  · calc log N ≤ log (C * r ^ (-t)) := log_le_log h0 h
      _ = log C + t * -log r := by
        rw [log_mul (by linarith) (rpow_pos_of_pos hr _).ne', log_rpow hr]; ring

/-- A power bound on covering numbers bounds the upper box dimension. -/
lemma ubox_le_of_bound {E : Set Plane} {C t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), (coverNum E r : ℝ) ≤ C * r ^ (-t)) : ubox E ≤ ENNReal.ofReal t := by
  set C' := max C 1
  have hg : Tendsto (fun r : ℝ => t + log C' / -log r) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_div_neg_log (log C')).const_add t
  have ht' := (ENNReal.continuous_ofReal.tendsto t).comp hg
  rw [← ht'.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_Ioo] with r hr hr1
  refine ENNReal.ofReal_le_ofReal ?_
  have hl : 0 < -log r := neg_pos.mpr (log_neg hr1.1 hr1.2)
  rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  have := log_le_of_bound (Nat.cast_nonneg _) (le_max_right C 1) ht hr1.1 hr1.2
    (hr.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (rpow_nonneg hr1.1.le _)))
  linarith

/-- A lower power bound on covering numbers bounds the lower box dimension from below. -/
lemma le_lbox_of_bound {E : Set Plane} {c t : ℝ} (hc : 0 < c)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), c * r ^ (-t) ≤ (coverNum E r : ℝ)) : ENNReal.ofReal t ≤ lbox E := by
  have hg : Tendsto (fun r : ℝ => t + log c / -log r) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_div_neg_log (log c)).const_add t
  have ht' := (ENNReal.continuous_ofReal.tendsto t).comp hg
  rw [← ht'.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h, eventually_Ioo] with r hr hr1
  refine ENNReal.ofReal_le_ofReal ?_
  have hl : 0 < -log r := neg_pos.mpr (log_neg hr1.1 hr1.2)
  rw [le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  have hp : 0 < c * r ^ (-t) := mul_pos hc (rpow_pos_of_pos hr1.1 _)
  have := log_le_log hp hr
  rw [log_mul hc.ne' (rpow_pos_of_pos hr1.1 _).ne', log_rpow hr1.1] at this
  linarith

lemma le_lbox_of_forall {E : Set Plane} {t : ℝ}
    (h : ∀ ε > 0, ∃ c > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), c * r ^ (-(t - ε)) ≤ (coverNum E r : ℝ)) :
    ENNReal.ofReal t ≤ lbox E := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨c, hc, hb⟩ := h ε hε
  calc ENNReal.ofReal t = ENNReal.ofReal ((t - ε) + ε) := by ring_nf
    _ ≤ ENNReal.ofReal (t - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ lbox E + ε := by rw [ENNReal.ofReal_coe_nnreal]; gcongr; exact le_lbox_of_bound hc hb

/-- A power bound along a sequence of scales bounds the lower box dimension. -/
lemma lbox_le_of_frequently {E : Set Plane} {C t : ℝ} (ht : 0 ≤ t)
    (h : ∃ᶠ r in 𝓝[>] (0:ℝ), (coverNum E r : ℝ) ≤ C * r ^ (-t)) : lbox E ≤ ENNReal.ofReal t := by
  set C' := max C 1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), log C' / -log r ≤ ε :=
    (tendsto_div_neg_log (log C')).eventually (ge_mem_nhds (by exact_mod_cast hε))
  have hfr : ∃ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (log (coverNum E r) / -log r) ≤
      ENNReal.ofReal (t + ε) := by
    refine (h.and_eventually (hev.and eventually_Ioo)).mono fun r ⟨hr, hr2, hr1⟩ => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr1.1 hr1.2)
    rw [div_le_iff₀ hl]
    have := log_le_of_bound (Nat.cast_nonneg _) (le_max_right C 1) ht hr1.1 hr1.2
      (hr.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (rpow_nonneg hr1.1.le _)))
    rw [div_le_iff₀ hl] at hr2
    nlinarith
  refine (liminf_le_of_frequently_le' hfr).trans ?_
  rw [ENNReal.ofReal_add ht (by positivity), ENNReal.ofReal_coe_nnreal]

/-- A lower power bound along a sequence of scales bounds the upper box dimension. -/
lemma le_ubox_of_frequently {E : Set Plane} {c t : ℝ} (hc : 0 < c)
    (h : ∃ᶠ r in 𝓝[>] (0:ℝ), c * r ^ (-t) ≤ (coverNum E r : ℝ)) : ENNReal.ofReal t ≤ ubox E := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), -(ε:ℝ) ≤ log c / -log r :=
    (tendsto_div_neg_log (log c)).eventually (le_mem_nhds (by
      have : (0:ℝ) < ε := hε; linarith))
  have hfr : ∃ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (t - ε) ≤
      ENNReal.ofReal (log (coverNum E r) / -log r) := by
    refine (h.and_eventually (hev.and eventually_Ioo)).mono fun r ⟨hr, hr2, hr1⟩ => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr1.1 hr1.2)
    rw [le_div_iff₀ hl]
    have hp : 0 < c * r ^ (-t) := mul_pos hc (rpow_pos_of_pos hr1.1 _)
    have := log_le_log hp hr
    rw [log_mul hc.ne' (rpow_pos_of_pos hr1.1 _).ne', log_rpow hr1.1] at this
    rw [le_div_iff₀ hl] at hr2
    nlinarith
  calc ENNReal.ofReal t = ENNReal.ofReal ((t - ε) + ε) := by ring_nf
    _ ≤ ENNReal.ofReal (t - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ ubox E + ε := by
        rw [ENNReal.ofReal_coe_nnreal]; gcongr; exact le_limsup_of_frequently_le' hfr

/-- Below the upper box dimension the covering numbers are eventually bounded by a power. -/
lemma eventually_of_ubox_lt {E : Set Plane} {t : ℝ} (h : ubox E < ENNReal.ofReal t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (coverNum E r : ℝ) ≤ r ^ (-t) := by
  filter_upwards [eventually_lt_of_limsup_lt h, eventually_Ioo] with r hr hr1
  have hl : 0 < -log r := neg_pos.mpr (log_neg hr1.1 hr1.2)
  have h1 : log (coverNum E r) / -log r < t := by
    by_contra hc; push Not at hc
    exact (ENNReal.ofReal_le_ofReal hc).not_gt hr
  rw [div_lt_iff₀ hl] at h1
  rcases Nat.eq_zero_or_pos (coverNum E r) with h0 | h0
  · rw [h0, Nat.cast_zero]; exact (rpow_pos_of_pos hr1.1 _).le
  · have hN : (0:ℝ) < coverNum E r := by exact_mod_cast h0
    rw [← exp_log hN, ← exp_log (rpow_pos_of_pos hr1.1 (-t)), log_rpow hr1.1]
    exact exp_le_exp.mpr (by linarith)

/-- Upper box dimension of a union. -/
lemma ubox_union_le {A B : Set Plane} (hA : A ⊆ USq) (hB : B ⊆ USq) :
    ubox (A ∪ B) ≤ max (ubox A) (ubox B) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_top_or_lt_top c with rfl | hct
  · exact le_top
  have hc0 : 0 < c := lt_of_le_of_lt zero_le hc
  set t := c.toReal
  have hct' : c = ENNReal.ofReal t := (ENNReal.ofReal_toReal hct.ne).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  rw [hct'] at hc ⊢
  have hA' := eventually_of_ubox_lt ((le_max_left _ _).trans_lt hc)
  have hB' := eventually_of_ubox_lt ((le_max_right _ _).trans_lt hc)
  refine ubox_le_of_bound (C := 2) ht0 ?_
  filter_upwards [hA', hB', self_mem_nhdsWithin] with r h1 h2 hr
  have := coverNum_union_usq hA hB (r := r) hr
  calc (coverNum (A ∪ B) r : ℝ) ≤ coverNum A r + coverNum B r := by exact_mod_cast this
    _ ≤ 2 * r ^ (-t) := by linarith

/-- **Hausdorff dimension is at most the lower box dimension.** -/
theorem dimH_le_lbox {E : Set Plane} (hE : E ⊆ USq) : dimH E ≤ lbox E := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_top_or_lt_top c with rfl | hct
  · exact le_top
  set t := c.toReal
  have hct' : c = ENNReal.ofReal t := (ENNReal.ofReal_toReal hct.ne).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  rw [hct'] at hc ⊢
  have hfr : ∃ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 1 ∧ (coverNum E r : ℝ) ≤ r ^ (-t) := by
    refine ((frequently_lt_of_liminf_lt (h := hc)).and_eventually eventually_Ioo).mono ?_
    rintro r ⟨hr, hr1⟩
    refine ⟨hr1, ?_⟩
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr1.1 hr1.2)
    have h1 : log (coverNum E r) / -log r < t := by
      by_contra hc; push Not at hc
      exact (ENNReal.ofReal_le_ofReal hc).not_gt hr
    rw [div_lt_iff₀ hl] at h1
    rcases Nat.eq_zero_or_pos (coverNum E r) with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (rpow_pos_of_pos hr1.1 _).le
    · have hN : (0:ℝ) < coverNum E r := by exact_mod_cast h0
      rw [← exp_log hN, ← exp_log (rpow_pos_of_pos hr1.1 (-t)), log_rpow hr1.1]
      exact exp_le_exp.mpr (by linarith)
  obtain ⟨rs, hrs, hrsp⟩ := exists_seq_forall_of_frequently hfr
  have hcov : ∀ n, ∃ T : Finset Plane, (T.card : ℝ) ≤ rs n ^ (-t) ∧
      E ⊆ ⋃ p ∈ T, square p.1 p.2 (rs n) := by
    intro n
    obtain ⟨t0, ht0⟩ := usq_cov hE (hrsp n).1.1
    obtain ⟨T, hTc, hT⟩ := exists_cover_of_coverNum t0 ht0
    exact ⟨T, (Nat.cast_le.mpr hTc).trans (hrsp n).2, hT⟩
  choose T hT1 hT2 using hcov
  have hr0 : Tendsto (fun n => ENNReal.ofReal (rs n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_nhds_of_tendsto_nhdsWithin hrs)
    rwa [ENNReal.ofReal_zero] at this
  have key := Measure.hausdorffMeasure_le_liminf_sum (ι := fun n => (T n : Set Plane)) t E
    (fun n => ENNReal.ofReal (rs n)) hr0 (fun n p => square p.1.1 p.1.2 (rs n))
    (Eventually.of_forall fun n p => square_diam _ _ _)
    (Eventually.of_forall fun n z hz => by
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hT2 n hz)
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hzp⟩)
  have hsum : ∀ n, ∑ p : (T n : Set Plane), Metric.ediam (square p.1.1 p.1.2 (rs n)) ^ t ≤ 1 := by
    intro n
    have hr := (hrsp n).1
    calc ∑ p : (T n : Set Plane), Metric.ediam (square p.1.1 p.1.2 (rs n)) ^ t
        ≤ ∑ _p : (T n : Set Plane), ENNReal.ofReal (rs n) ^ t :=
          Finset.sum_le_sum fun p _ => ENNReal.rpow_le_rpow (square_diam _ _ _) ht0
      _ = ENNReal.ofReal ((T n).card * rs n ^ t) := by
          rw [Finset.sum_const, Finset.card_univ, ENNReal.ofReal_rpow_of_nonneg hr.1.le ht0,
            nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          simp
      _ ≤ ENNReal.ofReal 1 := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((T n).card : ℝ) * rs n ^ t ≤ rs n ^ (-t) * rs n ^ t :=
                mul_le_mul_of_nonneg_right (hT1 n) (rpow_nonneg hr.1.le _)
            _ = 1 := by rw [← rpow_add hr.1]; simp
      _ = 1 := ENNReal.ofReal_one
  have hle : μH[t] E ≤ 1 :=
    key.trans (liminf_le_of_frequently_le' (Eventually.of_forall hsum).frequently)
  have hfin : μH[(t.toNNReal : ℝ)] E ≠ ⊤ := by
    rw [Real.coe_toNNReal _ ht0]; exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  exact dimH_le_of_hausdorffMeasure_ne_top hfin

/-- Box dimensions of subsets of the graph. -/
lemma ubox_le_graph {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {E : Set Plane} (hE : E ⊆ graph a) :
    ubox E ≤ ENNReal.ofReal (fullBox a) :=
  (ubox_graph ha ha1) ▸ ubox_mono hE (graph_sub_usq ha ha1)

end
end Okamoto
