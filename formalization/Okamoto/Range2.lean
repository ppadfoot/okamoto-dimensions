import Okamoto.Range1
import Mathlib.MeasureTheory.Measure.Support
/-!
# Theorem 18, measures: Hausdorff dimension of sets of positive and of full mass

For an exact dimensional finite measure `μ` of dimension `d`:
* every closed set carrying a nonzero measure `ν ≤ μ` has Hausdorff dimension `≥ d`;
* some measurable set of full `μ`-mass has Hausdorff dimension `≤ d`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Points where the balls of radius `2^{-k}`, `k ≥ m`, have mass at most `2^{-kt}`. -/
def lightSet (μ : Measure X) (t : ℝ) (m : ℕ) : Set X :=
  {z | ∀ k, m ≤ k → μ (closedBall z ((1/2)^k)) ≤ ENNReal.ofReal (((1/2:ℝ)^k)^t)}

/-- Points where the balls of radius `2^{-k}`, `k ≥ m`, have mass at least `2^{-kt}`. -/
def heavySet (μ : Measure X) (t : ℝ) (m : ℕ) : Set X :=
  {z | ∀ k, m ≤ k → ENNReal.ofReal (((1/2:ℝ)^k)^t) ≤ μ (closedBall z ((1/2)^k))}

lemma measurableSet_lightSet (μ : Measure X) [IsFiniteMeasure μ] (t : ℝ) (m : ℕ) :
    MeasurableSet (lightSet μ t m) := by
  have : lightSet μ t m = ⋂ k, ⋂ (_ : m ≤ k),
      {z | μ (closedBall z ((1/2)^k)) ≤ ENNReal.ofReal (((1/2:ℝ)^k)^t)} := by
    ext z; simp [lightSet]
  rw [this]
  exact .iInter fun k => .iInter fun _ =>
    measurableSet_le (Info.measurable_measure_closedBall μ _) measurable_const

lemma measurableSet_heavySet (μ : Measure X) [IsFiniteMeasure μ] (t : ℝ) (m : ℕ) :
    MeasurableSet (heavySet μ t m) := by
  have : heavySet μ t m = ⋂ k, ⋂ (_ : m ≤ k),
      {z | ENNReal.ofReal (((1/2:ℝ)^k)^t) ≤ μ (closedBall z ((1/2)^k))} := by
    ext z; simp [heavySet]
  rw [this]
  exact .iInter fun k => .iInter fun _ =>
    measurableSet_le measurable_const (Info.measurable_measure_closedBall μ _)

/-- Ball bound at all small radii for a light point. -/
lemma ball_le_of_light {μ : Measure X} {t : ℝ} (ht : 0 < t) {m : ℕ} {z : X}
    (hz : z ∈ lightSet μ t m) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1/2)^m) :
    μ (closedBall z r) ≤ ENNReal.ofReal ((2 * r)^t) := by
  rcases hr0.eq_or_lt with h0 | hpos
  · -- radius zero: the mass of the point is zero
    subst h0
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (((1/2:ℝ)^k)^t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((1/2:ℝ)^k)^t) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num)).rpow_const (p := t) (Or.inr ht.le)
        rwa [zero_rpow ht.ne'] at this
      simpa using ENNReal.tendsto_ofReal h1
    have : μ (closedBall z 0) ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      exact (measure_mono (closedBall_subset_closedBall (by positivity))).trans (hz k hk)
    exact (nonpos_iff_eq_zero.mp this).le.trans zero_le
  · have h1r : 1 ≤ 1 / r := by
      rw [le_div_iff₀ hpos, one_mul]
      exact hr.trans (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1r (by norm_num : (1:ℝ) < 2)
    have hrn : r ≤ (1/2)^n := by
      rw [one_div_pow, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hpos] at hn1; linarith
    have hrn2 : (1/2:ℝ)^n < 2 * r := by
      rw [div_lt_iff₀ hpos] at hn2
      rw [one_div_pow, div_lt_iff₀ (by positivity)]
      rw [pow_succ] at hn2; linarith
    have hmn : m ≤ n := by
      by_contra hlt; push_neg at hlt
      have h1 : (2:ℝ)^m ≤ 1 / r := by
        rw [le_div_iff₀ hpos]; rw [one_div_pow, le_div_iff₀ (by positivity)] at hr; linarith
      have h2 : (2:ℝ)^(n+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    calc μ (closedBall z r) ≤ μ (closedBall z ((1/2)^n)) := measure_mono (closedBall_subset_closedBall hrn)
      _ ≤ ENNReal.ofReal (((1/2:ℝ)^n)^t) := hz n hmn
      _ ≤ ENNReal.ofReal ((2 * r)^t) :=
          ENNReal.ofReal_le_ofReal (rpow_le_rpow (by positivity) hrn2.le ht.le)

/-- Exactness gives light points almost everywhere. -/
lemma ae_light {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ} (h : ExactDim μ d) {t : ℝ}
    (htd : t < d) : ∀ᵐ z ∂μ, ∃ m, z ∈ lightSet μ t m := by
  filter_upwards [h] with z hz
  have hr : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun k => mem_Ioi.mpr (by positivity)⟩
  have hk := (hz.comp hr).eventually (lt_mem_nhds htd)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hk.and (eventually_ge_atTop 1))
  refine ⟨m, fun k hk' => ?_⟩
  obtain ⟨h1, h2⟩ := hm k hk'
  simp only [Function.comp] at h1
  have hlog : log ((1/2:ℝ)^k) < 0 := log_neg (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  rw [lt_div_iff_of_neg hlog] at h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (measureReal_nonneg (μ := μ) (s := closedBall z ((1/2)^k))).eq_or_lt with h0 | hp
  · rw [Measure.real] at h0; rw [← h0]; positivity
  · have : log (μ.real (closedBall z ((1/2)^k))) ≤ log (((1/2:ℝ)^k)^t) := by
      rw [log_rpow (by positivity)]; linarith
    exact (log_le_log_iff hp (by positivity)).mp this

/-- **Positive mass forces dimension.** -/
theorem dimH_ge_of_exact {μ ν : Measure X} [IsFiniteMeasure μ] (hνμ : ν ≤ μ) (hν0 : ν ≠ 0)
    {F : Set X} (hF : IsClosed F) (hνF : ν Fᶜ = 0) {d : ℝ} (h : ExactDim μ d) :
    ENNReal.ofReal d ≤ dimH F := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
  rcases (zero_le : (0:ℝ≥0) ≤ t).eq_or_lt with h0 | htpos
  · rw [← h0]; simp
  have htd : (t:ℝ) < d := by
    rw [← ENNReal.ofReal_coe_nnreal] at ht
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2).mp ht
  have htpos' : (0:ℝ) < t := htpos
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le hνμ
  have hae := hac.ae_le (ae_light h htd)
  -- a light set of positive mass inside F
  obtain ⟨m, hm⟩ : ∃ m, ν (lightSet μ t m ∩ F) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h1 : ν (⋃ m, lightSet μ t m ∩ F) = 0 := measure_iUnion_null hall
    have h2 : ν (⋃ m, lightSet μ t m)ᶜ = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hae)
      simp only [mem_compl_iff, mem_iUnion, not_exists] at hz
      simpa using hz
    have h3 : ν univ = 0 := by
      refine measure_mono_null (fun z _ => ?_) (measure_union_null (measure_union_null h1 h2) hνF)
      by_cases hz : z ∈ ⋃ m, lightSet μ t m
      · by_cases hzF : z ∈ F
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hz
          exact Or.inl (Or.inl (mem_iUnion.mpr ⟨m, hm, hzF⟩))
        · exact Or.inr hzF
      · exact Or.inl (Or.inr hz)
    exact hν0 (Measure.measure_univ_eq_zero.mp h3)
  set T := lightSet μ t m ∩ F
  have hT : MeasurableSet T := (measurableSet_lightSet μ t m).inter hF.measurableSet
  set ν' := ν.restrict T
  -- mass distribution
  have hle : ν' ≤ Measure.mkMetric (fun r : ℝ≥0∞ => (2:ℝ≥0∞) ^ (t:ℝ) * r ^ (t:ℝ)) := by
    refine Measure.le_mkMetric _ ν' (ENNReal.ofReal ((1/2)^m)) (by positivity) fun s hs => ?_
    rw [Measure.restrict_apply' hT]
    by_cases hsT : (s ∩ T).Nonempty
    · obtain ⟨z, hzs, hzT⟩ := hsT
      have hst : EMetric.diam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
      have hbd : Bornology.IsBounded s := isBounded_iff_ediam_ne_top.mpr hst
      set δ := diam s
      have hδ0 : 0 ≤ δ := diam_nonneg
      have hδ : δ ≤ (1/2)^m := ENNReal.toReal_le_of_le_ofReal (by positivity) hs
      have hsub : s ∩ T ⊆ closedBall z δ := fun y hy => mem_closedBall.mpr (dist_le_diam_of_mem hbd hy.1 hzs)
      have hed : EMetric.diam s = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hst).symm
      calc ν (s ∩ T) ≤ ν (closedBall z δ) := measure_mono hsub
        _ ≤ μ (closedBall z δ) := hνμ _
        _ ≤ ENNReal.ofReal ((2 * δ)^(t:ℝ)) := ball_le_of_light htpos' hzT.1 hδ0 hδ
        _ = (2:ℝ≥0∞) ^ (t:ℝ) * EMetric.diam s ^ (t:ℝ) := by
            rw [hed, mul_rpow (by norm_num) hδ0, ENNReal.ofReal_mul (by positivity)]
            congr 1
            · have := ENNReal.ofReal_rpow_of_nonneg (x := 2) (p := (t:ℝ)) (by norm_num) t.2
              simp only [ENNReal.ofReal_ofNat] at this
              exact this.symm
            · exact (ENNReal.ofReal_rpow_of_nonneg hδ0 t.2).symm
    · rw [not_nonempty_iff_eq_empty.mp hsT, measure_empty]; exact zero_le
  have hsmul : (Measure.mkMetric (fun r : ℝ≥0∞ => (2:ℝ≥0∞) ^ (t:ℝ) * r ^ (t:ℝ)) : Measure X) ≤
      (2:ℝ≥0∞) ^ (t:ℝ) • μH[t] := by
    refine Measure.mkMetric_mono_smul (ENNReal.rpow_ne_top_of_nonneg t.2 (by norm_num))
      (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne' (Eventually.of_forall fun r => le_rfl)
  have hTpos : μH[t] T ≠ 0 := by
    intro hz
    have h1 : ν' T ≤ ((2:ℝ≥0∞) ^ (t:ℝ) • μH[t]) T := (hle.trans hsmul) T
    rw [Measure.smul_apply, hz, smul_zero] at h1
    rw [Measure.restrict_apply hT, inter_self] at h1
    exact hm (nonpos_iff_eq_zero.mp h1)
  exact (le_dimH_of_hausdorffMeasure_ne_zero hTpos).trans (dimH_mono inter_subset_right)

/-- Almost every point is in the support: all balls have positive mass. -/
lemma ae_ball_pos (μ : Measure X) : ∀ᵐ z ∂μ, ∀ r : ℝ, 0 < r → 0 < μ (closedBall z r) := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz r hr
  exact (Measure.mem_support_iff_forall z).mp hz _ (closedBall_mem_nhds z hr)

/-- Exactness gives heavy points almost everywhere. -/
lemma ae_heavy {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ} (h : ExactDim μ d) {t : ℝ}
    (htd : d < t) : ∀ᵐ z ∂μ, ∃ m, z ∈ heavySet μ t m := by
  filter_upwards [h, ae_ball_pos μ] with z hz hpos
  have hr : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun k => mem_Ioi.mpr (by positivity)⟩
  have hk := (hz.comp hr).eventually (gt_mem_nhds htd)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hk.and (eventually_ge_atTop 1))
  refine ⟨m, fun k hk' => ?_⟩
  obtain ⟨h1, h2⟩ := hm k hk'
  simp only [Function.comp] at h1
  have hlog : log ((1/2:ℝ)^k) < 0 :=
    log_neg (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  rw [div_lt_iff_of_neg hlog] at h1
  have hp : 0 < μ.real (closedBall z ((1/2)^k)) :=
    ENNReal.toReal_pos (hpos _ (by positivity)).ne' (measure_ne_top μ _)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (closedBall z ((1/2)^k)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have : log (((1/2:ℝ)^k)^t) ≤ log (μ.real (closedBall z ((1/2)^k))) := by
    rw [log_rpow (by positivity)]; linarith
  exact (log_le_log_iff (by positivity) hp).mp this

/-- A separated subset of maximal cardinality: its `r`-balls cover. -/
lemma exists_max_separated (μ : Measure X) [IsFiniteMeasure μ] {S : Set X} {r : ℝ} (hr : 0 ≤ r)
    {c : ℝ} (hc : 0 < c) (hS : ∀ z ∈ S, ENNReal.ofReal c ≤ μ (closedBall z (r/2))) :
    ∃ F : Finset X, ↑F ⊆ S ∧ (F.card : ℝ) * c ≤ μ.real univ ∧
      ∀ z ∈ S, ∃ x ∈ F, dist z x ≤ r := by
  classical
  have hbound : ∀ F : Finset X, ↑F ⊆ S → (F : Set X).Pairwise (fun x y => r < dist x y) →
      (F.card : ℝ) * c ≤ μ.real univ := by
    intro F hFS hsep
    have hdisj : (F : Set X).PairwiseDisjoint (fun x => closedBall x (r/2)) := by
      intro x hx y hy hxy
      exact closedBall_disjoint_closedBall (by have := hsep hx hy hxy; linarith)
    have h1 : ((F.card : ℝ≥0∞)) * ENNReal.ofReal c ≤ μ univ :=
      calc (F.card : ℝ≥0∞) * ENNReal.ofReal c = ∑ x ∈ F, ENNReal.ofReal c := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ F, μ (closedBall x (r/2)) := Finset.sum_le_sum fun x hx => hS x (hFS hx)
        _ = μ (⋃ x ∈ F, closedBall x (r/2)) :=
            (measure_biUnion_finset hdisj fun x _ => measurableSet_closedBall).symm
        _ ≤ μ univ := measure_mono (subset_univ _)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_toReal (measure_ne_top μ univ)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  set K : ℕ := ⌊μ.real univ / c⌋₊
  set P : ℕ → Prop := fun n => ∃ F : Finset X, ↑F ⊆ S ∧
    (F : Set X).Pairwise (fun x y => r < dist x y) ∧ F.card = n
  have hle : ∀ n, P n → n ≤ K := by
    rintro n ⟨F, hFS, hsep, rfl⟩
    exact Nat.le_floor ((le_div_iff₀ hc).mpr (hbound F hFS hsep))
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨F, hFS, hsep, hcard⟩ := Nat.findGreatest_spec (P := P) (zero_le) hP0
  refine ⟨F, hFS, hbound F hFS hsep, fun z hz => ?_⟩
  by_contra hfar
  push_neg at hfar
  have hzF : z ∉ F := fun h => by have := hfar z h; rw [dist_self] at this; linarith
  have hP1 : P (F.card + 1) := by
    refine ⟨insert z F, ?_, ?_, Finset.card_insert_of_notMem hzF⟩
    · rw [Finset.coe_insert]; exact insert_subset hz hFS
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hsep, fun b hb _ => ⟨hfar b hb, by rw [dist_comm]; exact hfar b hb⟩⟩
  have hgt : Nat.findGreatest P K < F.card + 1 := lt_of_eq_of_lt hcard.symm (Nat.lt_succ_self _)
  exact Nat.findGreatest_is_greatest hgt (hle _ hP1) hP1

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma ediam_closedBall_le' (x : X) {ρ : ℝ} : EMetric.diam (closedBall x ρ) ≤ ENNReal.ofReal (2 * ρ) := by
  refine EMetric.diam_le fun y hy z hz => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have := dist_triangle_right y z x
  rw [mem_closedBall] at hy hz; linarith

/-- Heavy sets are small in dimension. -/
theorem hausdorff_heavy_zero (μ : Measure X) [IsFiniteMeasure μ] {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t < t') (m : ℕ) : μH[t'] (heavySet μ t m) = 0 := by
  classical
  set ρ : ℕ → ℝ := fun n => (1/2:ℝ)^(n + m)
  have hρ : ∀ n, 0 < ρ n := fun n => by positivity
  set c : ℕ → ℝ := fun n => ((1/2:ℝ)^(n + m + 1))^t
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hS : ∀ n, ∀ z ∈ heavySet μ t m, ENNReal.ofReal (c n) ≤ μ (closedBall z (ρ n / 2)) := by
    intro n z hz
    have := hz (n + m + 1) (by omega)
    have e : (1/2:ℝ)^(n + m + 1) = ρ n / 2 := by simp only [ρ]; rw [pow_succ]; ring
    rw [e] at this; simp only [c]; rw [e]; exact this
  choose F hFS hFcard hFcov using fun n =>
    exists_max_separated μ (S := heavySet μ t m) (hρ n).le (hc n) (hS n)
  set M := μ.real univ
  have hM : 0 ≤ M := measureReal_nonneg
  set b : ℕ → ℝ := fun n => M * 2 ^ t * 2 ^ t' * (ρ n) ^ (t' - t)
  have hcard : ∀ n, ((F n).card : ℝ) * (2 * ρ n) ^ t' ≤ b n := by
    intro n
    have h1 : ((F n).card : ℝ) ≤ M / c n := (le_div_iff₀ (hc n)).mpr (hFcard n)
    have hcn : c n = (ρ n) ^ t / 2 ^ t := by
      simp only [c, ρ]
      rw [pow_succ, mul_rpow (by positivity) (by norm_num), div_rpow zero_le_one zero_le_two, one_rpow,
        mul_one_div]
    calc ((F n).card : ℝ) * (2 * ρ n) ^ t' ≤ M / c n * (2 * ρ n) ^ t' :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = b n := by
          simp only [b]
          rw [hcn, mul_rpow (by norm_num) (hρ n).le, rpow_sub (hρ n)]
          field_simp
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto ρ atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
        (tendsto_add_atTop_nat m)
    have h2 := h1.rpow_const (p := t' - t) (Or.inr (by linarith))
    rw [zero_rpow (by linarith)] at h2
    simpa using h2.const_mul (M * 2 ^ t * 2 ^ t')
  have key := Measure.hausdorffMeasure_le_liminf_sum (X := X) t' (heavySet μ t m) (l := atTop)
    (fun n => ENNReal.ofReal (2 * ρ n))
    (by have h := ENNReal.tendsto_ofReal ((h1' ρ hρ m).const_mul 2)
        rw [mul_zero, ENNReal.ofReal_zero] at h; exact h)
    (fun n (i : F n) => closedBall (i : X) (ρ n))
    (Eventually.of_forall fun n i => ediam_closedBall_le' _)
    (Eventually.of_forall fun n z hz => by
      obtain ⟨x, hx, hzx⟩ := hFcov n z hz
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_closedBall.mpr hzx⟩)
  refine le_antisymm (key.trans ?_) zero_le
  have hsum : ∀ n, ∑ i : F n, EMetric.diam (closedBall (i : X) (ρ n)) ^ t' ≤ ENNReal.ofReal (b n) := by
    intro n
    calc ∑ i : F n, EMetric.diam (closedBall (i : X) (ρ n)) ^ t'
        ≤ ∑ _i : F n, ENNReal.ofReal (2 * ρ n) ^ t' :=
          Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (ediam_closedBall_le' _) (by linarith)
      _ = ENNReal.ofReal (((F n).card : ℝ) * (2 * ρ n) ^ t') := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ENNReal.ofReal_rpow_of_nonneg (by linarith [hρ n]) (by linarith),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (b n) := ENNReal.ofReal_le_ofReal (hcard n)
  calc liminf (fun n => ∑ i : F n, EMetric.diam (closedBall (i : X) (ρ n)) ^ t') atTop
      ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop := liminf_le_liminf (Eventually.of_forall hsum)
    _ = 0 := by
        have := ENNReal.tendsto_ofReal hb
        rw [ENNReal.ofReal_zero] at this
        exact this.liminf_eq
where
  h1' (ρ : ℕ → ℝ) (_ : ∀ n, 0 < ρ n) (m : ℕ) : Tendsto (fun n : ℕ => (1/2:ℝ)^(n + m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
      (tendsto_add_atTop_nat m)

lemma dimH_heavy_le (μ : Measure X) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) {t' : ℝ} (htt : t < t')
    (m : ℕ) : dimH (heavySet μ t m) ≤ ENNReal.ofReal t' := by
  have h := hausdorff_heavy_zero μ ht htt m
  have ht' : 0 ≤ t' := by linarith
  have : ((Real.toNNReal t' : ℝ≥0) : ℝ) = t' := Real.coe_toNNReal _ ht'
  rw [← this] at h
  exact dimH_le_of_hausdorffMeasure_ne_top (by rw [h]; exact ENNReal.zero_ne_top)

/-- **A full-mass set of small dimension.** -/
theorem exists_full_dimH_le {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ} (hd : 0 ≤ d)
    (h : ExactDim μ d) : ∃ S, MeasurableSet S ∧ μ Sᶜ = 0 ∧ dimH S ≤ ENNReal.ofReal d := by
  set S := ⋂ j : ℕ, ⋃ m : ℕ, heavySet μ (d + 1/(j+1)) m
  refine ⟨S, .iInter fun j => .iUnion fun m => measurableSet_heavySet μ _ m, ?_, ?_⟩
  · have hj : ∀ j : ℕ, ∀ᵐ z ∂μ, ∃ m, z ∈ heavySet μ (d + 1/(j+1)) m := fun j =>
      ae_heavy h (by have : (0:ℝ) < 1/(j+1) := (by positivity); linarith)
    have hall := ae_iff.mp (ae_all_iff.mpr hj)
    refine measure_mono_null (fun z hz => ?_) hall
    simp only [S, mem_compl_iff, mem_iInter, mem_iUnion, not_forall] at hz
    simpa using hz
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨j, hj⟩ := exists_nat_gt (2 / (ε:ℝ))
    have hε' : (0:ℝ) < ε := hε
    have hj2 : 2 / ((j:ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε'] at hj; nlinarith
    calc dimH S ≤ dimH (⋃ m, heavySet μ (d + 1/(j+1)) m) := dimH_mono (iInter_subset _ j)
      _ = ⨆ m, dimH (heavySet μ (d + 1/(j+1)) m) := dimH_iUnion _
      _ ≤ ENNReal.ofReal (d + 2/(j+1)) := iSup_le fun m =>
          dimH_heavy_le μ (by positivity) (by
            have : (1:ℝ)/(j+1) < 2/(j+1) := div_lt_div_of_pos_right (by norm_num) (by positivity)
            linarith) m
      _ ≤ ENNReal.ofReal d + ε := by
          rw [ENNReal.ofReal_add hd (by positivity)]
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hj2.le

end
end Okamoto
