import Okamoto.Meas7
/-!
# Exact dimension from a geometric sequence of radii

Monotonicity of ball masses passes a limit along the radii `e^{-nc}` to all radii.
The set of centres where the sequential limit holds is measurable, so a statement
at almost every sampled point gives one at almost every point of the image measure.
As a first consequence, the stationary measure `ν` of an affine system is exact
dimensional with dimension `I_*/Y` (the case `b = 0` of the tail limit).
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal

/-- **Sandwich.** Monotone ball masses in `(0,1]` with a limit along `e^{-nc}`. -/
lemma sandwich_exact {g : ℝ → ℝ} (hmono : ∀ r s, 0 < r → r ≤ s → g r ≤ g s)
    (hpos : ∀ r, 0 < r → 0 < g r) (hle : ∀ r, 0 < r → g r ≤ 1) {c d : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => -log (g (exp (-(n * c)))) / n) atTop (𝓝 (c * d))) :
    Tendsto (fun r => log (g r) / log r) (𝓝[>] 0) (𝓝 d) := by
  set A : ℕ → ℝ := fun n => -log (g (exp (-(n * c))))
  have hA0 : ∀ n, 0 ≤ A n := fun n => by
    simp only [A]; rw [neg_nonneg]
    exact log_nonpos (hpos _ (exp_pos _)).le (hle _ (exp_pos _))
  set L : ℕ → ℝ := fun n => A n / ((n + 1) * c)
  set U : ℕ → ℝ := fun n => A (n + 1) / (n * c)
  have hL : Tendsto L atTop (𝓝 d) := by
    have h1 : Tendsto (fun n : ℕ => (A n / n) * (((n:ℝ) / (n + 1)) / c)) atTop
        (𝓝 ((c * d) * (1 / c))) := h.mul ((tendsto_natCast_div_add_atTop (1:ℝ)).div_const c)
    rw [show c * d * (1 / c) = d by field_simp] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [L]; field_simp
  have hU : Tendsto U atTop (𝓝 d) := by
    have h0 : Tendsto (fun n : ℕ => A (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (c * d)) :=
      h.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => (1 + 1 / (n:ℝ)) / c) atTop (𝓝 ((1 + 0) / c)) :=
      (tendsto_one_div_atTop_nhds_zero_nat.const_add 1).div_const c
    have h1 := h0.mul h2
    rw [show c * d * ((1 + 0) / c) = d by rw [add_zero]; field_simp] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [U]; push_cast; field_simp
  set k : ℝ → ℕ := fun r => ⌊-log r / c⌋₊
  have hk : Tendsto k (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).atTop_div_const hc)
  have key : ∀ᶠ r in 𝓝[>] 0, L (k r) ≤ log (g r) / log r ∧ log (g r) / log r ≤ U (k r) := by
    have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    filter_upwards [h1, self_mem_nhdsWithin, hk.eventually (eventually_ge_atTop 1)] with r hr1 hr0 hkr
    have hr0' : (0:ℝ) < r := hr0
    set n := k r
    have hlr : 0 < -log r := by rw [neg_pos]; exact log_neg hr0' hr1
    have hfl1 : (n:ℝ) ≤ -log r / c := Nat.floor_le (div_nonneg hlr.le hc.le)
    have hfl2 : -log r / c < n + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hc] at hfl1
    rw [div_lt_iff₀ hc] at hfl2
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hkr
    have hra : r ≤ exp (-(n * c)) := by
      rw [← exp_log hr0']; exact exp_le_exp.mpr (by linarith)
    have hrb : exp (-((n + 1 : ℕ) * c)) ≤ r := by
      rw [← exp_log hr0']; refine exp_le_exp.mpr ?_; push_cast; linarith
    have hg1 : g (exp (-((n + 1 : ℕ) * c))) ≤ g r := hmono _ _ (exp_pos _) hrb
    have hg2 : g r ≤ g (exp (-(n * c))) := hmono _ _ hr0' hra
    have hgr := hpos r hr0'
    have e1 : -log (g (exp (-(n * c)))) ≤ -log (g r) :=
      neg_le_neg (log_le_log hgr hg2)
    have e2 : -log (g r) ≤ -log (g (exp (-((n + 1 : ℕ) * c)))) :=
      neg_le_neg (log_le_log (hpos _ (exp_pos _)) hg1)
    have hgl : 0 ≤ -log (g r) := by rw [neg_nonneg]; exact log_nonpos hgr.le (hle r hr0')
    rw [← neg_div_neg_eq]
    constructor
    · simp only [L]
      calc A n / ((n + 1) * c) ≤ A n / (-log r) :=
            div_le_div_of_nonneg_left (hA0 n) hlr (by linarith)
        _ ≤ -log (g r) / -log r := div_le_div_of_nonneg_right e1 hlr.le
    · simp only [U]
      calc -log (g r) / -log r ≤ A (n + 1) / (-log r) := div_le_div_of_nonneg_right e2 hlr.le
        _ ≤ A (n + 1) / (n * c) :=
            div_le_div_of_nonneg_left (hA0 _) (by positivity) hfl1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hL.comp hk) (hU.comp hk)
    (key.mono fun r h => h.1) (key.mono fun r h => h.2)

/-- Ball masses depend measurably on the centre. -/
lemma measurable_measure_closedBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable fun z => μ (closedBall z r) := by
  have hs : MeasurableSet {p : X × X | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have := measurable_measure_prodMk_left (ν := μ) hs
  convert this using 3 with z
  ext y; simp [mem_closedBall]

/-- Limits from two-sided bounds with errors `C/(m+1)`. -/
lemma tendsto_of_bounds {x : ℕ → ℝ} {L C : ℝ}
    (hup : ∀ m : ℕ, ∀ᶠ n in atTop, x n ≤ L + C / (m + 1))
    (hlo : ∀ m : ℕ, ∀ᶠ n in atTop, L - C / (m + 1) ≤ x n) : Tendsto x atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| / ε)
  have hCm : C / (m + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith [le_abs_self C]
  obtain ⟨N1, h1⟩ := eventually_atTop.mp (hup m)
  obtain ⟨N2, h2⟩ := eventually_atTop.mp (hlo m)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have a1 := h1 n (le_of_max_le_left hn)
  have a2 := h2 n (le_of_max_le_right hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A lower mass bound gives an upper bound on the exponent. -/
lemma exponent_le {t : ℝ≥0∞} (ht : t ≠ ⊤) {A : ℝ} {n : ℕ} (hn : 0 < n)
    (h : ENNReal.ofReal (exp (-(n * A))) ≤ t) : -log t.toReal / n ≤ A := by
  have h1 : exp (-(n * A)) ≤ t.toReal := (ENNReal.ofReal_le_iff_le_toReal ht).mp h
  have h2 : -(n * A) ≤ log t.toReal := by
    rw [← log_exp (-(n * A))]; exact log_le_log (exp_pos _) h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']; linarith

/-- An upper mass bound gives a lower bound on the exponent. -/
lemma exponent_ge {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ⊤) {A : ℝ} {n : ℕ} (hn : 0 < n)
    (h : t ≤ ENNReal.ofReal (exp (-(n * A)))) : A ≤ -log t.toReal / n := by
  have h1 : t.toReal ≤ exp (-(n * A)) := ENNReal.toReal_le_of_le_ofReal (exp_pos _).le h
  have h0 : 0 < t.toReal := ENNReal.toReal_pos ht0 ht
  have h2 : log t.toReal ≤ -(n * A) := by
    rw [← log_exp (-(n * A))]; exact log_le_log h0 h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']; linarith

/-- **From sampled points to the image measure.** -/
theorem exact_of_seq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {G : Ω → X} (hG : Measurable G) {c d : ℝ} (hc : 0 < c)
    (hpos : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < (P.map G) (closedBall (G ω) (exp (-(n * c)))))
    (h : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => -log ((P.map G).real (closedBall (G ω) (exp (-(n * c))))) / n)
      atTop (𝓝 (c * d))) :
    ∀ᵐ z ∂(P.map G),
      Tendsto (fun r => log ((P.map G).real (closedBall z r)) / log r) (𝓝[>] 0) (𝓝 d) := by
  set μ := P.map G
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hG.aemeasurable
  set E := (⋂ n : ℕ, {z | 0 < μ (closedBall z (exp (-(n * c))))}) ∩
    {z | Tendsto (fun n : ℕ => -log (μ.real (closedBall z (exp (-(n * c))))) / n) atTop (𝓝 (c * d))}
  have hE : MeasurableSet E := by
    refine (MeasurableSet.iInter fun n => measurableSet_lt measurable_const
      (measurable_measure_closedBall μ _)).inter ?_
    refine measurableSet_tendsto _ fun n => ?_
    exact (((measurable_measure_closedBall μ _).ennreal_toReal.log).neg).div_const _
  have hae : ∀ᵐ z ∂μ, z ∈ E :=
    (ae_map_iff hG.aemeasurable hE).mpr (by
      filter_upwards [hpos, h] with ω h1 h2 using ⟨mem_iInter.mpr h1, h2⟩)
  filter_upwards [hae] with z hz
  refine sandwich_exact (g := fun r => μ.real (closedBall z r)) ?_ ?_ ?_ hc hz.2
  · intro r s _ hrs
    exact measureReal_mono (closedBall_subset_closedBall hrs) (measure_ne_top _ _)
  · intro r hr
    obtain ⟨n, hn⟩ := exists_nat_ge (-log r / c)
    have hle : exp (-(n * c)) ≤ r := by
      rw [div_le_iff₀ hc] at hn
      rw [← exp_log hr]; exact exp_le_exp.mpr (by linarith)
    have h0 := (mem_iInter.mp hz.1 n).trans_le (measure_mono (closedBall_subset_closedBall hle))
    exact ENNReal.toReal_pos h0.ne' (measure_ne_top _ _)
  · intro r _
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
@[simp] lemma sh_zero (ω : ℕ → ι) : sh 0 ω = ω := by funext k; simp [sh]

/-- **The stationary measure is exact dimensional**, of dimension `I_*/Y`. -/
theorem nu_exact : ∀ᵐ x ∂S.nu,
    Tendsto (fun r => log (S.nu.real (closedBall x r)) / log r) (𝓝[>] 0)
      (𝓝 (S.Istar / S.chi)) := by
  have hb : ∀ n : ℕ, 0 < n → (((fun _ : ℕ => (0:ℕ)) n : ℕ) : ℝ) ≤ 0 * n := fun n _ => by simp
  have hU := ae_all_iff.mpr fun m : ℕ =>
    S.tail_upper (u := 1) one_pos hb (δ := 1 / (m + 1)) (by positivity)
  have hL := ae_all_iff.mpr fun m : ℕ =>
    S.tail_lower (u := 1) one_pos hb (δ := 1 / (m + 1)) (by positivity)
  have hpos : ∀ᵐ ω ∂S.seqM, ∀ n : ℕ,
      0 < (S.seqM.map S.Tout) (closedBall (S.Tout ω) (exp (-(n * 1)))) := by
    filter_upwards [hU] with ω hω n
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hω 0)
    have h1 := hN0 (max n N0) (le_max_right _ _)
    simp only [sh_zero] at h1
    refine lt_of_lt_of_le (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (exp_pos _)) h1) ?_
    refine measure_mono (closedBall_subset_closedBall (exp_le_exp.mpr ?_))
    have : (n:ℝ) ≤ (max n N0 : ℕ) := by exact_mod_cast le_max_left _ _
    linarith
  refine exact_of_seq S.seqM S.measurable_Tout one_pos hpos ?_
  filter_upwards [hU, hL, hpos] with ω hu hl hp
  rw [one_mul]
  refine tendsto_of_bounds (C := 1) (fun m => ?_) (fun m => ?_)
  · filter_upwards [hu m, eventually_ge_atTop 1] with n hn hn1
    simp only [sh_zero, one_mul] at hn
    exact exponent_le (measure_ne_top _ _) hn1 hn
  · filter_upwards [hl m, eventually_ge_atTop 1] with n hn hn1
    simp only [sh_zero, one_mul] at hn
    exact exponent_ge (hp n).ne' (measure_ne_top _ _) hn1 hn

end AffSys
end
end Okamoto.Info
