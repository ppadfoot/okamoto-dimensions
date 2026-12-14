import Okamoto.RateF

/-! # Growth of `𝓗_s(T)` (Section 3)

With `d = I_*/χ`, the function `Φ(s) = 𝓗_s(T) - d log(1/s)` satisfies
`Φ(s) ≤ Σ p_i Φ(s/r_i)`. A descent over finitely many scales gives the bound
`𝓗_s(T) - 𝓗_t(T) ≤ d log(t/s) + dD + log 2` for `s ≤ t`, and the matching lower
bound gives `𝓗_s(T)/log(1/s) → d`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset Filter
open scoped Topology

/-- Descent over scales: a subharmonic function bounded on `[t, t e^D]` is bounded on
`(0, t]`. -/
lemma subharmonic_bound {ι : Type*} [Fintype ι] (p r : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hr0 : ∀ i, 0 < r i) {Dmin D t B : ℝ} (hDmin : 0 < Dmin)
    (hlo : ∀ i, exp Dmin ≤ 1 / r i) (hhi : ∀ i, 1 / r i ≤ exp D) (ht : 0 < t)
    (Φ : ℝ → ℝ) (hΦ : ∀ s, 0 < s → s < t → Φ s ≤ ∑ i, p i * Φ (s / r i))
    (hB : ∀ s, t ≤ s → s ≤ t * exp D → Φ s ≤ B) :
    ∀ s, 0 < s → s ≤ t * exp D → Φ s ≤ B := by
  have key : ∀ k : ℕ, ∀ s, t * exp (-(k * Dmin)) ≤ s → s ≤ t * exp D → Φ s ≤ B := by
    intro k
    induction k with
    | zero => intro s hs1 hs2; simp at hs1; exact hB s hs1 hs2
    | succ k ih =>
      intro s hs1 hs2
      rcases le_or_gt t s with hts | hts
      · exact hB s hts hs2
      have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
      refine (hΦ s hs0 hts).trans ?_
      calc ∑ i, p i * Φ (s / r i) ≤ ∑ i, p i * B := by
            refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
            refine ih _ ?_ ?_
            · calc t * exp (-(k * Dmin)) = t * exp (-((k+1:ℕ) * Dmin)) * exp Dmin := by
                    rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
                _ ≤ s * (1 / r i) := mul_le_mul hs1 (hlo i) (exp_pos _).le hs0.le
                _ = s / r i := by ring
            · calc s / r i = s * (1 / r i) := by ring
                _ ≤ t * exp D := mul_le_mul hts.le (hhi i) (div_pos one_pos (hr0 i)).le ht.le
        _ = B := by rw [← sum_mul, hp1, one_mul]
  intro s hs hs2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t * exp (-(k * Dmin)) ≤ s := by
    have hlim : Tendsto (fun k : ℕ => t * exp (-(k * Dmin))) atTop (𝓝 0) := by
      have := (tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        hDmin)).inv_tendsto_atTop.const_mul t
      simp only [mul_zero] at this
      refine this.congr fun k => ?_
      simp only [Function.comp, Pi.inv_apply, exp_neg]
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hs)).exists
    exact ⟨k, hk.le⟩
  exact key k s hk hs2

/-- The superharmonic version. -/
lemma superharmonic_bound {ι : Type*} [Fintype ι] (p r : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hr0 : ∀ i, 0 < r i) {Dmin D t B : ℝ} (hDmin : 0 < Dmin)
    (hlo : ∀ i, exp Dmin ≤ 1 / r i) (hhi : ∀ i, 1 / r i ≤ exp D) (ht : 0 < t)
    (Φ : ℝ → ℝ) (hΦ : ∀ s, 0 < s → s < t → ∑ i, p i * Φ (s / r i) ≤ Φ s)
    (hB : ∀ s, t ≤ s → s ≤ t * exp D → B ≤ Φ s) :
    ∀ s, 0 < s → s ≤ t * exp D → B ≤ Φ s := by
  have := subharmonic_bound p r hp hp1 hr0 hDmin hlo hhi ht (fun s => -Φ s)
    (fun s hs hst => by
      have := hΦ s hs hst
      simp only [mul_neg, sum_neg_distrib]; linarith)
    (fun s h1 h2 => by have := hB s h1 h2; linarith) (B := -B)
  intro s hs hs2
  have := this s hs hs2
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

/-- A variable in `[0,1]` has at most `1/s + 2` labels at mesh `s`. -/
lemma gridEnt_le_mesh {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (h1 : ∑ ω, P ω = 1) {U : Ω → ℝ} (hU : ∀ ω, U ω ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 < s)
    (b : ℝ) : gridEnt P U s b ≤ log (1 / s + 2) := by
  refine (ent_le_log_card hP h1 (Finset.Icc ⌊b / s⌋ ⌊(1 + b) / s⌋) fun ω _ => ?_).trans ?_
  · simp only [Finset.mem_Icc]
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(hU ω).1]) hs.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(hU ω).2]) hs.le)⟩
  · apply log_le_log
    · have : (Finset.Icc ⌊b / s⌋ ⌊(1 + b) / s⌋).Nonempty := Finset.nonempty_Icc.mpr
        (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le))
      exact_mod_cast this.card_pos
    · rw [Int.card_Icc]
      have a1 : (⌊(1 + b) / s⌋ : ℝ) ≤ (1 + b) / s := Int.floor_le _
      have a2 : b / s < ⌊b / s⌋ + 1 := Int.lt_floor_add_one _
      have a3 : (1 + b) / s = 1 / s + b / s := by field_simp
      have hnn : (0:ℤ) ≤ ⌊(1 + b) / s⌋ + 1 - ⌊b / s⌋ := by
        have := Int.floor_mono (div_le_div_of_nonneg_right (by linarith : b ≤ 1 + b) hs.le); omega
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      push_cast; linarith

namespace AffSys

theorem HT_le_coarse {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : S.HT t ≤ S.HT s + log 2 :=
  le_of_tendsto_of_tendsto (S.tendsto_HT (hs.trans_le hst)) ((S.tendsto_HT hs).add_const _)
    (Eventually.of_forall fun m => avgEnt_le_coarse (iidP_nonneg S.p_nonneg m)
      (iidP_sum S.p_sum m) hs hst)

theorem HT_le_fine {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : S.HT s ≤ S.HT t + log (t / s + 2) :=
  le_of_tendsto_of_tendsto (S.tendsto_HT hs) ((S.tendsto_HT (hs.trans_le hst)).add_const _)
    (Eventually.of_forall fun m => avgEnt_le_fine (iidP_nonneg S.p_nonneg m)
      (iidP_sum S.p_sum m) hs hst)

theorem HT_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ S.HT s :=
  ge_of_tendsto (S.tendsto_HT hs) (Eventually.of_forall fun m => by
    unfold avgEnt
    exact div_nonneg (intervalIntegral.integral_nonneg hs.le fun b _ =>
      gridEnt_nonneg (iidP_nonneg S.p_nonneg m) (iidP_sum S.p_sum m) s b) hs.le)

theorem HT_le_mesh {s : ℝ} (hs : 0 < s) : S.HT s ≤ log (1 / s + 2) :=
  le_of_tendsto (S.tendsto_HT hs) (Eventually.of_forall fun m => by
    unfold avgEnt
    rw [div_le_iff₀ hs]
    calc ∫ b in (0:ℝ)..s, gridEnt (iidP S.p m) (S.Tvar m) s b ≤ ∫ b in (0:ℝ)..s, log (1 / s + 2) :=
          intervalIntegral.integral_mono_on hs.le (intervalIntegrable_gridEnt
            (iidP_nonneg S.p_nonneg m) (iidP_sum S.p_sum m) s 0 s) intervalIntegrable_const
            fun b _ => gridEnt_le_mesh (iidP_nonneg S.p_nonneg m) (iidP_sum S.p_sum m)
              (S.Tvar_mem m) hs b
      _ = log (1 / s + 2) * s := by rw [intervalIntegral.integral_const]; simp; ring)

/-- The one-step identity `𝓗_s(T) = f(s) + Σ p_i 𝓗_{s/r_i}(T)`. -/
lemma HT_step (s : ℝ) : S.HT s = S.frate s + ∑ i, S.p i * S.HT (s / |S.l i|) := by
  unfold frate; ring

/-- The mean negative log contraction. -/
def chi : ℝ := ∑ i, S.p i * log (1 / |S.l i|)

/-- Largest and smallest negative log contractions. -/
def Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => log (1 / |S.l i|)
def Dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => log (1 / |S.l i|)

lemma log_inv_l_pos (i : ι) : 0 < log (1 / |S.l i|) :=
  log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨S.abs_l_pos i, S.l_lt i⟩)

lemma Dmin_pos : 0 < S.Dmin := (Finset.lt_inf'_iff _).mpr fun i _ => S.log_inv_l_pos i

lemma Dmin_le (i : ι) : S.Dmin ≤ log (1 / |S.l i|) :=
  Finset.inf'_le (fun i => log (1 / |S.l i|)) (Finset.mem_univ i)

lemma le_Dmax (i : ι) : log (1 / |S.l i|) ≤ S.Dmax :=
  Finset.le_sup' (fun i => log (1 / |S.l i|)) (Finset.mem_univ i)

lemma exp_Dmin_le (i : ι) : exp S.Dmin ≤ 1 / |S.l i| := by
  rw [← exp_log (by have := S.abs_l_pos i; positivity : (0:ℝ) < 1 / |S.l i|)]
  exact exp_le_exp.mpr (S.Dmin_le i)

lemma le_exp_Dmax (i : ι) : 1 / |S.l i| ≤ exp S.Dmax := by
  rw [← exp_log (by have := S.abs_l_pos i; positivity : (0:ℝ) < 1 / |S.l i|)]
  exact exp_le_exp.mpr (S.le_Dmax i)

lemma chi_pos : 0 < S.chi := by
  calc 0 < S.Dmin := S.Dmin_pos
    _ = ∑ i, S.p i * S.Dmin := by rw [← sum_mul, S.p_sum, one_mul]
    _ ≤ S.chi := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (S.Dmin_le i) (S.p_nonneg i)

lemma Dmax_nonneg : 0 ≤ S.Dmax := (S.log_inv_l_pos (Classical.arbitrary ι)).le.trans (S.le_Dmax _)

/-- `d = I_*/χ`. -/
def dim : ℝ := S.Istar / S.chi

lemma dim_mul_chi : S.dim * S.chi = S.Istar := by unfold dim; field_simp [S.chi_pos.ne']

lemma dim_nonneg : 0 ≤ S.dim := div_nonneg S.Istar_nonneg S.chi_pos.le

/-- **(3.4)** `𝓗_s(T) - 𝓗_t(T) ≤ d log(t/s) + dD + log 2` for `0 < s ≤ t`. -/
theorem HT_stop {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    S.HT s - S.HT t ≤ S.dim * log (t / s) + S.dim * S.Dmax + log 2 := by
  have ht : 0 < t := hs.trans_le hst
  set Φ : ℝ → ℝ := fun x => S.HT x + S.dim * log x
  have hsub : ∀ x, 0 < x → x < t → Φ x ≤ ∑ i, S.p i * Φ (x / |S.l i|) := by
    intro x hx _
    simp only [Φ]
    rw [S.HT_step x]
    have hf := S.frate_le_Istar hx
    have e : ∑ i, S.p i * (S.HT (x / |S.l i|) + S.dim * log (x / |S.l i|)) =
        ∑ i, S.p i * S.HT (x / |S.l i|) + S.dim * log x + S.Istar := by
      have : ∀ i, log (x / |S.l i|) = log x + log (1 / |S.l i|) := fun i => by
        rw [div_eq_mul_one_div x, log_mul hx.ne' (by have := S.abs_l_pos i; positivity)]
      have e1 : ∑ i, S.p i * (S.dim * log x) = S.dim * log x := by
        rw [← sum_mul, S.p_sum, one_mul]
      have e2 : ∑ i, S.p i * (S.dim * log (1 / |S.l i|)) = S.Istar := by
        rw [← S.dim_mul_chi, chi, mul_sum]; exact sum_congr rfl fun i _ => by ring
      simp only [this, mul_add, sum_add_distrib, e1, e2]; ring
    rw [e]; linarith
  have hB : ∀ x, t ≤ x → x ≤ t * exp S.Dmax →
      Φ x ≤ S.HT t + log 2 + S.dim * log t + S.dim * S.Dmax := by
    intro x h1 h2
    simp only [Φ]
    have a1 := S.HT_le_coarse ht h1
    have a2 : log x ≤ log t + S.Dmax := by
      rw [← log_exp S.Dmax, ← log_mul ht.ne' (exp_pos _).ne']
      exact log_le_log (ht.trans_le h1) h2
    have := mul_le_mul_of_nonneg_left a2 S.dim_nonneg
    linarith
  have := subharmonic_bound S.p (fun i => |S.l i|) S.p_nonneg S.p_sum S.abs_l_pos S.Dmin_pos
    S.exp_Dmin_le S.le_exp_Dmax ht Φ hsub hB s hs
    (hst.trans (le_mul_of_one_le_right ht.le (one_le_exp S.Dmax_nonneg)))
  simp only [Φ] at this
  rw [log_div ht.ne' hs.ne']
  nlinarith

/-- Lower growth bound: for `0 < ε ≤ I_*`, eventually
`𝓗_s(T) ≥ ((I_* - ε)/χ) log(1/s) + B`. -/
theorem HT_lower {ε : ℝ} (hε : 0 < ε) (hεI : ε ≤ S.Istar) :
    ∃ t0 > 0, ∃ B : ℝ, ∀ s, 0 < s → s ≤ t0 →
      (S.Istar - ε) / S.chi * log (1 / s) + B ≤ S.HT s := by
  obtain ⟨t0, ht0, hf⟩ : ∃ t0 > 0, ∀ x, 0 < x → x < t0 → S.Istar - ε ≤ S.frate x := by
    have := (Metric.tendsto_nhdsWithin_nhds.mp S.tendsto_frate) ε hε
    obtain ⟨δ, hδ, h⟩ := this
    refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
    have := h hx (by rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact hxδ)
    rw [Real.dist_eq, abs_lt] at this; linarith
  set d' := (S.Istar - ε) / S.chi
  have hd' : 0 ≤ d' := div_nonneg (by linarith) S.chi_pos.le
  have hd'chi : d' * S.chi = S.Istar - ε := by simp only [d']; field_simp [S.chi_pos.ne']
  set Ψ : ℝ → ℝ := fun x => S.HT x + d' * log x
  have hsup : ∀ x, 0 < x → x < t0 → ∑ i, S.p i * Ψ (x / |S.l i|) ≤ Ψ x := by
    intro x hx hxt
    simp only [Ψ]
    rw [S.HT_step x]
    have hfx := hf x hx hxt
    have : ∀ i, log (x / |S.l i|) = log x + log (1 / |S.l i|) := fun i => by
      rw [div_eq_mul_one_div x, log_mul hx.ne' (by have := S.abs_l_pos i; positivity)]
    have e1 : ∑ i, S.p i * (d' * log x) = d' * log x := by rw [← sum_mul, S.p_sum, one_mul]
    have e2 : ∑ i, S.p i * (d' * log (1 / |S.l i|)) = S.Istar - ε := by
      rw [← hd'chi, chi, mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [this, mul_add, sum_add_distrib, e1, e2]
    linarith
  set B := S.HT t0 - log (exp S.Dmax + 2) + d' * log t0
  have hB : ∀ x, t0 ≤ x → x ≤ t0 * exp S.Dmax → B ≤ Ψ x := by
    intro x h1 h2
    simp only [Ψ, B]
    have a1 := S.HT_le_fine ht0 h1
    have a2 : log (x / t0 + 2) ≤ log (exp S.Dmax + 2) := by
      have hx0 : 0 < x := ht0.trans_le h1
      apply log_le_log (by positivity)
      have : x / t0 ≤ exp S.Dmax := by rw [div_le_iff₀ ht0]; linarith
      linarith
    have a3 : d' * log t0 ≤ d' * log x := mul_le_mul_of_nonneg_left (log_le_log ht0 h1) hd'
    linarith
  refine ⟨t0, ht0, B, fun s hs hst => ?_⟩
  have := superharmonic_bound S.p (fun i => |S.l i|) S.p_nonneg S.p_sum S.abs_l_pos S.Dmin_pos
    S.exp_Dmin_le S.le_exp_Dmax ht0 Ψ hsup hB s hs
    (hst.trans (le_mul_of_one_le_right ht0.le (one_le_exp S.Dmax_nonneg)))
  simp only [Ψ] at this
  rw [one_div, log_inv]
  linarith

/-- `I_* ≤ χ`, that is `d ≤ 1`. -/
theorem Istar_le_chi : S.Istar ≤ S.chi := by
  by_contra hlt
  push Not at hlt
  set ε := (S.Istar - S.chi) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hεI : ε ≤ S.Istar := by simp only [ε]; linarith [S.chi_pos]
  obtain ⟨t0, ht0, B, hlow⟩ := S.HT_lower hε hεI
  have hd1 : 1 < (S.Istar - ε) / S.chi := by
    rw [lt_div_iff₀ S.chi_pos]; simp only [ε]; linarith
  set c := (S.Istar - ε) / S.chi - 1
  have hc : 0 < c := by simp only [c]; linarith
  -- choose `s` small with `c log(1/s) > log 3 - B`
  obtain ⟨s, hs0, hst0, hs1, hbig⟩ : ∃ s, 0 < s ∧ s ≤ t0 ∧ s ≤ 1 ∧ log 3 - B < c * log (1 / s) := by
    set L := max 1 ((log 3 - B) / c + 1)
    refine ⟨min (min t0 1) (exp (-L)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have hL : L ≤ log (1 / min (min t0 1) (exp (-L))) := by
      rw [one_div, log_inv]
      have : log (min (min t0 1) (exp (-L))) ≤ -L := by
        have := log_le_log (by positivity : (0:ℝ) < min (min t0 1) (exp (-L))) (min_le_right _ _)
        rwa [log_exp] at this
      linarith
    have : (log 3 - B) / c < L := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hc] at this
    nlinarith
  have h1 := hlow s hs0 hst0
  have h2 := S.HT_le_mesh hs0
  have h3 : log (1 / s + 2) ≤ log 3 + log (1 / s) := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    have : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
    linarith
  have : (S.Istar - ε) / S.chi * log (1 / s) = c * log (1 / s) + log (1 / s) := by
    simp only [c]; ring
  linarith

lemma dim_le_one : S.dim ≤ 1 := by
  rw [dim, div_le_one S.chi_pos]; exact S.Istar_le_chi

lemma log_inv_gt {s L : ℝ} (hs : 0 < s) (hsL : s < exp (-L)) : L < log (1 / s) := by
  rw [one_div, log_inv]
  have := log_lt_log hs hsL
  rw [log_exp] at this; linarith

/-- **Theorem 4**, second limit: `𝓗_s(T)/log(1/s) → d = I_*/χ`. -/
theorem tendsto_HT_div : Tendsto (fun s => S.HT s / log (1 / s)) (𝓝[>] 0) (𝓝 S.dim) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set C1 := S.HT 1 + S.dim * S.Dmax + log 2
  have hC1 : 0 ≤ C1 := by
    have := S.HT_nonneg one_pos
    have := mul_nonneg S.dim_nonneg S.Dmax_nonneg
    have := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    simp only [C1]; linarith
  -- lower bound data
  obtain ⟨t0, ht0, B, hlow⟩ : ∃ t0 > 0, ∃ B : ℝ, ∀ s, 0 < s → s ≤ t0 →
      (S.dim - η / 2) * log (1 / s) + B ≤ S.HT s := by
    rcases S.Istar_nonneg.lt_or_eq with hI | hI
    · set ε := min S.Istar (η * S.chi / 2)
      have hε : 0 < ε := lt_min hI (by have := S.chi_pos; positivity)
      obtain ⟨t0, ht0, B, h⟩ := S.HT_lower hε (min_le_left _ _)
      refine ⟨min t0 1, by positivity, B, fun s hs hst => ?_⟩
      have hlog : 0 ≤ log (1 / s) := log_nonneg (by
        rw [le_div_iff₀ hs]; linarith [hst.trans (min_le_right _ _)])
      have h1 := h s hs (hst.trans (min_le_left _ _))
      have : S.dim - η / 2 ≤ (S.Istar - ε) / S.chi := by
        rw [dim, sub_div]
        have : ε / S.chi ≤ η / 2 := by
          rw [div_le_iff₀ S.chi_pos]; have : ε ≤ η * S.chi / 2 := min_le_right _ _; linarith
        linarith
      nlinarith
    · refine ⟨1, one_pos, 0, fun s hs hst => ?_⟩
      have hd : S.dim = 0 := by rw [dim, ← hI, zero_div]
      have hlog : 0 ≤ log (1 / s) := log_nonneg (by rw [le_div_iff₀ hs]; linarith)
      rw [hd]
      have := S.HT_nonneg hs
      nlinarith
  set L := max (max (2 * C1 / η) (2 * |B| / η)) 1
  refine ⟨min (min t0 1) (exp (-L)), by positivity, fun s hs hd => ?_⟩
  have hs0 : 0 < s := hs
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hd
  have hst0 : s ≤ t0 := (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hs1 : s ≤ 1 := (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hLlog : L < log (1 / s) := log_inv_gt hs0 (hd.trans_le (min_le_right _ _))
  have hL1 : 1 ≤ L := le_max_right _ _
  have hlogpos : 0 < log (1 / s) := by linarith
  have hC1L : C1 ≤ η / 2 * log (1 / s) := by
    have : 2 * C1 / η ≤ L := (le_max_left _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ hη] at this; nlinarith
  have hBL : -B < η / 2 * log (1 / s) := by
    have : 2 * |B| / η ≤ L := (le_max_right _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ hη] at this; nlinarith [neg_abs_le B, le_abs_self B]
  have hup := S.HT_stop hs0 hs1
  rw [show (1:ℝ) / s = 1 / s from rfl] at hup
  have hlo := hlow s hs0 hst0
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hlogpos,
    div_lt_iff₀ hlogpos]
  constructor
  · nlinarith
  · simp only [C1] at hC1L; nlinarith

end AffSys

end
end Okamoto.Info
