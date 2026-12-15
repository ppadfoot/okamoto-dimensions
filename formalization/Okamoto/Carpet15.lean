import Okamoto.Carpet14
/-!
# Theorem 2, upper bound: the chain along a good atom

Along the address of a good atom the slow axis is fixed.  With
`b_n = −log μ(π⁻¹B(πz, 2R_n)) / Y_n ∈ [0, b_max]`, each step to the first `m` with
`Y_m ≥ X_n + log 2` raises `b` by at least `γ/2` and multiplies the length by at most `C₀`.
`L > 2 b_max / γ` steps inside `[n₀, C₀^L n₀]` contradict `b ≤ b_max`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)

/-- Normalized coarse strip exponent. -/
def bq (μ : Plane →₀ ℝ) (ω : ℕ → ι) (e : Bool) (n : ℕ) : ℝ :=
  -log (fmass μ (strip e (crd e (S.cpt ω)) (2 * S.Rs (S.tvec (cw ω n))))) / S.Ye (S.tvec (cw ω n))

/-- Normalized fine strip exponent. -/
def iq (μ : Plane →₀ ℝ) (ω : ℕ → ι) (e : Bool) (n : ℕ) : ℝ :=
  -log (fmass μ (strip e (crd e (S.cpt ω)) (S.rs (S.tvec (cw ω n))))) / S.Xe (S.tvec (cw ω n))

lemma cols_pos (ω : ℕ → ι) (n : ℕ) :
    1 ≤ ((S.colsT (S.tvec (cw ω n)) n (S.jcell (cw ω n))).card : ℝ) := by
  have : S.icell (cw ω n) ∈ S.colsT (S.tvec (cw ω n)) n (S.jcell (cw ω n)) :=
    Finset.mem_image.mpr ⟨cw ω n, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_iwords.mpr (cw_length ω n), rfl⟩, rfl⟩, rfl⟩
  exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩

lemma tys_cw (ω : ℕ → ι) (n : ℕ) : S.tvec (cw ω n) ∈ S.tys n :=
  (S.mem_tys).mpr ⟨_, cw_length ω n, rfl⟩

lemma Zt_le_pow {n : ℕ} (hn : 1 ≤ n) {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) :
    S.Zt τ n ≤ ((Fintype.card ι : ℝ) ^ n) ^ 2 := by
  obtain ⟨hθ0, hθ1⟩ := S.theta_mem hn hτ
  have hWt : (S.Wt τ n).card ≤ Fintype.card ι ^ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_iwords_le n)
  have hcols : ∀ j, ((S.colsT τ n j).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ n := fun j => by
    exact_mod_cast Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hWt)
  have hrows : ((S.rowsT τ n).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ n := by
    exact_mod_cast Finset.card_image_le.trans hWt
  calc S.Zt τ n ≤ ∑ _j ∈ S.rowsT τ n, (Fintype.card ι : ℝ) ^ n := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 : (1:ℝ) ≤ (S.colsT τ n j).card := by
          exact_mod_cast Finset.card_pos.mpr (S.colsT_nonempty hj)
        calc ((S.colsT τ n j).card : ℝ) ^ (S.Ye τ / S.Xe τ) ≤ ((S.colsT τ n j).card : ℝ) ^ (1:ℝ) :=
              rpow_le_rpow_of_exponent_le h1 hθ1
          _ ≤ _ := by rw [rpow_one]; exact hcols j
    _ = (S.rowsT τ n).card * (Fintype.card ι : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) ^ n * (Fintype.card ι : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hrows (by positivity)
    _ = _ := by ring

/-- The bound for `b`. -/
def bmax : ℝ := 2 * log (Fintype.card ι) / S.alp + 1

/-- The length factor of one step. -/
def C0 : ℕ := ⌈(S.bet + log 2) / S.alp⌉₊ + 2

lemma bmax_nonneg : 0 ≤ S.bmax := by
  have : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have := log_nonneg this
  unfold bmax; have := S.alp_pos; positivity

lemma one_le_C0 : 1 ≤ S.C0 := by unfold C0; omega

section chain

variable {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) (htot : fmass μ univ = 1) {s γ : ℝ} {A : ℕ}
  {ω : ℕ → ι} (hz : μ (S.cpt ω) ≠ 0) {n0 n1 : ℕ}
  (hgood : ∀ n ∈ Finset.Icc n0 n1, S.fineOK μ s A ω n ∧ S.coarseOK μ A ω n ∧ S.axisOK ω n)
include hμ htot hz hgood

lemma axis_const {n : ℕ} (hn : n ∈ Finset.Icc n0 n1) :
    S.fastX (S.tvec (cw ω n)) = S.fastX (S.tvec (cw ω n0)) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  induction n, h1 using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [S.fastX_succ ω k (hgood k (Finset.mem_Icc.mpr ⟨hk, by omega⟩)).2.2,
      ih (Finset.mem_Icc.mpr ⟨hk, by omega⟩) (by omega)]

lemma strip_pos (e : Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < fmass μ (strip e (crd e (S.cpt ω)) ρ) :=
  lt_of_lt_of_le ((hμ _).lt_of_ne (Ne.symm hz))
    (fmass_ge_of_mem hμ (show |crd e (S.cpt ω) - crd e (S.cpt ω)| ≤ ρ by simpa using hρ))

lemma strip_le_one (e : Bool) (ρ : ℝ) : fmass μ (strip e (crd e (S.cpt ω)) ρ) ≤ 1 :=
  htot ▸ fmass_le_univ hμ _

lemma bq_nonneg (e : Bool) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ S.bq μ ω e n :=
  div_nonneg (neg_nonneg.mpr (log_nonpos (fmass_nonneg hμ _) (S.strip_le_one hμ htot hz hgood e _)))
    (S.Ye_pos hn (S.tys_cw ω n)).le

lemma iq_nonneg (e : Bool) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ S.iq μ ω e n :=
  div_nonneg (neg_nonneg.mpr (log_nonpos (fmass_nonneg hμ _) (S.strip_le_one hμ htot hz hgood e _)))
    (S.Xe_pos hn (S.tys_cw ω n)).le

/-- **The key inequality** at a good length. -/
lemma iq_ge {n : ℕ} (hn : n ∈ Finset.Icc n0 n1) (hn1 : 1 ≤ n) (hP : S.Pn n ≤ s - 2 * γ) :
    S.bq μ ω (!S.fastX (S.tvec (cw ω n0))) n + 2 * γ -
        2 * A * log n / S.Ye (S.tvec (cw ω n)) ≤ S.iq μ ω (!S.fastX (S.tvec (cw ω n0))) n := by
  obtain ⟨hf, hc, -⟩ := hgood n hn
  have hax := S.axis_const hμ htot hz hgood hn
  set τ := S.tvec (cw ω n)
  have hτ : τ ∈ S.tys n := S.tys_cw ω n
  unfold fineOK at hf; unfold coarseOK at hc
  rw [hax] at hf hc
  rw [S.rs_eq_exp τ hτ] at hf
  unfold bq iq
  rw [S.rs_eq_exp τ hτ]
  refine key_step hn1 (S.cols_pos ω n) (S.one_le_Zt hn1 hτ) (S.Ye_pos hn1 hτ) (S.Ye_le_Xe hτ)
    (S.strip_pos hμ htot hz hgood _ (exp_pos _).le)
    (S.strip_pos hμ htot hz hgood _ (by have := (S.rs_pos hτ).trans_le (S.rs_le_Rs τ); positivity))
    hf hc ?_ ((S.Pt_le_Pn hτ).trans hP)
  rw [Pt, div_mul_cancel₀ _ (S.Ye_pos hn1 hτ).ne']

/-- An upper bound for `b_n`. -/
lemma bq_le {n : ℕ} (hn : n ∈ Finset.Icc n0 n1) (hn1 : 1 ≤ n) :
    S.bq μ ω (!S.fastX (S.tvec (cw ω n0))) n ≤
      2 * log (Fintype.card ι) / S.alp + A * log n / (n * S.alp) := by
  obtain ⟨-, hc, -⟩ := hgood n hn
  have hax := S.axis_const hμ htot hz hgood hn
  set τ := S.tvec (cw ω n)
  have hτ : τ ∈ S.tys n := S.tys_cw ω n
  unfold coarseOK at hc
  rw [hax] at hc
  unfold bq
  set M2 := fmass μ (strip (!S.fastX (S.tvec (cw ω n0))) (crd (!S.fastX (S.tvec (cw ω n0)))
    (S.cpt ω)) (2 * S.Rs τ))
  have hM2 : 0 < M2 := S.strip_pos hμ htot hz hgood _
    (by have := (S.rs_pos hτ).trans_le (S.rs_le_Rs τ); positivity)
  have hN := S.cols_pos ω n
  have hZ := S.one_le_Zt hn1 hτ
  have hY := S.Ye_pos hn1 hτ
  have hYn := S.Ye_ge hτ
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hcard : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- from the coarse condition
  have h1 : -log M2 ≤ log (S.Zt τ n) + A * log n := by
    have hθ := (S.theta_mem hn1 hτ).1
    have hNθ : 1 ≤ ((S.colsT τ n (S.jcell (cw ω n))).card : ℝ) ^ (S.Ye τ / S.Xe τ) :=
      one_le_rpow hN hθ.le
    have := log_le_log (by positivity) (hc.trans' (div_le_div_of_nonneg_right hNθ (by linarith)))
    rw [log_div (by norm_num) (by linarith), log_one, log_mul (by positivity) hM2.ne',
      log_pow] at this
    linarith
  have h2 : log (S.Zt τ n) ≤ 2 * n * log (Fintype.card ι) := by
    have := log_le_log (by linarith) (S.Zt_le_pow hn1 hτ)
    rw [← pow_mul, log_pow] at this; push_cast at this; linarith
  have hlc : 0 ≤ log (Fintype.card ι : ℝ) := log_nonneg hcard
  have hln : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn1)
  have hα := S.alp_pos
  rw [div_le_iff₀ hY]
  have e1 : (2 * log (Fintype.card ι) / S.alp + A * log n / (n * S.alp)) * (n * S.alp) =
      2 * n * log (Fintype.card ι) + A * log n := by field_simp
  have e2 : 0 ≤ 2 * log (Fintype.card ι) / S.alp + A * log n / (n * S.alp) := by positivity
  nlinarith

/-- **One step of the chain.** -/
lemma step {n : ℕ} (hn : n ∈ Finset.Icc n0 n1) (hn1 : 1 ≤ n) (hγ : 0 < γ)
    (hP : S.Pn n ≤ s - 2 * γ) (hA : 2 * A * log n / (n * S.alp) ≤ γ)
    (hbig : 2 * (log 2 + S.bet) * (S.bmax + γ) / γ ≤ n * S.alp)
    (hb : S.bq μ ω (!S.fastX (S.tvec (cw ω n0))) n ≤ S.bmax) :
    ∃ m, n < m ∧ m ≤ S.C0 * n ∧ (m ≤ n1 →
      S.bq μ ω (!S.fastX (S.tvec (cw ω n0))) n + γ / 2 ≤
        S.bq μ ω (!S.fastX (S.tvec (cw ω n0))) m) := by
  classical
  set e := !S.fastX (S.tvec (cw ω n0))
  set X := S.Xe (S.tvec (cw ω n))
  set Y := S.Ye (S.tvec (cw ω n))
  have hτ := S.tys_cw ω n
  have hα := S.alp_pos
  have hY : 0 < Y := S.Ye_pos hn1 hτ
  have hYX : Y ≤ X := S.Ye_le_Xe hτ
  have hXn : X ≤ n * S.bet := S.Xe_le hτ
  have hYn : n * S.alp ≤ Y := S.Ye_ge hτ
  have hl2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hex : ∃ m, X + log 2 ≤ S.Ye (S.tvec (cw ω m)) := by
    refine ⟨⌈(X + log 2) / S.alp⌉₊, le_trans ?_ (S.Ye_ge_cw ω _)⟩
    have := Nat.le_ceil ((X + log 2) / S.alp)
    rw [div_le_iff₀ hα] at this; linarith
  set m := Nat.find hex
  have hm : X + log 2 ≤ S.Ye (S.tvec (cw ω m)) := Nat.find_spec hex
  have hnm : n < m := by
    by_contra h; push Not at h
    have := S.Ye_mono ω h
    linarith
  have hm_le : m ≤ S.C0 * n := by
    have h0 : X + log 2 ≤ S.Ye (S.tvec (cw ω ⌈(X + log 2) / S.alp⌉₊)) := by
      refine le_trans ?_ (S.Ye_ge_cw ω _)
      have := Nat.le_ceil ((X + log 2) / S.alp)
      rw [div_le_iff₀ hα] at this; linarith
    refine (Nat.find_min' hex h0).trans (Nat.ceil_le.mpr ?_)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hq := Nat.le_ceil ((S.bet + log 2) / S.alp)
    rw [div_le_iff₀ hα]
    push_cast [C0]
    have : X + log 2 ≤ n * (S.bet + log 2) := by nlinarith
    have h2 : (S.bet + log 2) ≤ (⌈(S.bet + log 2) / S.alp⌉₊ : ℝ) * S.alp := by
      rwa [div_le_iff₀ hα] at hq
    nlinarith
  refine ⟨m, hnm, hm_le, fun hm1 => ?_⟩
  -- the slow exponent at `m`
  have hmY : S.Ye (S.tvec (cw ω m)) ≤ X + log 2 + S.bet := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk' : ¬ (X + log 2 ≤ S.Ye (S.tvec (cw ω k))) := Nat.find_min hex (by omega)
    push Not at hk'
    have := S.Ye_succ ω k
    rw [← hk] at this; linarith
  have hτm := S.tys_cw ω m
  have hYm : 0 < S.Ye (S.tvec (cw ω m)) := S.Ye_pos (by omega) hτm
  -- strips
  set Mr := fmass μ (strip e (crd e (S.cpt ω)) (S.rs (S.tvec (cw ω n))))
  set M2 := fmass μ (strip e (crd e (S.cpt ω)) (2 * S.Rs (S.tvec (cw ω m))))
  have hMr : 0 < Mr := S.strip_pos hμ htot hz hgood _ (S.rs_pos hτ).le
  have hM2 : 0 < M2 := S.strip_pos hμ htot hz hgood _
    (by have := (S.rs_pos hτm).trans_le (S.rs_le_Rs _); positivity)
  have hwidth : 2 * S.Rs (S.tvec (cw ω m)) ≤ S.rs (S.tvec (cw ω n)) := by
    rw [S.Rs_eq_exp _ hτm, S.rs_eq_exp _ hτ]
    have : exp (-S.Ye (S.tvec (cw ω m))) ≤ exp (-X - log 2) := exp_le_exp.mpr (by linarith)
    rw [exp_sub, exp_log (by norm_num)] at this
    linarith
  have hM : M2 ≤ Mr := fmass_mono hμ (strip_mono hwidth)
  have hlog : -log Mr ≤ -log M2 := neg_le_neg (log_le_log hM2 hM)
  -- the key inequality at `n`
  have hiq := S.iq_ge hμ htot hz hgood hn hn1 hP
  have hAY : 2 * A * log n / Y ≤ γ := by
    refine le_trans ?_ hA
    have : 0 ≤ 2 * A * log (n:ℝ) := by
      have := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1); positivity
    exact div_le_div_of_nonneg_left this (by positivity) hYn
  have hiq' : S.bq μ ω e n + γ ≤ S.iq μ ω e n := by linarith
  have hiq0 : 0 ≤ S.iq μ ω e n := S.iq_nonneg hμ htot hz hgood e hn1
  have hb0 : 0 ≤ S.bq μ ω e n := S.bq_nonneg hμ htot hz hgood e hn1
  have hX0 : 0 < X := hY.trans_le hYX
  have hIX : S.iq μ ω e n * X = -log Mr := by
    unfold iq; rw [div_mul_cancel₀ _ hX0.ne']
  -- assemble
  have hc : 0 < log 2 + S.bet := by linarith [S.alp_le_bet]
  have hXbig : 2 * (log 2 + S.bet) * (S.bmax + γ) / γ ≤ X := hbig.trans (hYn.trans hYX)
  have hXbig' : 2 * (log 2 + S.bet) * (S.bmax + γ) ≤ γ * X := by
    rw [div_le_iff₀ hγ] at hXbig; linarith
  calc S.bq μ ω e n + γ / 2 ≤ (S.bq μ ω e n + γ) * X / (X + log 2 + S.bet) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
    _ ≤ S.iq μ ω e n * X / (X + log 2 + S.bet) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hiq' hX0.le) (by linarith)
    _ ≤ S.iq μ ω e n * X / S.Ye (S.tvec (cw ω m)) :=
        div_le_div_of_nonneg_left (mul_nonneg hiq0 hX0.le) hYm hmY
    _ ≤ -log M2 / S.Ye (S.tvec (cw ω m)) := by
        rw [hIX]; exact div_le_div_of_nonneg_right hlog hYm.le
    _ = S.bq μ ω e m := rfl


/-- **The chain cannot be continued `L` times.** -/
theorem chain_false (hγ : 0 < γ) {L : ℕ} (hL : S.bmax < L * (γ / 2)) (hn0 : 1 ≤ n0)
    (hn1 : S.C0 ^ L * n0 ≤ n1)
    (hP : ∀ n ∈ Finset.Icc n0 n1, S.Pn n ≤ s - 2 * γ)
    (hA : ∀ n, n0 ≤ n → 2 * A * log n / (n * S.alp) ≤ γ)
    (hB : ∀ n, n0 ≤ n → A * log n / (n * S.alp) ≤ 1)
    (hX : ∀ n, n0 ≤ n → 2 * (log 2 + S.bet) * (S.bmax + γ) / γ ≤ n * S.alp) : False := by
  set e := !S.fastX (S.tvec (cw ω n0))
  have hC0 := S.one_le_C0
  have hpow : ∀ k ≤ L, S.C0 ^ k * n0 ≤ n1 := fun k hk =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC0 hk)).trans hn1
  have hbq_le : ∀ n ∈ Finset.Icc n0 n1, S.bq μ ω e n ≤ S.bmax := by
    intro n hn
    have hn' : 1 ≤ n := hn0.trans (Finset.mem_Icc.mp hn).1
    refine (S.bq_le hμ htot hz hgood hn hn').trans ?_
    unfold bmax; linarith [hB n (Finset.mem_Icc.mp hn).1]
  have key : ∀ k ≤ L, ∃ n ∈ Finset.Icc n0 (S.C0 ^ k * n0), (k:ℝ) * (γ / 2) ≤ S.bq μ ω e n := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨n0, Finset.mem_Icc.mpr ⟨le_rfl, by simp⟩, ?_⟩
      simpa using S.bq_nonneg hμ htot hz hgood e hn0
    | succ k ih =>
      intro hk
      obtain ⟨n, hn, hb⟩ := ih (by omega)
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      have hnI : n ∈ Finset.Icc n0 n1 := Finset.mem_Icc.mpr ⟨h1, h2.trans (hpow k (by omega))⟩
      have hn' : 1 ≤ n := hn0.trans h1
      obtain ⟨m, hnm, hmC, hstep⟩ := S.step hμ htot hz hgood hnI hn' hγ (hP n hnI) (hA n h1)
        (hX n h1) (hbq_le n hnI)
      have hmk : m ≤ S.C0 ^ (k+1) * n0 := by
        calc m ≤ S.C0 * n := hmC
          _ ≤ S.C0 * (S.C0 ^ k * n0) := Nat.mul_le_mul_left _ h2
          _ = S.C0 ^ (k+1) * n0 := by ring
      refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, hmk⟩, ?_⟩
      have := hstep (hmk.trans (hpow (k+1) hk))
      push_cast; linarith
  obtain ⟨n, hn, hb⟩ := key L le_rfl
  have hnI : n ∈ Finset.Icc n0 n1 :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hn1⟩
  linarith [hbq_le n hnI]

end chain

end PSys
end Carpet
end
end Okamoto
