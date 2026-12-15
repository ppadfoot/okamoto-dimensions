import Okamoto.Carpet13
/-!
# Theorem 2, upper bound: exponents along an address and one step of the chain

Along an address both coordinate exponents increase by amounts in `[α, β]` at each step, so a
gap `X − Y > 2β` keeps the slow axis.  With `b_n = I(Y_n − log 2) / Y_n`, where
`I(t) = −log μ(π⁻¹B(πz, e^{-t}))`, the fine and coarse conditions give
`I(X_n)/X_n ≥ b_n + γ`, and at the first `m` with `Y_m ≥ X_n + log 2`,
`b_m ≥ (b_n + γ) X_n / (X_n + log 2 + β)`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

open scoped Classical in
lemma fmass_ge_of_mem {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) {E : Set Plane} {x : Plane}
    (hx : x ∈ E) : μ x ≤ fmass μ E := by
  by_cases hs : x ∈ μ.support
  · rw [fmass_eq]
    calc μ x = if x ∈ E then μ x else 0 := by rw [if_pos hx]
      _ ≤ ∑ y ∈ μ.support, if y ∈ E then μ y else 0 :=
        Finset.single_le_sum (f := fun y => if y ∈ E then μ y else 0)
          (fun y _ => by split_ifs; exacts [hμ y, le_rfl]) hs
  · rw [Finsupp.notMem_support_iff.mp hs]; exact fmass_nonneg hμ E

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)

lemma wmap_single (i : ι) : S.wmap [i] = S.F i := by
  rw [wmap_cons, wmap_nil, comp_idm]

/-- Coordinate exponents along an address. -/
def Ex (ω : ℕ → ι) (n : ℕ) : ℝ := -log |(S.wmap (cw ω n)).cx|
def Ey (ω : ℕ → ι) (n : ℕ) : ℝ := -log |(S.wmap (cw ω n)).cy|

lemma cw_succ (ω : ℕ → ι) (n : ℕ) : cw ω (n+1) = cw ω n ++ [ω n] := by
  rw [cw_add]; simp [cw]

lemma letter_bounds (i : ι) : S.rmin ≤ |(S.F i).cx| ∧ |(S.F i).cx| ≤ S.rmax ∧
    S.rmin ≤ |(S.F i).cy| ∧ |(S.F i).cy| ≤ S.rmax := by
  have h1 := S.rmin_le i
  have h2 := S.le_rmax i
  exact ⟨h1.trans (min_le_left _ _), (le_max_left _ _).trans h2, h1.trans (min_le_right _ _),
    (le_max_right _ _).trans h2⟩

lemma neg_log_bounds {t : ℝ} (h1 : S.rmin ≤ t) (h2 : t ≤ S.rmax) :
    S.alp ≤ -log t ∧ -log t ≤ S.bet := by
  have ht := S.rmin_pos.trans_le h1
  exact ⟨neg_le_neg (log_le_log ht h2), neg_le_neg (log_le_log S.rmin_pos h1)⟩

lemma side_pos (w : List ι) : 0 < |(S.wmap w).cx| ∧ 0 < |(S.wmap w).cy| :=
  ⟨(pow_pos S.rmin_pos _).trans_le (S.sides_ge w).1, (pow_pos S.rmin_pos _).trans_le (S.sides_ge w).2⟩

lemma E_succ (ω : ℕ → ι) (n : ℕ) :
    (S.Ex ω n + S.alp ≤ S.Ex ω (n+1) ∧ S.Ex ω (n+1) ≤ S.Ex ω n + S.bet) ∧
    (S.Ey ω n + S.alp ≤ S.Ey ω (n+1) ∧ S.Ey ω (n+1) ≤ S.Ey ω n + S.bet) := by
  have hb := S.letter_bounds (ω n)
  obtain ⟨p1, p2⟩ := S.side_pos (cw ω n)
  unfold Ex Ey
  rw [cw_succ, wmap_append, wmap_single, comp_cx_abs, comp_cy_abs]
  have key : ∀ a t : ℝ, 0 < a → S.rmin ≤ t → t ≤ S.rmax →
      -log a + S.alp ≤ -log (a * t) ∧ -log (a * t) ≤ -log a + S.bet := by
    intro a t ha h1 h2
    have ht := S.rmin_pos.trans_le h1
    rw [log_mul ha.ne' ht.ne']
    obtain ⟨q1, q2⟩ := S.neg_log_bounds h1 h2
    constructor <;> linarith
  split_ifs
  · exact ⟨key _ _ p1 hb.2.2.1 hb.2.2.2, key _ _ p2 hb.1 hb.2.1⟩
  · exact ⟨key _ _ p1 hb.1 hb.2.1, key _ _ p2 hb.2.2.1 hb.2.2.2⟩

lemma Xe_Ye_eq (ω : ℕ → ι) (n : ℕ) :
    S.Xe (S.tvec (cw ω n)) = max (S.Ex ω n) (S.Ey ω n) ∧
      S.Ye (S.tvec (cw ω n)) = min (S.Ex ω n) (S.Ey ω n) := by
  obtain ⟨p1, p2⟩ := S.side_pos (cw ω n)
  unfold Xe Ye rs Rs Ex Ey
  rw [S.lx_tvec, S.ly_tvec]
  rcases le_total |(S.wmap (cw ω n)).cx| |(S.wmap (cw ω n)).cy| with h | h
  · have h' := neg_le_neg (log_le_log p1 h)
    rw [min_eq_left h, max_eq_right h, max_eq_left h', min_eq_right h']; exact ⟨rfl, rfl⟩
  · have h' := neg_le_neg (log_le_log p2 h)
    rw [min_eq_right h, max_eq_left h, max_eq_right h', min_eq_left h']; exact ⟨rfl, rfl⟩

lemma fastX_iff (ω : ℕ → ι) (n : ℕ) :
    S.fastX (S.tvec (cw ω n)) = true ↔ S.Ey ω n ≤ S.Ex ω n := by
  obtain ⟨p1, p2⟩ := S.side_pos (cw ω n)
  unfold fastX Ex Ey
  rw [S.lx_tvec, S.ly_tvec, decide_eq_true_iff]
  constructor
  · intro h; exact neg_le_neg (log_le_log p1 h)
  · intro h
    have := neg_le_neg h
    rw [neg_neg, neg_neg] at this
    exact (log_le_log_iff p1 p2).mp this

/-- **A gap keeps the slow axis.** -/
lemma fastX_succ (ω : ℕ → ι) (n : ℕ)
    (hax : 2 * S.bet < S.Xe (S.tvec (cw ω n)) - S.Ye (S.tvec (cw ω n))) :
    S.fastX (S.tvec (cw ω (n+1))) = S.fastX (S.tvec (cw ω n)) := by
  obtain ⟨hX, hY⟩ := S.Xe_Ye_eq ω n
  rw [hX, hY] at hax
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := S.E_succ ω n
  have hab := S.alp_le_bet
  have hα := S.alp_pos
  rcases le_total (S.Ey ω n) (S.Ex ω n) with h | h
  · rw [max_eq_left h, min_eq_right h] at hax
    have e1 : S.fastX (S.tvec (cw ω n)) = true := (S.fastX_iff ω n).mpr h
    have e2 : S.fastX (S.tvec (cw ω (n+1))) = true := (S.fastX_iff ω (n+1)).mpr (by linarith)
    rw [e1, e2]
  · rw [max_eq_right h, min_eq_left h] at hax
    have e1 : S.fastX (S.tvec (cw ω n)) = false := by
      rw [← Bool.not_eq_true, S.fastX_iff]; push Not; linarith
    have e2 : S.fastX (S.tvec (cw ω (n+1))) = false := by
      rw [← Bool.not_eq_true, S.fastX_iff]; push Not; linarith
    rw [e1, e2]

lemma Ye_succ (ω : ℕ → ι) (n : ℕ) :
    S.Ye (S.tvec (cw ω (n+1))) ≤ S.Ye (S.tvec (cw ω n)) + S.bet := by
  rw [(S.Xe_Ye_eq ω n).2, (S.Xe_Ye_eq ω (n+1)).2]
  obtain ⟨⟨-, a2⟩, ⟨-, b2⟩⟩ := S.E_succ ω n
  rcases le_total (S.Ex ω n) (S.Ey ω n) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans a2
  · rw [min_eq_right h]; exact (min_le_right _ _).trans b2

lemma Ye_ge_cw (ω : ℕ → ι) (n : ℕ) : n * S.alp ≤ S.Ye (S.tvec (cw ω n)) :=
  S.Ye_ge ((S.mem_tys).mpr ⟨_, cw_length ω n, rfl⟩)

lemma Xe_le_cw (ω : ℕ → ι) (n : ℕ) : S.Xe (S.tvec (cw ω n)) ≤ n * S.bet :=
  S.Xe_le ((S.mem_tys).mpr ⟨_, cw_length ω n, rfl⟩)

lemma Ye_le_Xe_cw (ω : ℕ → ι) (n : ℕ) : S.Ye (S.tvec (cw ω n)) ≤ S.Xe (S.tvec (cw ω n)) :=
  S.Ye_le_Xe ((S.mem_tys).mpr ⟨_, cw_length ω n, rfl⟩)

lemma Ye_succ_ge (ω : ℕ → ι) (n : ℕ) :
    S.Ye (S.tvec (cw ω n)) + S.alp ≤ S.Ye (S.tvec (cw ω (n+1))) := by
  rw [(S.Xe_Ye_eq ω n).2, (S.Xe_Ye_eq ω (n+1)).2]
  obtain ⟨⟨a1, -⟩, ⟨b1, -⟩⟩ := S.E_succ ω n
  have h1 := min_le_left (S.Ex ω n) (S.Ey ω n)
  have h2 := min_le_right (S.Ex ω n) (S.Ey ω n)
  refine le_min ?_ ?_ <;> linarith

lemma Ye_mono (ω : ℕ → ι) {m n : ℕ} (h : m ≤ n) :
    S.Ye (S.tvec (cw ω m)) ≤ S.Ye (S.tvec (cw ω n)) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((le_add_of_nonneg_right S.alp_pos.le).trans (S.Ye_succ_ge ω _))

/-! ### The key inequality at one length -/

lemma rs_eq_exp (τ : ι × Bool → ℕ) {n : ℕ} (hτ : τ ∈ S.tys n) : S.rs τ = exp (-S.Xe τ) := by
  rw [Xe, neg_neg, exp_log (S.rs_pos hτ)]

lemma Rs_eq_exp (τ : ι × Bool → ℕ) {n : ℕ} (hτ : τ ∈ S.tys n) : S.Rs τ = exp (-S.Ye τ) := by
  rw [Ye, neg_neg, exp_log ((S.rs_pos hτ).trans_le (S.rs_le_Rs τ))]

/-- From fine and coarse: `I(X)/X ≥ I(Y − log 2)/Y + 2γ − 2A log n / Y`. -/
lemma key_step {Mr M2 N Z X Y P s γ : ℝ} {A n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hZ : 1 ≤ Z)
    (hY : 0 < Y) (hYX : Y ≤ X) (hMr : 0 < Mr) (hM2 : 0 < M2)
    (hfine : Mr ≤ N * (n:ℝ) ^ A * exp (-X) ^ s)
    (hcoarse : N ^ (Y / X) / Z ≤ (n:ℝ) ^ A * M2) (hP : log Z = P * Y) (hPs : P ≤ s - 2 * γ) :
    -log M2 / Y + 2 * γ - 2 * A * log n / Y ≤ -log Mr / X := by
  have hX : 0 < X := hY.trans_le hYX
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hθ0 : 0 ≤ Y / X := (div_pos hY hX).le
  have hθ1 : Y / X ≤ 1 := (div_le_one hX).mpr hYX
  -- logarithmic forms
  have f1 : log Mr ≤ log N + A * log n - s * X := by
    have := log_le_log hMr hfine
    rw [log_mul (by positivity) (by positivity), log_mul hN0.ne' (by positivity), log_pow,
      ← exp_mul, log_exp] at this
    linarith
  have f2 : Y / X * log N - log Z ≤ A * log n + log M2 := by
    have := log_le_log (by positivity) hcoarse
    rw [log_div (by positivity) (by linarith), log_rpow hN0, log_mul (by positivity) hM2.ne',
      log_pow] at this
    linarith
  have hlogN : 0 ≤ log N := log_nonneg hN
  have hlogn : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  -- combine
  have h3 : Y / X * (-log Mr) ≥ s * Y - Y / X * log N - Y / X * (A * log n) := by
    have : Y / X * (s * X) = s * Y := by field_simp
    nlinarith
  have h4 : Y / X * (-log Mr) + log M2 ≥ 2 * γ * Y - 2 * (A * log n) := by
    have hAl : 0 ≤ (A:ℝ) * log n := mul_nonneg (Nat.cast_nonneg _) hlogn
    nlinarith
  have e : -log Mr / X = (Y / X * (-log Mr)) / Y := by field_simp
  rw [e, div_add' _ _ _ hY.ne', div_sub_div_same, div_le_div_iff_of_pos_right hY]
  nlinarith

end PSys
end Carpet
end
end Okamoto
