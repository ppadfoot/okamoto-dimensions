import Okamoto.UpperMain

/-! # Theorem 6: which parameters retain the box formula

For `1/2 < a < 1`, `dim_H G_a = D_B(a)` if and only if `h_N ≥ Nχ` for every `N ≥ 1`.
For a law `P` on words with `Y < X`, `F(P, H_e) ≤ 1 + (H - Y)/X ≤ D_B(a)`, with
equality in the second step only at `P = p^{⊗N}` (strict Gibbs inequality); there
`h_N < Nχ` makes the first step strict. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

/-- Strict Gibbs inequality. -/
lemma gibbs_strict {ι : Type*} [Fintype ι] {P q : ι → ℝ} (hP : ∀ u, 0 ≤ P u)
    (hP1 : ∑ u, P u = 1) (hq : ∀ u, 0 < q u) (hq1 : ∑ u, q u = 1) (hne : P ≠ q) :
    ∑ u, negMulLog (P u) < ∑ u, P u * -log (q u) := by
  have hterm : ∀ u, negMulLog (P u) - P u * -log (q u) ≤ q u - P u := by
    intro u
    rcases (hP u).lt_or_eq with h | h
    · have hl := log_le_sub_one_of_pos (div_pos (hq u) h)
      rw [log_div (hq u).ne' h.ne'] at hl
      rw [negMulLog]
      have : P u * (q u / P u - 1) = q u - P u := by field_simp
      nlinarith
    · rw [← h]; simp; exact (hq u).le
  have hstrict : ∃ u, negMulLog (P u) - P u * -log (q u) < q u - P u := by
    by_cases hc : ∃ u, 0 < P u ∧ P u ≠ q u
    · obtain ⟨u, hu, hne'⟩ := hc
      refine ⟨u, ?_⟩
      have hl := log_lt_sub_one_of_pos (div_pos (hq u) hu) (by
        intro h; apply hne'; field_simp at h; linarith)
      rw [log_div (hq u).ne' hu.ne'] at hl
      rw [negMulLog]
      have : P u * (q u / P u - 1) = q u - P u := by field_simp
      nlinarith
    · push Not at hc
      obtain ⟨u, hu⟩ : ∃ u, P u ≠ q u := by
        by_contra h; push Not at h; exact hne (funext h)
      have hP0 : P u = 0 := by
        rcases (hP u).lt_or_eq with h | h
        · exact absurd (hc u h) hu
        · exact h.symm
      refine ⟨u, ?_⟩
      rw [hP0]; simp; exact hq u
  have := sum_lt_sum (fun u _ => hterm u) (let ⟨u, hu⟩ := hstrict; ⟨u, mem_univ u, hu⟩)
  rw [sum_sub_distrib, sum_sub_distrib, hP1, hq1, sub_self] at this
  linarith

variable {a : ℝ}

lemma scale_ofFn {n : ℕ} (u : Fin n → Digit) : scale a (List.ofFn u) = ∏ t, scale a [u t] := by
  induction n with
  | zero => simp [scale]
  | succ n ih => rw [List.ofFn_succ, scale, ih (fun t => u t.succ), Fin.prod_univ_succ]; simp [scale]

lemma lamB_ofFn (ha12 : 1/2 < a) {n : ℕ} (u : Fin n → Digit) :
    lamB a u = ∑ t, log (1 / scale a [u t]) := by
  unfold lamB
  rw [scale_ofFn, one_div, log_inv, log_prod (fun t _ => (scale_pos ha12 _).ne'), ← sum_neg_distrib]
  exact sum_congr rfl fun t _ => by rw [one_div, log_inv]

lemma pvec_eq_scale (ha12 : 1/2 < a) (i : Digit) : pvec a i = scale a [i] / (4*a-1) := by
  unfold pvec
  simp only [scale, coeff, mul_one]
  split_ifs
  · rw [abs_of_neg (by linarith)]; ring_nf
  · rw [abs_of_pos (by linarith)]

lemma iidP_pvec_log (ha12 : 1/2 < a) {N : ℕ} (u : Fin N → Digit) :
    -log (iidP (pvec a) N u) = lamB a u + N * log (4*a-1) := by
  have hZ : 0 < 4*a-1 := by linarith
  unfold iidP
  rw [log_prod (fun t _ => (pvec_pos ha12 _).ne'), lamB_ofFn ha12, ← sum_neg_distrib]
  simp only [pvec_eq_scale ha12, log_div (scale_pos ha12 _).ne' hZ.ne', one_div, log_inv]
  have e : ∀ x : Fin N, -(log (scale a [u x]) - log (4*a-1)) =
      -log (scale a [u x]) + log (4*a-1) := fun x => by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma chiA_eq_sum (ha12 : 1/2 < a) : chiA a = ∑ i, pvec a i * log (1 / scale a [i]) := by
  have hZ : 0 < 4*a-1 := by linarith
  have ha : 0 < a := by linarith
  rw [Fin.sum_univ_three]
  simp only [pvec, scale, coeff, show (0:Digit) ≠ 1 by decide, show (2:Digit) ≠ 1 by decide,
    if_true, if_false, mul_one, chiA]
  rw [abs_of_pos ha, abs_of_neg (by linarith : 1 - 2*a < 0), one_div, one_div, log_inv, log_inv,
    show -(1 - 2*a) = 2*a-1 by ring]
  field_simp
  ring

lemma Yb_iid (ha12 : 1/2 < a) (N : ℕ) : Yb a (iidP (pvec a) N) = N * chiA a := by
  classical
  unfold Yb
  simp_rw [lamB_ofFn ha12, mul_sum]
  rw [sum_comm]
  have : ∀ t : Fin N, ∑ u : Fin N → Digit, iidP (pvec a) N u * log (1 / scale a [u t]) =
      chiA a := fun t => by
    rw [chiA_eq_sum ha12]
    exact sum_prod_one (fun _ => pvec a) (fun _ => pvec_sum ha12) t (fun i => log (1 / scale a [i]))
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma boxD_gt_one (ha12 : 1/2 < a) : 1 < boxD a := by
  unfold boxD
  have : 0 < log (4*a-1) / log 3 := div_pos (log_pos (by linarith)) (log_pos (by norm_num))
  linarith

/-- If `h_N < Nχ` then `F(P, H_e(P)) < D_B(a)` for every law `P` on words of length `N`. -/
theorem FP_lt_box (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN1 : 1 ≤ N)
    (hlt : hN a N < N * chiA a) {P : (Fin N → Digit) → ℝ}
    (hP : P ∈ stdSimplex ℝ (Fin N → Digit)) : FP a N P < boxD a := by
  set q := iidP (pvec a) N
  have hq : ∀ u, 0 < q u := fun u => prod_pos fun t _ => pvec_pos ha12 _
  have hq1 : ∑ u, q u = 1 := iidP_sum (pvec_sum ha12) N
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hlZ : 0 < log (4*a-1) := log_pos (by linarith)
  have hX : X N = N * log 3 := rfl
  have hXN : 0 < X N := X_pos (by omega)
  have hbox : boxD a = 1 + N * log (4*a-1) / X N := by
    rw [boxD, hX]; field_simp
  -- the Gibbs inequality
  have hcross : ∑ u, P u * -log (q u) = Yb a P + N * log (4*a-1) := by
    simp only [q, iidP_pvec_log ha12, mul_add, sum_add_distrib, ← sum_mul, hP.2, one_mul]; rfl
  have hG : ent P id ≤ Yb a P + N * log (4*a-1) := by
    rw [ent_id_eq, ← hcross]
    by_cases h : P = q
    · rw [h]; refine le_of_eq ?_
      exact sum_congr rfl fun u _ => by rw [negMulLog]; ring
    · exact (gibbs_strict hP.1 hP.2 hq hq1 h).le
  have hH : ent P id ≤ X N := by
    have := ent_le_log_card hP.1 hP.2 (univ : Finset (Fin N → Digit)) (X := id) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      log_pow] at this
    exact this
  have hYb0 : 0 < Yb a P := lt_of_lt_of_le
    (by have := log_inv_pos (by linarith : 0 < a) ha1; positivity) (Yb_bounds ha12 ha1 hP).1
  unfold FP Ffun
  by_cases hYX : Yb a P < X N
  · have hd : 0 < 1 / Yb a P - 1 / X N := by
      rw [sub_pos]; exact one_div_lt_one_div_of_lt hYb0 hYX
    rw [max_eq_right hd.le]
    have hmin : min (ent P (emap a)) (Yb a P) ≤ Yb a P := min_le_right _ _
    by_cases hPq : P = q
    · -- at the product law the exact map entropy is below `Y`
      have hHe : ent P (emap a) = hN a N := by rw [hPq]; rfl
      have hY : Yb a P = N * chiA a := by rw [hPq]; exact Yb_iid ha12 N
      have hmin' : min (ent P (emap a)) (Yb a P) < Yb a P := by
        rw [hHe, hY, min_eq_left hlt.le]; exact hlt
      have key : (1 / Yb a P - 1 / X N) * min (ent P (emap a)) (Yb a P) <
          (1 / Yb a P - 1 / X N) * Yb a P := mul_lt_mul_of_pos_left hmin' hd
      have e : (1 / Yb a P - 1 / X N) * Yb a P = 1 - Yb a P / X N := by field_simp
      rw [hbox]
      have : ent P id / X N ≤ (Yb a P + N * log (4*a-1)) / X N :=
        div_le_div_of_nonneg_right hG hXN.le
      rw [add_div] at this
      linarith
    · have hGs : ent P id < Yb a P + N * log (4*a-1) := by
        rw [ent_id_eq, ← hcross]; exact gibbs_strict hP.1 hP.2 hq hq1 hPq
      have key : (1 / Yb a P - 1 / X N) * min (ent P (emap a)) (Yb a P) ≤
          (1 / Yb a P - 1 / X N) * Yb a P := mul_le_mul_of_nonneg_left hmin hd.le
      have e : (1 / Yb a P - 1 / X N) * Yb a P = 1 - Yb a P / X N := by field_simp
      rw [hbox]
      have : ent P id / X N < (Yb a P + N * log (4*a-1)) / X N :=
        div_lt_div_of_pos_right hGs hXN
      rw [add_div] at this
      linarith
  · push Not at hYX
    rw [max_eq_left (by rw [sub_nonpos]; exact one_div_le_one_div_of_le hXN hYX), zero_mul,
      add_zero]
    have := boxD_gt_one ha12
    calc ent P id / X N ≤ X N / X N := div_le_div_of_nonneg_right hH hXN.le
      _ = 1 := div_self hXN.ne'
      _ < boxD a := this

/-- **Theorem 6.** For `1/2 < a < 1`, `dim_H G_a = D_B(a)` if and only if `h_N ≥ Nχ` for
every `N ≥ 1`. -/
theorem crit (ha12 : 1/2 < a) (ha1 : a < 1) :
    hdim a = boxD a ↔ ∀ n : ℕ, 1 ≤ n → n * chiA a ≤ hN a n := by
  refine ⟨fun h N hN1 => ?_, box_of_exact ha12 ha1⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP, -, hdle⟩ := lemma5_upper ha12 ha1 hN1
  have h1 := FP_lt_box ha12 ha1 hN1 hlt hP
  have h2 := boxD_gt_one ha12
  have : hdim a < boxD a := lt_of_le_of_lt hdle (max_lt h2 h1)
  rw [h] at this
  exact lt_irrefl _ this

end
end Okamoto
