import Okamoto.UpperBlocks

/-! # Lemma 5, upper bound, and Theorem 6

`dim_H G_a ≤ U_N = max(1, max_P F(P, H_e(P)))` for every `N ≥ 1`, the maximum
being attained on the simplex of laws on words of length `N`. Consequently
`dim_H G_a = D_B(a)` if and only if `h_N ≥ Nχ` for every `N ≥ 1` (Theorem 6). -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

variable {a : ℝ}

/-- `F(P, H_e(P))` for a law on words of length `N`. -/
def FP (a : ℝ) (N : ℕ) (P : (Fin N → Digit) → ℝ) : ℝ :=
  Ffun N (ent P id) (Yb a P) (ent P (emap a))

/-- The constant in the block comparison. -/
def CU (a : ℝ) (N : ℕ) : ℝ :=
  1 + N * log (1 / (2*a-1)) / X N + (N * log (1 / (2*a-1)) + X N + log 2) / (N * log (1 / a))

lemma upper_algebra {X0 Xl Yl H He Y HW HJ C1 C5 c0 : ℝ} {m : ℕ} (hm : 1 ≤ m) (hX0 : 0 < X0)
    (hXl1 : m * X0 ≤ Xl) (hXl2 : Xl ≤ (m + 1) * X0) (hYl0 : m * Y ≤ Yl) (hYl1 : Yl ≤ m * Y + C1)
    (hY0 : 0 < Y) (hYmax : Y ≤ C5) (hc0 : 0 < c0) (hYlmin : m * c0 ≤ Yl) (hYX : Yl < Xl)
    (hH0 : 0 ≤ H) (hHe0 : 0 ≤ He) (hHW : HW ≤ m * H + X0) (hHJ1 : HJ ≤ m * He + X0)
    (hHJ2 : HJ ≤ Yl + log 2) (hHJ0 : 0 ≤ HJ) (hC1 : 0 ≤ C1) :
    HW / Xl + (1 / Yl - 1 / Xl) * HJ ≤
      H / X0 + max 0 (1 / Y - 1 / X0) * min He Y + (1 + C5 / X0 + (C1 + X0 + log 2) / c0) / m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hYl : 0 < Yl := lt_of_lt_of_le (by positivity) hYlmin
  have hXl : 0 < Xl := hYl.trans hYX
  have hl2 : 0 < log 2 := log_pos one_lt_two
  -- first term
  have T1 : HW / Xl ≤ H / X0 + 1 / m := by
    calc HW / Xl ≤ (m * H + X0) / Xl := div_le_div_of_nonneg_right hHW hXl.le
      _ ≤ (m * H + X0) / (m * X0) := div_le_div_of_nonneg_left (by positivity) (by positivity) hXl1
      _ = H / X0 + 1 / m := by field_simp
  -- second term
  set d := 1 / Yl - 1 / Xl
  have hd0 : 0 ≤ d := by rw [sub_nonneg]; exact one_div_le_one_div_of_le hYl hYX.le
  have hdle : d ≤ 1 / Yl := by have : 0 < 1 / Xl := by positivity
                               linarith
  set C4 := C1 + X0 + log 2
  have hmin : HJ ≤ m * min He Y + C4 := by
    rcases le_total He Y with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hmin0 : 0 ≤ min He Y := le_min hHe0 hY0.le
  have hdm : d * m ≤ max 0 (1 / Y - 1 / X0) + 1 / (m * X0) := by
    have e1 : (m:ℝ) / Yl ≤ 1 / Y := by
      rw [div_le_div_iff₀ hYl hY0]; linarith
    have e2 : (m:ℝ) / ((m + 1) * X0) ≤ m / Xl := div_le_div_of_nonneg_left hm0.le hXl hXl2
    have e3 : (1:ℝ) / X0 - m / ((m + 1) * X0) ≤ 1 / (m * X0) := by
      rw [div_sub_div _ _ hX0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have : d * m = m / Yl - m / Xl := by simp only [d]; ring
    rw [this]
    have := le_max_right 0 (1 / Y - 1 / X0)
    linarith
  have T2a : d * (m * min He Y) ≤ max 0 (1 / Y - 1 / X0) * min He Y + C5 / (m * X0) := by
    calc d * (m * min He Y) = (d * m) * min He Y := by ring
      _ ≤ (max 0 (1 / Y - 1 / X0) + 1 / (m * X0)) * min He Y :=
          mul_le_mul_of_nonneg_right hdm hmin0
      _ = max 0 (1 / Y - 1 / X0) * min He Y + min He Y / (m * X0) := by ring
      _ ≤ max 0 (1 / Y - 1 / X0) * min He Y + C5 / (m * X0) := by
          gcongr
          exact (min_le_right _ _).trans hYmax
  have hC4 : 0 ≤ C4 := by positivity
  have T2b : d * C4 ≤ C4 / (m * c0) := by
    calc d * C4 ≤ (1 / Yl) * C4 := mul_le_mul_of_nonneg_right hdle hC4
      _ = C4 / Yl := by ring
      _ ≤ C4 / (m * c0) := div_le_div_of_nonneg_left hC4 (by positivity) hYlmin
  have T2 : d * HJ ≤ d * (m * min He Y) + d * C4 := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hmin hd0
  have hfin : (1 + C5 / X0 + C4 / c0) / m = 1 / m + C5 / (m * X0) + C4 / (m * c0) := by
    field_simp
  rw [hfin]
  linarith

lemma Yb_bounds (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} {P : (Fin N → Digit) → ℝ}
    (hP : P ∈ stdSimplex ℝ (Fin N → Digit)) :
    N * log (1 / a) ≤ Yb a P ∧ Yb a P ≤ N * log (1 / (2*a-1)) := by
  unfold Yb
  constructor
  · calc (N:ℝ) * log (1 / a) = ∑ u, P u * (N * log (1 / a)) := by rw [← sum_mul, hP.2, one_mul]
      _ ≤ ∑ u, P u * lamB a u :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (lamB_bounds ha12 ha1 u).1 (hP.1 u)
  · calc ∑ u, P u * lamB a u ≤ ∑ u, P u * (N * log (1 / (2*a-1))) :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (lamB_bounds ha12 ha1 u).2 (hP.1 u)
      _ = N * log (1 / (2*a-1)) := by rw [← sum_mul, hP.2, one_mul]

lemma log_inv_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < log (1 / x) := by
  rw [one_div, log_inv]; linarith [log_neg h0 h1]

/-- Each row term of the finite formula is at most `F(P, H_e(P)) + C/m` for some law `P`
on words of length `N`. -/
theorem row_term_le (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) {m r k : ℕ}
    (hm : 1 ≤ m) (hr : r < N) (hk : k ≤ m * N + r) (hY : Y a (m * N + r) k < X (m * N + r)) :
    ∃ P ∈ stdSimplex ℝ (Fin N → Digit),
      log (pressure a (m * N + r) k) / Y a (m * N + r) k ≤ FP a N P + CU a N / m := by
  set l := m * N + r
  have hl : 0 < l := by simp only [l]; positivity
  have hne := W_nonempty (n := l) hk
  set Q := gibbsQ a N m r k
  have hQ : ∀ q, 0 ≤ Q q := gibbsQ_nonneg hne
  have hQ1 : ∑ q, Q q = 1 := gibbsQ_sum hne
  have hsupp : ∀ q, Q q ≠ 0 → wordBR q ∈ W l k := fun q h => gibbsQ_pos_mem h
  set P := avgMarg Q
  have hPs : P ∈ stdSimplex ℝ (Fin N → Digit) := avgMarg_simplex hQ hQ1 hm
  refine ⟨P, hPs, ?_⟩
  rw [← gibbs_identity ha12 ha1 hl hne]
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hXN : 0 < X N := X_pos (by omega)
  have hla := log_inv_pos (by linarith : 0 < a) ha1
  have hlc := log_inv_pos (by linarith : 0 < 2*a-1) (by linarith)
  have hXl : X l = m * X N + r * log 3 := by simp only [X, l]; push_cast; ring
  have hr' : (r:ℝ) < N := by exact_mod_cast hr
  obtain ⟨hY1, hY2⟩ := Y_block_rel hQ hQ1 hm ha12 ha1 hsupp
  obtain ⟨hYb1, hYb2⟩ := Yb_bounds ha12 ha1 hPs
  have hYlmin : m * (N * log (1 / a)) ≤ Y a l k := by
    have := Y_ge ha12 ha1 hk
    rw [one_div, log_inv]
    have : (m:ℝ) * N ≤ l := by simp only [l]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    nlinarith [log_neg (by linarith : 0 < a) ha1]
  have hPnn : ∀ u, 0 ≤ P u := hPs.1
  have hP1 : ∑ u, P u = 1 := hPs.2
  have hwl := ent_word_le hQ hQ1 hm
  have hrl := ent_row_le hQ hQ1 hm (a := a) l k
  have hry := ent_row_le_Y hQ hQ1 ha12 ha1 hk hsupp
  have hXN' : X N = N * log 3 := rfl
  have hr3 : (r:ℝ) * log 3 ≤ X N := by
    rw [hXN']; exact mul_le_mul_of_nonneg_right hr'.le hl3.le
  have hr3' : 0 ≤ (r:ℝ) * log 3 := by positivity
  have hrc : (r:ℝ) * log (1 / (2*a-1)) ≤ N * log (1 / (2*a-1)) :=
    mul_le_mul_of_nonneg_right hr'.le hlc.le
  have hYb0 : 0 < Yb a P := lt_of_lt_of_le (by positivity) hYb1
  unfold FP Ffun CU
  refine upper_algebra (C1 := N * log (1 / (2*a-1))) (C5 := N * log (1 / (2*a-1)))
    (c0 := N * log (1 / a)) hm hXN (by rw [hXl]; linarith) (by rw [hXl]; linarith) hY1
    (by linarith) hYb0 hYb2 (by positivity) hYlmin hY
    (ent_nonneg hPnn hP1) (ent_nonneg hPnn hP1) (by linarith) (by linarith)
    (by linarith [hry]) (ent_nonneg hQ hQ1) (by positivity)

lemma CU_nonneg (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) : 0 ≤ CU a N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hla := log_inv_pos (by linarith : 0 < a) ha1
  have hlc := log_inv_pos (by linarith : 0 < 2*a-1) (by linarith)
  have hXN : 0 < X N := X_pos (by omega)
  have := log_pos one_lt_two
  unfold CU; positivity

lemma continuousOn_FP (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (FP a N) (stdSimplex ℝ (Fin N → Digit)) := by
  classical
  have hcont : ∀ {β : Type} [DecidableEq β] (g : (Fin N → Digit) → β),
      Continuous fun P : (Fin N → Digit) → ℝ => ent P g := by
    intro β _ g
    unfold ent mass
    exact continuous_finset_sum _ fun y _ => continuous_negMulLog.comp
      (continuous_finset_sum _ fun ω _ => continuous_apply ω)
  have hY : Continuous fun P : (Fin N → Digit) → ℝ => Yb a P := by
    unfold Yb
    exact continuous_finset_sum _ fun u _ => (continuous_apply u).mul continuous_const
  have hY0 : ∀ P ∈ stdSimplex ℝ (Fin N → Digit), Yb a P ≠ 0 := fun P hP => by
    have := (Yb_bounds ha12 ha1 hP).1
    have hla := log_inv_pos (by linarith : 0 < a) ha1
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    exact (lt_of_lt_of_le (by positivity) this).ne'
  unfold FP Ffun
  refine ((hcont id).continuousOn.div_const _).add ?_
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_const.sup ((continuousOn_const.div hY.continuousOn hY0).sub continuousOn_const)
  · exact (hcont (emap a)).continuousOn.inf hY.continuousOn

/-- **Lemma 5, upper bound.** For every `N ≥ 1` there is a law `P` on words of length `N`
maximizing `F(P, H_e(P))`, and `dim_H G_a ≤ max(1, F(P, H_e(P)))`. -/
theorem lemma5_upper (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ P ∈ stdSimplex ℝ (Fin N → Digit),
      (∀ P' ∈ stdSimplex ℝ (Fin N → Digit), FP a N P' ≤ FP a N P) ∧ hdim a ≤ max 1 (FP a N P) := by
  have hq : iidP (pvec a) N ∈ stdSimplex ℝ (Fin N → Digit) :=
    ⟨iidP_nonneg (pvec_nonneg ha12) N, iidP_sum (pvec_sum ha12) N⟩
  obtain ⟨P, hPs, hmax⟩ := (isCompact_stdSimplex ℝ (Fin N → Digit)).exists_isMaxOn ⟨_, hq⟩
    (continuousOn_FP ha12 ha1 hN)
  refine ⟨P, hPs, fun P' hP' => hmax hP', ?_⟩
  have hCU := CU_nonneg ha12 ha1 hN
  have hD : ∀ l, N ≤ l → D a l ≤ max 1 (FP a N P) + CU a N / (l / N : ℕ) := by
    intro l hl
    obtain ⟨m, r, rfl, hr⟩ : ∃ m r, l = m * N + r ∧ r < N :=
      ⟨l / N, l % N, (Nat.div_add_mod' l N).symm, Nat.mod_lt l (by omega)⟩
    have hm : 1 ≤ m := by
      by_contra h; push Not at h; interval_cases m; omega
    have hdiv : (m * N + r) / N = m := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    rw [hdiv]
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    rw [D_le_iff]
    refine ⟨le_trans (le_max_left _ _) (le_add_of_nonneg_right (by positivity)), fun k hk hY => ?_⟩
    obtain ⟨P', hP', hle⟩ := row_term_le ha12 ha1 hN hm hr hk hY
    calc _ ≤ FP a N P' + CU a N / m := hle
      _ ≤ max 1 (FP a N P) + CU a N / m := by
          gcongr; exact le_trans (hmax hP') (le_max_right _ _)
  have hdivt : Tendsto (fun l : ℕ => l / N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * N, fun l hl => (Nat.le_div_iff_mul_le (by omega)).mpr hl⟩
  have hR : Tendsto (fun l : ℕ => max 1 (FP a N P) + CU a N / ((l / N : ℕ) : ℝ)) atTop
      (𝓝 (max 1 (FP a N P) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp hdivt))
  rw [add_zero] at hR
  exact le_of_tendsto_of_tendsto (dimension_limit ha12 ha1) hR
    ((eventually_ge_atTop N).mono fun l hl => hD l hl)

end
end Okamoto
