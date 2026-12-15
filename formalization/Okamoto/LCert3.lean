import Okamoto.LCert2
import Okamoto.Cert3
/-!
# Theorem 10: the certified lower bound at the golden parameter

For the law `(p, q, p)` with `p = g/(4g-1)` the kernel evaluation and its soundness give
`Σ_v E(p a_0(v), q a_1(v), p a_2(v)) ≤ 0.40093353068` over the `6765` stopping words, hence
`I_* ≥ H - 0.40093353068` with `H = χ + log(4g - 1)`.  Lemma 5 with this law gives
`dim_H G_g ≥ H/log 3 + (1/χ - 1/log 3) min(I_*, χ) > 1.34257`.
-/
namespace Okamoto.Golden.LCert
noncomputable section
open Real Okamoto Okamoto.Info Okamoto.Golden.Cert

/-- Entropy of the symmetric law. -/
lemma ent_Pg (p : ℝ) : ent (Pg p) id = negMulLog p + negMulLog (1 - 2 * p) + negMulLog p := by
  rw [ent_id_eq]
  have h : ∑ ω, negMulLog (Pg p ω) = ∑ d : Digit, negMulLog (if d = 1 then 1 - 2 * p else p) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Digit) _ _ (fun ω => rfl)
  rw [h, Fin.sum_univ_three]
  simp only [show (0 : Digit) ≠ 1 by decide, show (2 : Digit) ≠ 1 by decide, if_false, if_true]

/-- Lyapunov exponent of the golden vertical system. -/
lemma gsys_chi {g p : ℝ} (hg : 0 < g) (hgg : g ^ 2 + g = 1) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (gsys hg hgg hp0 hp1).chi = (1 + 2 * (1 - 2 * p)) * -log g := by
  rw [AffSys.chi, sum_letters hp0 hp1, p0, p1, p2, l0, l1, l2]
  have hg1 : 1 / 2 < g := g_half hg hgg
  have hc : |1 - 2 * g| = g ^ 3 := by
    rw [abs_of_neg (by linarith)]; nlinarith
  rw [hc, abs_of_pos hg, one_div, log_inv, one_div, log_inv, log_pow]
  push_cast; ring

/-- The golden law. -/
abbrev gp : ℝ := gg / (4 * gg - 1)

lemma gp_pos : 0 < gp := by
  show 0 < gg / (4 * gg - 1)
  rw [p_eq]; have := sqrt5_gt; positivity

lemma gp_half : gp < 1 / 2 := by
  show gg / (4 * gg - 1) < 1 / 2
  rw [p_eq]; have := (LogNum.sqrt5_bounds).2; linarith

lemma q_cube {g : ℝ} (hgg : g ^ 2 + g = 1) (hZ : 4 * g - 1 ≠ 0) :
    1 - 2 * (g / (4 * g - 1)) = g ^ 3 / (4 * g - 1) := by
  rw [eq_div_iff hZ, sub_mul, mul_assoc, div_mul_cancel₀ _ hZ]
  linear_combination (1 - g) * hgg

/-- **The certified bound on the stopping sum.** -/
theorem golden_E : ((leavesL 18).map fun v => Φv gp (1 - 2 * gp) v).sum ≤
    (484698897178464975356224 : ℝ) / S := by
  have h := sumE_sound gPrm hpl hph hql hqh ⟨hcl, hch⟩ 18 [] (fun l => l)
    (fun v L hB => by simpa using hB) (by rw [gtotal])
  rw [gtotal] at h
  simpa using h

/-- **Information of the golden law.** -/
theorem golden_Istar :
    negMulLog gp + negMulLog (1 - 2 * gp) + negMulLog gp - (484698897178464975356224 : ℝ) / S ≤
      (gsys gg_pos gg_eq gp_pos gp_half).Istar := by
  have h := gsys_Istar_ge gg_pos gg_eq gp_pos gp_half 18
  have hE := golden_E
  unfold Φv at hE
  linarith

/-- `H = χ + log(4g - 1)`. -/
lemma golden_H : negMulLog gp + negMulLog (1 - 2 * gp) + negMulLog gp =
    (1 + 2 * (1 - 2 * gp)) * -log gg + log (4 * gg - 1) := by
  have hg := gg_pos
  have he := gg_eq
  have hZ : 0 < 4 * gg - 1 := by nlinarith
  have hq : 1 - 2 * gp = gg ^ 3 / (4 * gg - 1) := q_cube he hZ.ne'
  have hlp : log gp = log gg - log (4 * gg - 1) := log_div hg.ne' hZ.ne'
  have hlq : log (1 - 2 * gp) = 3 * log gg - log (4 * gg - 1) := by
    rw [hq, log_div (by positivity) hZ.ne', log_pow]; push_cast; ring
  unfold negMulLog
  rw [hlp, hlq]
  have h2 : 2 * gp + (1 - 2 * gp) = 1 := by ring
  linear_combination (log (4 * gg - 1)) * h2 - (log (4 * gg - 1)) * h2

/-- **Theorem 10**, lower bound: `1.34257 < dim_H G_g`. -/
theorem golden_lower_bound : (1.34257 : ℝ) < hdim gg := by
  have L5 := (lemma5_lower (g_half gg_pos gg_eq) (g_lt_one gg_pos gg_eq) le_rfl
    (Pg_nonneg gp_pos gp_half) (Pg_sum gp)).2
  set Sy := gsys gg_pos gg_eq gp_pos gp_half
  have hI := golden_Istar
  have hchi := gsys_chi gg_pos gg_eq gp_pos gp_half
  have hH := golden_H
  unfold Ffun X at L5
  rw [ent_Pg] at L5
  change (negMulLog gp + negMulLog (1 - 2 * gp) + negMulLog gp) / ((1:ℕ) * log 3) +
      max 0 (1 / Sy.chi - 1 / ((1:ℕ) * log 3)) * min Sy.Istar Sy.chi ≤ hdim gg at L5
  rw [hchi] at L5
  simp only [Nat.cast_one, one_mul] at L5
  set H := negMulLog gp + negMulLog (1 - 2 * gp) + negMulLog gp
  set EU : ℝ := (484698897178464975356224 : ℝ) / S
  set lam := -log gg
  set Z := log (4 * gg - 1)
  set L3 := log 3
  set q := 1 - 2 * gp
  obtain ⟨l1, l2⟩ := LogNum.lam_bounds
  obtain ⟨z1, z2⟩ := LogNum.logZ_bounds
  obtain ⟨t1, t2⟩ := LogNum.log3_bounds
  obtain ⟨s1, s2⟩ := LogNum.sqrt5_bounds
  have hlam1 : (0.481211825 : ℝ) < lam := l1
  have hZ1 : (0.3867143766 : ℝ) < Z := z1
  have hL32 : L3 < 1.0986122888 := t2
  have hq : q = (4 - √5) / 11 := q_eq
  have hq1 : (4 - 22360679775 / 10 ^ 10) / 11 < q := by rw [hq]; linarith
  have hq2 : q < (4 - 22360679774 / 10 ^ 10) / 11 := by rw [hq]; linarith
  have hEU : EU = (484698897178464975356224 : ℝ) / 2 ^ 80 := by simp only [EU, S]; norm_num
  have hEU1 : (0.4009335306 : ℝ) < EU := by rw [hEU]; norm_num
  have hEU2 : EU < (0.4009335307 : ℝ) := by rw [hEU]; norm_num
  set χ := (1 + 2 * q) * lam
  have hχlo : (1 + 2 * ((4 - 22360679775 / 10 ^ 10) / 11)) * 0.481211825 ≤ χ :=
    mul_le_mul (by linarith) hlam1.le (by norm_num) (by linarith)
  have hχpos : 0 < χ := lt_of_lt_of_le (by norm_num) hχlo
  have hχhi : χ < 0.64 := by
    have hlam2 : lam < 0.4812118251 := l2
    have : χ < (1 + 2 * ((4 - 22360679774 / 10 ^ 10) / 11)) * 0.4812118251 :=
      mul_lt_mul'' (by linarith) hlam2 (by linarith) (by linarith)
    norm_num at this ⊢; linarith
  have hL3pos : 0 < L3 := by linarith
  have hHeq : H = χ + Z := hH
  -- the coefficient
  have hcoef : 0 < 1 / χ - 1 / L3 := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hχpos (by linarith)
  rw [max_eq_right hcoef.le] at L5
  -- the information
  have hmin : H - EU ≤ min Sy.Istar χ := le_min hI (by rw [hHeq]; linarith)
  have hL5 : H / L3 + (1 / χ - 1 / L3) * (H - EU) ≤ hdim gg := by
    have := mul_le_mul_of_nonneg_left hmin hcoef.le
    linarith
  have hform : H / L3 + (1 / χ - 1 / L3) * (H - EU) = 1 + (Z - EU) / χ + EU / L3 := by
    rw [hHeq]; field_simp; ring
  rw [hform] at hL5
  -- numerical bounds
  have hb1 : (0.3867143766 - 0.4009335307) / ((1 + 2 * ((4 - 22360679775 / 10 ^ 10) / 11)) *
      0.481211825) ≤ (Z - EU) / χ := by
    have hn : (0.3867143766 : ℝ) - 0.4009335307 ≤ Z - EU := by linarith
    have hχlo' : (0:ℝ) < (1 + 2 * ((4 - 22360679775 / 10 ^ 10) / 11)) * 0.481211825 := by
      norm_num
    rw [div_le_div_iff₀ hχlo' hχpos]
    nlinarith
  have hb2 : (0.4009335306 : ℝ) / 1.0986122888 ≤ EU / L3 := by
    rw [div_le_div_iff₀ (by norm_num) hL3pos]; nlinarith
  have hnum : (1.34257 : ℝ) < 1 + (0.3867143766 - 0.4009335307) /
      ((1 + 2 * ((4 - 22360679775 / 10 ^ 10) / 11)) * 0.481211825) + 0.4009335306 / 1.0986122888 := by
    norm_num
  linarith

end
end Okamoto.Golden.LCert
