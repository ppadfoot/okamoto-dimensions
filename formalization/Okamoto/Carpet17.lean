import Okamoto.Carpet16
/-!
# Theorem 2

For every planar system whose linear parts have one nonzero entry in each row and column,
`dim_H K = lim_n P_n`, `P_n ≤ dim_H K + O(log(n+1)/n)`, and homogeneous diagonal subsystems of
iterates with separated rectangles carry uniform Bernoulli measures whose sets of positive mass
have Hausdorff dimension arbitrarily close to `dim_H K`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)

lemma dimH_K_ne_top : dimH S.K ≠ ⊤ := by
  have h : dimH (univ : Set Plane) = 2 := by
    rw [Real.dimH_univ_eq_finrank]; simp
  exact ne_top_of_le_ne_top (by rw [h]; exact ENNReal.ofNat_ne_top) (dimH_mono (subset_univ _))

lemma Pn_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ S.Pn n := by
  obtain ⟨c, hc, he⟩ := S.exists_Pn n
  rw [he]; exact S.Pt_nonneg hn hc

/-- The constant of the error term. -/
def Ce : ℝ :=
  1 / S.alp + (log (32 * ((Fintype.card ι : ℝ) + 1)) / S.alp +
    2 * log (Fintype.card ι) * S.bet / S.alp ^ 2) / log 2

lemma Er_le {n : ℕ} (hn : 1 ≤ n) : S.Er n ≤ S.Ce * log ((n:ℝ) + 1) / n := by
  have hα := S.alp_pos
  have hcard : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hln : log 2 ≤ log ((n:ℝ) + 1) := log_le_log (by norm_num) (by linarith)
  set K1 := log (32 * ((Fintype.card ι : ℝ) + 1)) / S.alp +
    2 * log (Fintype.card ι) * S.bet / S.alp ^ 2
  have hK1 : 0 ≤ K1 := by
    have : 0 ≤ log (32 * ((Fintype.card ι : ℝ) + 1)) := log_nonneg (by linarith)
    have : 0 ≤ log (Fintype.card ι : ℝ) := log_nonneg hcard
    have := S.alp_pos.le.trans S.alp_le_bet
    positivity
  have h1 : log (32 * (((n * Fintype.card ι : ℕ) : ℝ) + 1)) ≤
      log (32 * ((Fintype.card ι : ℝ) + 1)) + log ((n:ℝ) + 1) := by
    rw [← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    push_cast; nlinarith
  unfold Er Ce
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have h2 : K1 ≤ K1 / log 2 * log ((n:ℝ) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; nlinarith
  have h3 : log (32 * (((n * Fintype.card ι : ℕ) : ℝ) + 1)) / S.alp ≤
      log (32 * ((Fintype.card ι : ℝ) + 1)) / S.alp + 1 / S.alp * log ((n:ℝ) + 1) := by
    rw [div_add' _ _ _ hα.ne', div_le_div_iff_of_pos_right hα]
    have : 1 / S.alp * log ((n:ℝ) + 1) * S.alp = log ((n:ℝ) + 1) := by field_simp
    linarith
  have e : (1 / S.alp + K1 / log 2) * log ((n:ℝ) + 1) =
      1 / S.alp * log ((n:ℝ) + 1) + K1 / log 2 * log ((n:ℝ) + 1) := by ring
  rw [e]
  linarith

lemma tendsto_Er : Tendsto S.Er atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => S.Ce * (log ((n:ℝ) + 1) / ((n:ℝ) + 1)) * (((n:ℝ) + 1) / n))
      atTop (𝓝 (S.Ce * 0 * 1)) := by
    refine (tendsto_const_nhds.mul ?_).mul ?_
    · have := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
      simp only [pow_one, one_mul, add_zero] at this
      exact this
    · have : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0:ℝ) < n := by exact_mod_cast hn
      field_simp
  rw [mul_zero, zero_mul] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hα := S.alp_pos
    have : 0 ≤ log (32 * (((n * Fintype.card ι : ℕ) : ℝ) + 1)) := log_nonneg (by
      have : (0:ℝ) ≤ ((n * Fintype.card ι : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
    have : 0 ≤ log (Fintype.card ι : ℝ) := log_nonneg (by exact_mod_cast Fintype.card_pos)
    have := S.alp_pos.le.trans S.alp_le_bet
    unfold Er; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine (S.Er_le hn).trans (le_of_eq ?_)
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp

/-- Some finite exponent is close to the dimension. -/
lemma exists_close {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ (dimH S.K).toReal) :
    ∃ n, 1 ≤ n ∧ (dimH S.K).toReal - ε ≤ S.Pn n - S.Er n := by
  set δ := (dimH S.K).toReal
  by_contra hno
  push Not at hno
  have hev : ∀ᶠ n in atTop, S.Pn n ≤ (δ - ε / 2) - 2 * (ε / 8) := by
    filter_upwards [S.tendsto_Er.eventually (gt_mem_nhds (show (0:ℝ) < ε / 4 by positivity)),
      eventually_ge_atTop 1] with n h1 h2
    have := hno n h2
    linarith
  have hup := S.dimH_le_of_eventually (by linarith) (by positivity) hev
  have hδ : dimH S.K = ENNReal.ofReal δ := (ENNReal.ofReal_toReal S.dimH_K_ne_top).symm
  rw [hδ, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hup
  linarith

/-- **Theorem 2.** -/
theorem theorem2 :
    Tendsto S.Pn atTop (𝓝 (dimH S.K).toReal) ∧
    (∃ C : ℝ, ∀ n, 1 ≤ n → S.Pn n ≤ (dimH S.K).toReal + C * log ((n:ℝ) + 1) / n) ∧
    (∀ ε > 0, ∃ (B L : ℕ) (_ : NeZero B) (_ : NeZero L) (T : DSys B L)
      (ws : Fin B × Fin L → List ι), (∀ v, T.F v = S.wmap (ws v)) ∧ T.K ⊆ S.K ∧
      ∀ E : Set Plane, T.mu E ≠ 0 → ENNReal.ofReal ((dimH S.K).toReal - ε) ≤ dimH E) := by
  set δ := (dimH S.K).toReal
  have hδ : dimH S.K = ENNReal.ofReal δ := (ENNReal.ofReal_toReal S.dimH_K_ne_top).symm
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
  have hlow : ∀ n, 1 ≤ n → S.Pn n - S.Er n ≤ δ := by
    intro n hn
    have := S.Pn_sub_Er_le hn
    rw [hδ] at this
    exact (ENNReal.ofReal_le_ofReal_iff hδ0).mp this
  refine ⟨?_, ⟨S.Ce, fun n hn => by linarith [hlow n hn, S.Er_le hn]⟩, ?_⟩
  · -- the limit
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hup : ∀ᶠ n in atTop, S.Pn n < δ + ε := by
      filter_upwards [S.tendsto_Er.eventually (gt_mem_nhds hε), eventually_ge_atTop 1]
        with n h1 h2
      linarith [hlow n h2]
    have hdown : ∀ᶠ N in atTop, δ - ε < S.Pn N := by
      by_cases hsmall : ε / 2 ≤ δ
      · obtain ⟨n, hn, hclose⟩ := S.exists_close (show 0 < ε / 2 by positivity) hsmall
        filter_upwards [S.persist hn (show 0 < ε / 4 by positivity)] with N hN
        linarith
      · filter_upwards [eventually_ge_atTop 1] with N hN
        linarith [S.Pn_nonneg hN]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hup.and hdown)
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(hN n hn).1, (hN n hn).2]⟩
  · -- the measures
    intro ε hε
    obtain ⟨n, hn, hclose⟩ : ∃ n, 1 ≤ n ∧ δ - ε ≤ max (S.Pn n - S.Er n) 0 := by
      by_cases h : ε ≤ δ
      · obtain ⟨n, hn, h'⟩ := S.exists_close hε h
        exact ⟨n, hn, h'.trans (le_max_left _ _)⟩
      · exact ⟨1, le_rfl, by push Not at h; linarith [le_max_right (S.Pn 1 - S.Er 1) 0]⟩
    obtain ⟨c, hc, he⟩ := S.exists_Pn n
    obtain ⟨B, L, hB, hL, T, ws, n', hF, -, -, -, -, h1, -⟩ := S.exists_dsys hn hc
    refine ⟨B, L, hB, hL, T, ws, hF, S.dsys_K_sub T ws hF, fun E hE => ?_⟩
    refine le_trans ?_ (T.dimH_ge hE)
    rcases le_total (S.Pn n - S.Er n) 0 with h0 | h0
    · rw [max_eq_right h0] at hclose
      rw [ENNReal.ofReal_of_nonpos hclose]; exact zero_le
    · rw [max_eq_left h0] at hclose
      exact ENNReal.ofReal_le_ofReal (by rw [he] at hclose; linarith)

end PSys
end Carpet
end
end Okamoto
