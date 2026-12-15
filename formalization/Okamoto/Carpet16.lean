import Okamoto.Carpet15
import Mathlib.Analysis.PSeries
/-!
# Theorem 2, upper bound: `dim_H K ≤ limsup P_n`

If `P_n ≤ s − 2γ` eventually and `s < dim_H K`, the tree lemma gives masses with
`μ(B(z,r)) ≤ C r^s` down to any scale.  The bad masses are summable, so for large `n₀` a good
atom exists on `[n₀, C₀^L n₀]`, and the chain along it is impossible.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

/-- Tails of a nonnegative summable sequence are eventually small, uniformly in the end. -/
lemma tail_small {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n0 in atTop, ∀ n1, ∑ n ∈ Finset.Icc n0 n1, f n < ε := by
  filter_upwards [(tendsto_sum_nat_add f).eventually (gt_mem_nhds hε)] with n0 hn0 n1
  have hs : Summable fun k => f (k + n0) := (summable_nat_add_iff n0).mpr hf
  calc ∑ n ∈ Finset.Icc n0 n1, f n = ∑ k ∈ Finset.range (n1 + 1 - n0), f (k + n0) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
    _ ≤ ∑' k, f (k + n0) := hs.sum_le_tsum _ fun k _ => hf0 _
    _ < ε := hn0

lemma eventually_log_div {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, log n / n ≤ c := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (ge_mem_nhds hc)] with n hn
  simpa using hn

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)

/-- The bad-mass bound at length `n`. -/
def badb (C γ : ℝ) (A : ℕ) (n : ℕ) : ℝ :=
  (S.tys n).card * (5 * C / (n:ℝ) ^ A + 1 / (n:ℝ) ^ A +
    2 * C * exp (2 * S.bet) * exp (-(2 * γ * S.alp * n)))

lemma badb_nonneg {C γ : ℝ} (hC : 0 ≤ C) (A n : ℕ) : 0 ≤ S.badb C γ A n := by
  unfold badb; positivity

lemma summable_badb {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    Summable (S.badb C γ (Fintype.card (ι × Bool) + 2)) := by
  set d := Fintype.card (ι × Bool)
  set c := 2 * γ * S.alp
  have hc : 0 < c := by have := S.alp_pos; positivity
  set K := 2 * C * exp (2 * S.bet)
  have hK : 0 ≤ K := by positivity
  have s1 : Summable fun n : ℕ => (2:ℝ) ^ d * (5 * C + 1) * (1 / (n:ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  have s2 : Summable fun n : ℕ => K * exp c * (((n + 1 : ℕ) : ℝ) ^ d * exp (-c * ((n + 1 : ℕ) : ℝ))) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul d hc)).mul_left _
  refine (s1.add s2).of_nonneg_of_le (fun n => S.badb_nonneg hC _ n) fun n => ?_
  have hcard : ((S.tys n).card : ℝ) ≤ ((n:ℝ) + 1) ^ d := by exact_mod_cast S.card_tys n
  unfold badb
  have e1 : 5 * C / (n:ℝ) ^ (d + 2) + 1 / (n:ℝ) ^ (d + 2) = (5 * C + 1) / (n:ℝ) ^ (d + 2) := by
    ring
  rw [e1]
  have hb0 : 0 ≤ (5 * C + 1) / (n:ℝ) ^ (d + 2) + K * exp (-(c * n)) := by positivity
  calc ((S.tys n).card : ℝ) * ((5 * C + 1) / (n:ℝ) ^ (d + 2) + K * exp (-(c * n)))
      ≤ ((n:ℝ) + 1) ^ d * ((5 * C + 1) / (n:ℝ) ^ (d + 2) + K * exp (-(c * n))) :=
        mul_le_mul_of_nonneg_right hcard hb0
    _ = ((n:ℝ) + 1) ^ d * (5 * C + 1) / (n:ℝ) ^ (d + 2) +
          K * exp c * (((n:ℝ) + 1) ^ d * exp (-c * ((n:ℝ) + 1))) := by
        rw [show -c * ((n:ℝ) + 1) = -(c * n) + -c by ring, exp_add, exp_neg c]
        field_simp
    _ ≤ (2:ℝ) ^ d * (5 * C + 1) * (1 / (n:ℝ) ^ 2) +
          K * exp c * (((n + 1 : ℕ) : ℝ) ^ d * exp (-c * ((n + 1 : ℕ) : ℝ))) := by
        push_cast
        refine add_le_add ?_ le_rfl
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0; simp
        · have hn : (1:ℝ) ≤ n := by exact_mod_cast hpos
          have hn0 : (0:ℝ) < n := by linarith
          have h2 : ((n:ℝ) + 1) ^ d ≤ (2 * n) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          rw [div_le_iff₀ (by positivity)]
          have : (2:ℝ) ^ d * (5 * C + 1) * (1 / (n:ℝ) ^ 2) * ((n:ℝ) ^ (d + 2)) =
              (2:ℝ) ^ d * (n:ℝ) ^ d * (5 * C + 1) := by
            field_simp; ring
          rw [this]
          have h5 : 0 ≤ 5 * C + 1 := by linarith
          rw [mul_pow] at h2
          nlinarith

/-- **The upper bound.** -/
theorem dimH_le_of_eventually {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hP : ∀ᶠ n in atTop, S.Pn n ≤ s - 2 * γ) : dimH S.K ≤ ENNReal.ofReal s := by
  by_contra hcon
  have hdim : ENNReal.ofReal s < dimH S.K := not_le.mp hcon
  obtain ⟨C, hC, hμex⟩ := tree_lemma S.K_sub hs hdim
  set d := Fintype.card (ι × Bool)
  set A := d + 2
  obtain ⟨L, hL⟩ := exists_nat_gt (S.bmax / (γ / 2))
  have hL' : S.bmax < L * (γ / 2) := by rwa [div_lt_iff₀ (by positivity)] at hL
  have hα := S.alp_pos
  -- the eventual requirements
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hP
  set gm := min γ 1
  have hgm : 0 < gm := lt_min hγ one_pos
  have hcA : 0 < gm * S.alp / (2 * A + 1) := by positivity
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (eventually_log_div hcA)
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp (tail_small (S.badb_nonneg hC.le A)
    (S.summable_badb hC.le hγ) one_pos)
  obtain ⟨N4, hN4⟩ := exists_nat_gt (2 * (log 2 + S.bet) * (S.bmax + γ) / γ / S.alp)
  set n0 := max (max N1 N2) (max N3 (max N4 1))
  have hn01 : 1 ≤ n0 := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hN1' : N1 ≤ n0 := (le_max_left _ _).trans (le_max_left _ _)
  have hN2' : N2 ≤ n0 := (le_max_right _ _).trans (le_max_left _ _)
  have hN3' : N3 ≤ n0 := (le_max_left _ _).trans (le_max_right _ _)
  have hN4' : N4 ≤ n0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set n1 := S.C0 ^ L * n0
  -- the scale
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (pow_pos S.rmin_pos n1) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨μ, hμ0, hsupp, htot, hball⟩ := hμex D
  have hq : ∀ n, n0 ≤ n → A * log n / (n * S.alp) ≤ gm / 2 := by
    intro n hn
    have h := hN2 n (hN2'.trans hn)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn01.trans hn
    have e : (A:ℝ) * log n / (n * S.alp) = A / S.alp * (log n / n) := by field_simp
    rw [e]
    calc (A:ℝ) / S.alp * (log n / n) ≤ A / S.alp * (gm * S.alp / (2 * A + 1)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = gm * (A / (2 * A + 1)) := by field_simp
      _ ≤ gm * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hgm.le
          rw [div_le_iff₀ (by positivity)]; linarith
      _ = gm / 2 := by ring
  have hAn : ∀ n, n0 ≤ n → 2 * A * log n / (n * S.alp) ≤ γ := by
    intro n hn
    have := hq n hn
    have e : 2 * (A:ℝ) * log n / (n * S.alp) = 2 * (A * log n / (n * S.alp)) := by ring
    rw [e]; linarith [min_le_left γ 1]
  have hBn : ∀ n, n0 ≤ n → A * log n / (n * S.alp) ≤ 1 := fun n hn => by
    linarith [hq n hn, min_le_right γ 1]
  have hXn : ∀ n, n0 ≤ n → 2 * (log 2 + S.bet) * (S.bmax + γ) / γ ≤ n * S.alp := by
    intro n hn
    have h1 : (N4:ℝ) ≤ n := by exact_mod_cast hN4'.trans hn
    have h2 := hN4
    rw [div_lt_iff₀ hα] at h2
    nlinarith
  -- a good atom
  have hrlo : side D ≤ S.rmin ^ n1 := by unfold side; exact hD.le
  obtain ⟨ω, hz, hgood⟩ := S.exists_good hμ0 htot hC.le hball hsupp hn01 hrlo hγ
    (fun n hn => hN1 n (hN1'.trans (Finset.mem_Icc.mp hn).1)) A
    (by simpa [badb] using hN3 n0 hN3' n1)
  exact S.chain_false hμ0 htot hz hgood hγ hL' hn01 le_rfl
    (fun n hn => hN1 n (hN1'.trans (Finset.mem_Icc.mp hn).1)) hAn hBn hXn

end PSys
end Carpet
end
end Okamoto
