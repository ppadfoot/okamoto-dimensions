import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- The scale cancellation from Section 3 and the finite descent from Section 2.
   No infinite sums or hypotheses about contraction ratios are used. -/
namespace Okamoto
open Finset

theorem swap_windows (f : ℕ → ℝ) (J K : ℕ) :
    (∑ j ∈ range J, (f (j+K) - f j)) =
      ∑ i ∈ range K, (f (i+J) - f i) := by
  have h := Finset.sum_range_add f K J
  have h' := Finset.sum_range_add f J K
  rw [Nat.add_comm K J] at h
  simp only [Finset.sum_sub_distrib, show (fun j => f (j+K)) = (fun j => f (K+j))
               from funext (fun j => congrArg f (Nat.add_comm j K)),
             show (fun i => f (i+J)) = (fun i => f (J+i))
               from funext (fun i => congrArg f (Nat.add_comm i J))]
  linarith

/-- K is twice the half-width. The right side has no dependence on depth J. -/
theorem uniform_window_bound (f : ℕ → ℝ) (J K : ℕ) (I ε : ℝ)
    (lo : ∀ i, I - ε ≤ f i) (hi : ∀ i, f i ≤ I) :
    (∑ j ∈ range J, (f (j+K) - f j)) ≤ (K : ℝ) * ε := by
  rw [swap_windows]
  calc
    _ ≤ ∑ _i ∈ range K, ε := by
      exact Finset.sum_le_sum (fun i _ => sub_le_iff_le_add.mpr (by
        linarith only [lo i, hi (i+J)]))
    _ = _ := by simp

/-- A finite obstruction to a persistent rise in the normalized projection cost. -/
theorem finite_rise (b : ℕ → ℝ) (N C L : ℕ) (δ : ℝ)
    (hC : 1 ≤ C) (hL : (3:ℝ) < L * δ)
    (bounds : ∀ n, N ≤ n → n ≤ C^L*N → 0 ≤ b n ∧ b n ≤ 3)
    (step : ∀ n, N ≤ n → C*n ≤ C^L*N →
        ∃ m, n ≤ m ∧ m ≤ C*n ∧ b n + δ ≤ b m) : False := by
  have go : ∀ i, i ≤ L → ∃ n, N ≤ n ∧ n ≤ C^i*N ∧ (i:ℝ)*δ ≤ b n := by
    intro i
    induction i with
    | zero =>
      intro _
      have hn : N ≤ C^L*N := Nat.le_mul_of_pos_left N (pow_pos hC L)
      exact ⟨N, le_rfl, by simp, by simpa using (bounds N le_rfl hn).1⟩
    | succ i ih =>
      intro hi
      obtain ⟨n,hn,hu,hb⟩ := ih (Nat.le_of_succ_le hi)
      have h : C*n ≤ C^(i+1)*N := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left C hu
      have hh : C^(i+1)*N ≤ C^L*N :=
        Nat.mul_le_mul_right N (Nat.pow_le_pow_right hC hi)
      obtain ⟨m,hm,hv,hd⟩ := step n hn (le_trans h hh)
      refine ⟨m, le_trans hn hm, le_trans hv h, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact le_trans (add_le_add hb (le_refl δ)) hd
  obtain ⟨n,hn,hu,hb⟩ := go L le_rfl
  exact (not_le_of_gt hL) (le_trans hb (bounds n hn hu).2)

end Okamoto
