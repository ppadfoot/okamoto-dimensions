import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Rational enclosures of the logarithms used at the golden parameter

With `log(1-x) = -Σ_{i ≥ 1} x^i / i` and Mathlib's remainder bound we enclose `log 2`, `log 3`, `log(5/2)`, `log φ = -log g`,
`log(4g-1) = log(2√5-3)` and `log 0.9612` to within `10⁻⁹`.
-/
namespace Okamoto.LogNum
open Real Finset

lemma log_one_sub_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ log (1 - x) ∧
      log (1 - x) ≤ -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) n
  rw [abs_of_nonneg h0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma log2_bounds : (0.69314718055 : ℝ) < log 2 ∧ log 2 < 0.69314718057 := by
  have e : log 2 = -log (1 - 1 / 2) := by
    rw [show (1:ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv, neg_neg]
  obtain ⟨h1, h2⟩ := log_one_sub_bounds (x := 1 / 2) (by norm_num) (by norm_num) 40
  simp only [sum_range_succ, sum_range_zero] at h1 h2
  norm_num at h1 h2
  rw [e]; constructor <;> linarith

/-- `√5` between two rationals. -/
lemma sqrt5_bounds : (22360679774 / 10 ^ 10 : ℝ) < √5 ∧ √5 < 22360679775 / 10 ^ 10 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

lemma log3_bounds : (1.0986122886 : ℝ) < log 3 ∧ log 3 < 1.0986122888 := by
  have e : log 3 = log 2 - log (2 / 3) := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  obtain ⟨h1, h2⟩ := log_one_sub_bounds (x := 1 / 3) (by norm_num) (by norm_num) 24
  simp only [sum_range_succ, sum_range_zero] at h1 h2
  norm_num at h1 h2
  obtain ⟨l2a, l2b⟩ := log2_bounds
  rw [e]; constructor <;> linarith

lemma log52_bounds : (0.9162907318 : ℝ) < log (5 / 2) ∧ log (5 / 2) < 0.916290732 := by
  have e : log (5 / 2) = log 2 - log (4 / 5) := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  obtain ⟨h1, h2⟩ := log_one_sub_bounds (x := 1 / 5) (by norm_num) (by norm_num) 16
  simp only [sum_range_succ, sum_range_zero] at h1 h2
  norm_num at h1 h2
  obtain ⟨l2a, l2b⟩ := log2_bounds
  rw [e]; constructor <;> linarith

lemma logeta_bounds : (-0.0395727752 : ℝ) < log 0.9612 ∧ log 0.9612 < -0.039572775 := by
  obtain ⟨h1, h2⟩ := log_one_sub_bounds (x := 0.0388) (by norm_num) (by norm_num) 8
  simp only [sum_range_succ, sum_range_zero] at h1 h2
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- `log φ = -log g` with `g = (√5-1)/2`. -/
lemma lam_bounds : (0.481211825 : ℝ) < -log ((√5 - 1) / 2) ∧
    -log ((√5 - 1) / 2) < 0.4812118251 := by
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  have hs := sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hg : 0 < (√5 - 1) / 2 := by linarith
  -- `-log g = log 2 + log (1 - x)` with `x = (3 - √5)/4`
  have e : -log ((√5 - 1) / 2) = log 2 + log (1 - (3 - √5) / 4) := by
    have h4 : (√5 - 1) / 2 * (2 * (1 - (3 - √5) / 4)) = 1 := by linear_combination hs / 4
    rw [← log_inv, ← log_mul (by norm_num) (by linarith)]
    congr 1
    exact (eq_inv_of_mul_eq_one_right h4).symm
  have m1 : log (16180339887 / 20000000000) ≤ log (1 - (3 - √5) / 4) :=
    log_le_log (by norm_num) (by linarith)
  have m2 : log (1 - (3 - √5) / 4) ≤ log (1294427191 / 1600000000) :=
    log_le_log (by linarith) (by linarith)
  obtain ⟨a1, -⟩ := log_one_sub_bounds (x := (3 - 22360679774 / 10 ^ 10) / 4) (by norm_num)
    (by norm_num) 16
  obtain ⟨-, b2⟩ := log_one_sub_bounds (x := (3 - 22360679775 / 10 ^ 10) / 4) (by norm_num)
    (by norm_num) 16
  simp only [sum_range_succ, sum_range_zero] at a1 b2
  norm_num at a1 b2
  obtain ⟨l2a, l2b⟩ := log2_bounds
  rw [e]; constructor <;> linarith

/-- `log (4g - 1) = log (2√5 - 3)`. -/
lemma logZ_bounds : (0.3867143766 : ℝ) < log (4 * ((√5 - 1) / 2) - 1) ∧
    log (4 * ((√5 - 1) / 2) - 1) < 0.3867143769 := by
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  have e : log (4 * ((√5 - 1) / 2) - 1) = log 2 + log (1 - (5 - 2 * √5) / 2) := by
    rw [← log_mul (by norm_num) (by linarith)]
    congr 1; ring
  have m1 : log (3680339887 / 5000000000) ≤ log (1 - (5 - 2 * √5) / 2) :=
    log_le_log (by norm_num) (by linarith)
  have m2 : log (1 - (5 - 2 * √5) / 2) ≤ log (294427191 / 400000000) :=
    log_le_log (by linarith) (by linarith)
  obtain ⟨a1, -⟩ := log_one_sub_bounds (x := (5 - 2 * (22360679774 / 10 ^ 10)) / 2) (by norm_num)
    (by norm_num) 20
  obtain ⟨-, b2⟩ := log_one_sub_bounds (x := (5 - 2 * (22360679775 / 10 ^ 10)) / 2) (by norm_num)
    (by norm_num) 20
  simp only [sum_range_succ, sum_range_zero] at a1 b2
  norm_num at a1 b2
  obtain ⟨l2a, l2b⟩ := log2_bounds
  rw [e]; constructor <;> linarith

end Okamoto.LogNum
