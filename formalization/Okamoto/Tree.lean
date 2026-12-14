import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Okamoto.Golden
noncomputable section

abbrev Word := List Bool
def witness : Word := [false,true,true,true,true]

/-- Sum over depth n below the prefix w, with false = A and true = B. -/
def total (f : Word → ℝ) : ℕ → Word → ℝ
  | 0, w => f w
  | n+1, w => total f n (w++[false]) + total f n (w++[true])

def balanced (m : Word → ℝ) : Prop :=
  ∀ w, m (w++[false]) + m (w++[true]) = m w

theorem leaf_le_total (f : Word → ℝ) (hf : ∀ w, 0 ≤ f w) (v w : Word) :
    f (w++v) ≤ total f v.length w := by
  have pos (n : ℕ) (u : Word) : 0 ≤ total f n u := by
    induction n generalizing u with
    | zero => exact hf u
    | succ n ih => exact add_nonneg (ih _) (ih _)
  induction v generalizing w with
  | nil => simp [total]
  | cons c v ih =>
    rw [List.length_cons, total]
    have h := ih (w++[c])
    rw [List.append_assoc, List.singleton_append] at h
    cases c
    · exact le_trans h (le_add_of_nonneg_right (pos _ _))
    · exact le_trans h (le_add_of_nonneg_left (pos _ _))

theorem total_linear_bound (f : Word → ℝ) (n : ℕ) (c : ℝ) (h : ∀ w, f w ≤ c)
    (w : Word) : total f n w ≤ 2^n * c := by
  induction n generalizing w with
  | zero => simpa [total] using h w
  | succ n ih =>
    rw [total, pow_succ]
    linarith only [ih (w++[false]), ih (w++[true])]

def affinity (m l : Word → ℝ) (w : Word) := Real.sqrt (m w) * Real.sqrt (l w)

theorem loss_sum {m l : Word → ℝ} (hm : balanced m) (hl : balanced l)
    (pm : ∀ w, 0 ≤ m w) (pl : ∀ w, 0 ≤ l w) (x y : ℝ) (n : ℕ) (w : Word) :
    total (fun v => (y * Real.sqrt (m v) - x * Real.sqrt (l v))^2) n w =
       y^2*m w+x^2*l w-2*(x*y)*total (affinity m l) n w := by
  induction n generalizing w with
  | zero =>
    simp only [total, affinity, sub_sq, mul_pow, Real.sq_sqrt (pm w), Real.sq_sqrt (pl w)]
    ring
  | succ n ih =>
    rw [total, ih, ih, total, ← hm w, ← hl w]
    ring

private theorem zero_sum {m l : Word → ℝ} (hm : balanced m) (pm : ∀ w, 0 ≤ m w)
    (w : Word) (n : ℕ) (hz : m w = 0) : total (affinity m l) n w = 0 := by
  induction n generalizing w with
  | zero => simp [total, affinity, hz]
  | succ n ih =>
    have h := hm w
    have a := pm (w++[false])
    have b := pm (w++[true])
    rw [total, ih _ (by linarith), ih _ (by linarith), add_zero]

theorem five_step {m l : Word → ℝ} (hm : balanced m) (hl : balanced l)
    (pm : ∀ w, 0 ≤ m w) (pl : ∀ w, 0 < l w)
    (r : ℝ) (w : Word) (hw : m (w++witness) ≤ 3/4*r*m w)
    (lw : l (w++witness) = r*l w) :
    total (affinity m l) 5 w ≤ (1-r/128)*affinity m l w := by
  rcases (pm w).eq_or_lt with hz | hz
  · rw [zero_sum hm pm w 5 hz.symm]
    simp [affinity, ← hz]
  let x := Real.sqrt (m w)
  let y := Real.sqrt (l w)
  let v := w++witness
  let a := Real.sqrt (m v)
  let b := Real.sqrt (l v)
  have ex : m w = x^2 := (Real.sq_sqrt (pm w)).symm
  have ey : l w = y^2 := (Real.sq_sqrt (pl w).le).symm
  have ea : a^2 ≤ 3/4*r*x^2 := by
    rw [← ex, show a^2 = m v from Real.sq_sqrt (pm v)]
    exact hw
  have eb : b^2 = r*y^2 := by
    rw [← ey, show b^2 = l v from Real.sq_sqrt (pl v).le]
    exact lw
  have h4 : 4*(y*a)^2 ≤ 3*(x*b)^2 := by
    rw [mul_pow, mul_pow x b, eb]
    linarith only [mul_le_mul_of_nonneg_left ea (sq_nonneg y)]
  have part : (x*b)^2 ≤ 64*(y*a-x*b)^2 := by
    nlinarith only [h4, sq_nonneg (8*(y*a) - 7*(x*b)), sq_nonneg (x*b)]
  have h := leaf_le_total (fun t => (y * Real.sqrt (m t) - x * Real.sqrt (l t))^2)
      (fun _ => sq_nonneg _) witness w
  rw [loss_sum hm hl pm (fun t => (pl t).le), ex, ey] at h
  change (y*a-x*b)^2 ≤ y^2*x^2+x^2*y^2-2*(x*y)*total (affinity m l) 5 w at h
  rw [mul_pow x b, eb] at part
  change _ ≤ (1-r/128)*(x*y)
  have pos : 0 < x*y := mul_pos (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr (pl w))
  apply le_of_mul_le_mul_left _ pos
  linarith only [part,h]

theorem total_iterate {f : Word → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, total f 5 w ≤ c*f w) (n : ℕ) (w : Word) :
    total f (5*n) w ≤ c^n*f w := by
  have step : ∀ k u, total f (k+5) u ≤ c * total f k u := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      intro u
      rw [show k+1+5=k+5+1 by omega, total, show total f (k+1) u = total f k (u++[false]) + total f k (u++[true]) from rfl, mul_add]
      exact add_le_add (ih _) (ih _)
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ', mul_assoc]
    exact le_trans (step _ _) (mul_le_mul_of_nonneg_left ih hc)

end
end Okamoto.Golden
