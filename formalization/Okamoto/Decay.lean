import Okamoto.Golden
import Okamoto.Tree
import Mathlib.Tactic.FieldSimp

namespace Okamoto.Golden
noncomputable section

def applyDigit (p q : ℝ) (digit : Bool) : Col → Col :=
  if digit then stepB p q else stepA p q

def act (p q : ℝ) : Word → Col → Col
  | [], x => x
  | d :: w, x => applyDigit p q d (act p q w x)

def mass (p q : ℝ) (w : Word) : ℝ := (act p q w (column p)).1
def len (g : ℝ) : Word → ℝ
  | [] => 1
  | false :: w => g * len g w
  | true :: w => g^2 * len g w

private theorem lin_digit (p q : ℝ) (d : Bool) (x y : Col) (t : ℝ) :
    applyDigit p q d (x+y) = applyDigit p q d x + applyDigit p q d y ∧
    applyDigit p q d (scale t x) = scale t (applyDigit p q d x) := by
  rcases x with ⟨a,b,c,e,f,g,h⟩
  rcases y with ⟨A,B,C,E,F,G,H⟩
  cases d <;> constructor <;> ext <;>
    simp [applyDigit, scale, stepA, stepB] <;> ring

private theorem act_add (p q : ℝ) (w : Word) (x y : Col) :
    act p q w (x+y) = act p q w x + act p q w y := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [act, ih]
    exact (lin_digit p q d _ _ 1).1

private theorem act_scale (p q : ℝ) (w : Word) (x : Col) (t : ℝ) :
    act p q w (scale t x) = scale t (act p q w x) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [act, ih]
    exact (lin_digit p q d _ x t).2

private theorem act_append (p q : ℝ) (w v : Word) (x : Col) :
    act p q (w++v) x = act p q w (act p q v x) := by
  induction w <;> simp [act, *]

private theorem act_bounds {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (w : Word) {x y : Col} (hx : (0:Col) ≤ x) (h : x ≤ y) :
    (0:Col) ≤ act p q w x ∧ act p q w x ≤ act p q w y := by
  induction w with
  | nil => exact ⟨hx,h⟩
  | cons d w ih =>
    cases d
    · have h0 : stepA p q 0 = 0 := by ext <;> simp [stepA]
      have h1 := stepA_bound hp hq le_rfl le_rfl (le_refl (0:Col)) ih.1
      rw [h0] at h1
      exact ⟨h1, stepA_bound hp hq le_rfl le_rfl ih.1 ih.2⟩
    · exact stepB_bound hp hq le_rfl le_rfl ih.1 ih.2

private theorem add_mass {p q : ℝ} (hp : 0 ≤ p) (eq : q = 1-2*p) :
    stepA p q (column p) + stepB p q (column p) = column p := by
  have hn : 1+p ≠ 0 := by linarith
  subst q
  ext <;> simp [stepA, stepB, column] <;> field_simp <;> ring

private theorem balance_mass {p q : ℝ} (hp : 0 ≤ p) (eq : q = 1-2*p) :
    balanced (mass p q) := by
  intro w
  unfold mass
  rw [act_append, act_append]
  change (act p q w (stepA p q (column p)) + act p q w (stepB p q (column p))).1 = _
  rw [← act_add, add_mass hp eq]

private theorem col_pos {p : ℝ} (hp : 0 ≤ p) : (0:Col) ≤ column p := by
  have h : 0 ≤ 1+p := by linarith
  have u := div_nonneg hp h
  have v := div_nonneg (show (0:ℝ) ≤ 1 by norm_num) h
  exact ⟨zero_le_one,zero_le_one,u,u,zero_le_one,v,zero_le_one⟩

private theorem len_append (g : ℝ) (w v : Word) :
    len g (w++v) = len g w * len g v := by
  induction w with
  | nil => simp [len]
  | cons d w ih => cases d <;> simp [len, ih, mul_assoc]

/-- At every five-letter generation the Hellinger affinity of the two
    exact tree laws decays by a uniform factor. No probability assumptions. -/
theorem golden_decay {g : ℝ} (hg : 0 < g) (eq : g^2 + g = 1) (n : ℕ) :
    let p := g / (4*g-1)
    let q := 1 - 2*p
    total (affinity (mass p q) (len g)) (5*n) [] ≤ (1-g^9/128)^n ∧
       0 ≤ 1-g^9/128 ∧ 1-g^9/128 < 1 := by
  let p := g / (4*g-1)
  let q := 1 - 2*p
  have gl : 1/2 ≤ g := by
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) hg]
  have gu : g ≤ 1 := by nlinarith
  have gd : 0 < 4*g-1 := by linarith
  have hp : 0 ≤ p := (div_pos hg gd).le
  have hp' : p ≤ 1/2 := by unfold p; rw [div_le_iff₀ gd]; linarith
  have hq : 0 ≤ q := by unfold q; linarith
  have hm := balance_mass hp (show q = 1 - 2*p from rfl)
  have hl : balanced (len g) := by
    intro w
    rw [len_append, len_append, ← mul_add]
    simp [len, add_comm g (g^2), eq]
  have pm : ∀ w, 0 ≤ mass p q w :=
    fun w => (act_bounds hp hq w (col_pos hp) le_rfl).1.1
  have pl : ∀ w, 0 < len g w := by
    intro w
    induction w with
    | nil => simp [len]
    | cons d w ih => cases d <;> simp only [len] <;> positivity
  have h0 : 0 ≤ 1-g^9/128 := by
    have := pow_le_pow_left₀ hg.le gu 9
    norm_num at this
    linarith
  have h1 : 1-g^9/128 < 1 := sub_lt_self _ (by positivity)
  have hrun : run p q (column p) ≤ scale (3/4*g^9) (column p) :=
    matrix_witness hg eq rfl rfl
  have hrun0 : (0:Col) ≤ run p q (column p) :=
    (act_bounds hp hq witness (col_pos hp) le_rfl).1
  have hstep : ∀ w, total (affinity (mass p q) (len g)) 5 w ≤
      (1-g^9/128)*affinity (mass p q) (len g) w := by
    intro w
    apply five_step hm hl pm pl
    · have hh := (act_bounds hp hq w hrun0 hrun).2
      rw [act_scale] at hh
      unfold mass
      rw [act_append]
      exact hh.1
    · rw [len_append]
      simp only [witness,len]
      ring
  have hi := total_iterate h0 hstep n []
  have hr : affinity (mass p q) (len g) [] = 1 := by simp [affinity,mass,act,column,len]
  rw [hr,mul_one] at hi
  exact ⟨hi,h0,h1⟩

end
end Okamoto.Golden
