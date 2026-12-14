import Okamoto.Intervals
namespace Okamoto.Golden
noncomputable section

def point (g : ℝ) : Word → ℝ → ℝ
  | [], t => t
  | false::w, t => A g (point g w t)
  | true::w, t => B g (point g w t)

def heightMass (g : ℝ) (F : ℝ → ℝ) (w : Word) : ℝ :=
  F (point g w 1) - F (point g w 0)

def width (g : ℝ) (w : Word) : ℝ := point g w 1 - point g w 0

lemma point_len (g x y : ℝ) (w : Word) :
    point g w y - point g w x = len g w * (y-x) := by
  induction w with
  | nil => simp [point,len]
  | cons d w ih =>
    cases d <;> simp only [point,len,A,B] <;> rw [mul_assoc, ← ih] <;> ring

lemma width_eq (g : ℝ) : width g = len g := by
  funext w
  simp [width,point_len]

variable {g p q : ℝ} {F : ℝ → ℝ} (h : Parameters g p q)
include h
lemma point_unit (w : Word) {t : ℝ} (ht : U t) : U (point g w t) := by
  induction w with
  | nil => exact ht
  | cons d w ih =>
    cases d
    · exact A_unit h ih
    · exact B_unit h ih

variable (f : FixedLaw g p q F)
include f

theorem signed_eq (x : ℝ) :
    F x = p*F (x/g) + q*(1-F ((g-x)/g^3)) + p*F ((x-g^2)/g) := by
  have inv : x/g = (g+1)*x := by
    apply (div_eq_iff h.pos.ne').2
    rw [mul_right_comm,h.shift,one_mul]
  have inv' : (x-g^2)/g = (g+1)*x-g := by
    apply (div_eq_iff h.pos.ne').2
    rw [sub_mul, mul_right_comm, h.shift]
    ring
  have em3 : (2*g+3)*g^3 = 1 := by rw [pow_succ,← mul_assoc,emul2 h,h.shift]
  have inv'' : (g-x)/g^3 = 1-((2*g+3)*x-(g+1)) := by
    apply (div_eq_iff (pow_ne_zero 3 h.pos.ne')).2
    have d3 : (g+2)*g^3 = g := by rw [pow_succ,← mul_assoc,dmul2 h,one_mul]
    linear_combination x*em3 - d3
  rw [inv,inv',inv'',f.symm,sub_sub_cancel]
  exact f.fixed x

lemma col_root : col g F 0 1 = column p := by
  have H := evalRight h f (le_refl g)
  rw [h.shift,f.symm] at H
  have hn : 1+p ≠ 0 := by linarith [h.pp]
  have hg : F g = 1/(1+p) := by
    apply (eq_div_iff hn).2
    linarith [h.mid]
  have hg' : F (1-g) = p/(1+p) := by
    rw [f.symm,hg]
    field_simp; try ring
  have hg2 : F (g^2) = p/(1+p) := by rw [show g^2 = 1-g by linarith [h.eq],hg']
  have h0 := h.pos
  have z : F 0 = 0 := f.left le_rfl
  have o : F 1 = 1 := f.right le_rfl
  unfold col column
  rw [f.right (by linarith : 1 ≤ (g+2)*1-(g+1)),
    f.left (by linarith : (g+2)*0-(g+1) ≤ 0),
    f.left (by linarith : 0-g ≤ 0), f.right (by linarith : 1 ≤ g+1),
    f.right (by linarith : 1 ≤ (g+2)*1),f.right (by nlinarith : 1 ≤ g^2+1),
    f.right (by linarith : 1 ≤ (g+1)*1)]
  simp only [z,o,add_zero,mul_zero,sub_zero,hg',hg,hg2,Prod.mk.injEq,true_and,and_true]
  constructor <;> (field_simp; try ring)

lemma col_word (w : Word) :
    col g F (point g w 0) (point g w 1) = act p q w (column p) := by
  induction w with
  | nil => exact col_root h f
  | cons d w ih =>
    have Hz := point_unit h w (show U 0 from ⟨le_rfl, zero_le_one⟩)
    have Ho := point_unit h w (show U 1 from ⟨zero_le_one, le_rfl⟩)
    cases d
    · simp only [point,interval_A h f Hz Ho,ih,act,applyDigit,Bool.false_eq_true,if_false]
    · simp only [point,interval_B h f Hz Ho,ih,act,applyDigit,if_true]

lemma height_eq : heightMass g F = mass p q := by
  funext w
  exact congrArg Prod.fst (col_word h f w)

theorem height_decay (n : ℕ) :
    total (affinity (heightMass g F) (width g)) (5*n) [] ≤ (1-g^9/128)^n ∧
       0 ≤ 1-g^9/128 ∧ 1-g^9/128 < 1 := by
  rw [height_eq h f,width_eq,h.prob,h.mid,h.prob]
  exact golden_decay h.pos h.eq n

omit f h in
theorem golden_height {g : ℝ} (hg : 0 < g) (eq : g^2+g=1) :
    ∃ F : ℝ → ℝ, Cumulative F ∧ (∀ x, F (1-x) = 1-F x) ∧
      (∀ x, F x = (g/(4*g-1))*F (x/g) + (g^3/(4*g-1))*(1-F ((g-x)/g^3)) +
          (g/(4*g-1))*F ((x-g^2)/g)) ∧
      (∀ n, total (affinity (heightMass g F) (width g)) (5*n) [] ≤ (1-g^9/128)^n) ∧
      0 ≤ 1-g^9/128 ∧ 1-g^9/128 < 1 := by
  have par : Parameters g (g/(4*g-1)) (1-2*(g/(4*g-1))) := ⟨hg,eq,rfl,rfl⟩
  obtain ⟨G,fg⟩ := exists_symmetric par
  refine ⟨G,fg.toCumulative,fg.symm,?_,fun n => (height_decay par fg n).1,
          (height_decay par fg 0).2⟩
  intro t
  rw [← par.middleWeight]
  exact signed_eq par fg t

end
end Okamoto.Golden
