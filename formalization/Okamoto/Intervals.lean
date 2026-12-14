import Okamoto.Cumulative
namespace Okamoto.Golden
noncomputable section

def A (g x : ℝ) := g*x
def B (g x : ℝ) := g+g^2*x
def C (g x : ℝ) := g^2+g*x
def U (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

variable {g p q x y : ℝ} {F : ℝ → ℝ}
variable (h : Parameters g p q)
include h
lemma A_unit (hx : U x) : U (A g x) :=
  ⟨mul_nonneg h.pos.le hx.1, mul_le_one₀ h.hi hx.1 hx.2⟩

lemma B_unit (hx : U x) : U (B g x) := by
  unfold U B
  exact ⟨add_nonneg h.pos.le (mul_nonneg (sq_nonneg _) hx.1),
    by linarith [h.eq,mul_le_mul_of_nonneg_left hx.2 (sq_nonneg g)]⟩

lemma C_unit (hx : U x) : U (C g x) := by
  unfold U C
  exact ⟨add_nonneg (sq_nonneg _) (mul_nonneg h.pos.le hx.1),
    by linarith [h.eq,mul_le_mul_of_nonneg_left hx.2 h.pos.le]⟩

lemma dmul : (g+2)*g = g+1 := by nlinarith [h.eq]
lemma emul : (2*g+3)*g = g+2 := by nlinarith [h.eq]
lemma bmul2 : (g+1)*g^2 = g := by rw [sq,← mul_assoc,h.shift,one_mul]
lemma dmul2 : (g+2)*g^2 = 1 := by rw [sq,← mul_assoc,dmul h,h.shift]
lemma emul2 : (2*g+3)*g^2 = g+1 := by rw [sq,← mul_assoc,emul h,dmul h]

variable (f : FixedLaw g p q F)
include f

lemma evalA (x : ℝ) : F (A g x) =
    p*F x + q*F ((g+2)*x-(g+1)) + p*F (x-g) := by
  rw [f.fixed (A g x)]
  unfold op A
  rw [← mul_assoc, h.shift, one_mul, ← mul_assoc, emul h]

lemma evalC (x : ℝ) : F (C g x) =
    p*F (g+x) + q*F ((g+2)*x) + p*F x := by
  rw [f.fixed (C g x)]
  unfold op C
  rw [mul_add (g+1), bmul2 h, ← mul_assoc, h.shift, one_mul, add_sub_cancel_left,
      mul_add (2*g+3), emul2 h, ← mul_assoc, emul h, add_sub_cancel_left]

lemma evalRight (hx : g ≤ x) : F x = p+q+p*F ((g+1)*x-g) := by
  have b : 1 ≤ (g+1)*x := by
    exact h.shift.ge.trans (mul_le_mul_of_nonneg_left hx (by linarith [h.pos]))
  have e : 1 ≤ (2*g+3)*x-(g+1) := by
    linarith [emul h,mul_le_mul_of_nonneg_left hx (by linarith [h.pos] : 0 ≤ 2*g+3)]
  conv_lhs => rw [f.fixed x]
  simp only [op, f.right b, f.right e, mul_one]

lemma evalA3 (hx : U x) : F (g+A g x) = p+q+p*F (g^2+x) := by
  rw [evalRight h f (le_add_of_nonneg_right (A_unit h hx).1)]
  unfold A
  rw [show (g+1)*(g+g*x)-g = g^2+x by
    rw [mul_add, h.shift, ← mul_assoc, h.shift]; linarith [h.eq]]

lemma evalB (hx : U x) : F (B g x) = p+q+p*F (C g x) := by
  rw [evalRight (x := B g x) h f (le_add_of_nonneg_right (mul_nonneg (sq_nonneg g) hx.1) : g ≤ B g x)]
  unfold B C
  rw [show (g+1)*(g+g^2*x)-g = g^2+g*x by
    rw [mul_add, h.shift, ← mul_assoc, bmul2 h]; linarith [h.eq]]

lemma evalB2 (hx : U x) : F (B g x-g) = p*F (A g x) := by
  have w : (g+2)*A g x-(g+1) ≤ 0 := by
    unfold A
    rw [← mul_assoc, dmul h]
    nlinarith [hx.2,h.pos]
  have z : A g x-g ≤ 0 := by unfold A; nlinarith [hx.2,h.pos]
  rw [show B g x-g = A g (A g x) by unfold A B; ring, evalA h f, f.left w, f.left z]
  ring

def col (g : ℝ) (F : ℝ → ℝ) (x y : ℝ) : Col :=
  (F y-F x,
   F ((g+2)*y-(g+1))-F ((g+2)*x-(g+1)),
   F (y-g)-F (x-g),
   F (g+y)-F (g+x),
   F ((g+2)*y)-F ((g+2)*x),
   F (g^2+y)-F (g^2+x),
   F ((g+1)*y)-F ((g+1)*x))

lemma interval_A (hx : U x) (hy : U y) :
    col g F (A g x) (A g y) = stepA p q (col g F x y) := by
  have z1 (t : ℝ) (ht : U t) : F ((g+2)*A g t-(g+1)) = 0 := by
    apply f.left
    unfold A
    rw [← mul_assoc,dmul h]
    nlinarith [ht.2,h.pos]
  have z2 (t : ℝ) (ht : U t) : F (A g t-g) = 0 := by
    apply f.left
    unfold A
    nlinarith [ht.2,h.pos]
  have d (t : ℝ) : (g+2)*A g t = (g+1)*t := by unfold A; rw [← mul_assoc, dmul h]
  have b (t : ℝ) : (g+1)*A g t = t := by unfold A; rw [← mul_assoc, h.shift, one_mul]
  have c (t : ℝ) : g^2+A g t = C g t := rfl
  simp only [stepA,col,z1 x hx,z1 y hy,z2 x hx,z2 y hy]
  simp only [d,b,c,
    evalA3 h f hx,evalA3 h f hy,evalC h f,evalA h f, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, trivial, by ring, trivial⟩

lemma interval_B (hx : U x) (hy : U y) :
    col g F (B g x) (B g y) = stepB p q (col g F x y) := by
  have d (t : ℝ) : (g+2)*B g t-(g+1) = t := by
    unfold B
    rw [mul_add,dmul h,← mul_assoc,dmul2 h,one_mul,add_sub_cancel_left]
  have z (t : ℝ) (ht : U t) : F (g+B g t) = 1 ∧ F ((g+2)*B g t) = 1 ∧
      F (g^2+B g t) = 1 ∧ F ((g+1)*B g t) = 1 := by
    have l : g ≤ B g t := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht.1)
    have b : 1 ≤ (g+1)*B g t :=
      h.shift.ge.trans (mul_le_mul_of_nonneg_left l (by linarith [h.pos]))
    exact ⟨f.right (by linarith [h.lo]), f.right (by linarith [h.pos]),
      f.right (by linarith [h.eq]),f.right b⟩
  obtain ⟨x1,x2,x3,x4⟩ := z x hx
  obtain ⟨y1,y2,y3,y4⟩ := z y hy
  simp only [stepB,col,d,x1,x2,x3,x4,y1,y2,y3,y4,evalB2 h f hx,evalB2 h f hy,
    evalB h f hx,evalB h f hy,evalC h f,evalA h f,Prod.mk.injEq]
  exact ⟨by ring, trivial, by ring, by ring, by ring, by ring, by ring⟩

end
end Okamoto.Golden
