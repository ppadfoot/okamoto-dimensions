import Okamoto.Heights
/-!
# The seven-measure identities for any symmetric law

The interval identities of Section 5 use only `p > 0`, `q ≥ 0`, `2p + q = 1` and the golden
equation, so they hold for every symmetric law `(p, q, p)`.  We restate them for such laws and
extend the word identity to arbitrary subintervals of the unit interval.
-/
namespace Okamoto.Golden
noncomputable section

/-- Golden geometry with a symmetric law `(p, q, p)`. -/
structure GPar (g p q : ℝ) : Prop where
  pos : 0 < g
  eq : g^2 + g = 1
  pp : 0 < p
  qq : 0 < q
  mid : q = 1-2*p

namespace GPar
variable {g p q : ℝ} (h : GPar g p q)
include h
theorem lo : 1/2 ≤ g := by
  by_contra! h'
  nlinarith [h.eq, mul_neg_of_neg_of_pos (sub_neg.mpr h') h.pos]
theorem hi : g ≤ 1 := by nlinarith [h.eq]
theorem qp : 0 ≤ q := h.qq.le
theorem shift : (g+1)*g = 1 := by nlinarith [h.eq]
theorem cube : g^3 = 2*g-1 := by linear_combination (g-1)*h.eq
end GPar

lemma Parameters.toGPar {g p q : ℝ} (h : Parameters g p q) (hq : 0 < q) : GPar g p q :=
  ⟨h.pos, h.eq, h.pp, hq, h.mid⟩

section S1
variable {g p q x y : ℝ} {F : ℝ → ℝ}
variable (h : GPar g p q)
include h
lemma A_unitG (hx : U x) : U (A g x) :=
  ⟨mul_nonneg h.pos.le hx.1, mul_le_one₀ h.hi hx.1 hx.2⟩

lemma B_unitG (hx : U x) : U (B g x) := by
  unfold U B
  exact ⟨add_nonneg h.pos.le (mul_nonneg (sq_nonneg _) hx.1),
    by linarith [h.eq,mul_le_mul_of_nonneg_left hx.2 (sq_nonneg g)]⟩

lemma C_unitG (hx : U x) : U (C g x) := by
  unfold U C
  exact ⟨add_nonneg (sq_nonneg _) (mul_nonneg h.pos.le hx.1),
    by linarith [h.eq,mul_le_mul_of_nonneg_left hx.2 h.pos.le]⟩

lemma dmulG : (g+2)*g = g+1 := by nlinarith [h.eq]
lemma emulG : (2*g+3)*g = g+2 := by nlinarith [h.eq]
lemma bmul2G : (g+1)*g^2 = g := by rw [sq,← mul_assoc,h.shift,one_mul]
lemma dmul2G : (g+2)*g^2 = 1 := by rw [sq,← mul_assoc,dmulG h,h.shift]
lemma emul2G : (2*g+3)*g^2 = g+1 := by rw [sq,← mul_assoc,emulG h,dmulG h]

variable (f : FixedLaw g p q F)
include f

lemma evalAG (x : ℝ) : F (A g x) =
    p*F x + q*F ((g+2)*x-(g+1)) + p*F (x-g) := by
  rw [f.fixed (A g x)]
  unfold op A
  rw [← mul_assoc, h.shift, one_mul, ← mul_assoc, emulG h]

lemma evalCG (x : ℝ) : F (C g x) =
    p*F (g+x) + q*F ((g+2)*x) + p*F x := by
  rw [f.fixed (C g x)]
  unfold op C
  rw [mul_add (g+1), bmul2G h, ← mul_assoc, h.shift, one_mul, add_sub_cancel_left,
      mul_add (2*g+3), emul2G h, ← mul_assoc, emulG h, add_sub_cancel_left]

lemma evalRightG (hx : g ≤ x) : F x = p+q+p*F ((g+1)*x-g) := by
  have b : 1 ≤ (g+1)*x := by
    exact h.shift.ge.trans (mul_le_mul_of_nonneg_left hx (by linarith [h.pos]))
  have e : 1 ≤ (2*g+3)*x-(g+1) := by
    linarith [emulG h,mul_le_mul_of_nonneg_left hx (by linarith [h.pos] : 0 ≤ 2*g+3)]
  conv_lhs => rw [f.fixed x]
  simp only [op, f.right b, f.right e, mul_one]

lemma evalA3G (hx : U x) : F (g+A g x) = p+q+p*F (g^2+x) := by
  rw [evalRightG h f (le_add_of_nonneg_right (A_unitG h hx).1)]
  unfold A
  rw [show (g+1)*(g+g*x)-g = g^2+x by
    rw [mul_add, h.shift, ← mul_assoc, h.shift]; linarith [h.eq]]

lemma evalBG (hx : U x) : F (B g x) = p+q+p*F (C g x) := by
  rw [evalRightG (x := B g x) h f (le_add_of_nonneg_right (mul_nonneg (sq_nonneg g) hx.1) : g ≤ B g x)]
  unfold B C
  rw [show (g+1)*(g+g^2*x)-g = g^2+g*x by
    rw [mul_add, h.shift, ← mul_assoc, bmul2G h]; linarith [h.eq]]

lemma evalB2G (hx : U x) : F (B g x-g) = p*F (A g x) := by
  have w : (g+2)*A g x-(g+1) ≤ 0 := by
    unfold A
    rw [← mul_assoc, dmulG h]
    nlinarith [hx.2,h.pos]
  have z : A g x-g ≤ 0 := by unfold A; nlinarith [hx.2,h.pos]
  rw [show B g x-g = A g (A g x) by unfold A B; ring, evalAG h f, f.left w, f.left z]
  ring

lemma interval_AG (hx : U x) (hy : U y) :
    col g F (A g x) (A g y) = stepA p q (col g F x y) := by
  have z1 (t : ℝ) (ht : U t) : F ((g+2)*A g t-(g+1)) = 0 := by
    apply f.left
    unfold A
    rw [← mul_assoc,dmulG h]
    nlinarith [ht.2,h.pos]
  have z2 (t : ℝ) (ht : U t) : F (A g t-g) = 0 := by
    apply f.left
    unfold A
    nlinarith [ht.2,h.pos]
  have d (t : ℝ) : (g+2)*A g t = (g+1)*t := by unfold A; rw [← mul_assoc, dmulG h]
  have b (t : ℝ) : (g+1)*A g t = t := by unfold A; rw [← mul_assoc, h.shift, one_mul]
  have c (t : ℝ) : g^2+A g t = C g t := rfl
  simp only [stepA,col,z1 x hx,z1 y hy,z2 x hx,z2 y hy]
  simp only [d,b,c,
    evalA3G h f hx,evalA3G h f hy,evalCG h f,evalAG h f, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, trivial, by ring, trivial⟩

lemma interval_BG (hx : U x) (hy : U y) :
    col g F (B g x) (B g y) = stepB p q (col g F x y) := by
  have d (t : ℝ) : (g+2)*B g t-(g+1) = t := by
    unfold B
    rw [mul_add,dmulG h,← mul_assoc,dmul2G h,one_mul,add_sub_cancel_left]
  have z (t : ℝ) (ht : U t) : F (g+B g t) = 1 ∧ F ((g+2)*B g t) = 1 ∧
      F (g^2+B g t) = 1 ∧ F ((g+1)*B g t) = 1 := by
    have l : g ≤ B g t := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht.1)
    have b : 1 ≤ (g+1)*B g t :=
      h.shift.ge.trans (mul_le_mul_of_nonneg_left l (by linarith [h.pos]))
    exact ⟨f.right (by linarith [h.lo]), f.right (by linarith [h.pos]),
      f.right (by linarith [h.eq]),f.right b⟩
  obtain ⟨x1,x2,x3,x4⟩ := z x hx
  obtain ⟨y1,y2,y3,y4⟩ := z y hy
  simp only [stepB,col,d,x1,x2,x3,x4,y1,y2,y3,y4,evalB2G h f hx,evalB2G h f hy,
    evalBG h f hx,evalBG h f hy,evalCG h f,evalAG h f,Prod.mk.injEq]
  exact ⟨by ring, trivial, by ring, by ring, by ring, by ring, by ring⟩


end S1

section S2
variable {g p q : ℝ} {F : ℝ → ℝ} (h : GPar g p q)
include h
lemma point_unitG (w : Word) {t : ℝ} (ht : U t) : U (point g w t) := by
  induction w with
  | nil => exact ht
  | cons d w ih =>
    cases d
    · exact A_unitG h ih
    · exact B_unitG h ih

variable (f : FixedLaw g p q F)
include f

theorem signed_eqG (x : ℝ) :
    F x = p*F (x/g) + q*(1-F ((g-x)/g^3)) + p*F ((x-g^2)/g) := by
  have inv : x/g = (g+1)*x := by
    apply (div_eq_iff h.pos.ne').2
    rw [mul_right_comm,h.shift,one_mul]
  have inv' : (x-g^2)/g = (g+1)*x-g := by
    apply (div_eq_iff h.pos.ne').2
    rw [sub_mul, mul_right_comm, h.shift]
    ring
  have em3 : (2*g+3)*g^3 = 1 := by rw [pow_succ,← mul_assoc,emul2G h,h.shift]
  have inv'' : (g-x)/g^3 = 1-((2*g+3)*x-(g+1)) := by
    apply (div_eq_iff (pow_ne_zero 3 h.pos.ne')).2
    have d3 : (g+2)*g^3 = g := by rw [pow_succ,← mul_assoc,dmul2G h,one_mul]
    linear_combination x*em3 - d3
  rw [inv,inv',inv'',f.symm,sub_sub_cancel]
  exact f.fixed x

lemma col_rootG : col g F 0 1 = column p := by
  have H := evalRightG h f (le_refl g)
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

lemma col_wordG (w : Word) :
    col g F (point g w 0) (point g w 1) = act p q w (column p) := by
  induction w with
  | nil => exact col_rootG h f
  | cons d w ih =>
    have Hz := point_unitG h w (show U 0 from ⟨le_rfl, zero_le_one⟩)
    have Ho := point_unitG h w (show U 1 from ⟨zero_le_one, le_rfl⟩)
    cases d
    · simp only [point,interval_AG h f Hz Ho,ih,act,applyDigit,Bool.false_eq_true,if_false]
    · simp only [point,interval_BG h f Hz Ho,ih,act,applyDigit,if_true]


/-- The word identity on any subinterval. -/
lemma col_wordI (w : Word) {x y : ℝ} (hx : U x) (hy : U y) :
    col g F (point g w x) (point g w y) = act p q w (col g F x y) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have Hx := point_unitG h w hx
    have Hy := point_unitG h w hy
    cases d
    · simp only [point,interval_AG h f Hx Hy,ih,act,applyDigit,Bool.false_eq_true,if_false]
    · simp only [point,interval_BG h f Hx Hy,ih,act,applyDigit,if_true]

end S2
end
end Okamoto.Golden
