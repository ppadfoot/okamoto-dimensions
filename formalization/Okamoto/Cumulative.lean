import Okamoto.Decay
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Archimedean

/- Fixed distribution by the order argument on subsolutions. No continuity
   or measure extension theorem is required for the interval comparisons. -/
namespace Okamoto.Golden
noncomputable section

structure Parameters (g p q : ℝ) : Prop where
  pos : 0 < g
  eq : g^2 + g = 1
  prob : p = g / (4*g-1)
  mid : q = 1-2*p

structure Cumulative (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  left : ∀ {x}, x ≤ 0 → F x = 0
  right : ∀ {x}, 1 ≤ x → F x = 1

variable {g p q : ℝ} {F : ℝ → ℝ}

lemma Cumulative.nn (h : Cumulative F) (x : ℝ) : 0 ≤ F x := by
  rcases le_total x 0 with l|l
  · exact (h.left l).symm.le
  · simpa only [h.left le_rfl] using h.mono l

lemma Cumulative.ub (h : Cumulative F) (x : ℝ) : F x ≤ 1 := by
  rcases le_total 1 x with l|l
  · exact (h.right l).le
  · simpa only [h.right le_rfl] using h.mono l

namespace Parameters
variable (h : Parameters g p q)
include h
theorem lo : 1/2 ≤ g := by
  by_contra! h'
  nlinarith [h.eq, mul_neg_of_neg_of_pos (sub_neg.mpr h') h.pos]

theorem hi : g ≤ 1 := by nlinarith [h.eq]

theorem pp : 0 < p := by
  rw [h.prob]
  exact div_pos h.pos (by linarith [h.lo])

theorem qp : 0 ≤ q := by
  have hp : p ≤ 1/2 := by
    rw [h.prob, div_le_iff₀ (by linarith [h.lo] : 0 < 4*g-1)]
    linarith [h.lo]
  linarith [h.mid]

theorem shift : (g+1)*g = 1 := by nlinarith [h.eq]

theorem cube : g^3 = 2*g-1 := by
  linear_combination (g-1)*h.eq

theorem middleWeight : q = g^3/(4*g-1) := by
  rw [h.cube, h.mid, h.prob]
  have h0 : 4*g-1 ≠ 0 := by linarith [h.lo]
  rw [eq_div_iff h0, sub_mul, mul_assoc, div_mul_cancel₀ _ h0]
  ring
end Parameters

def op (g p q : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  p*F ((g+1)*x) + q*F ((2*g+3)*x-(g+1)) + p*F ((g+1)*x-g)

structure FixedLaw (g p q : ℝ) (F : ℝ → ℝ) : Prop extends Cumulative F where
  fixed : ∀ x, F x = op g p q F x
  symm : ∀ x, F (1-x) = 1-F x

variable (h : Parameters g p q)
include h
theorem op_order {G : ℝ → ℝ} (hfg : F ≤ G) :
    op g p q F ≤ op g p q G := by
  intro x
  unfold op
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hfg _) h.pp.le)
    (mul_le_mul_of_nonneg_left (hfg _) h.qp)) (mul_le_mul_of_nonneg_left (hfg _) h.pp.le)

theorem op_preserves (f : Cumulative F) : Cumulative (op g p q F) := by
  have g0 := h.pos
  constructor
  · intro x y le
    unfold op
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (f.mono (by nlinarith)) h.pp.le)
      (mul_le_mul_of_nonneg_left (f.mono (by nlinarith)) h.qp))
      (mul_le_mul_of_nonneg_left (f.mono (by nlinarith)) h.pp.le)
  · intro x hx
    unfold op
    rw [f.left (by nlinarith : (g+1)*x ≤ 0),
        f.left (by nlinarith : (2*g+3)*x-(g+1) ≤ 0),
        f.left (by nlinarith : (g+1)*x-g ≤ 0)]
    ring
  · intro x hx
    unfold op
    rw [f.right (by nlinarith : 1 ≤ (g+1)*x),
        f.right (by nlinarith : 1 ≤ (2*g+3)*x-(g+1)),
        f.right (by nlinarith : 1 ≤ (g+1)*x-g)]
    linarith [h.mid]

theorem exists_fixed : ∃ F, Cumulative F ∧ F = op g p q F := by
  let S := {F : ℝ → ℝ | Cumulative F ∧ F ≤ op g p q F}
  let T (x : ℝ) := {u : ℝ | ∃ F ∈ S, F x = u}
  let Z (x : ℝ) : ℝ := if 1 ≤ x then 1 else 0
  have z : Cumulative Z := by
    constructor
    · intro x y le
      unfold Z
      split_ifs <;> linarith
    · intro x hx
      exact if_neg (by linarith)
    · intro x hx
      exact if_pos hx
  have zs : Z ∈ S := by
    refine ⟨z, fun x => ?_⟩
    have H := op_preserves h z
    by_cases hx : 1 ≤ x
    · exact (z.right hx).trans (H.right hx).symm |>.le
    · simpa [Z, hx] using H.nn x
  have ne (x) : (T x).Nonempty := ⟨_,Z,zs,rfl⟩
  have ub (x) : BddAbove (T x) := by
    refine ⟨1, ?_⟩
    rintro u ⟨G, hG, rfl⟩
    exact hG.1.ub _
  let M := fun x => sSup (T x)
  have dominates (G : ℝ → ℝ) (hg : G ∈ S) : G ≤ M :=
    fun x => le_csSup (ub x) (show G x ∈ T x from ⟨G,hg,rfl⟩)
  have m : Cumulative M := by
    constructor
    · intro x y xy
      apply csSup_le (ne x)
      rintro u ⟨G,hG,rfl⟩
      exact (hG.1.mono xy).trans (dominates G hG y)
    · intro x hx
      refine le_antisymm (csSup_le (ne x) ?_) ((z.left hx).symm.le.trans (dominates Z zs x))
      rintro u ⟨G,hG,rfl⟩
      exact (hG.1.left hx).le
    · intro x hx
      refine le_antisymm (csSup_le (ne x) ?_) ((z.right hx).symm.le.trans (dominates Z zs x))
      rintro u ⟨G,hG,rfl⟩
      exact hG.1.ub _
  have sub : M ≤ op g p q M := by
    intro x
    apply csSup_le (ne x)
    rintro u ⟨G,hG,rfl⟩
    exact (hG.2 x).trans (op_order h (dominates G hG) x)
  exact ⟨M, m, le_antisymm sub (dominates _ ⟨op_preserves h m, op_order h sub⟩)⟩

theorem exists_symmetric : ∃ F, FixedLaw g p q F := by
  obtain ⟨G,hG,fix⟩ := exists_fixed h
  let F (x : ℝ) := (G x + 1 - G (1-x))/2
  have c : Cumulative F := by
    constructor
    · intro x y l
      unfold F
      linarith [hG.mono l,hG.mono (sub_le_sub_left l 1)]
    · intro x hx
      unfold F
      rw [hG.left hx, hG.right (by linarith : 1 ≤ 1-x)]
      ring
    · intro x hx
      unfold F
      rw [hG.right hx,hG.left (by linarith : 1-x ≤ 0)]
      ring
  refine ⟨F,c,?_,?_⟩
  · intro x
    have e1 := congrFun fix x
    have e2 := congrFun fix (1-x)
    unfold op at e1 e2
    rw [show (g+1)*(1-x) = 1-((g+1)*x-g) by ring,
        show (2*g+3)*(1-x)-(g+1) = 1-((2*g+3)*x-(g+1)) by ring,
        show 1-((g+1)*x-g)-g = 1-((g+1)*x) by ring] at e2
    unfold op F
    linarith only [e1,e2,h.mid]
  · intro x
    unfold F
    rw [sub_sub_cancel]
    ring

end
end Okamoto.Golden
