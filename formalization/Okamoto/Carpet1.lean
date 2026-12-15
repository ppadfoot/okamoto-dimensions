import Okamoto.TreeLemma
import Okamoto.DimTools
/-!
# Theorem 2: planar systems with signed permutation linear parts

A planar affine map whose linear part has exactly one nonzero entry in each row and column is
`p ↦ (c_x p_{σ1} + t_x, c_y p_{σ2} + t_y)` with `σ` the identity or the swap.  A system is a
finite nonempty family of such maps with all entries of modulus in `(0,1)`, sending the unit
square into itself.  Its attractor is the set of coded points.

At word length `n`, words are grouped into *types* by their letter counts split by the parity of
the swaps before each letter.  The type determines the linear part of the composed map
(`lin_of_tvec`), and there are at most `(n+1)^{2|ι|}` types.  For a type, `r = e^{-X}` and
`R = e^{-Y}` are the short and long sides, the cells are the floors of the rectangle minima along
the fast and slow axes, `N_j` counts distinct occupied fast indices in row `j`, and
`P_n = max_τ log Σ_j N_j^{Y/X} / Y`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet

/-! ### Maps -/

/-- `p ↦ (cx · p_{σ1} + tx, cy · p_{σ2} + ty)`, `σ` the swap when `sw`. -/
structure PMap where
  sw : Bool
  cx : ℝ
  cy : ℝ
  tx : ℝ
  ty : ℝ

namespace PMap

/-- The input coordinate producing the output `x`. -/
def inx (f : PMap) (p : Plane) : ℝ := if f.sw then p.2 else p.1

/-- The input coordinate producing the output `y`. -/
def iny (f : PMap) (p : Plane) : ℝ := if f.sw then p.1 else p.2

def app (f : PMap) (p : Plane) : Plane := (f.cx * f.inx p + f.tx, f.cy * f.iny p + f.ty)

/-- The identity. -/
def idm : PMap := ⟨false, 1, 1, 0, 0⟩

/-- Composition, `f` outermost. -/
def comp (f g : PMap) : PMap where
  sw := xor f.sw g.sw
  cx := f.cx * (if f.sw then g.cy else g.cx)
  cy := f.cy * (if f.sw then g.cx else g.cy)
  tx := f.cx * (if f.sw then g.ty else g.tx) + f.tx
  ty := f.cy * (if f.sw then g.tx else g.ty) + f.ty

lemma app_idm (p : Plane) : idm.app p = p := by simp [app, idm, inx, iny]

lemma app_comp (f g : PMap) (p : Plane) : (comp f g).app p = f.app (g.app p) := by
  cases hf : f.sw <;> cases hg : g.sw <;>
    simp only [app, comp, inx, iny, hf, hg, Bool.xor_false, Bool.xor_true, Bool.not_true,
      Bool.not_false, if_true, if_false, Bool.false_eq_true] <;> ext <;> ring

/-- Left end of the `x`-image of the unit square. -/
def xlo (f : PMap) : ℝ := f.tx + min 0 f.cx

/-- Bottom end of the `y`-image of the unit square. -/
def ylo (f : PMap) : ℝ := f.ty + min 0 f.cy

/-- The image rectangle of the unit square. -/
def rect (f : PMap) : Set Plane :=
  Icc f.xlo (f.xlo + |f.cx|) ×ˢ Icc f.ylo (f.ylo + |f.cy|)

lemma aff_mem {c d t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    c * t + d ∈ Icc (d + min 0 c) (d + min 0 c + |c|) := by
  obtain ⟨h0, h1⟩ := ht
  rcases le_total 0 c with hc | hc
  · rw [min_eq_left hc, abs_of_nonneg hc]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [min_eq_right hc, abs_of_nonpos hc]
    exact ⟨by nlinarith, by nlinarith⟩

lemma aff_surj {c d y : ℝ} (hy : y ∈ Icc (d + min 0 c) (d + min 0 c + |c|)) :
    ∃ t ∈ Icc (0:ℝ) 1, c * t + d = y := by
  obtain ⟨h0, h1⟩ := hy
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [min_eq_right hc.le] at h0 h1; rw [abs_of_neg hc] at h1
    refine ⟨(y - d) / c, ⟨?_, ?_⟩, by field_simp [hc.ne]; ring⟩
    · exact div_nonneg_of_nonpos (by linarith) hc.le
    · rw [div_le_one_of_neg hc]; linarith
  · simp at h0 h1; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  · rw [min_eq_left hc.le] at h0 h1; rw [abs_of_pos hc] at h1
    refine ⟨(y - d) / c, ⟨div_nonneg (by linarith) hc.le, ?_⟩, by field_simp; ring⟩
    rw [div_le_one hc]; linarith

lemma app_mem_rect (f : PMap) {p : Plane} (hp : p ∈ USq) : f.app p ∈ f.rect := by
  obtain ⟨h1, h2⟩ := hp
  have hx : f.inx p ∈ Icc (0:ℝ) 1 := by unfold inx; split_ifs <;> assumption
  have hy : f.iny p ∈ Icc (0:ℝ) 1 := by unfold iny; split_ifs <;> assumption
  exact ⟨aff_mem hx, aff_mem hy⟩

lemma image_USq (f : PMap) : f.app '' USq = f.rect := by
  refine Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact f.app_mem_rect hp) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨s, hs, rfl⟩ := aff_surj hx
  obtain ⟨t, ht, rfl⟩ := aff_surj hy
  cases hf : f.sw
  · exact ⟨(s, t), ⟨hs, ht⟩, by simp [app, inx, iny, hf]⟩
  · exact ⟨(t, s), ⟨ht, hs⟩, by simp [app, inx, iny, hf]⟩

lemma rect_comp (f g : PMap) : (comp f g).rect = f.app '' g.rect := by
  rw [← image_USq, ← image_USq, image_image]
  exact image_congr fun p _ => app_comp f g p

lemma rect_comp_sub (f g : PMap) (hg : g.rect ⊆ USq) : (comp f g).rect ⊆ f.rect := by
  rw [rect_comp]
  calc f.app '' g.rect ⊆ f.app '' USq := image_mono hg
    _ = f.rect := image_USq f

lemma comp_cx_abs (f g : PMap) :
    |(comp f g).cx| = |f.cx| * (if f.sw then |g.cy| else |g.cx|) := by
  simp only [comp, abs_mul]; split_ifs <;> rfl

lemma comp_cy_abs (f g : PMap) :
    |(comp f g).cy| = |f.cy| * (if f.sw then |g.cx| else |g.cy|) := by
  simp only [comp, abs_mul]; split_ifs <;> rfl

/-- Differences of images along the two output axes. -/
lemma app_sub_fst (f : PMap) (p q : Plane) :
    (f.app p).1 - (f.app q).1 = f.cx * (f.inx p - f.inx q) := by simp [app]; ring

lemma app_sub_snd (f : PMap) (p q : Plane) :
    (f.app p).2 - (f.app q).2 = f.cy * (f.iny p - f.iny q) := by simp [app]; ring

end PMap

open PMap

/-! ### Systems -/

/-- A planar system with signed permutation linear parts sending the unit square into itself. -/
structure PSys (ι : Type*) where
  F : ι → PMap
  cx_pos : ∀ i, 0 < |(F i).cx|
  cx_lt : ∀ i, |(F i).cx| < 1
  cy_pos : ∀ i, 0 < |(F i).cy|
  cy_lt : ∀ i, |(F i).cy| < 1
  maps : ∀ i, (F i).rect ⊆ USq

variable {ι : Type*} (S : PSys ι)

namespace PSys

/-- The composed map of a word, first letter outermost. -/
def wmap (w : List ι) : PMap := w.foldr (fun i g => comp (S.F i) g) idm

@[simp] lemma wmap_nil : S.wmap [] = idm := rfl
@[simp] lemma wmap_cons (i : ι) (w : List ι) : S.wmap (i :: w) = comp (S.F i) (S.wmap w) := rfl

lemma app_wmap_append (u v : List ι) (p : Plane) :
    (S.wmap (u ++ v)).app p = (S.wmap u).app ((S.wmap v).app p) := by
  induction u with
  | nil => simp [app_idm]
  | cons i u ih => simp only [List.cons_append, wmap_cons, app_comp, ih]

lemma rect_wmap_sub (w : List ι) : (S.wmap w).rect ⊆ USq := by
  induction w with
  | nil =>
    intro p hp
    simpa [rect, xlo, ylo, idm] using hp
  | cons i w ih => exact (rect_comp_sub _ _ ih).trans (S.maps i)

lemma app_wmap_mem (w : List ι) {p : Plane} (hp : p ∈ USq) : (S.wmap w).app p ∈ USq :=
  S.rect_wmap_sub w ((S.wmap w).app_mem_rect hp)

lemma rect_append_sub (u v : List ι) : (S.wmap (u ++ v)).rect ⊆ (S.wmap u).rect := by
  rw [← image_USq, ← image_USq]
  rintro _ ⟨p, hp, rfl⟩
  rw [app_wmap_append]
  exact ⟨_, S.app_wmap_mem v hp, rfl⟩

/-- The largest modulus of an entry. -/
def rmax : ℝ := ⨆ i, max |(S.F i).cx| |(S.F i).cy|

variable [Finite ι]

lemma le_rmax (i : ι) : max |(S.F i).cx| |(S.F i).cy| ≤ S.rmax :=
  le_ciSup (f := fun i => max |(S.F i).cx| |(S.F i).cy|) (Set.finite_range _).bddAbove i

variable [Nonempty ι]

lemma rmax_lt_one : S.rmax < 1 := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => max |(S.F i).cx| |(S.F i).cy|
  refine (ciSup_le hj).trans_lt (max_lt (S.cx_lt j) (S.cy_lt j))

lemma rmax_nonneg : 0 ≤ S.rmax := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (le_max_of_le_left (abs_nonneg _)).trans (S.le_rmax i)

lemma sides_le (w : List ι) : |(S.wmap w).cx| ≤ S.rmax ^ w.length ∧
    |(S.wmap w).cy| ≤ S.rmax ^ w.length := by
  induction w with
  | nil => simp [idm]
  | cons i w ih =>
    rw [wmap_cons, comp_cx_abs, comp_cy_abs, List.length_cons, pow_succ']
    have h1 := le_max_left |(S.F i).cx| |(S.F i).cy|
    have h2 := le_max_right |(S.F i).cx| |(S.F i).cy|
    have hr := S.le_rmax i
    have h0 := S.rmax_nonneg
    constructor <;> split_ifs <;>
      exact mul_le_mul (by linarith) (by linarith [ih.1, ih.2]) (abs_nonneg _) h0

end PSys

end Carpet
end
end Okamoto
