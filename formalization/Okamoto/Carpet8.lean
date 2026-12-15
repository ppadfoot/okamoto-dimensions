import Okamoto.Carpet7
/-!
# Theorem 2: the selected subsystem

From a type at length `n` and the selection of `Carpet5`, one word for each retained cell,
followed by one fixed swapping letter when the type swaps, gives a homogeneous diagonal system
with separated rows and columns.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

namespace PMap

lemma comp_idm (f : PMap) : comp f idm = f := by
  obtain ⟨fs, a, b, c, d⟩ := f
  cases fs <;> simp [comp, idm]

lemma comp_assoc (f g h : PMap) : comp (comp f g) h = comp f (comp g h) := by
  obtain ⟨fs, a, b, c, d⟩ := f
  obtain ⟨gs, a', b', c', d'⟩ := g
  obtain ⟨hs, a'', b'', c'', d''⟩ := h
  cases fs <;> cases gs <;> simp only [comp, mk.injEq] <;>
    refine ⟨by decide +revert, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

end PMap

namespace PSys

variable {ι : Type*} (S : PSys ι)

lemma wmap_append (u v : List ι) : S.wmap (u ++ v) = comp (S.wmap u) (S.wmap v) := by
  induction u with
  | nil => simp only [List.nil_append, wmap_nil]; obtain ⟨fs, a, b, c, d⟩ := S.wmap v; cases fs <;> simp [comp, idm]
  | cons i u ih => rw [List.cons_append, wmap_cons, wmap_cons, ih, comp_assoc]

lemma exists_sw_letter {w : List ι} (h : (S.wmap w).sw = true) : ∃ i, (S.F i).sw = true := by
  induction w with
  | nil => simp [idm] at h
  | cons i w ih =>
    by_cases hi : (S.F i).sw = true
    · exact ⟨i, hi⟩
    · simp only [wmap_cons, comp, Bool.not_eq_true] at h hi
      rw [hi] at h; simp at h; exact ih h

variable [Fintype ι] [DecidableEq ι]

/-! ### Cells -/

lemma floor_ne {x y s : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2 * s ≤ |x - y|) :
    ⌊x / s⌋₊ ≠ ⌊y / s⌋₊ := by
  intro he
  have h1 := Nat.floor_le (div_nonneg hx hs.le)
  have h2 := Nat.lt_floor_add_one (x / s)
  have h3 := Nat.floor_le (div_nonneg hy hs.le)
  have h4 := Nat.lt_floor_add_one (y / s)
  rw [he] at h1 h2
  have : |x / s - y / s| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
  linarith

variable [Nonempty ι]

lemma smin_cell {w : List ι} {n : ℕ} (hw : w.length = n) :
    (S.jcell w : ℝ) * S.Rs (S.tvec w) ≤ S.smin w ∧
      S.smin w < ((S.jcell w : ℝ) + 1) * S.Rs (S.tvec w) := by
  have hc : S.tvec w ∈ S.tys n := (S.mem_tys).mpr ⟨w, hw, rfl⟩
  have hR := (S.rs_pos hc).trans_le (S.rs_le_Rs _)
  have h0 := div_nonneg (S.smin_nonneg w) hR.le
  constructor
  · have := Nat.floor_le h0; rw [jcell]; rwa [le_div_iff₀ hR] at this
  · have := Nat.lt_floor_add_one (S.smin w / S.Rs (S.tvec w)); rw [jcell]
    rwa [div_lt_iff₀ hR] at this

lemma fmin_cell {w : List ι} {n : ℕ} (hw : w.length = n) :
    (S.icell w : ℝ) * S.rs (S.tvec w) ≤ S.fmin w ∧
      S.fmin w < ((S.icell w : ℝ) + 1) * S.rs (S.tvec w) := by
  have hc : S.tvec w ∈ S.tys n := (S.mem_tys).mpr ⟨w, hw, rfl⟩
  have hr := S.rs_pos hc
  have h0 := div_nonneg (S.fmin_nonneg w) hr.le
  constructor
  · have := Nat.floor_le h0; rw [icell]; rwa [le_div_iff₀ hr] at this
  · have := Nat.lt_floor_add_one (S.fmin w / S.rs (S.tvec w)); rw [icell]
    rwa [div_lt_iff₀ hr] at this

/-- Rows four apart are separated along the slow axis by twice the long side. -/
lemma row_gap {w w' : List ι} {n : ℕ} (hw : w.length = n) (hw' : w'.length = n)
    (hc : S.tvec w = S.tvec w') (hj : S.jcell w + 4 ≤ S.jcell w')
    {p p' : Plane} (hp : p ∈ (S.wmap w).rect) (hp' : p' ∈ (S.wmap w').rect) :
    2 * S.Rs (S.tvec w) + S.slowP (S.tvec w) p ≤ S.slowP (S.tvec w) p' := by
  have h1 := (S.rect_fast_slow hp).2
  have h2 := (S.rect_fast_slow hp').2
  rw [← hc] at h2
  have c1 := S.smin_cell hw
  have c2 := S.smin_cell hw'
  rw [← hc] at c2
  have hj' : (S.jcell w : ℝ) + 4 ≤ S.jcell w' := by exact_mod_cast hj
  have hR : 0 ≤ S.Rs (S.tvec w) :=
    ((S.rs_pos ((S.mem_tys).mpr ⟨w, hw, rfl⟩)).trans_le (S.rs_le_Rs _)).le
  nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma col_gap {w w' : List ι} {n : ℕ} (hw : w.length = n) (hw' : w'.length = n)
    (hc : S.tvec w = S.tvec w') (hi : S.icell w + 4 ≤ S.icell w')
    {p p' : Plane} (hp : p ∈ (S.wmap w).rect) (hp' : p' ∈ (S.wmap w').rect) :
    2 * S.rs (S.tvec w) + S.fastP (S.tvec w) p ≤ S.fastP (S.tvec w) p' := by
  have h1 := (S.rect_fast_slow hp).1
  have h2 := (S.rect_fast_slow hp').1
  rw [← hc] at h2
  have c1 := S.fmin_cell hw
  have c2 := S.fmin_cell hw'
  rw [← hc] at c2
  have hi' : (S.icell w : ℝ) + 4 ≤ S.icell w' := by exact_mod_cast hi
  have hr : 0 ≤ S.rs (S.tvec w) := (S.rs_pos ((S.mem_tys).mpr ⟨w, hw, rfl⟩)).le
  nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma mod4_sep {j j' : ℕ} (h : j % 4 = j' % 4) (hne : j ≠ j') : j + 4 ≤ j' ∨ j' + 4 ≤ j := by
  omega

lemma row_gap' {w w' : List ι} {n : ℕ} (hw : w.length = n) (hw' : w'.length = n)
    (hc : S.tvec w = S.tvec w') (hm : S.jcell w % 4 = S.jcell w' % 4)
    (hne : S.jcell w ≠ S.jcell w')
    {p p' : Plane} (hp : p ∈ (S.wmap w).rect) (hp' : p' ∈ (S.wmap w').rect) :
    2 * S.Rs (S.tvec w) ≤ |S.slowP (S.tvec w) p - S.slowP (S.tvec w) p'| := by
  have hR : 0 ≤ S.Rs (S.tvec w) :=
    ((S.rs_pos ((S.mem_tys).mpr ⟨w, hw, rfl⟩)).trans_le (S.rs_le_Rs _)).le
  rcases mod4_sep hm hne with h | h
  · have := S.row_gap hw hw' hc h hp hp'
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have := S.row_gap hw' hw hc.symm h hp' hp
    rw [← hc] at this
    rw [abs_of_nonneg (by linarith)]; linarith

lemma col_gap' {w w' : List ι} {n : ℕ} (hw : w.length = n) (hw' : w'.length = n)
    (hc : S.tvec w = S.tvec w') (hm : S.icell w % 4 = S.icell w' % 4)
    (hne : S.icell w ≠ S.icell w')
    {p p' : Plane} (hp : p ∈ (S.wmap w).rect) (hp' : p' ∈ (S.wmap w').rect) :
    2 * S.rs (S.tvec w) ≤ |S.fastP (S.tvec w) p - S.fastP (S.tvec w) p'| := by
  have hr : 0 ≤ S.rs (S.tvec w) := (S.rs_pos ((S.mem_tys).mpr ⟨w, hw, rfl⟩)).le
  rcases mod4_sep hm hne with h | h
  · have := S.col_gap hw hw' hc h hp hp'
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have := S.col_gap hw' hw hc.symm h hp' hp
    rw [← hc] at this
    rw [abs_of_nonneg (by linarith)]; linarith

end PSys
end Carpet
end
end Okamoto
