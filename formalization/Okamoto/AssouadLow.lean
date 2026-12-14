import Okamoto.Assouad
import Okamoto.Monotone

/-! # Theorem 16 for `0 < a ≤ 1/2`

For `a ≤ 1/2` Okamoto's function is nondecreasing, so a square of radius `R`
meets the graph in at most `O(1 + R/r)` grid squares of side `r`
(a staircase count).  Hence the Assouad dimension of the graph is one.
Below `1/2` every ternary interval has positive oscillation, so the
function is strictly increasing and every level set is a single point;
at `a = 1/2` the middle third is a constant interval at height `1/2`. -/

namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

variable {a : ℝ}

open Classical in
/-- Staircase count: a monotone graph meets at most `2M+1` cells of an
`(M+1) × (M+1)` grid. -/
lemma monotone_cover (hmono : MonotoneOn (fn a) I) (z : Plane) {r R : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) :
    (coverNum (graph a ∩ closedBall z R) r : ℝ) ≤ 2 * (2 * R / r) + 1 := by
  set E := graph a ∩ closedBall z R with hE
  set x0 := z.1 - R
  set y0 := z.2 - R
  set M := ⌊2 * R / r⌋₊
  let ci : Plane → ℕ := fun p => ⌊(p.1 - x0) / r⌋₊
  let cj : Plane → ℕ := fun p => ⌊(p.2 - y0) / r⌋₊
  have hbox : ∀ p ∈ E, p.1 - x0 ∈ Icc 0 (2*R) ∧ p.2 - y0 ∈ Icc 0 (2*R) := by
    intro p hp
    have h := mem_closedBall.mp hp.2
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hci : ∀ p ∈ E, ci p ≤ M ∧ cj p ≤ M := by
    intro p hp
    obtain ⟨h1, h2⟩ := hbox p hp
    exact ⟨Nat.floor_mono (div_le_div_of_nonneg_right h1.2 hr.le),
      Nat.floor_mono (div_le_div_of_nonneg_right h2.2 hr.le)⟩
  let S : Finset (ℕ × ℕ) := ((Finset.range (M+1)) ×ˢ (Finset.range (M+1))).filter
    (fun ij => ∃ p ∈ E, (ci p, cj p) = ij)
  let t : Finset Plane := S.image (fun ij => (x0 + ij.1 * r, y0 + ij.2 * r))
  have hcov : E ⊆ ⋃ p ∈ t, square p.1 p.2 r := by
    intro p hp
    obtain ⟨h1, h2⟩ := hbox p hp
    have hmem : (ci p, cj p) ∈ S := by
      refine Finset.mem_filter.mpr ⟨?_, p, hp, rfl⟩
      obtain ⟨c1, c2⟩ := hci p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    refine mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr ⟨_, hmem, rfl⟩, ?_⟩
    have a1 := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg h1.1 hr.le))
    have a2 := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((p.1 - x0) / r))
    have b1 := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg h2.1 hr.le))
    have b2 := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((p.2 - y0) / r))
    simp only [square, mem_prod, mem_Icc, ci, cj] at *
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcard : S.card ≤ 2 * M + 1 := by
    have h := Finset.card_le_card_of_injOn (fun ij : ℕ × ℕ => ij.1 + ij.2)
      (s := S) (t := Finset.range (2*M+1)) ?_ ?_
    · simpa using h
    · intro ij hij
      obtain ⟨hp, -⟩ := Finset.mem_filter.mp hij
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      simp only [Finset.mem_range] at h1 h2
      simp only [Finset.coe_range, mem_Iio]; omega
    · intro ij hij ij' hij' heq
      obtain ⟨-, p, hp, rfl⟩ := Finset.mem_filter.mp hij
      obtain ⟨-, p', hp', rfl⟩ := Finset.mem_filter.mp hij'
      simp only at heq
      have hg := (mem_graph_iff.mp hp.1)
      have hg' := (mem_graph_iff.mp hp'.1)
      have mono : ∀ q ∈ E, ∀ q' ∈ E, q.1 ≤ q'.1 → ci q ≤ ci q' ∧ cj q ≤ cj q' := by
        intro q hq q' hq' hle
        have g := mem_graph_iff.mp hq.1
        have g' := mem_graph_iff.mp hq'.1
        have hy : q.2 ≤ q'.2 := by rw [g.2, g'.2]; exact hmono g.1 g'.1 hle
        exact ⟨Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hr.le),
          Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hr.le)⟩
      rcases le_total p.1 p'.1 with h | h
      · obtain ⟨u1, u2⟩ := mono p hp p' hp' h
        exact Prod.ext (by omega) (by omega)
      · obtain ⟨u1, u2⟩ := mono p' hp' p hp h
        exact Prod.ext (by omega) (by omega)
  have hM : (M : ℝ) ≤ 2 * R / r := Nat.floor_le (by positivity)
  calc (coverNum E r : ℝ) ≤ t.card := by exact_mod_cast coverNum_le t hcov
    _ ≤ S.card := by exact_mod_cast Finset.card_image_le
    _ ≤ 2 * M + 1 := by exact_mod_cast hcard
    _ ≤ 2 * (2 * R / r) + 1 := by linarith

/-- For a nondecreasing Okamoto function the exponent one is admissible. -/
lemma assouadBound_one (hmono : MonotoneOn (fn a) I) : AssouadBound (graph a) 1 := by
  refine ⟨5, fun z _ r R hr hrR _ => ?_⟩
  have h := monotone_cover hmono z hr (by linarith)
  have h1 : 1 ≤ R / r := (one_le_div hr).mpr hrR.le
  rw [rpow_one]
  have : 2 * (2 * R / r) + 1 = 4 * (R / r) + 1 := by ring
  linarith

/-- A grid of squares covers any square box. -/
lemma cover_box {x0 y0 L r : ℝ} (hr : 0 < r) :
    ∃ t : Finset Plane, Icc x0 (x0+L) ×ˢ Icc y0 (y0+L) ⊆ ⋃ p ∈ t, square p.1 p.2 r := by
  classical
  refine ⟨(Finset.univ : Finset (Fin (⌊L/r⌋₊+1) × Fin (⌊L/r⌋₊+1))).image
    (fun ij => (x0 + ((ij.1:ℕ):ℝ) * r, y0 + ((ij.2:ℕ):ℝ) * r)), ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨i, hi⟩ := grid_cell hr hx
  obtain ⟨j, hj⟩ := grid_cell hr hy
  exact mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, hi, hj⟩

/-- Every admissible Assouad exponent of the graph is at least one,
by horizontal projection. -/
lemma one_le_of_assouadBound (ha : 0 < a) (ha1 : a < 1) {s : ℝ}
    (hB : AssouadBound (graph a) s) : 1 ≤ s := by
  obtain ⟨C, hC⟩ := hB
  have hz : ((0:ℝ), fn a 0) ∈ graph a := ⟨0, ⟨le_refl _, zero_le_one⟩, rfl⟩
  have key : ∀ r : ℝ, 0 < r → r < 1 → 1 ≤ C * (1 / r)^s * r := by
    intro r hr hr1
    set E := graph a ∩ closedBall ((0:ℝ), fn a 0) 1
    have hEsub : E ⊆ Icc 0 (0+1) ×ˢ Icc 0 (0+1) := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_graph_iff.mp hp.1
      rw [zero_add]; exact ⟨h1, h2 ▸ fn_mem ha ha1 h1⟩
    obtain ⟨t0, ht0⟩ := cover_box (x0 := 0) (y0 := 0) (L := 1) hr
    obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 (hEsub.trans ht0)
    have hproj : Icc (0:ℝ) (0+1) ⊆ ⋃ p ∈ t, Icc p.1 (p.1 + r) := by
      intro x hx
      rw [zero_add] at hx
      have hfx := fn_mem ha ha1 hx
      have hf0 := fn_mem ha ha1 (show (0:ℝ) ∈ I from ⟨le_refl _, zero_le_one⟩)
      have hp : (x, fn a x) ∈ E := by
        refine ⟨⟨x, hx, rfl⟩, mem_closedBall.mpr ?_⟩
        rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
          ⟨by linarith [hfx.1, hf0.2], by linarith [hfx.2, hf0.1]⟩⟩
      obtain ⟨p, hpt, hpm⟩ := mem_iUnion₂.mp (ht hp)
      exact mem_iUnion₂.mpr ⟨p, hpt, hpm.1⟩
    have hc := interval_cost t (fun p => p.1) hr.le hproj
    have hb := hC _ hz r 1 hr hr1 le_rfl
    have : (t.card : ℝ) ≤ coverNum E r := by exact_mod_cast htc
    nlinarith
  by_contra hlt; push Not at hlt
  have h1s : 0 < 1 - s := by linarith
  set c : ℝ := 1 / (2 * (|C| + 1))
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
  set r := c ^ (1 - s)⁻¹
  have hr0 : 0 < r := rpow_pos_of_pos hc0 _
  have hr1 : r < 1 := rpow_lt_one hc0.le hc1 (inv_pos.mpr h1s)
  have h := key r hr0 hr1
  have hpow : (1 / r)^s * r = c := by
    rw [one_div, inv_rpow hr0.le, ← rpow_neg hr0.le]
    calc r ^ (-s) * r = r ^ (-s) * r ^ (1:ℝ) := by rw [rpow_one]
      _ = r ^ (1 - s) := by rw [← rpow_add hr0]; ring_nf
      _ = c := rpow_inv_rpow hc0.le h1s.ne'
  rw [mul_assoc, hpow] at h
  have : C * c < 1 := by
    have : C * c ≤ |C| * c := mul_le_mul_of_nonneg_right (le_abs_self C) hc0.le
    have h2 : |C| * c < 1 := by
      simp only [c]; rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg C]
    linarith
  linarith

/-- Positive slopes below `1/2`. -/
lemma sl_pos (ha : 0 < a) (h2 : a < 1/2) (w : Block) : 0 < sl a w := by
  induction w with
  | nil => simp [sl]
  | cons i w ih =>
    simp only [sl]
    refine mul_pos ?_ ih
    unfold coeff; split_ifs <;> linarith

/-- Below `1/2` Okamoto's function is strictly increasing. -/
theorem fn_strictMono (ha : 0 < a) (h2 : a < 1/2) : StrictMonoOn (fn a) I := by
  have ha1 : a < 1 := by linarith
  have hmono := fn_mono ha h2.le
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (y - x)/2 by linarith)
    (show (1/3:ℝ) < 1 by norm_num)
  have hmesh : mesh n < (y - x)/2 := by rwa [mesh, ← one_div_pow]
  have hm : (x+y)/2 ∈ I := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  obtain ⟨w, hw, t, ht, hwt⟩ := H_surj n hm
  have hlen := mem_words.mp hw
  have e0 := H_eq w 0
  have e1 := H_eq w 1
  rw [H_eq, hlen] at hwt
  rw [hlen] at e0 e1
  have hmp := mesh_pos n
  have hI0 : (0:ℝ) ∈ I := ⟨le_refl _, zero_le_one⟩
  have hI1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_refl _⟩
  have l0 : x ≤ H w 0 := by
    rw [e0]; nlinarith [ht.2]
  have l1 : H w 1 ≤ y := by
    rw [e1]; nlinarith [ht.1]
  have f0 : fn a (H w 0) = V a w 0 := by rw [fn_word ha ha1 w hI0, fn_zero ha ha1]
  have f1 : fn a (H w 1) = V a w 0 + sl a w := by
    rw [fn_word ha ha1 w hI1, fn_one ha ha1, V_affine, mul_one]
  calc fn a x ≤ fn a (H w 0) := hmono hx (H_mem w hI0) l0
    _ < fn a (H w 1) := by rw [f0, f1]; linarith [sl_pos ha h2 w]
    _ ≤ fn a y := hmono (H_mem w hI1) hy l1

/-- At `a = 1/2` the middle third is a level set at height `1/2`. -/
lemma middle_sub_slice : Icc (1/3:ℝ) (2/3) ⊆ slice (1/2) (1/2) := by
  intro x hx
  have hxI : x ∈ I := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have ht : 3*x - 1 ∈ I := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh : hor 1 (3*x - 1) = x := by simp [hor]
  refine ⟨hxI, ?_⟩
  rw [← hh, fn_branch (by norm_num) (by norm_num) 1 ht]
  simp [vert]

/-- **Theorem 16** for `0 < a ≤ 1/2`: the Assouad dimension of the graph is
one; the largest level-set dimension is `0` below `1/2` (every level set is a
point) and `1` at `a = 1/2`. -/
theorem assouad_le_half (ha : 0 < a) (hm : a ≤ 1/2) :
    assouadDim (graph a) = 1 ∧
    (a < 1/2 → ∀ y, dimH (slice a y) = 0) ∧
    (a = 1/2 → (∀ y, dimH (slice a y) ≤ 1) ∧ dimH (slice a (1/2)) = 1) := by
  have ha1 : a < 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine IsLeast.csInf_eq ⟨⟨zero_le_one, assouadBound_one (fn_mono ha hm)⟩, ?_⟩
    rintro s ⟨-, hs⟩
    exact one_le_of_assouadBound ha ha1 hs
  · intro h2 y
    refine dimH_subsingleton ?_
    intro x hx x' hx'
    exact (fn_strictMono ha h2).injOn hx.1 hx'.1 (hx.2.trans hx'.2.symm)
  · rintro rfl
    have hle : ∀ y, dimH (slice (1/2) y) ≤ 1 := fun y =>
      (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
    refine ⟨hle, le_antisymm (hle _) ?_⟩
    have he : (interior (Icc (1/3:ℝ) (2/3))).Nonempty := by
      rw [interior_Icc]; exact nonempty_Ioo.mpr (by norm_num)
    have := dimH_mono middle_sub_slice
    rwa [Real.dimH_of_nonempty_interior he, Module.finrank_self, Nat.cast_one] at this

end
end Okamoto
