import Okamoto.Continuity
import Okamoto.AssouadLow

/-! # Corollary 8: packing dimension equals box dimension

`ubox E` is the upper box dimension, defined by the least number of closed
squares of side `r` covering `E`, and `packDim E` is the packing dimension in
its countable-cover form `inf { sup_i ubox E_i : E ⊆ ⋃ E_i }` (the pieces are
intersected with `E`, which changes nothing for bounded sets).  Covering
numbers do not change under closure.  By Baire's theorem one closure contains
a relatively open patch of the graph, hence a full ternary copy, whose upper
box dimension is that of the whole graph (an affine copy for `a ≠ 1/2`, and
horizontal projection when the box dimension is one). -/

namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology

/-- Upper box dimension by closed squares. -/
def ubox (E : Set Plane) : ℝ≥0∞ :=
  limsup (fun r : ℝ => ENNReal.ofReal (log (coverNum E r) / -log r)) (𝓝[>] 0)

/-- Packing dimension in its countable-cover description by upper box dimensions. -/
def packDim (E : Set Plane) : ℝ≥0∞ :=
  ⨅ (F : ℕ → Set Plane) (_ : E ⊆ ⋃ i, F i), ⨆ i, ubox (E ∩ F i)

/-- The unit square. -/
abbrev USq : Set Plane := Icc 0 1 ×ˢ Icc 0 1

lemma cover_box_card {x0 y0 L r : ℝ} (hr : 0 < r) (hL : 0 ≤ L) :
    ∃ t : Finset Plane, (t.card : ℝ) ≤ (L/r + 1)^2 ∧
      Icc x0 (x0+L) ×ˢ Icc y0 (y0+L) ⊆ ⋃ p ∈ t, square p.1 p.2 r := by
  classical
  refine ⟨(Finset.univ : Finset (Fin (⌊L/r⌋₊+1) × Fin (⌊L/r⌋₊+1))).image
    (fun ij => (x0 + ((ij.1:ℕ):ℝ) * r, y0 + ((ij.2:ℕ):ℝ) * r)), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have := Nat.floor_le (div_nonneg hL hr.le)
    nlinarith
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := grid_cell hr hx
    obtain ⟨j, hj⟩ := grid_cell hr hy
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, hi, hj⟩

lemma usq_cover {r : ℝ} (hr : 0 < r) : ∃ t0 : Finset Plane, USq ⊆ ⋃ p ∈ t0, square p.1 p.2 r := by
  obtain ⟨t, -, ht⟩ := cover_box_card (x0 := 0) (y0 := 0) (L := 1) hr zero_le_one
  exact ⟨t, by simpa using ht⟩

lemma graph_sub_usq {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : graph a ⊆ USq := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, fn_mem ha ha1 hx⟩

lemma coverNum_mono {E E' : Set Plane} {r : ℝ} (hE : E ⊆ E')
    (h0 : ∃ t0 : Finset Plane, E' ⊆ ⋃ p ∈ t0, square p.1 p.2 r) :
    coverNum E r ≤ coverNum E' r := by
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 ht0
  exact (coverNum_le t (hE.trans ht)).trans htc

lemma coverNum_closure {E : Set Plane} {r : ℝ}
    (h0 : ∃ t0 : Finset Plane, E ⊆ ⋃ p ∈ t0, square p.1 p.2 r) :
    coverNum (closure E) r = coverNum E r := by
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 ht0
  have hcl : IsClosed (⋃ p ∈ t, square p.1 p.2 r) :=
    isClosed_biUnion_finset fun p _ => isClosed_Icc.prod isClosed_Icc
  have hsub : closure E ⊆ ⋃ p ∈ t, square p.1 p.2 r := closure_minimal ht hcl
  exact le_antisymm ((coverNum_le t hsub).trans htc) (coverNum_mono subset_closure ⟨t, hsub⟩)

lemma one_le_coverNum {E : Set Plane} {r : ℝ} (hne : E.Nonempty)
    (h0 : ∃ t0 : Finset Plane, E ⊆ ⋃ p ∈ t0, square p.1 p.2 r) : 1 ≤ coverNum E r := by
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 ht0
  obtain ⟨z, hz⟩ := hne
  obtain ⟨p, hp, -⟩ := mem_iUnion₂.mp (ht hz)
  exact (Finset.card_pos.mpr ⟨p, hp⟩).trans_le htc

lemma eventually_Ioo : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos

lemma log_coverNum_mono {E E' : Set Plane} {r : ℝ} (h : coverNum E r ≤ coverNum E' r) :
    log (coverNum E r) ≤ log (coverNum E' r) := by
  rcases Nat.eq_zero_or_pos (coverNum E r) with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]; exact log_natCast_nonneg _
  · exact log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)

lemma ubox_mono {E E' : Set Plane} (hE : E ⊆ E') (hE' : E' ⊆ USq) : ubox E ≤ ubox E' := by
  refine limsup_le_limsup ?_
  filter_upwards [eventually_Ioo] with r hr
  have hl : 0 < -log r := neg_pos.mpr (log_neg hr.1 hr.2)
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hl.le)
  obtain ⟨t0, ht0⟩ := usq_cover hr.1
  exact log_coverNum_mono (coverNum_mono hE ⟨t0, hE'.trans ht0⟩)

lemma ubox_closure {E : Set Plane} (hE : E ⊆ USq) : ubox (closure E) = ubox E := by
  refine limsup_congr ?_
  filter_upwards [eventually_Ioo] with r hr
  obtain ⟨t0, ht0⟩ := usq_cover hr.1
  rw [coverNum_closure ⟨t0, hE.trans ht0⟩]

/-- A lower bound for `ubox` from an eventual lower bound tending to `c`. -/
lemma ofReal_le_ubox {E : Set Plane} {g : ℝ → ℝ} {c : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), g r ≤ log (coverNum E r) / -log r) : ENNReal.ofReal c ≤ ubox E := by
  have ht := (ENNReal.continuous_ofReal.tendsto c).comp hg
  rw [← ht.limsup_eq]
  exact limsup_le_limsup (h.mono fun r hr => ENNReal.ofReal_le_ofReal hr)

section Graph

variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
include ha ha1

lemma covers_of_finset {r : ℝ} (t : Finset Plane) (h : graph a ⊆ ⋃ p ∈ t, square p.1 p.2 r) :
    Covers a r t.card := by
  refine ⟨fun i => (t.equivFin.symm i : Plane), fun z hz => ?_⟩
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (h hz)
  exact mem_iUnion.mpr ⟨t.equivFin ⟨p, hp⟩, by simpa using hzp⟩

lemma coverNum_graph {r : ℝ} (hr : 0 < r) : coverNum (graph a) r = countSquares a r := by
  classical
  obtain ⟨t0, ht0⟩ := usq_cover hr
  have h0 := (graph_sub_usq ha ha1).trans ht0
  apply le_antisymm
  · obtain ⟨hc, -⟩ := count_min (covers_of_finset ha ha1 t0 h0)
    obtain ⟨p, hp⟩ := hc
    refine (coverNum_le (Finset.univ.image p) ?_).trans ?_
    · intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hp hz)
      exact mem_iUnion₂.mpr ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i), hi⟩
    · exact Finset.card_image_le.trans (by simp)
  · obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 h0
    exact (count_min (covers_of_finset ha ha1 t ht)).2.trans htc

/-- The upper box dimension of the graph is the (full) box dimension. -/
theorem ubox_graph : ubox (graph a) = ENNReal.ofReal (fullBox a) := by
  have h := all_box ha ha1
  have h' : Tendsto (fun r : ℝ => log (coverNum (graph a) r) / -log r) (𝓝[>] 0)
      (𝓝 (fullBox a)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [coverNum_graph ha ha1 hr]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp h').limsup_eq

/-- The ternary copy of the graph over the interval of a word. -/
def gcopy (a : ℝ) (w : Block) : Set Plane := (fun x => (x, fn a x)) '' (H w '' I)

omit ha ha1 in
lemma gcopy_sub_graph (w : Block) : gcopy a w ⊆ graph a := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨H w t, H_mem w ht, rfl⟩

omit ha ha1 in
lemma H_sub_H0 (w : Block) (t : ℝ) : H w t - H w 0 = t * mesh w.length := by
  rw [H_eq, H_eq]; ring

/-- Projection: the copy over an interval of length `3^{-n}` needs at least
`3^{-n}/r` squares. -/
lemma gcopy_proj (w : Block) {r : ℝ} (hr : 0 < r) :
    mesh w.length ≤ (coverNum (gcopy a w) r : ℝ) * r := by
  obtain ⟨t0, ht0⟩ := usq_cover hr
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0
    (((gcopy_sub_graph w).trans (graph_sub_usq ha ha1)).trans ht0)
  have hproj : Icc (H w 0) (H w 0 + mesh w.length) ⊆ ⋃ p ∈ t, Icc p.1 (p.1 + r) := by
    intro x hx
    have hm := mesh_pos w.length
    set s := (x - H w 0) / mesh w.length
    have hs : s ∈ I := ⟨div_nonneg (by linarith [hx.1]) hm.le,
      (div_le_one hm).mpr (by linarith [hx.2])⟩
    have hxs : H w s = x := by
      have := H_sub_H0 w s
      simp only [s, div_mul_cancel₀ _ hm.ne'] at this; linarith
    obtain ⟨p, hp, hm'⟩ := mem_iUnion₂.mp (ht ⟨H w s, ⟨s, hs, rfl⟩, rfl⟩)
    exact mem_iUnion₂.mpr ⟨p, hp, by rw [← hxs]; exact hm'.1⟩
  have := interval_cost t (fun p => p.1) hr.le hproj
  have h2 : (t.card : ℝ) ≤ coverNum (gcopy a w) r := by exact_mod_cast htc
  nlinarith

/-- For `a ≠ 1/2` the copy is an affine image of the graph, so the covering
numbers of the graph are at most a constant times those of the copy. -/
lemma coverNum_graph_le (hh : a ≠ 1/2) (w : Block) {r : ℝ} (hr : 0 < r) :
    (coverNum (graph a) r : ℝ) ≤
      (2 * max ((3:ℝ)^w.length) (1/|sl a w|) + 1)^2 * coverNum (gcopy a w) r := by
  classical
  set n := w.length
  set s := sl a w
  set c := V a w 0
  have hs0 : s ≠ 0 := sl_ne ha hh w
  have hs : 0 < |s| := abs_pos.mpr hs0
  set K := max ((3:ℝ)^n) (1/|s|)
  have hK1 : (3:ℝ)^n ≤ K := le_max_left _ _
  have hK2 : 1/|s| ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := (by positivity : (0:ℝ) ≤ 3^n).trans hK1
  obtain ⟨t0, ht0⟩ := usq_cover hr
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0
    (((gcopy_sub_graph w).trans (graph_sub_usq ha ha1)).trans ht0)
  have hbox : ∀ p : Plane, ∃ tp : Finset Plane, (tp.card : ℝ) ≤ (2*K + 1)^2 ∧
      Icc ((p.1 - H w 0) * 3^n) ((p.1 - H w 0) * 3^n + 2*r*K) ×ˢ
        Icc ((p.2 - c)/s - r/|s|) ((p.2 - c)/s - r/|s| + 2*r*K) ⊆ ⋃ q ∈ tp, square q.1 q.2 r := by
    intro p
    obtain ⟨tp, hc, hcov⟩ := cover_box_card (x0 := (p.1 - H w 0) * 3^n)
      (y0 := (p.2 - c)/s - r/|s|) (L := 2*r*K) hr (by positivity)
    refine ⟨tp, ?_, hcov⟩
    rwa [show 2*r*K/r = 2*K by field_simp] at hc
  choose tp htp using hbox
  set T := t.biUnion tp
  have hcov : graph a ⊆ ⋃ q ∈ T, square q.1 q.2 r := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : (H w x, fn a (H w x)) ∈ gcopy a w := ⟨H w x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨p, hp, hsq⟩ := mem_iUnion₂.mp (ht hmem)
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hsq
    have hxH : x = (H w x - H w 0) * 3^n := by
      rw [H_sub_H0, mesh]; field_simp; rfl
    have hfx : fn a (H w x) = c + s * fn a x := by
      rw [fn_word ha ha1 w hx, V_affine]
    have hy : |fn a x - (p.2 - c)/s| ≤ r/|s| := by
      have e : fn a x - (p.2 - c)/s = (fn a (H w x) - p.2)/s := by
        rw [hfx]; field_simp; ring
      rw [e, abs_div]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hs.le
    have hpt : (x, fn a x) ∈ Icc ((p.1 - H w 0) * 3^n) ((p.1 - H w 0) * 3^n + 2*r*K) ×ˢ
        Icc ((p.2 - c)/s - r/|s|) ((p.2 - c)/s - r/|s| + 2*r*K) := by
      have h3n : (0:ℝ) < 3^n := by positivity
      have hrK : r * 3^n ≤ 2*r*K := by nlinarith
      have hrs : r/|s| ≤ r*K := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hK2 hr.le
      obtain ⟨hy1, hy2⟩ := abs_le.mp hy
      refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
      · rw [hxH]; exact mul_le_mul_of_nonneg_right (by linarith) h3n.le
      · rw [hxH]; nlinarith
    obtain ⟨q, hq, hqs⟩ := mem_iUnion₂.mp ((htp p).2 hpt)
    exact mem_iUnion₂.mpr ⟨q, Finset.mem_biUnion.mpr ⟨p, hp, hq⟩, hqs⟩
  have hcard : (T.card : ℝ) ≤ t.card * (2*K + 1)^2 := by
    calc (T.card : ℝ) ≤ ∑ p ∈ t, ((tp p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ t, (2*K + 1)^2 := Finset.sum_le_sum fun p _ => (htp p).1
      _ = t.card * (2*K + 1)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have htc' : (t.card : ℝ) ≤ coverNum (gcopy a w) r := by exact_mod_cast htc
  calc (coverNum (graph a) r : ℝ) ≤ T.card := by exact_mod_cast coverNum_le T hcov
    _ ≤ t.card * (2*K + 1)^2 := hcard
    _ ≤ coverNum (gcopy a w) r * (2*K + 1)^2 :=
        mul_le_mul_of_nonneg_right htc' (by positivity)
    _ = _ := by ring

/-- Every ternary copy has the full upper box dimension of the graph. -/
theorem ubox_gcopy (w : Block) : ENNReal.ofReal (fullBox a) ≤ ubox (gcopy a w) := by
  have hne : (gcopy a w).Nonempty := ⟨_, ⟨H w 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩⟩
  have hge1 : ∀ r, 0 < r → (1:ℝ) ≤ coverNum (gcopy a w) r := fun r hr => by
    obtain ⟨t0, ht0⟩ := usq_cover hr
    exact_mod_cast one_le_coverNum hne
      ⟨t0, (((gcopy_sub_graph w).trans (graph_sub_usq ha ha1)).trans ht0)⟩
  have hlogr : Tendsto (fun r : ℝ => -log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hz (C : ℝ) : Tendsto (fun r : ℝ => C / -log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogr
  rcases le_or_gt a (1/2) with hm | hm
  · -- box dimension one: horizontal projection
    rw [fullBox_low hm]
    refine ofReal_le_ubox (g := fun r => log (mesh w.length) / -log r + 1) ?_ ?_
    · simpa using (hz (log (mesh w.length))).add_const 1
    · filter_upwards [eventually_Ioo] with r hr
      have hl : 0 < -log r := neg_pos.mpr (log_neg hr.1 hr.2)
      have hp := gcopy_proj ha ha1 w hr.1
      have hpos := mesh_pos w.length
      have hlog : log (mesh w.length) ≤ log (coverNum (gcopy a w) r) + log r := by
        rw [← log_mul (by linarith [hge1 r hr.1]) hr.1.ne']
        exact log_le_log hpos hp
      rw [div_add_one hl.ne', div_le_div_iff_of_pos_right hl]; linarith
  · rw [fullBox_high hm]
    have hh : a ≠ 1/2 := hm.ne'
    set C := (2 * max ((3:ℝ)^w.length) (1/|sl a w|) + 1)^2
    have hC : 1 ≤ C := by
      have : (0:ℝ) ≤ max ((3:ℝ)^w.length) (1/|sl a w|) :=
        (by positivity : (0:ℝ) ≤ 3^w.length).trans (le_max_left _ _)
      nlinarith
    have hbox := box_dimension hm ha1
    have hbox' : Tendsto (fun r : ℝ => log (coverNum (graph a) r) / -log r) (𝓝[>] 0)
        (𝓝 (boxD a)) := by
      refine hbox.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [coverNum_graph ha ha1 hr]
    refine ofReal_le_ubox (g := fun r => log (coverNum (graph a) r) / -log r - log C / -log r)
      (by simpa using hbox'.sub (hz (log C))) ?_
    filter_upwards [eventually_Ioo] with r hr
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr.1 hr.2)
    have h1 := coverNum_graph_le ha ha1 hh w hr.1
    have hg1 : (1:ℝ) ≤ coverNum (gcopy a w) r := hge1 r hr.1
    have hG1 : (1:ℝ) ≤ coverNum (graph a) r := by
      obtain ⟨t0, ht0⟩ := usq_cover hr.1
      exact_mod_cast one_le_coverNum
        (show (graph a).Nonempty from ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩)
        ⟨t0, (graph_sub_usq ha ha1).trans ht0⟩
    have hlog : log (coverNum (graph a) r) ≤ log C + log (coverNum (gcopy a w) r) := by
      rw [← log_mul (by linarith) (by linarith)]
      exact log_le_log (by linarith) h1
    rw [← sub_div, div_le_div_iff_of_pos_right hl]; linarith

end Graph

section Baire

variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
include ha ha1

/-- Baire: some piece of a countable cover of the graph has a closure that
contains a full ternary copy. -/
lemma exists_gcopy (F : ℕ → Set Plane) (hF : graph a ⊆ ⋃ i, F i) :
    ∃ i, ∃ w : Block, gcopy a w ⊆ closure (graph a ∩ F i) := by
  set K := graph a
  have hK : IsCompact K := graph_compact ha ha1
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  haveI : Nonempty K := ⟨⟨(0, fn a 0), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  let f : ℕ → Set K := fun i => Subtype.val ⁻¹' closure (K ∩ F i)
  have hc : ∀ i, IsClosed (f i) := fun i => isClosed_closure.preimage continuous_subtype_val
  have hU : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF z.2)
    exact mem_iUnion.mpr ⟨i, subset_closure ⟨z.2, hi⟩⟩
  obtain ⟨i, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  obtain ⟨x, hx, hzx⟩ := z.2
  simp only at hzx
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp (fn_cont ha ha1) x hx ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hδ hε) (show (1/3:ℝ) < 1 by norm_num)
  have hmesh : mesh n < min δ ε := by rwa [mesh, ← one_div_pow]
  obtain ⟨w, hw, t0, ht0, hwt⟩ := H_surj n hx
  refine ⟨i, w, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hlen := mem_words.mp hw
  have hd : |H w t - x| < min δ ε := by
    rw [← hwt, H_eq, H_eq, hlen]
    have e : ((idx w:ℝ) + t) * mesh n - (idx w + t0) * mesh n = (t - t0) * mesh n := by ring
    rw [e, abs_mul, abs_of_pos (mesh_pos n)]
    have : |t - t0| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, ht0.2], by linarith [ht.2, ht0.1]⟩
    calc |t - t0| * mesh n ≤ 1 * mesh n := mul_le_mul_of_nonneg_right this (mesh_pos n).le
      _ < min δ ε := by rw [one_mul]; exact hmesh
  have hHI := H_mem w ht
  have hf := hcont (H w t) hHI (by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _))
  have hmemK : (H w t, fn a (H w t)) ∈ K := ⟨H w t, hHI, rfl⟩
  have hin : (⟨_, hmemK⟩ : K) ∈ ball z ε := by
    rw [mem_ball, Subtype.dist_eq, ← hzx, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨hd.trans_le (min_le_right _ _), hf⟩
  exact (interior_subset (hball hin) : (⟨_, hmemK⟩ : K) ∈ f i)

/-- **Corollary 8**, packing dimension: for `0 < a < 1` the packing dimension and
the upper box dimension of the graph both equal the box dimension
(`fullBox a = 1` for `a ≤ 1/2`). -/
theorem packing_eq_box : packDim (graph a) = ENNReal.ofReal (fullBox a) ∧
    ubox (graph a) = ENNReal.ofReal (fullBox a) := by
  have hub := ubox_graph ha ha1
  refine ⟨le_antisymm ?_ ?_, hub⟩
  · rw [← hub]
    refine iInf₂_le_of_le (fun _ => univ) (fun z _ => mem_iUnion.mpr ⟨0, mem_univ z⟩) ?_
    simp
  · refine le_iInf₂ fun F hF => ?_
    obtain ⟨i, w, hw⟩ := exists_gcopy ha ha1 F hF
    have hsub : closure (graph a ∩ F i) ⊆ USq :=
      (closure_minimal inter_subset_left (graph_compact ha ha1).isClosed).trans
        (graph_sub_usq ha ha1)
    calc ENNReal.ofReal (fullBox a) ≤ ubox (gcopy a w) := ubox_gcopy ha ha1 w
      _ ≤ ubox (closure (graph a ∩ F i)) := ubox_mono hw hsub
      _ = ubox (graph a ∩ F i) := ubox_closure (inter_subset_left.trans (graph_sub_usq ha ha1))
      _ ≤ ⨆ i, ubox (graph a ∩ F i) := le_iSup (fun i => ubox (graph a ∩ F i)) i

end Baire

end
end Okamoto
