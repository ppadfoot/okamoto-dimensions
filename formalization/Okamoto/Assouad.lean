import Okamoto.SliceLower
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Assouad dimension of Okamoto graphs (Theorem 16)

`coverNum E r` is the least number of closed squares of side `r` covering `E`,
and `assouadDim K` is the infimum of the exponents `s ≥ 0` with
`coverNum (K ∩ B(z,R)) r ≤ C (R/r)^s` for `z ∈ K`, `0 < r < R ≤ 1`. -/

namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-- Least number of closed squares of side `r` covering `E`. -/
def coverNum (E : Set Plane) (r : ℝ) : ℕ :=
  sInf {m | ∃ t : Finset Plane, t.card ≤ m ∧ E ⊆ ⋃ p ∈ t, square p.1 p.2 r}

/-- The Assouad covering condition with exponent `s`. -/
def AssouadBound (K : Set Plane) (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ z ∈ K, ∀ r R : ℝ, 0 < r → r < R → R ≤ 1 →
    (coverNum (K ∩ closedBall z R) r : ℝ) ≤ C * (R / r)^s

/-- Assouad dimension: the infimum of admissible exponents. -/
def assouadDim (K : Set Plane) : ℝ := sInf {s : ℝ | 0 ≤ s ∧ AssouadBound K s}

lemma coverNum_le {E : Set Plane} {r : ℝ} (t : Finset Plane)
    (h : E ⊆ ⋃ p ∈ t, square p.1 p.2 r) : coverNum E r ≤ t.card :=
  Nat.sInf_le ⟨t, le_rfl, h⟩

lemma exists_cover_of_coverNum {E : Set Plane} {r : ℝ} (t0 : Finset Plane)
    (h0 : E ⊆ ⋃ p ∈ t0, square p.1 p.2 r) :
    ∃ t : Finset Plane, t.card ≤ coverNum E r ∧ E ⊆ ⋃ p ∈ t, square p.1 p.2 r :=
  Nat.sInf_mem (s := {m | ∃ t : Finset Plane, t.card ≤ m ∧ E ⊆ ⋃ p ∈ t, square p.1 p.2 r})
    ⟨t0.card, t0, le_rfl, h0⟩

/-- Covering a rectangle of width at most `r` by a column of squares. -/
lemma cover_rect {x0 w c d r : ℝ} (hr : 0 < r) (hw : w ≤ r) (hcd : c ≤ d) :
    ∃ t : Finset Plane, (t.card : ℝ) ≤ (d - c) / r + 1 ∧
      Icc x0 (x0 + w) ×ˢ Icc c d ⊆ ⋃ p ∈ t, square p.1 p.2 r := by
  classical
  refine ⟨(Finset.univ : Finset (Fin (⌊(d-c)/r⌋₊+1))).image
    (fun i : Fin (⌊(d-c)/r⌋₊+1) => (x0, c + ((i:ℕ):ℝ) * r)), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    linarith [Nat.floor_le (div_nonneg (sub_nonneg.mpr hcd) hr.le)]
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := grid_cell hr (show y ∈ Icc c (c + (d - c)) by simpa using hy)
    refine mem_iUnion₂.mpr ⟨(x0, c + (i:ℕ) * r), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      ⟨⟨hx.1, hx.2.trans (by linarith)⟩, hi⟩⟩

open Classical in
/-- The sum of lengths of a family of sets with multiplicity at most `L`
inside a window is at most `L` times the window length. -/
lemma sum_volume_inter_le {ι : Type*} (t : Finset ι) (A : ι → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (L : ℕ)
    (hL : ∀ y, (t.filter (fun i => y ∈ A i)).card ≤ L) (W : Set ℝ) (hW : MeasurableSet W) :
    ∑ i ∈ t, volume (A i ∩ W) ≤ L * volume W := by
  classical
  have hpt : ∀ y, ∑ i ∈ t, (A i ∩ W).indicator (fun _ => (1:ℝ≥0∞)) y ≤
      (L : ℝ≥0∞) * W.indicator (fun _ => (1:ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy, mul_one]
      calc ∑ i ∈ t, (A i ∩ W).indicator (fun _ => (1:ℝ≥0∞)) y
          = ((t.filter (fun i => y ∈ A i)).card : ℝ≥0∞) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : y ∈ A i <;> simp [h, hy]
        _ ≤ L := by exact_mod_cast hL y
    · rw [indicator_of_notMem hy, mul_zero]
      exact le_of_eq (Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hy h.2) _)
  have hint := lintegral_mono (μ := volume) hpt
  rw [lintegral_finsetSum' _ (fun i _ =>
      (measurable_const.indicator ((hA i).inter hW)).aemeasurable),
    lintegral_const_mul _ (measurable_const.indicator hW)] at hint
  simpa only [lintegral_indicator_const ((hA _).inter hW), lintegral_indicator_const hW, one_mul]
    using hint

lemma Icc_inter_length {a1 b1 a2 b2 : ℝ} (h : max a1 a2 ≤ min b1 b2) :
    min b1 b2 - max a1 a2 = (volume (Icc a1 b1 ∩ Icc a2 b2)).toReal := by
  rw [Icc_inter_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2)

lemma mem_graph_iff {p : Plane} : p ∈ graph a ↔ p.1 ∈ I ∧ p.2 = fn a p.1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx, he⟩; exact ⟨p.1, hx, Prod.ext rfl he.symm⟩

include ha ha1 in
lemma graph_in_column {u v : Block} {x : ℝ} (hx : x ∈ H (u ++ v) '' I) :
    fn a x ∈ J a (u ++ v) := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [fn_word ha ha1 _ ht]
  exact V_bounds a _ (fn_mem ha ha1 ht)

include ha ha1 hh in
/-- Covering the graph over one column of depth `m`, inside a height window. -/
lemma cover_column {m n : ℕ} (u : Block) (hu : u.length = m) {r R yc : ℝ} (hr : 0 < r)
    (hmr : mesh (m+n) ≤ r) (hR : 0 ≤ R) :
    ∃ t : Finset Plane, (t.card : ℝ) ≤ 3^n + 2 * R * Lmax a n / r ∧
      graph a ∩ ((H u '' I) ×ˢ Icc (yc - R) (yc + R)) ⊆ ⋃ p ∈ t, square p.1 p.2 r := by
  classical
  set W := Icc (yc - R) (yc + R)
  set c : Block → ℝ := fun v => max (low a (u++v)) (yc - R)
  set d : Block → ℝ := fun v => min (low a (u++v) + scale a (u++v)) (yc + R)
  set x0 : Block → ℝ := fun v => idx (u++v) * mesh (m+n)
  have hloc : ∀ v : Block, ∃ tv : Finset Plane,
      (tv.card : ℝ) ≤ 1 + (volume (J a (u++v) ∩ W)).toReal / r ∧
      Icc (x0 v) (x0 v + mesh (m+n)) ×ˢ Icc (c v) (d v) ⊆ ⋃ p ∈ tv, square p.1 p.2 r := by
    intro v
    by_cases hcd : c v ≤ d v
    · obtain ⟨tv, h1, h2⟩ := cover_rect (x0 := x0 v) hr hmr hcd
      refine ⟨tv, ?_, h2⟩
      have hl : d v - c v = (volume (J a (u++v) ∩ W)).toReal := Icc_inter_length hcd
      rw [← hl]
      linarith
    · refine ⟨∅, by simp; positivity, ?_⟩
      intro p hp
      exact absurd (hp.2.1.trans hp.2.2) hcd
  choose tv htv1 htv2 using hloc
  refine ⟨(words n).biUnion tv, ?_, ?_⟩
  · have hsum : ∑ v ∈ words n, (volume (J a (u++v) ∩ W)).toReal ≤ 2 * R * Lmax a n := by
      rw [← ENNReal.toReal_sum (fun v _ => measure_ne_top_of_subset inter_subset_right
        (by simp [W, Real.volume_Icc]))]
      have hle := sum_volume_inter_le (words n) (fun v => J a (u++v)) (fun v => measurableSet_J a _)
        (Lmax a n) (fun y => card_ext_le ha hh u n y) W measurableSet_Icc
      have hW : volume W = ENNReal.ofReal (2 * R) := by
        simp only [W, Real.volume_Icc]; ring_nf
      rw [hW] at hle
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        ENNReal.ofReal_ne_top) hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at this
      linarith
    calc ((words n).biUnion tv).card ≤ ∑ v ∈ words n, ((tv v).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ v ∈ words n, (1 + (volume (J a (u++v) ∩ W)).toReal / r) := Finset.sum_le_sum fun v _ => htv1 v
      _ = 3^n + (∑ v ∈ words n, (volume (J a (u++v) ∩ W)).toReal) / r := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, card_words, nsmul_eq_mul,
            mul_one]; push_cast; ring
      _ ≤ 3^n + 2 * R * Lmax a n / r := by gcongr
  · rintro ⟨x, y⟩ ⟨hg, hxu, hy⟩
    obtain ⟨hxI, hyx⟩ := mem_graph_iff.mp hg
    have hyx' : y = fn a x := hyx
    subst hyx'
    obtain ⟨t', ht', rfl⟩ := hxu
    obtain ⟨v, hv, t, ht, rfl⟩ := H_surj n ht'
    have huv : u ++ v ∈ words (m+n) := by
      rw [mem_words, List.length_append, hu, mem_words.mp hv]
    rw [← H_append] at hy ⊢
    have hJ := graph_in_column ha ha1 (u := u) (v := v) ⟨t, ht, rfl⟩
    have hmem : (H (u ++ v) t, fn a (H (u ++ v) t)) ∈
        Icc (x0 v) (x0 v + mesh (m+n)) ×ˢ Icc (c v) (d v) := by
      refine ⟨col_H huv ht, ⟨max_le hJ.1 hy.1, le_min hJ.2 hy.2⟩⟩
    obtain ⟨p, hp, hsq⟩ := mem_iUnion₂.mp (htv2 v hmem)
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨v, hv, hp⟩, hsq⟩

lemma mesh_add (m n : ℕ) : mesh (m+n) * 3^n = mesh m := by
  unfold mesh; rw [pow_add]; field_simp

include ha ha1 hh in
/-- Theorem 16, upper half: every exponent above `1 + lrate a / log 3` is admissible. -/
theorem assouad_upper {s : ℝ} (hs : 1 + lrate a / log 3 < s) :
    AssouadBound (graph a) s := by
  classical
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hs1 : 1 < s := by linarith [div_nonneg (lrate_nonneg (a := a)) hl3.le]
  set b := exp ((s - 1) * log 3)
  have hb : lrate a < log b := by
    rw [log_exp]; have := (div_lt_iff₀ hl3).mp (by linarith : lrate a / log 3 < s - 1); linarith
  obtain ⟨C, hC0, hC⟩ := Lmax_le_pow ha ha1 hh (exp_pos _) hb
  refine ⟨36 + 8 * C * 9^(s-1), ?_⟩
  intro z _ r R hr hrR hR1
  have hR0 : 0 < R := hr.trans hrR
  obtain ⟨m, hm1, hm2⟩ := exists_pow_scale (r := R/2) (by positivity) (by linarith)
  have hex : ∃ n, mesh (m+n) ≤ r := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((mesh_tendsto).eventually (ge_mem_nhds hr))
    exact ⟨N, hN _ (Nat.le_add_left _ _)⟩
  set n := Nat.find hex
  have hn : mesh (m+n) ≤ r := Nat.find_spec hex
  have hn1 : 1 ≤ n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    rw [this, add_zero] at hn; linarith
  have hn' : r < mesh (m + (n-1)) := by
    have := Nat.find_min hex (show n - 1 < n by omega)
    push Not at this; exact this
  have h3n : (3:ℝ)^n < 9 * R / r := by
    have e1 := mesh_add m n
    have e2 := mesh_add (m + (n-1)) 1
    rw [show m + (n-1) + 1 = m + n by omega, pow_one] at e2
    rw [lt_div_iff₀ hr]
    nlinarith [mesh_pos (m+n)]
  -- columns near `z`
  set U := (words m).filter (fun u => ∃ x ∈ H u '' I, |x - z.1| ≤ R)
  have hU : U.card ≤ 4 := by
    apply small_spread _ idx 3
    · intro u hu v hv he
      exact idx_inj (by rw [mem_words.mp (Finset.mem_filter.mp hu).1,
        mem_words.mp (Finset.mem_filter.mp hv).1]) he
    · intro u hu v hv
      obtain ⟨hu1, x, hx, hxz⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv1, x', hx', hxz'⟩ := Finset.mem_filter.mp hv
      have h1 := H_image_sub u hx
      have h2 := H_image_sub v hx'
      rw [mem_words.mp hu1] at h1; rw [mem_words.mp hv1] at h2
      rw [abs_le] at hxz hxz'
      have hm := mesh_pos m
      have : (idx u : ℝ) ≤ idx v + 3 := by
        have h3 : (idx u : ℝ) * mesh m ≤ (idx v + 3) * mesh m := by nlinarith [h1.1, h2.2]
        exact le_of_mul_le_mul_right h3 hm
      have : idx u ≤ idx v + 3 := by exact_mod_cast this
      omega
  have hcol : ∀ u : Block, ∃ tu : Finset Plane, (u ∈ U →
      (tu.card : ℝ) ≤ 3^n + 2 * R * Lmax a n / r ∧
      graph a ∩ ((H u '' I) ×ˢ Icc (z.2 - R) (z.2 + R)) ⊆ ⋃ p ∈ tu, square p.1 p.2 r) := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨tu, h1, h2⟩ := cover_column ha ha1 hh (n := n) u
        (mem_words.mp (Finset.mem_filter.mp hu).1) (yc := z.2) hr hn hR0.le
      exact ⟨tu, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hu⟩
  choose tu htu using hcol
  have hcov : graph a ∩ closedBall z R ⊆ ⋃ p ∈ U.biUnion tu, square p.1 p.2 r := by
    rintro ⟨x, y⟩ ⟨hg, hb⟩
    obtain ⟨hxI, hyx⟩ := mem_graph_iff.mp hg
    have hyx' : y = fn a x := hyx
    subst hyx'
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hb
    obtain ⟨u, hu, t, ht, rfl⟩ := H_surj m hxI
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, H u t, ⟨t, ht, rfl⟩, hb.1⟩
    have hin : (H u t, fn a (H u t)) ∈ graph a ∩ ((H u '' I) ×ˢ Icc (z.2 - R) (z.2 + R)) :=
      ⟨mem_graph_iff.mpr ⟨H_mem u ht, rfl⟩, ⟨t, ht, rfl⟩,
        ⟨by linarith [(abs_le.mp hb.2).1], by linarith [(abs_le.mp hb.2).2]⟩⟩
    obtain ⟨p, hp, hsq⟩ := mem_iUnion₂.mp ((htu u huU).2 hin)
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨u, huU, hp⟩, hsq⟩
  have hRr : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
  have hLn : (Lmax a n : ℝ) ≤ C * (9 * R / r)^(s-1) := by
    refine (hC n).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have : b^n = ((3:ℝ)^n)^(s-1) := by
      rw [rpow_def_of_pos (by positivity), log_pow, ← exp_nat_mul]; congr 1; ring
    rw [this]
    exact rpow_le_rpow (by positivity) h3n.le (by linarith)
  calc (coverNum (graph a ∩ closedBall z R) r : ℝ) ≤ (U.biUnion tu).card := by
        exact_mod_cast coverNum_le _ hcov
    _ ≤ ∑ u ∈ U, ((tu u).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, (3^n + 2 * R * Lmax a n / r) := Finset.sum_le_sum fun u hu => (htu u hu).1
    _ = U.card * (3^n + 2 * R * Lmax a n / r) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (9 * R / r + 2 * (R / r) * (C * (9 * R / r)^(s-1))) := by
        apply mul_le_mul (by exact_mod_cast hU) _ (by positivity) (by norm_num)
        have h2 : 2 * R * (Lmax a n : ℝ) / r ≤ 2 * (R/r) * (C * (9*R/r)^(s-1)) := by
          rw [show 2 * R * (Lmax a n : ℝ) / r = 2 * (R/r) * Lmax a n by ring]
          exact mul_le_mul_of_nonneg_left hLn (by positivity)
        linarith [h3n.le]
    _ = 36 * (R / r) + 8 * C * 9^(s-1) * (R / r)^(s-1) * (R / r) := by
        rw [mul_div_assoc 9 R r, mul_rpow (by norm_num) (by positivity)]; ring
    _ = 36 * (R / r) + 8 * C * 9^(s-1) * (R / r)^s := by
        rw [mul_assoc (8 * C * 9^(s-1)), ← rpow_add_one (by positivity), sub_add_cancel]
    _ ≤ 36 * (R / r)^s + 8 * C * 9^(s-1) * (R / r)^s := by
        gcongr
        calc R / r = (R / r)^(1:ℝ) := (rpow_one _).symm
          _ ≤ (R / r)^s := rpow_le_rpow_of_exponent_le hRr hs1.le
    _ = (36 + 8 * C * 9^(s-1)) * (R / r)^s := by ring

/-! ## The lower bound -/

lemma V_zeros (a : ℝ) (m : ℕ) (t : ℝ) : V a (List.replicate m 0) t = a^m * t := by
  induction m with
  | zero => simp [V]
  | succ m ih => rw [List.replicate_succ, V, ih, vert]; simp; ring

lemma low_zeros (ha : 0 < a) (m : ℕ) (v : Block) :
    low a (List.replicate m 0 ++ v) = a^m * low a v := by
  simp only [low, V_append, V_zeros]
  exact (mul_min_of_nonneg _ _ (pow_nonneg ha.le m)).symm

lemma scale_zeros (ha : 0 < a) (m : ℕ) (v : Block) :
    scale a (List.replicate m 0 ++ v) = a^m * scale a v := by
  rw [scale_append]
  congr 1
  induction m with
  | zero => simp [scale]
  | succ m ih => rw [List.replicate_succ, scale, ih, coeff, if_neg (by decide), abs_of_pos ha,
      pow_succ']

lemma idx_zeros (m : ℕ) (v : Block) : idx (List.replicate m 0 ++ v) = idx v := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, idx, ih]; simp

lemma scale_ge (ha12 : 1/2 < a) (ha1 : a < 1) (v : Block) : (2*a-1)^v.length ≤ scale a v := by
  induction v with
  | nil => simp [scale]
  | cons i v ih =>
    rw [scale, List.length_cons, pow_succ']
    apply mul_le_mul _ ih (pow_nonneg (by linarith) _) (abs_nonneg _)
    unfold coeff; split_ifs
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

lemma H_zeros_sub {m n : ℕ} {v : Block} (hv : v ∈ words n) :
    H (List.replicate m 0 ++ v) '' I ⊆ Icc 0 (mesh m) := by
  intro x hx
  have h := H_image_sub _ hx
  rw [idx_zeros, List.length_append, List.length_replicate, mem_words.mp hv] at h
  have hi : (idx v : ℝ) + 1 ≤ 3^n := by
    have := idx_lt v; rw [mem_words.mp hv] at this; exact_mod_cast this
  have hm := mesh_add m n
  have hp := mesh_pos (m+n)
  refine ⟨le_trans (by positivity) h.1, h.2.trans ?_⟩
  rw [← hm, mul_comm (mesh (m+n))]; exact mul_le_mul_of_nonneg_right hi hp.le

/-- An interval covered by finitely many intervals of length `r`. -/
lemma length_le_card {α R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (T : Finset Plane)
    (h : Icc α (α + R) ⊆ ⋃ q ∈ T, Icc q.2 (q.2 + r)) : R ≤ T.card * r := by
  have h1 := measure_mono (μ := volume) h
  have h2 := h1.trans (measure_biUnion_finset_le T _)
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul] at h2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

include ha ha1 hh in
/-- For every `n ≥ 1`, Assouad covering at the scales `3^{-m}`, `3^{-m-n}` forces
`Lmax a n · 3^n ≤ 3 C (3^n)^s`. -/
lemma lower_count (ha12 : 1/2 < a) {s C : ℝ}
    (hC : ∀ z ∈ graph a, ∀ r R : ℝ, 0 < r → r < R → R ≤ 1 →
      (coverNum (graph a ∩ closedBall z R) r : ℝ) ≤ C * (R / r)^s) {n : ℕ} (hn : 1 ≤ n) :
    (Lmax a n : ℝ) * 3^n ≤ 3 * C * ((3:ℝ)^n)^s := by
  classical
  set c := 2*a - 1
  have hc0 : 0 < c := by simp only [c]; linarith
  have hq : 1 < 3*a := by linarith
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop (2 / c^n)) |>.imp
    fun m h => h m le_rfl
  have hm' : 2 * mesh m ≤ a^m * c^n := by
    have : 2 ≤ (3*a)^m * c^n := by rwa [div_le_iff₀ (by positivity)] at hm
    unfold mesh; rw [mul_pow] at this
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [pow_pos (show (0:ℝ) < 3 by norm_num) m]
  set R := mesh m
  set r := mesh (m+n)
  have hRr : R = r * 3^n := (mesh_add m n).symm
  have hr0 : 0 < r := mesh_pos _
  have hrR : r < R := by rw [hRr]; exact lt_mul_of_one_lt_right hr0 (one_lt_pow₀ (by norm_num) (by omega))
  have hR1 : R ≤ 1 := by unfold R mesh; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨w0, hw0, hmw0⟩ := exists_Lmax (a := a) n
  set y0 := low a w0
  have hy0 : y0 ∈ I := J_sub ha ha1 w0 (low_mem_J a w0)
  set F := (words n).filter (fun v => y0 ∈ J a v)
  have hF : F.card = Lmax a n := hmw0
  set pz := a^m * y0
  -- the centre
  have hz0 : ∃ t ∈ I, fn a (H (List.replicate m 0) t) = pz := by
    have := cylinder_range ha ha1 (List.replicate m 0)
    have hJ : pz ∈ Icc (low a (List.replicate m 0)) (low a (List.replicate m 0) +
        scale a (List.replicate m 0)) := by
      have hl : low a (List.replicate m 0) = 0 := by
        have := low_zeros ha m []; rw [List.append_nil] at this; rw [this]; simp [low, V]
      have hs : scale a (List.replicate m 0) = a^m := by
        have := scale_zeros ha m []; rw [List.append_nil] at this; rw [this]; simp [scale]
      rw [hl, hs, zero_add]
      exact ⟨mul_nonneg (pow_nonneg ha.le _) hy0.1, mul_le_of_le_one_right (pow_nonneg ha.le _) hy0.2⟩
    rw [← this] at hJ
    obtain ⟨t, ht, h⟩ := hJ
    exact ⟨t, ht, h⟩
  obtain ⟨t0, ht0, hft0⟩ := hz0
  set xz := H (List.replicate m 0) t0
  have hxz : xz ∈ Icc 0 (mesh m) := by
    have hsub := H_zeros_sub (m := m) (n := 0) (v := []) (by simp)
    rw [List.append_nil] at hsub
    exact hsub ⟨t0, ht0, rfl⟩
  set z : Plane := (xz, pz)
  have hzg : z ∈ graph a := mem_graph_iff.mpr ⟨H_mem _ ht0, hft0.symm⟩
  have hN := hC z hzg r R hr0 hrR hR1
  rw [show R / r = (3:ℝ)^n by rw [hRr]; field_simp] at hN
  -- an optimal cover
  obtain ⟨p0, hp0⟩ := has_cover ha ha1 (m+n)
  obtain ⟨t, htc, htcov⟩ := exists_cover_of_coverNum (E := graph a ∩ closedBall z R) (r := r)
    (Finset.univ.image p0) (fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hp0 hq.1)
      exact mem_iUnion₂.mpr ⟨p0 i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩)
  set T : Block → Finset Plane := fun v =>
    t.filter (fun q => ∃ x ∈ H (List.replicate m 0 ++ v) '' I, x ∈ Icc q.1 (q.1 + r))
  -- each descendant column needs `3^n` squares
  have hTv : ∀ v ∈ F, (3:ℝ)^n ≤ (T v).card := by
    intro v hv
    obtain ⟨hvw, hyv⟩ := Finset.mem_filter.mp hv
    set w := List.replicate m 0 ++ v
    have hl := low_zeros ha m v
    have hs := scale_zeros ha m v
    have hsc := scale_ge ha12 ha1 v
    rw [mem_words.mp hvw] at hsc
    have hpJ : pz ∈ J a w := by
      simp only [J, w, hl, hs]
      exact ⟨mul_le_mul_of_nonneg_left hyv.1 (pow_nonneg ha.le _),
        by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hyv.2 (pow_nonneg ha.le _)⟩
    have hlen : 2 * R ≤ scale a w := by
      rw [hs]; exact hm'.trans (mul_le_mul_of_nonneg_left hsc (pow_nonneg ha.le _))
    obtain ⟨α, hαJ, hαW⟩ : ∃ α, Icc α (α + R) ⊆ J a w ∧ Icc α (α + R) ⊆ Icc (pz - R) (pz + R) := by
      by_cases hc : pz + R ≤ low a w + scale a w
      · refine ⟨pz, fun y hy => ⟨hpJ.1.trans hy.1, hy.2.trans hc⟩, fun y hy => ⟨by linarith [hy.1],
          hy.2⟩⟩
      · push Not at hc
        refine ⟨pz - R, fun y hy => ⟨by linarith [hy.1, hpJ.1], ?_⟩, fun y hy => ⟨hy.1, by
          linarith [hy.2]⟩⟩
        linarith [hy.2, hpJ.2]
    have hcov : Icc α (α + R) ⊆ ⋃ q ∈ T v, Icc q.2 (q.2 + r) := by
      intro y hy
      have := cylinder_range ha ha1 w
      have hyJ := hαJ hy
      rw [J, ← this] at hyJ
      obtain ⟨t', ht', hft'⟩ := hyJ
      set x := H w t'
      have hxcol : x ∈ Icc 0 (mesh m) := H_zeros_sub hvw ⟨t', ht', rfl⟩
      have hmem : (x, y) ∈ graph a ∩ closedBall z R := by
        refine ⟨mem_graph_iff.mpr ⟨H_mem _ ht', hft'.symm⟩, ?_⟩
        rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
        have := hαW hy
        refine ⟨⟨by simp only [z]; linarith [hxz.2, hxcol.1], by simp only [z]; linarith [hxz.1,
          hxcol.2]⟩, ⟨by simp only [z]; linarith [this.1], by simp only [z]; linarith [this.2]⟩⟩
      obtain ⟨q, hq, hsq⟩ := mem_iUnion₂.mp (htcov hmem)
      exact mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, x, ⟨t', ht', rfl⟩, hsq.1⟩, hsq.2⟩
    have := length_le_card (α := α) (R := R) (r := r) (mesh_pos m).le hr0.le (T v) hcov
    rw [hRr] at this
    exact le_of_mul_le_mul_right (by linarith) hr0
  -- each square meets at most three descendant columns
  have hq3 : ∀ q ∈ t, (F.filter (fun v => q ∈ T v)).card ≤ 3 := by
    intro q _
    apply small_spread _ idx 2
    · intro u hu v hv he
      exact idx_inj (by rw [mem_words.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1,
        mem_words.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1]) he
    · intro u hu v hv
      have hu' := Finset.mem_filter.mp hu
      have hv' := Finset.mem_filter.mp hv
      obtain ⟨_, x, hx, hxq⟩ := Finset.mem_filter.mp hu'.2
      obtain ⟨_, x', hx', hxq'⟩ := Finset.mem_filter.mp hv'.2
      have h1 := H_image_sub _ hx
      have h2 := H_image_sub _ hx'
      have hlu := mem_words.mp (Finset.mem_filter.mp hu'.1).1
      have hlv := mem_words.mp (Finset.mem_filter.mp hv'.1).1
      rw [idx_zeros, List.length_append, List.length_replicate, hlu] at h1
      rw [idx_zeros, List.length_append, List.length_replicate, hlv] at h2
      have : (idx u : ℝ) ≤ idx v + 2 := by
        have h3 : (idx u : ℝ) * r ≤ (idx v + 2) * r := by nlinarith [h1.1, h2.2, hxq.1, hxq.2,
          hxq'.1, hxq'.2]
        exact le_of_mul_le_mul_right h3 hr0
      have : idx u ≤ idx v + 2 := by exact_mod_cast this
      omega
  have hsum : (Lmax a n : ℝ) * 3^n ≤ 3 * t.card := by
    calc (Lmax a n : ℝ) * 3^n = ∑ _v ∈ F, (3:ℝ)^n := by
          rw [Finset.sum_const, nsmul_eq_mul, hF]
      _ ≤ ∑ v ∈ F, ((T v).card : ℝ) := Finset.sum_le_sum hTv
      _ = ∑ q ∈ t, ((F.filter (fun v => q ∈ T v)).card : ℝ) := by
          have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := F) (t := t) (r := fun v q => q ∈ T v)
          have hT : ∀ v, t.bipartiteAbove (fun v q => q ∈ T v) v = T v := by
            intro v
            rw [Finset.bipartiteAbove, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
          simp only [hT] at hdc
          exact_mod_cast hdc
      _ ≤ ∑ _q ∈ t, (3:ℝ) := Finset.sum_le_sum fun q hq => by exact_mod_cast hq3 q hq
      _ = 3 * t.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc (Lmax a n : ℝ) * 3^n ≤ 3 * t.card := hsum
    _ ≤ 3 * coverNum (graph a ∩ closedBall z R) r := by
        have : (t.card:ℝ) ≤ coverNum (graph a ∩ closedBall z R) r := by exact_mod_cast htc
        linarith
    _ ≤ 3 * (C * ((3:ℝ)^n)^s) := by linarith [hN]
    _ = 3 * C * ((3:ℝ)^n)^s := by ring

include ha ha1 hh in
/-- Theorem 16, lower half: admissible exponents are at least `1 + lrate a / log 3`. -/
theorem assouad_lower (ha12 : 1/2 < a) {s : ℝ} (hB : AssouadBound (graph a) s) :
    1 + lrate a / log 3 ≤ s := by
  obtain ⟨C, hC⟩ := hB
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hcount := fun n (hn : 1 ≤ n) => lower_count ha ha1 hh ha12 hC hn
  have hC0 : 0 < C := by
    have h1 := hcount 1 le_rfl
    have : (0:ℝ) < Lmax a 1 * 3^1 := mul_pos (Lmax_pos' 1) (by norm_num)
    by_contra hc; push Not at hc
    have : 3 * C * ((3:ℝ)^1)^s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (rpow_nonneg (by norm_num) _)
    linarith
  have key : ∀ n : ℕ, 1 ≤ n → lrate a ≤ log (3*C) / n + (s - 1) * log 3 := by
    intro n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h := hcount n hn
    have hlog := log_le_log (mul_pos (Lmax_pos' n) (by positivity)) h
    rw [log_mul (Lmax_pos' n).ne' (by positivity), log_mul (by positivity) (by positivity),
      log_rpow (by positivity), log_pow] at hlog
    have hl := lrate_le ha ha1 hh (show n ≠ 0 by omega)
    rw [le_div_iff₀ hn0] at hl
    rw [div_add' _ _ _ hn0.ne', le_div_iff₀ hn0]
    nlinarith
  have hlim : Tendsto (fun n : ℕ => log (3*C) / n + (s - 1) * log 3) atTop (𝓝 ((s-1) * log 3)) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (log (3*C))).add_const ((s-1) * log 3)
    simpa using this
  have hle : lrate a ≤ (s-1) * log 3 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn => key n hn⟩)
  have := (div_le_iff₀ hl3).mpr hle
  linarith

include ha ha1 hh in
/-- **Theorem 16** (Assouad dimension): for `1/2 < a < 1`,
`dim_A G_a = 1 + lrate a / log 3`. -/
theorem assouad_dim_eq (ha12 : 1/2 < a) : assouadDim (graph a) = 1 + lrate a / log 3 := by
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have h0 : 0 ≤ 1 + lrate a / log 3 := by have := lrate_nonneg (a := a); positivity
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨1 + lrate a / log 3 + 1, by linarith, assouad_upper ha ha1 hh (by linarith)⟩
  · rintro s ⟨_, hs⟩; exact assouad_lower ha ha1 hh ha12 hs
  · intro w hw
    refine ⟨(1 + lrate a / log 3 + w) / 2, ⟨by linarith, assouad_upper ha ha1 hh (by linarith)⟩,
      by linarith⟩

include ha ha1 hh in
theorem rho_tendsto :
    Tendsto (fun n : ℕ => (Lmax a n : ℝ) ^ (1 / (n:ℝ))) atTop (𝓝 (rhoA a)) := by
  have h := (continuous_exp.tendsto _).comp (lrate_tendsto ha ha1 hh)
  refine h.congr fun n => ?_
  simp only [Function.comp]
  rw [rpow_def_of_pos (Lmax_pos' n)]; ring_nf

/-- **Theorem 16** for `1/2 < a < 1`: the Assouad dimension of the graph is one
plus the largest Hausdorff dimension of a horizontal slice, and both are given
by the growth constant `ρ = lim (Lmax a n)^{1/n}` of the largest multiplicity. -/
theorem assouad_slices (ha12 : 1/2 < a) (ha1 : a < 1) :
    assouadDim (graph a) = 1 + log (rhoA a) / log 3 ∧
    (∀ y, dimH (slice a y) ≤ ENNReal.ofReal (log (rhoA a) / log 3)) ∧
    (∃ y ∈ I, dimH (slice a y) = ENNReal.ofReal (log (rhoA a) / log 3)) ∧
    Tendsto (fun n : ℕ => (Lmax a n : ℝ) ^ (1 / (n:ℝ))) atTop (𝓝 (rhoA a)) := by
  have ha : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  simp only [rhoA, log_exp]
  refine ⟨assouad_dim_eq ha ha1 hh ha12, slice_dim_le ha ha1 hh, ?_, rho_tendsto ha ha1 hh⟩
  obtain ⟨y, hy, hle⟩ := exists_slice_dim ha ha1 hh ha12
  exact ⟨y, hy, le_antisymm (slice_dim_le ha ha1 hh y) hle⟩

end
end Okamoto
