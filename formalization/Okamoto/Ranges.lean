import Okamoto.Packing

/-! # Theorem 18, graphs over intervals

For a nondegenerate interval `J ⊆ [0,1]` the graph `G(J)` has the same
Hausdorff, upper box, packing and Assouad dimensions and the same box-counting
limit as the full graph, and `f_a(J)` is a nondegenerate interval unless
`a = 1/2` and `f_a` is constant on `J`.  `J` contains a full ternary interval,
over which the graph is the image of `G_a` under the affine map
`Φ(x,y) = (H_w x, V_w y)`; `Φ` is `1`-Lipschitz and, for `a ≠ 1/2`, has a
Lipschitz inverse, so covering numbers of any subset of the graph are at most
a constant times those of its image. -/

namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology

variable {a : ℝ}

/-- The graph over a set of abscissae. -/
def Gs (a : ℝ) (J : Set ℝ) : Set Plane := (fun x => (x, fn a x)) '' J

/-- The affine copy map of a word. -/
def phiW (a : ℝ) (w : Block) (p : Plane) : Plane := (H w p.1, V a w p.2)

lemma Gs_sub_graph {J : Set ℝ} (hJ : J ⊆ I) : Gs a J ⊆ graph a := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hJ hx, rfl⟩

lemma Gs_mono {J J' : Set ℝ} (h : J ⊆ J') : Gs a J ⊆ Gs a J' := image_mono h

lemma abs_sl_le_one (ha : 0 < a) (ha1 : a < 1) (w : Block) : |sl a w| ≤ 1 := by
  induction w with
  | nil => simp [sl]
  | cons i w ih =>
    rw [sl, abs_mul]
    have hc : |coeff a i| ≤ 1 := by
      unfold coeff; split_ifs
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_of_pos ha]; linarith
    exact mul_le_one₀ hc (abs_nonneg _) ih

lemma phiW_lip (ha : 0 < a) (ha1 : a < 1) (w : Block) (p q : Plane) :
    dist (phiW a w p) (phiW a w q) ≤ dist p q := by
  simp only [phiW, Prod.dist_eq, Real.dist_eq]
  have h1 : |H w p.1 - H w q.1| = mesh w.length * |p.1 - q.1| := by
    rw [H_eq, H_eq, show ((idx w:ℝ) + p.1) * mesh w.length - (idx w + q.1) * mesh w.length =
      mesh w.length * (p.1 - q.1) by ring, abs_mul, abs_of_pos (mesh_pos _)]
  have h2 : |V a w p.2 - V a w q.2| = |sl a w| * |p.2 - q.2| := by
    rw [V_affine, V_affine a w q.2, show V a w 0 + sl a w * p.2 - (V a w 0 + sl a w * q.2) =
      sl a w * (p.2 - q.2) by ring, abs_mul]
  rw [h1, h2]
  have hm : mesh w.length ≤ 1 := by
    unfold mesh; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hs := abs_sl_le_one ha ha1 w
  refine max_le_max ?_ ?_
  · nlinarith [abs_nonneg (p.1 - q.1)]
  · nlinarith [abs_nonneg (p.2 - q.2)]

lemma phiW_graph (ha : 0 < a) (ha1 : a < 1) (w : Block) : phiW a w '' graph a = gcopy a w := by
  ext q; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨H w x, ⟨x, hx, rfl⟩, by simp [phiW, fn_word ha ha1 w hx]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x, fn a x), ⟨x, hx, rfl⟩, by simp [phiW, fn_word ha ha1 w hx]⟩

lemma phiW_USq (ha : 0 < a) (ha1 : a < 1) (w : Block) {p : Plane} (hp : p ∈ USq) :
    phiW a w p ∈ USq := ⟨H_mem w hp.1, V_mem ha ha1 w hp.2⟩

/-- Covering numbers of a subset of the square are at most a constant times
those of its affine copy (`a ≠ 1/2`). -/
lemma coverNum_le_phiW (ha : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (w : Block) {A : Set Plane}
    (hA : A ⊆ USq) {r : ℝ} (hr : 0 < r) :
    (coverNum A r : ℝ) ≤
      (2 * max ((3:ℝ)^w.length) (1/|sl a w|) + 1)^2 * coverNum (phiW a w '' A) r := by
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
  have hsub : phiW a w '' A ⊆ USq := by
    rintro _ ⟨p, hp, rfl⟩; exact phiW_USq ha ha1 w (hA hp)
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 (hsub.trans ht0)
  have hbox : ∀ p : Plane, ∃ tp : Finset Plane, (tp.card : ℝ) ≤ (2*K + 1)^2 ∧
      Icc ((p.1 - H w 0) * 3^n) ((p.1 - H w 0) * 3^n + 2*r*K) ×ˢ
        Icc ((p.2 - c)/s - r/|s|) ((p.2 - c)/s - r/|s| + 2*r*K) ⊆
          ⋃ q ∈ tp, square q.1 q.2 r := by
    intro p
    obtain ⟨tp, hc, hcov⟩ := cover_box_card (x0 := (p.1 - H w 0) * 3^n)
      (y0 := (p.2 - c)/s - r/|s|) (L := 2*r*K) hr (by positivity)
    refine ⟨tp, ?_, hcov⟩
    rwa [show 2*r*K/r = 2*K by field_simp] at hc
  choose tp htp using hbox
  set T := t.biUnion tp
  have hcov : A ⊆ ⋃ q ∈ T, square q.1 q.2 r := by
    intro p hpA
    have hmem : phiW a w p ∈ phiW a w '' A := ⟨p, hpA, rfl⟩
    obtain ⟨q, hq, hsq⟩ := mem_iUnion₂.mp (ht hmem)
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hsq
    simp only [phiW] at h1 h2 h3 h4
    have hxH : p.1 = (H w p.1 - H w 0) * 3^n := by
      rw [H_sub_H0, mesh]; field_simp; rfl
    have hfx : V a w p.2 = c + s * p.2 := V_affine a w p.2
    have hy : |p.2 - (q.2 - c)/s| ≤ r/|s| := by
      have e : p.2 - (q.2 - c)/s = (V a w p.2 - q.2)/s := by
        rw [hfx]; field_simp; ring
      rw [e, abs_div]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hs.le
    have hpt : p ∈ Icc ((q.1 - H w 0) * 3^n) ((q.1 - H w 0) * 3^n + 2*r*K) ×ˢ
        Icc ((q.2 - c)/s - r/|s|) ((q.2 - c)/s - r/|s| + 2*r*K) := by
      have h3n : (0:ℝ) < 3^n := by positivity
      have hrK : r * 3^n ≤ 2*r*K := by nlinarith
      have hrs : r/|s| ≤ r*K := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hK2 hr.le
      obtain ⟨hy1, hy2⟩ := abs_le.mp hy
      refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
      · rw [hxH]; exact mul_le_mul_of_nonneg_right (by linarith) h3n.le
      · rw [hxH]; nlinarith
    obtain ⟨q', hq', hqs⟩ := mem_iUnion₂.mp ((htp q).2 hpt)
    exact mem_iUnion₂.mpr ⟨q', Finset.mem_biUnion.mpr ⟨q, hq, hq'⟩, hqs⟩
  have hcard : (T.card : ℝ) ≤ t.card * (2*K + 1)^2 := by
    calc (T.card : ℝ) ≤ ∑ p ∈ t, ((tp p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ t, (2*K + 1)^2 := Finset.sum_le_sum fun p _ => (htp p).1
      _ = t.card * (2*K + 1)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have htc' : (t.card : ℝ) ≤ coverNum (phiW a w '' A) r := by exact_mod_cast htc
  calc (coverNum A r : ℝ) ≤ T.card := by exact_mod_cast coverNum_le T hcov
    _ ≤ t.card * (2*K + 1)^2 := hcard
    _ ≤ coverNum (phiW a w '' A) r * (2*K + 1)^2 :=
        mul_le_mul_of_nonneg_right htc' (by positivity)
    _ = _ := by ring

/-- A nondegenerate subinterval of `[0,1]` contains a full ternary interval. -/
lemma exists_word_in {lo hi : ℝ} (hlh : lo < hi) (hlo : 0 ≤ lo) (hhi : hi ≤ 1) :
    ∃ w : Block, ∀ t ∈ I, H w t ∈ Icc lo hi := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (hi - lo)/2 by linarith)
    (show (1/3:ℝ) < 1 by norm_num)
  have hmesh : mesh n < (hi - lo)/2 := by rwa [mesh, ← one_div_pow]
  have hm : (lo + hi)/2 ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨w, hw, t0, ht0, hwt⟩ := H_surj n hm
  refine ⟨w, fun t ht => ?_⟩
  have hlen := mem_words.mp hw
  have e1 := H_eq w t
  rw [H_eq, hlen] at hwt
  rw [hlen] at e1
  have hmp := mesh_pos n
  constructor <;> nlinarith [ht.1, ht.2, ht0.1, ht0.2]

lemma gcopy_sub_Gs {w : Block} {J : Set ℝ} (hw : ∀ t ∈ I, H w t ∈ J) : gcopy a w ⊆ Gs a J := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨H w t, hw t ht, rfl⟩

/-! ## Monotonicity of the dimensions -/

lemma packDim_mono {E E' : Set Plane} (h : E ⊆ E') (h' : E' ⊆ USq) : packDim E ≤ packDim E' := by
  refine le_iInf₂ fun F hF => ?_
  refine iInf₂_le_of_le F (h.trans hF) (iSup_mono fun i => ?_)
  exact ubox_mono (inter_subset_inter_left _ h) (inter_subset_left.trans h')

lemma coverNum_mono_usq {E E' : Set Plane} (h : E ⊆ E') (h' : E' ⊆ USq) {r : ℝ} (hr : 0 < r) :
    coverNum E r ≤ coverNum E' r := by
  obtain ⟨t0, ht0⟩ := usq_cover hr
  exact coverNum_mono h ⟨t0, h'.trans ht0⟩

/-! ## Projection lower bounds -/

/-- An Assouad exponent of a set whose part in some unit ball projects onto an
interval of positive length is at least one. -/
lemma one_le_of_proj {E : Set Plane} {z : Plane} (hz : z ∈ E) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hproj : ∀ r : ℝ, 0 < r → r < 1 → ℓ ≤ coverNum (E ∩ closedBall z 1) r * r)
    {s : ℝ} (hB : AssouadBound E s) : 1 ≤ s := by
  obtain ⟨C, hC⟩ := hB
  have key : ∀ r : ℝ, 0 < r → r < 1 → ℓ ≤ C * (1 / r)^s * r := by
    intro r hr hr1
    have hb := hC _ hz r 1 hr hr1 le_rfl
    have h1 := hproj r hr hr1
    nlinarith
  by_contra hlt; push Not at hlt
  have h1s : 0 < 1 - s := by linarith
  set c : ℝ := ℓ / (2 * (|C| + 1)) with hcdef
  have hc0 : 0 < c := by positivity
  set c' := min c (1/2) with hc'
  have hc'0 : 0 < c' := lt_min hc0 (by norm_num)
  have hc'1 : c' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set r := c' ^ (1 - s)⁻¹
  have hr0 : 0 < r := rpow_pos_of_pos hc'0 _
  have hr1 : r < 1 := rpow_lt_one hc'0.le hc'1 (inv_pos.mpr h1s)
  have h := key r hr0 hr1
  have hpow : (1 / r)^s * r = c' := by
    rw [one_div, inv_rpow hr0.le, ← rpow_neg hr0.le]
    calc r ^ (-s) * r = r ^ (-s) * r ^ (1:ℝ) := by rw [rpow_one]
      _ = r ^ (1 - s) := by rw [← rpow_add hr0]; ring_nf
      _ = c' := rpow_inv_rpow hc'0.le h1s.ne'
  rw [mul_assoc, hpow] at h
  have : C * c' < ℓ := by
    have h1 : C * c' ≤ |C| * c' := mul_le_mul_of_nonneg_right (le_abs_self C) hc'0.le
    have h2 : |C| * c' ≤ |C| * c := mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg C)
    have h3 : |C| * c < ℓ := by
      simp only [hcdef]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]
    linarith
  linarith

section Interval

variable (ha : 0 < a) (ha1 : a < 1) {c d : ℝ} (hcd : c < d) {J : Set ℝ}
  (hJ1 : Icc c d ⊆ J) (hJ2 : J ⊆ I)
include ha ha1 hcd hJ1 hJ2

lemma Gs_usq : Gs a J ⊆ USq := (Gs_sub_graph hJ2).trans (graph_sub_usq ha ha1)

lemma c_d_mem : 0 ≤ c ∧ d ≤ 1 :=
  ⟨(hJ2 (hJ1 ⟨le_rfl, hcd.le⟩)).1, (hJ2 (hJ1 ⟨hcd.le, le_rfl⟩)).2⟩

lemma exists_copy_in : ∃ w : Block, gcopy a w ⊆ Gs a J := by
  obtain ⟨hc0, hd1⟩ := c_d_mem ha ha1 hcd hJ1 hJ2
  obtain ⟨w, hw⟩ := exists_word_in hcd hc0 hd1
  exact ⟨w, gcopy_sub_Gs fun t ht => hJ1 (hw t ht)⟩

/-- Upper box dimension over an interval. -/
theorem ubox_Gs : ubox (Gs a J) = ENNReal.ofReal (fullBox a) := by
  refine le_antisymm ?_ ?_
  · rw [← ubox_graph ha ha1]; exact ubox_mono (Gs_sub_graph hJ2) (graph_sub_usq ha ha1)
  · obtain ⟨w, hw⟩ := exists_copy_in ha ha1 hcd hJ1 hJ2
    exact (ubox_gcopy ha ha1 w).trans (ubox_mono hw (Gs_usq ha ha1 hcd hJ1 hJ2))

/-- Box-counting limit over an interval. -/
theorem box_Gs : Tendsto (fun r : ℝ => log (coverNum (Gs a J) r) / -log r) (𝓝[>] 0)
    (𝓝 (fullBox a)) := by
  obtain ⟨w, hw⟩ := exists_copy_in ha ha1 hcd hJ1 hJ2
  have hGU := graph_sub_usq ha ha1
  have hJU := Gs_usq ha ha1 hcd hJ1 hJ2
  have hbox : Tendsto (fun r : ℝ => log (coverNum (graph a) r) / -log r) (𝓝[>] 0)
      (𝓝 (fullBox a)) := by
    refine (all_box ha ha1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [coverNum_graph ha ha1 hr]
  have hlogr : Tendsto (fun r : ℝ => -log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hz (C : ℝ) : Tendsto (fun r : ℝ => C / -log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogr
  have hne : (gcopy a w).Nonempty := ⟨_, ⟨H w 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩⟩
  have hge1 : ∀ r, 0 < r → (1:ℝ) ≤ coverNum (Gs a J) r := fun r hr => by
    obtain ⟨t0, ht0⟩ := usq_cover hr
    exact_mod_cast one_le_coverNum (hne.mono hw) ⟨t0, hJU.trans ht0⟩
  -- upper bound by the full graph
  have hup : ∀ᶠ r in 𝓝[>] (0:ℝ), log (coverNum (Gs a J) r) / -log r ≤
      log (coverNum (graph a) r) / -log r := by
    filter_upwards [eventually_Ioo] with r hr
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr.1 hr.2)
    exact div_le_div_of_nonneg_right
      (log_coverNum_mono (coverNum_mono_usq (Gs_sub_graph hJ2) hGU hr.1)) hl.le
  rcases eq_or_ne a (1/2) with hh | hh
  · -- `a = 1/2`: projection
    have hf : fullBox a = 1 := fullBox_low hh.le
    rw [hf] at hbox ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun r => log (mesh w.length) / -log r + 1) (by simpa using (hz _).add_const 1) hbox
      ?_ hup
    filter_upwards [eventually_Ioo] with r hr
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr.1 hr.2)
    have hp := gcopy_proj ha ha1 w hr.1
    have hcm : (coverNum (gcopy a w) r : ℝ) ≤ coverNum (Gs a J) r := by
      exact_mod_cast coverNum_mono_usq hw hJU hr.1
    have hlog : log (mesh w.length) ≤ log (coverNum (Gs a J) r) + log r := by
      rw [← log_mul (by linarith [hge1 r hr.1]) hr.1.ne']
      exact log_le_log (mesh_pos _) (hp.trans (mul_le_mul_of_nonneg_right hcm hr.1.le))
    rw [div_add_one hl.ne', div_le_div_iff_of_pos_right hl]; linarith
  · set C := (2 * max ((3:ℝ)^w.length) (1/|sl a w|) + 1)^2
    have hC : 1 ≤ C := by
      have : (0:ℝ) ≤ max ((3:ℝ)^w.length) (1/|sl a w|) :=
        (by positivity : (0:ℝ) ≤ 3^w.length).trans (le_max_left _ _)
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun r => log (coverNum (graph a) r) / -log r - log C / -log r)
      (by simpa using hbox.sub (hz (log C))) hbox ?_ hup
    filter_upwards [eventually_Ioo] with r hr
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr.1 hr.2)
    have h1 := coverNum_le_phiW ha ha1 hh w hGU hr.1
    rw [phiW_graph ha ha1] at h1
    have hcm : (coverNum (gcopy a w) r : ℝ) ≤ coverNum (Gs a J) r := by
      exact_mod_cast coverNum_mono_usq hw hJU hr.1
    have hG1 : (1:ℝ) ≤ coverNum (graph a) r := by
      obtain ⟨t0, ht0⟩ := usq_cover hr.1
      exact_mod_cast one_le_coverNum
        (show (graph a).Nonempty from ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩) ⟨t0, hGU.trans ht0⟩
    have hlog : log (coverNum (graph a) r) ≤ log C + log (coverNum (Gs a J) r) := by
      rw [← log_mul (by linarith) (by linarith [hge1 r hr.1])]
      exact log_le_log (by linarith) (h1.trans (mul_le_mul_of_nonneg_left hcm (by linarith)))
    rw [← sub_div, div_le_div_iff_of_pos_right hl]; linarith

end Interval

section Interval2

variable (ha : 0 < a) (ha1 : a < 1) {c d : ℝ} (hcd : c < d) {J : Set ℝ}
  (hJ1 : Icc c d ⊆ J) (hJ2 : J ⊆ I)
include ha ha1 hcd hJ1 hJ2

/-- Hausdorff dimension over an interval. -/
theorem dimH_Gs : dimH (Gs a J) = dimH (graph a) := by
  refine le_antisymm (dimH_mono (Gs_sub_graph hJ2)) ?_
  rcases eq_or_ne a (1/2) with hh | hh
  · -- projection onto the interval
    have hg : dimH (graph a) = 1 := graph_dim_of_mono (fn_mono ha hh.le)
    rw [hg]
    have hp := LipschitzWith.prod_fst.dimH_image_le (Gs a J)
    have himg : Prod.fst '' Gs a J = J := by
      rw [Gs, image_image]; exact image_id' J
    rw [himg] at hp
    have he : (interior (Icc c d)).Nonempty := by
      rw [interior_Icc]; exact nonempty_Ioo.mpr hcd
    have h1 : dimH (Icc c d) = 1 := by
      rw [Real.dimH_of_nonempty_interior he, Module.finrank_self, Nat.cast_one]
    calc (1 : ℝ≥0∞) = dimH (Icc c d) := h1.symm
      _ ≤ dimH J := dimH_mono hJ1
      _ ≤ dimH (Gs a J) := hp
  · obtain ⟨w, hw⟩ := exists_copy_in ha ha1 hcd hJ1 hJ2
    set K := max ((3:ℝ)^w.length) (1/|sl a w|)
    have hs : 0 < |sl a w| := abs_pos.mpr (sl_ne ha hh w)
    have hK0 : 0 ≤ K := (by positivity : (0:ℝ) ≤ 3^w.length).trans (le_max_left _ _)
    have hanti : AntilipschitzWith (Real.toNNReal K) (phiW a w) := by
      refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
      rw [Real.coe_toNNReal _ hK0]
      simp only [phiW, Prod.dist_eq, Real.dist_eq]
      have h1 : |H w p.1 - H w q.1| = mesh w.length * |p.1 - q.1| := by
        rw [H_eq, H_eq, show ((idx w:ℝ) + p.1) * mesh w.length - (idx w + q.1) * mesh w.length =
          mesh w.length * (p.1 - q.1) by ring, abs_mul, abs_of_pos (mesh_pos _)]
      have h2 : |V a w p.2 - V a w q.2| = |sl a w| * |p.2 - q.2| := by
        rw [V_affine, V_affine a w q.2, show V a w 0 + sl a w * p.2 - (V a w 0 + sl a w * q.2) =
          sl a w * (p.2 - q.2) by ring, abs_mul]
      rw [h1, h2]
      have hm3 : mesh w.length * 3^w.length = 1 := by unfold mesh; field_simp
      have e1 : |p.1 - q.1| ≤ K * (mesh w.length * |p.1 - q.1|) := by
        have : 3^w.length * (mesh w.length * |p.1 - q.1|) = |p.1 - q.1| := by
          rw [← mul_assoc, mul_comm ((3:ℝ)^w.length), hm3, one_mul]
        rw [← this] at ⊢
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (mesh_pos _).le (abs_nonneg _)) |>.trans_eq (by rw [this])
      have e2 : |p.2 - q.2| ≤ K * (|sl a w| * |p.2 - q.2|) := by
        have : 1/|sl a w| * (|sl a w| * |p.2 - q.2|) = |p.2 - q.2| := by field_simp
        calc |p.2 - q.2| = 1/|sl a w| * (|sl a w| * |p.2 - q.2|) := this.symm
          _ ≤ K * (|sl a w| * |p.2 - q.2|) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      refine max_le (e1.trans ?_) (e2.trans ?_)
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hK0
      · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hK0
    calc dimH (graph a) ≤ dimH (phiW a w '' graph a) := hanti.le_dimH_image _
      _ = dimH (gcopy a w) := by rw [phiW_graph ha ha1]
      _ ≤ dimH (Gs a J) := dimH_mono hw

/-- Baire: some piece of a countable cover of the graph over `[c,d]` has a
closure that contains a full ternary copy. -/
lemma exists_gcopy_Icc (F : ℕ → Set Plane) (hF : Gs a (Icc c d) ⊆ ⋃ i, F i) :
    ∃ i, ∃ w : Block, gcopy a w ⊆ closure (Gs a (Icc c d) ∩ F i) := by
  obtain ⟨hc0, hd1⟩ := c_d_mem ha ha1 hcd hJ1 hJ2
  have hIcc : Icc c d ⊆ I := fun x hx => ⟨hc0.trans hx.1, hx.2.trans hd1⟩
  set Kc := Gs a (Icc c d)
  have hK : IsCompact Kc := isCompact_Icc.image_of_continuousOn
    ((continuousOn_id.prodMk (fn_cont ha ha1)).mono hIcc)
  haveI : CompactSpace Kc := isCompact_iff_compactSpace.mp hK
  haveI : Nonempty Kc := ⟨⟨(c, fn a c), c, ⟨le_rfl, hcd.le⟩, rfl⟩⟩
  let f : ℕ → Set Kc := fun i => Subtype.val ⁻¹' closure (Kc ∩ F i)
  have hc : ∀ i, IsClosed (f i) := fun i => isClosed_closure.preimage continuous_subtype_val
  have hU : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF z.2)
    exact mem_iUnion.mpr ⟨i, subset_closure ⟨z.2, hi⟩⟩
  obtain ⟨i, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  obtain ⟨x, hx, hzx⟩ := z.2
  simp only at hzx
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp (fn_cont ha ha1) x (hIcc hx) ε hε
  set δ' := min δ ε
  have hδ' : 0 < δ' := lt_min hδ hε
  set lo := max c (x - δ'/2)
  set hi := min d (x + δ'/2)
  have hlh : lo < hi := by
    rcases hx.1.lt_or_eq with h | h
    · have : lo < x := max_lt h (by linarith)
      have : x ≤ hi := le_min hx.2 (by linarith)
      linarith
    · have : lo ≤ x := max_le h.le (by linarith)
      have : x < hi := lt_min (h ▸ hcd) (by linarith)
      linarith
  obtain ⟨w, hw⟩ := exists_word_in hlh (le_max_of_le_left hc0) (min_le_of_left_le hd1)
  refine ⟨i, w, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hHt := hw t ht
  have hHI : H w t ∈ Icc c d := ⟨(le_max_left _ _).trans hHt.1, hHt.2.trans (min_le_left _ _)⟩
  have hd : |H w t - x| < δ' := by
    rw [abs_lt]
    constructor
    · linarith [(le_max_right c (x - δ'/2)).trans hHt.1]
    · linarith [hHt.2.trans (min_le_right d (x + δ'/2))]
  have hf := hcont (H w t) (H_mem w ht) (by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _))
  have hmemK : (H w t, fn a (H w t)) ∈ Kc := ⟨H w t, hHI, rfl⟩
  have hin : (⟨_, hmemK⟩ : Kc) ∈ ball z ε := by
    rw [mem_ball, Subtype.dist_eq, ← hzx, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨hd.trans_le (min_le_right _ _), hf⟩
  exact (interior_subset (hball hin) : (⟨_, hmemK⟩ : Kc) ∈ f i)

/-- Packing dimension over an interval. -/
theorem packDim_Gs : packDim (Gs a J) = ENNReal.ofReal (fullBox a) := by
  obtain ⟨hc0, hd1⟩ := c_d_mem ha ha1 hcd hJ1 hJ2
  have hIcc : Icc c d ⊆ I := fun x hx => ⟨hc0.trans hx.1, hx.2.trans hd1⟩
  have hJU := Gs_usq ha ha1 hcd hJ1 hJ2
  refine le_antisymm ?_ ?_
  · rw [← (packing_eq_box ha ha1).1]
    exact packDim_mono (Gs_sub_graph hJ2) (graph_sub_usq ha ha1)
  · have hcU : Gs a (Icc c d) ⊆ USq := (Gs_mono hJ1).trans hJU
    refine le_trans ?_ (packDim_mono (Gs_mono hJ1) hJU)
    refine le_iInf₂ fun F hF => ?_
    obtain ⟨i, w, hw⟩ := exists_gcopy_Icc ha ha1 hcd le_rfl hIcc F hF
    have hsub : closure (Gs a (Icc c d) ∩ F i) ⊆ USq := by
      refine closure_minimal (inter_subset_left.trans hcU) ?_
      exact isClosed_Icc.prod isClosed_Icc
    calc ENNReal.ofReal (fullBox a) ≤ ubox (gcopy a w) := ubox_gcopy ha ha1 w
      _ ≤ ubox (closure (Gs a (Icc c d) ∩ F i)) := ubox_mono hw hsub
      _ = ubox (Gs a (Icc c d) ∩ F i) := ubox_closure (inter_subset_left.trans hcU)
      _ ≤ ⨆ i, ubox (Gs a (Icc c d) ∩ F i) := le_iSup (fun i => ubox (Gs a (Icc c d) ∩ F i)) i

/-- Assouad dimension over an interval. -/
theorem assouadDim_Gs : assouadDim (Gs a J) = assouadDim (graph a) := by
  have hGU := graph_sub_usq ha ha1
  have hJU := Gs_usq ha ha1 hcd hJ1 hJ2
  -- admissible exponents of the graph are admissible over `J`
  have hdown : ∀ s, AssouadBound (graph a) s → AssouadBound (Gs a J) s := by
    rintro s ⟨C, hC⟩
    refine ⟨C, fun z hz r R hr hrR hR => ?_⟩
    have := hC z (Gs_sub_graph hJ2 hz) r R hr hrR hR
    have hm : coverNum (Gs a J ∩ closedBall z R) r ≤ coverNum (graph a ∩ closedBall z R) r :=
      coverNum_mono_usq (inter_subset_inter_left _ (Gs_sub_graph hJ2))
        (inter_subset_left.trans hGU) hr
    exact (Nat.cast_le.mpr hm).trans this
  rcases eq_or_ne a (1/2) with hh | hh
  · have h1 := (assouad_le_half ha hh.le).1
    rw [h1]
    have hle : assouadDim (Gs a J) ≤ 1 :=
      csInf_le ⟨0, fun s hs => hs.1⟩ ⟨zero_le_one, hdown 1 (assouadBound_one (fn_mono ha hh.le))⟩
    refine le_antisymm hle (le_csInf ⟨1, zero_le_one, hdown 1 (assouadBound_one (fn_mono ha hh.le))⟩
      fun s ⟨_, hs⟩ => ?_)
    obtain ⟨hc0, hd1⟩ := c_d_mem ha ha1 hcd hJ1 hJ2
    have hz : (c, fn a c) ∈ Gs a J := ⟨c, hJ1 ⟨le_rfl, hcd.le⟩, rfl⟩
    refine one_le_of_proj hz (sub_pos.mpr hcd) (fun r hr hr1 => ?_) hs
    obtain ⟨t0, ht0⟩ := usq_cover hr
    obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0
      ((inter_subset_left.trans hJU).trans ht0 : Gs a J ∩ closedBall (c, fn a c) 1 ⊆ _)
    have hproj : Icc c (c + (d - c)) ⊆ ⋃ p ∈ t, Icc p.1 (p.1 + r) := by
      intro x hx
      rw [add_sub_cancel] at hx
      have hxI : x ∈ I := ⟨hc0.trans hx.1, hx.2.trans hd1⟩
      have hcI : c ∈ I := ⟨hc0, hcd.le.trans hd1⟩
      have hfx := fn_mem ha ha1 hxI
      have hfc := fn_mem ha ha1 hcI
      have hp : (x, fn a x) ∈ Gs a J ∩ closedBall (c, fn a c) 1 := by
        refine ⟨⟨x, hJ1 hx, rfl⟩, mem_closedBall.mpr ?_⟩
        rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
          ⟨by linarith [hfx.1, hfc.2], by linarith [hfx.2, hfc.1]⟩⟩
      obtain ⟨p, hpt, hpm⟩ := mem_iUnion₂.mp (ht hp)
      exact mem_iUnion₂.mpr ⟨p, hpt, hpm.1⟩
    have hcst := interval_cost t (fun p => p.1) hr.le hproj
    have : (t.card : ℝ) ≤ coverNum (Gs a J ∩ closedBall (c, fn a c) 1) r := by exact_mod_cast htc
    nlinarith
  · obtain ⟨w, hw⟩ := exists_copy_in ha ha1 hcd hJ1 hJ2
    have hup : ∀ s, AssouadBound (Gs a J) s → AssouadBound (graph a) s := by
      rintro s ⟨C, hC⟩
      set Cw := (2 * max ((3:ℝ)^w.length) (1/|sl a w|) + 1)^2
      refine ⟨Cw * C, fun z hz r R hr hrR hR => ?_⟩
      have hphiz : phiW a w z ∈ Gs a J := hw (by rw [← phiW_graph ha ha1]; exact ⟨z, hz, rfl⟩)
      have h1 := coverNum_le_phiW ha ha1 hh w (inter_subset_left.trans hGU) (A := graph a ∩ closedBall z R) hr
      have hsub : phiW a w '' (graph a ∩ closedBall z R) ⊆ Gs a J ∩ closedBall (phiW a w z) R := by
        rintro _ ⟨p, ⟨hpG, hpB⟩, rfl⟩
        refine ⟨hw (by rw [← phiW_graph ha ha1]; exact ⟨p, hpG, rfl⟩), ?_⟩
        exact mem_closedBall.mpr ((phiW_lip ha ha1 w p z).trans (mem_closedBall.mp hpB))
      have h2 : (coverNum (phiW a w '' (graph a ∩ closedBall z R)) r : ℝ) ≤
          coverNum (Gs a J ∩ closedBall (phiW a w z) R) r := by
        exact_mod_cast coverNum_mono_usq hsub (inter_subset_left.trans hJU) hr
      have h3 := hC _ hphiz r R hr hrR hR
      have hCw : 0 ≤ Cw := by positivity
      calc (coverNum (graph a ∩ closedBall z R) r : ℝ)
          ≤ Cw * coverNum (phiW a w '' (graph a ∩ closedBall z R)) r := h1
        _ ≤ Cw * (C * (R / r)^s) := mul_le_mul_of_nonneg_left (h2.trans h3) hCw
        _ = Cw * C * (R / r)^s := by ring
    unfold assouadDim
    congr 1
    ext s
    exact ⟨fun ⟨h0, h⟩ => ⟨h0, hup s h⟩, fun ⟨h0, h⟩ => ⟨h0, hdown s h⟩⟩

/-- The image of an interval is an interval, nondegenerate unless `a = 1/2` and
`f_a` is constant on it. -/
theorem image_Gs (hJ : J.OrdConnected)
    (hnc : a ≠ 1/2 ∨ ∃ x ∈ J, ∃ y ∈ J, fn a x ≠ fn a y) :
    (fn a '' J).OrdConnected ∧ ∃ y₁ ∈ fn a '' J, ∃ y₂ ∈ fn a '' J, y₁ < y₂ := by
  refine ⟨?_, ?_⟩
  · rw [← isPreconnected_iff_ordConnected]
    exact hJ.isPreconnected.image _ ((fn_cont ha ha1).mono hJ2)
  · have hne : ∃ x ∈ J, ∃ y ∈ J, fn a x ≠ fn a y := by
      rcases hnc with hh | h
      · obtain ⟨hc0, hd1⟩ := c_d_mem ha ha1 hcd hJ1 hJ2
        obtain ⟨w, hw⟩ := exists_word_in hcd hc0 hd1
        have hI0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
        have hI1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
        refine ⟨H w 0, hJ1 (hw 0 hI0), H w 1, hJ1 (hw 1 hI1), ?_⟩
        rw [fn_word ha ha1 w hI0, fn_word ha ha1 w hI1, fn_zero ha ha1, fn_one ha ha1,
          V_affine a w 1, mul_one]
        intro h
        exact sl_ne ha hh w (by linarith)
      · exact h
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩
    · exact ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, h⟩

end Interval2

end
end Okamoto
