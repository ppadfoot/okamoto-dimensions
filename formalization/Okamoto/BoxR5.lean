import Okamoto.BoxR4
/-!
# Theorem 20 for graphs

For compact `E` of positive length, the triples `(dim_H, lbox, ubox)` of `G(E)` are exactly
`d_G ≤ s ≤ D`, `s ≤ t ≤ u ≤ B = dim_B G_a`.

* Triples `(s, s, s)`: the strengthened `K` for `s = d_G`; otherwise pieces of dimensions
  `s_j ↑ s` (and equal upper box dimensions) placed in all-left columns of increasing depth,
  so that their covering costs sum (the stacking lemma).
* Raising the box dimensions: countable compact sets in all-left columns (every index for
  `t`, a sparse subsequence for `u`).
* Necessity: `dim_H ≤ lbox ≤ ubox ≤ ubox G_a`, and the Hausdorff range of Theorem 18.
For `a ≤ 1/2` everything equals one.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-- **Stacking.** Pieces shrinking to the origin whose covering costs at scales below their
size are `2^{-j} r^{-s}` have a union with covering numbers `≤ 3 r^{-s}`. -/
theorem stack_bound {Q : ℕ → Set Plane} {ρ : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hQU : ∀ j, Q j ⊆ USq) (hsq : ∀ j, Q j ⊆ square 0 0 (ρ j)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hb : ∀ j r, 0 < r → r ≤ ρ j → (coverNum (Q j) r : ℝ) ≤ (1/2)^j * r^(-s)) :
    ∀ r ∈ Ioo (0:ℝ) 1, (coverNum (insert 0 (⋃ j, Q j)) r : ℝ) ≤ 3 * r^(-s) := by
  classical
  intro r hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hρ.eventually (gt_mem_nhds hr.1))
  set J := (Finset.range N).filter (fun j => r ≤ ρ j)
  have hsqU : square 0 0 r ⊆ USq := square_usq hr.1.le hr.2.le
  have hsub : insert 0 (⋃ j, Q j) ⊆ (⋃ j ∈ J, Q j) ∪ square 0 0 r := by
    rintro z (rfl | hz)
    · exact Or.inr (zero_mem_square hr.1.le)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      by_cases hrj : r ≤ ρ j
      · have hjN : j < N := by
          by_contra h; push Not at h; have := hN j h; linarith
        exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hjN, hrj⟩, hj⟩)
      · push Not at hrj
        exact Or.inr (square_mono' hrj.le (hsq j hj))
  have h1 : coverNum (insert 0 (⋃ j, Q j)) r ≤ ∑ j ∈ J, coverNum (Q j) r + 1 := by
    refine (coverNum_mono hsub (usq_cov (union_subset (iUnion₂_subset fun j _ => hQU j) hsqU)
      hr.1)).trans ?_
    refine (coverNum_union_usq (iUnion₂_subset fun j _ => hQU j) hsqU hr.1).trans ?_
    exact Nat.add_le_add (coverNum_biUnion_le _ _ hr.1 fun j _ => hQU j)
      (coverNum_le_one (u := 0) (v := 0) subset_rfl)
  have hrs : 1 ≤ r ^ (-s) := one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (by linarith)
  have hgeom : ∑ j ∈ J, ((1:ℝ)/2)^j ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity).trans (sum_geometric_two_le N)
  calc (coverNum (insert 0 (⋃ j, Q j)) r : ℝ) ≤ ∑ j ∈ J, (coverNum (Q j) r : ℝ) + 1 := by
        exact_mod_cast h1
    _ ≤ ∑ j ∈ J, (1/2:ℝ)^j * r^(-s) + 1 := by
        gcongr with j hj
        exact hb j r hr.1 (Finset.mem_filter.mp hj).2
    _ = (∑ j ∈ J, (1/2:ℝ)^j) * r^(-s) + 1 := by rw [Finset.sum_mul]
    _ ≤ 2 * r^(-s) + r^(-s) := by gcongr
    _ = 3 * r^(-s) := by ring

variable {a : ℝ}

/-- Covering numbers of an image under `L^k`. -/
lemma coverNum_Lmap_le (ha13 : 1/3 ≤ a) (k : ℕ) {X : Set Plane} (hX : X ⊆ USq) {ρ : ℝ}
    (hρ : 0 < ρ) : coverNum (Lmap a k '' X) (a ^ k * ρ) ≤ coverNum X ρ := by
  classical
  have ha0 : 0 < a := by linarith
  have hak : 0 < a ^ k := pow_pos ha0 k
  have h3 : (1/3:ℝ) ^ k ≤ a ^ k := pow_le_pow_left₀ (by norm_num) ha13 k
  obtain ⟨t0, ht0⟩ := usq_cov hX hρ
  obtain ⟨t, htc, ht⟩ := exists_cover_of_coverNum t0 ht0
  refine (coverNum_le (t.image fun p => (p.1 / 3^k, a^k * p.2)) ?_).trans
    (Finset.card_image_le.trans htc)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, ⟨⟨h1, h2⟩, ⟨h3', h4⟩⟩⟩ := mem_iUnion₂.mp (ht hz)
  refine mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Lmap]
  · exact div_le_div_of_nonneg_right h1 (by positivity)
  · calc z.1 / 3 ^ k ≤ (p.1 + ρ) / 3 ^ k := div_le_div_of_nonneg_right h2 (by positivity)
      _ = p.1 / 3 ^ k + (1/3:ℝ)^k * ρ := by rw [one_div_pow]; field_simp
      _ ≤ p.1 / 3 ^ k + a ^ k * ρ := by gcongr
  · exact mul_le_mul_of_nonneg_left h3' hak.le
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left h4 hak.le

lemma Gs_fst {X : Set Plane} (hX : X ⊆ graph a) : Gs a (Prod.fst '' X) = X := by
  ext p
  constructor
  · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨y, _, rfl⟩ := hX hq
    exact hq
  · intro hp
    obtain ⟨x, _, rfl⟩ := hX hp
    exact ⟨x, ⟨(x, fn a x), hp, rfl⟩, rfl⟩

lemma fst_sub_I {X : Set Plane} (hX : X ⊆ graph a) : Prod.fst '' X ⊆ Icc 0 1 := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hX hp
  exact hx

lemma Gs_usq' (ha0 : 0 < a) (ha1 : a < 1) {E : Set ℝ} (hE : E ⊆ Icc 0 1) : Gs a E ⊆ USq :=
  (Gs_sub_graph hE).trans (graph_sub_usq ha0 ha1)

/-- A uniform covering bound on `(0,1]` below the upper box dimension. -/
lemma exists_cover_const {X : Set Plane} (hX : X ⊆ USq) {s : ℝ} (hs : 0 ≤ s)
    (h : ubox X < ENNReal.ofReal s) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, 0 < r → r ≤ 1 → (coverNum X r : ℝ) ≤ C * r ^ (-s) := by
  obtain ⟨δ, hδ, hδb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp (eventually_of_ubox_lt h)
  have hδ0 : 0 < δ := hδ
  set δ' := min (δ/2) (1/2)
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < δ := by simp only [δ']; exact (min_le_left _ _).trans_lt (by linarith)
  have hδ'2 : δ' < 1 := by simp only [δ']; exact (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ' ^ (-s), by positivity, fun r hr0 hr1 => ?_⟩
  rcases lt_or_ge r δ with hrδ | hrδ
  · have := hδb ⟨hr0, hrδ⟩
    simp only [mem_setOf_eq] at this
    calc (coverNum X r : ℝ) ≤ r ^ (-s) := this
      _ ≤ δ' ^ (-s) * r ^ (-s) := le_mul_of_one_le_left (by positivity)
          (one_le_rpow_of_pos_of_le_one_of_nonpos hδ'0 hδ'2.le (by linarith))
  · have h1 : coverNum X r ≤ coverNum X δ' :=
      coverNum_anti (by linarith) (usq_cov hX hδ'0)
    have h2 := hδb ⟨hδ'0, hδ'1⟩
    simp only [mem_setOf_eq] at h2
    calc (coverNum X r : ℝ) ≤ coverNum X δ' := by exact_mod_cast h1
      _ ≤ δ' ^ (-s) := h2
      _ ≤ δ' ^ (-s) * r ^ (-s) := le_mul_of_one_le_right (by positivity)
          (one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith))

/-- **Triples `(s,s,s)`.** -/
theorem graph_sss (ha12 : 1/2 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) {s : ℝ} (hs1 : dG ≤ s)
    (hsD : ENNReal.ofReal s ≤ dimH (graph a)) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
      dimH (Gs a E) = ENNReal.ofReal s ∧ ubox (Gs a E) ≤ ENNReal.ofReal s := by
  have ha0 : 0 < a := by linarith
  obtain ⟨K, hK, hK1, hKpos, hKG, hKb, -, -⟩ := exists_K_box ha0 ha1 hdG hdV
  rcases hs1.eq_or_lt with rfl | hlt
  · exact ⟨K, hK, hK1, hKpos, hKG, hKb⟩
  have h1dG : 1 ≤ dG := by
    have := one_le_dG ha0 ha1 hdG hdV
    have hdG0 := @exactDim_nonneg _ _ _ _ (isProb_dGmeas ha0 ha1) _ hdG
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hdG0] at this
  have hsD' : s ≤ hdim a := by
    unfold hdim
    exact (ENNReal.ofReal_le_iff_le_toReal dimH_graph_ne_top).mp hsD
  set sj : ℕ → ℝ := fun j => s - (s - dG) / (j + 2)
  have hsj1 : ∀ j, dG < sj j := fun j => by
    simp only [sj]
    have : (s - dG) / (j + 2) < s - dG := div_lt_self (by linarith) (by
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith)
    linarith
  have hsj2 : ∀ j, sj j < s := fun j => by
    simp only [sj]; have : 0 < (s - dG) / (j + 2) := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have hpiece : ∀ j, ∃ T : Set ℝ, IsCompact T ∧ T ⊆ Icc 0 1 ∧
      dimH (Gs a T) = ENNReal.ofReal (sj j) ∧ ubox (Gs a T) ≤ ENNReal.ofReal (sj j) :=
    fun j => exists_piece_box ha12 ha1 (by linarith [hsj1 j]) ((hsj2 j).trans_le hsD')
  choose T hT hT1 hTd hTb using hpiece
  have hC : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ r, 0 < r → r ≤ 1 →
      (coverNum (Gs a (T j)) r : ℝ) ≤ C * r ^ (-s) := fun j =>
    exists_cover_const (Gs_usq' ha0 ha1 (hT1 j)) hs0.le
      ((hTb j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr (hsj2 j)))
  choose C hC0 hCb using hC
  have hk : ∀ j, ∃ k : ℕ, j ≤ k ∧ C j * (a ^ k) ^ s ≤ (1/2)^j := by
    intro j
    have ht : Tendsto (fun k : ℕ => C j * (a ^ k) ^ s) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).rpow_const
        (Or.inr hs0.le)).const_mul (C j)
      rwa [zero_rpow hs0.ne', mul_zero] at this
    exact ((eventually_ge_atTop j).and (ht.eventually (ge_mem_nhds (by positivity)))).exists
  choose k hkj hkC using hk
  set Q : ℕ → Set Plane := fun j => Lmap a (k j) '' Gs a (T j)
  have hQ : ∀ j, Q j = Gs a ((· / 3 ^ k j) '' T j) := fun j => (Gs_scale ha0 ha1 _ (hT1 j)).symm
  have hQg : ∀ j, Q j ⊆ col a (k j) := fun j => image_mono (Gs_sub_graph (hT1 j))
  have hQU : ∀ j, Q j ⊆ USq := fun j => (hQg j).trans (col_usq ha0 ha1 _)
  have hQsq : ∀ j, Q j ⊆ square 0 0 (a ^ k j) := fun j => (hQg j).trans (col_sq (by linarith) ha1 _)
  have hρ : Tendsto (fun j => a ^ k j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).comp
      (tendsto_atTop_mono hkj tendsto_id)
  have hQb : ∀ j r, 0 < r → r ≤ a ^ k j → (coverNum (Q j) r : ℝ) ≤ (1/2)^j * r^(-s) := by
    intro j r hr hrk
    have hak : 0 < a ^ k j := pow_pos ha0 _
    have e : r = a ^ k j * (r / a ^ k j) := by field_simp
    have h1 := coverNum_Lmap_le (a := a) (by linarith) (k j) (Gs_usq' ha0 ha1 (hT1 j))
      (div_pos hr hak)
    rw [← e] at h1
    have h2 := hCb j (r / a ^ k j) (div_pos hr hak) ((div_le_one hak).mpr hrk)
    calc (coverNum (Q j) r : ℝ) ≤ coverNum (Gs a (T j)) (r / a ^ k j) := by exact_mod_cast h1
      _ ≤ C j * (r / a ^ k j) ^ (-s) := h2
      _ = C j * (a ^ k j) ^ s * r ^ (-s) := by
          rw [div_rpow hr.le hak.le, rpow_neg hr.le, rpow_neg hak.le]
          field_simp
      _ ≤ (1/2)^j * r^(-s) := by gcongr; exact hkC j
  have hP := stack_bound hs0.le hQU hQsq hρ hQb
  set P := insert (0:Plane) (⋃ j, Q j)
  have hPU : P ⊆ USq :=
    insert_subset ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩ (iUnion_subset hQU)
  have hPb : ubox P ≤ ENNReal.ofReal s :=
    ubox_le_of_bound hs0.le (eventually_Ioo.mono fun r hr => hP r hr)
  have hPd : dimH P = ENNReal.ofReal s := by
    rw [show P = {0} ∪ ⋃ j, Q j from rfl, dimH_union, dimH_singleton, dimH_iUnion]
    simp only [zero_le, max_eq_right]
    have hQd : ∀ j, dimH (Q j) = ENNReal.ofReal (sj j) := fun j => by
      rw [dimH_Lmap ha0 ha1, hTd]
    simp_rw [hQd]
    refine le_antisymm (iSup_le fun j => ENNReal.ofReal_le_ofReal (hsj2 j).le) ?_
    refine ofReal_le_of_forall_sub fun ε hε _ => ?_
    obtain ⟨j, hj⟩ := exists_nat_gt ((s - dG) / ε)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup (fun i => ENNReal.ofReal (sj i)) j)
    simp only [sj]
    have : (s - dG) / (j + 2) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hj
      nlinarith
    linarith
  -- the time set
  set E := K ∪ insert 0 (⋃ j, (· / 3 ^ k j) '' T j)
  have hE2 : IsCompact (insert (0:ℝ) (⋃ j, (· / 3 ^ k j) '' T j)) := by
    refine isCompact_insert_iUnion (fun j => (hT j).image (by fun_prop)) (ε := fun j => 1 / 3 ^ k j)
      ?_ fun j => (scale_sub _ (hT1 j)).trans inter_subset_left
    have : Tendsto (fun j => (1/3:ℝ) ^ k j) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop_mono hkj tendsto_id)
    simpa [one_div_pow] using this
  have hE1 : E ⊆ Icc 0 1 := union_subset hK1 (insert_subset ⟨le_rfl, zero_le_one⟩
    (iUnion_subset fun j => (scale_sub _ (hT1 j)).trans inter_subset_right))
  have hGE : Gs a E = Gs a K ∪ P := by
    simp only [E, Gs, image_union, image_insert_eq, image_iUnion, P, fn_zero ha0 ha1]
    congr 2
    refine iUnion_congr fun j => ?_
    rw [hQ j]; rfl
  refine ⟨E, hK.union hE2, hE1, hKpos.trans_le (measure_mono subset_union_left), ?_, ?_⟩
  · rw [hGE, dimH_union, hKG, hPd, max_eq_right (ENNReal.ofReal_le_ofReal hlt.le)]
  · rw [hGE]
    refine (ubox_union_le (Gs_usq' ha0 ha1 hK1) hPU).trans (max_le ?_ hPb)
    exact hKb.trans (ENNReal.ofReal_le_ofReal hlt.le)

/-- **Theorem 20, graphs.** For `0 < a < 1` the attainable triples
`(dim_H G(E), lbox G(E), ubox G(E))` over sets `E ⊆ [0,1]` of positive length are exactly
`d_G ≤ s ≤ D`, `s ≤ t ≤ u ≤ B`; compact sets suffice. -/
theorem boxrange_graph (ha0 : 0 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) (s t u : ℝ≥0∞) :
    ((∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
        dimH (Gs a E) = s ∧ lbox (Gs a E) = t ∧ ubox (Gs a E) = u) ↔
      (ENNReal.ofReal dG ≤ s ∧ s ≤ dimH (graph a) ∧ s ≤ t ∧ t ≤ u ∧
        u ≤ ENNReal.ofReal (fullBox a))) ∧
    ((ENNReal.ofReal dG ≤ s ∧ s ≤ dimH (graph a) ∧ s ≤ t ∧ t ≤ u ∧
        u ≤ ENNReal.ofReal (fullBox a)) →
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
        dimH (Gs a E) = s ∧ lbox (Gs a E) = t ∧ ubox (Gs a E) = u) := by
  have hsuff : (ENNReal.ofReal dG ≤ s ∧ s ≤ dimH (graph a) ∧ s ≤ t ∧ t ≤ u ∧
        u ≤ ENNReal.ofReal (fullBox a)) →
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
        dimH (Gs a E) = s ∧ lbox (Gs a E) = t ∧ ubox (Gs a E) = u := by
    rintro ⟨h1, h2, h3, h4, h5⟩
    have h1dG := one_le_dG ha0 ha1 hdG hdV
    rcases le_or_gt a (1/2) with hlow | hhigh
    · -- everything equals one
      rw [fullBox_low hlow, ENNReal.ofReal_one] at h5
      have hs1 : s = 1 := le_antisymm (h3.trans (h4.trans h5)) (h1dG.trans h1)
      have ht1 : t = 1 := le_antisymm (h4.trans h5) (hs1 ▸ h3)
      have hu1 : u = 1 := le_antisymm h5 (ht1 ▸ h4)
      subst hs1 ht1 hu1
      have hG : Gs a (Icc 0 1) = graph a := rfl
      have hGU := graph_sub_usq ha0 ha1
      have hub : ubox (graph a) ≤ 1 := by
        rw [ubox_graph ha0 ha1, fullBox_low hlow, ENNReal.ofReal_one]
      have hdl := dimH_le_lbox hGU
      have hlu := lbox_le_ubox (graph a)
      refine ⟨Icc 0 1, isCompact_Icc, subset_rfl, by simp, ?_, ?_, ?_⟩ <;> rw [hG]
      · exact le_antisymm (hdl.trans (hlu.trans hub)) h2
      · exact le_antisymm (hlu.trans hub) (h2.trans hdl)
      · exact le_antisymm hub (h2.trans (hdl.trans hlu))
    · rw [fullBox_high hhigh] at h5
      have hBt : ENNReal.ofReal (boxD a) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hu' : u ≠ ⊤ := ne_top_of_le_ne_top hBt h5
      have ht' : t ≠ ⊤ := ne_top_of_le_ne_top hu' h4
      have hs' : s ≠ ⊤ := ne_top_of_le_ne_top ht' h3
      set s' := s.toReal
      set t' := t.toReal
      set u' := u.toReal
      have es : s = ENNReal.ofReal s' := (ENNReal.ofReal_toReal hs').symm
      have et : t = ENNReal.ofReal t' := (ENNReal.ofReal_toReal ht').symm
      have eu : u = ENNReal.ofReal u' := (ENNReal.ofReal_toReal hu').symm
      have hdG1 : 1 ≤ dG := by
        rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff
          (@exactDim_nonneg _ _ _ _ (isProb_dGmeas ha0 ha1) _ hdG)] at h1dG
      have hdG0 : 0 ≤ dG := by linarith
      have hs1 : dG ≤ s' := (ENNReal.ofReal_le_iff_le_toReal hs').mp h1
      have hst : s' ≤ t' := ENNReal.toReal_mono ht' h3
      have htu : t' ≤ u' := ENNReal.toReal_mono hu' h4
      have huB : u' ≤ boxD a := by
        rw [eu] at h5
        exact (ENNReal.ofReal_le_ofReal_iff (boxD_pos hhigh).le).mp h5
      obtain ⟨EA, hEA, hEA1, hEApos, hEAd, hEAb⟩ :=
        graph_sss hhigh ha1 hdG hdV hs1 (es ▸ h2)
      obtain ⟨Ct, -, hCg, -, hCc, -, hCcount, -, hCb, hCl, -, -⟩ :=
        graph_family hhigh ha1 (v := t') (by linarith) (htu.trans huB)
      obtain ⟨-, Wu, -, hWg, -, hWc, -, hWcount, -, -, hWb, hWl⟩ :=
        graph_family hhigh ha1 (v := u') (by linarith) huB
      have hasm := assemble (Gs_usq' ha0 ha1 hEA1) (hCg.trans (graph_sub_usq ha0 ha1))
        (hWg.trans (graph_sub_usq ha0 ha1)) hCcount hWcount hst htu (by linarith) hEAd hEAb
        hCb hCl hWb hWl
      set E := EA ∪ Prod.fst '' Ct ∪ Prod.fst '' Wu
      have hGE : Gs a E = Gs a EA ∪ Ct ∪ Wu := by
        have : Gs a E = Gs a EA ∪ Gs a (Prod.fst '' Ct) ∪ Gs a (Prod.fst '' Wu) := by
          simp only [E, Gs, image_union]
        rw [this, Gs_fst hCg, Gs_fst hWg]
      refine ⟨E, (hEA.union hCc).union hWc,
        union_subset (union_subset hEA1 (fst_sub_I hCg)) (fst_sub_I hWg),
        hEApos.trans_le (measure_mono (subset_union_left.trans subset_union_left)), ?_⟩
      rw [hGE, es, et, eu]
      exact hasm
  refine ⟨⟨?_, fun h => ?_⟩, hsuff⟩
  · rintro ⟨E, hE, hE1, hEpos, rfl, rfl, rfl⟩
    have hr := ((graph_range_full ha0 ha1 hdG hdV (dimH (Gs a E))).1.mp
      ⟨E, hE, hE1, hEpos, rfl⟩)
    have hU := Gs_usq' ha0 ha1 hE1
    exact ⟨hr.1, hr.2, dimH_le_lbox hU, lbox_le_ubox _,
      (ubox_le_graph ha0 ha1 (Gs_sub_graph hE1))⟩
  · obtain ⟨E, hE, hE1, hEpos, hEs⟩ := hsuff h
    exact ⟨E, hE.measurableSet, hE1, hEpos, hEs⟩

end
end Okamoto
