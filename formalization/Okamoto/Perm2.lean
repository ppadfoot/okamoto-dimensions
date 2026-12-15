import Okamoto.Perm1
/-!
# Theorem 21: transfer under level-wise digit permutations

For a family of codes `c i` and heights `h i`, compare
`Xs = {(tv (c i), h i)}` with `Ys = {(tv (π · c i), h i)}`, where `π` permutes the digits
at every level.  Heights are unchanged, and a set of diameter at most `3^{-m}` meets at most
five columns of depth `m`, which are carried to five columns of the same depth.  Hence every
set of diameter `ρ` meeting `Xs` corresponds to five sets of diameter at most `3ρ` covering
the corresponding part of `Ys`.  Consequently Hausdorff, upper and lower box, packing and
Assouad dimensions of `Ys` are at most those of `Xs` (and equal, by symmetry).
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

lemma between_mesh' {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : ∃ n : ℕ, mesh (n+1) ≤ r ∧ r ≤ mesh n := by
  rcases hr1.eq_or_lt with rfl | hlt
  · exact ⟨0, by simp [mesh]; norm_num, by simp [mesh]⟩
  · exact between_mesh hr hlt

lemma mesh_succ' (m : ℕ) : mesh m = 3 * mesh (m+1) := by
  unfold mesh; rw [pow_succ]; field_simp

section Transfer
variable {ι : Type*} (c : ι → Code) (h : ι → ℝ) (pm : ℕ → Equiv.Perm Digit)

/-- Points with the original times. -/
def Xs : Set Plane := range fun i => (tv (c i), h i)

/-- Points with permuted times. -/
def Ys : Set Plane := range fun i => (tv (pact pm (c i)), h i)

lemma Ys_eq_Xs : Ys c h pm = Xs (fun i => pact pm (c i)) h := rfl

lemma Xs_eq_Ys : Xs c h = Ys (fun i => pact pm (c i)) h (pinv pm) := by
  simp only [Xs, Ys, pinv_pact]

/-- Permuted images of the points in `U` whose prefix of length `m` has index `k`. -/
def ppiece (U : Set Plane) (m k : ℕ) : Set Plane :=
  {p | ∃ i, (tv (c i), h i) ∈ U ∧ idx (cpre (c i) m) = k ∧ p = (tv (pact pm (c i)), h i)}

lemma ppiece_sub (U : Set Plane) (m k : ℕ) : ppiece c h pm U m k ⊆ Ys c h pm := by
  rintro _ ⟨i, -, -, rfl⟩; exact ⟨i, rfl⟩

lemma ppiece_diam {U : Set Plane} {m : ℕ} (hU : EMetric.diam U ≤ ENNReal.ofReal (mesh m))
    (k : ℕ) : EMetric.diam (ppiece c h pm U m k) ≤ ENNReal.ofReal (mesh m) := by
  refine EMetric.diam_le fun p hp q hq => ?_
  obtain ⟨i, hiU, hik, rfl⟩ := hp
  obtain ⟨i', hiU', hik', rfl⟩ := hq
  have hpre : cpre (c i) m = cpre (c i') m := cpre_eq_of_idx (hik.trans hik'.symm)
  have hpre' := cpre_pact_eq (pm := pm) hpre
  have h1 := tv_col (pact pm (c i)) m
  have h2 := tv_col (pact pm (c i')) m
  rw [hpre'] at h1
  have hd : edist (tv (c i), h i) (tv (c i'), h i') ≤ ENNReal.ofReal (mesh m) :=
    (EMetric.edist_le_diam_of_mem hiU hiU').trans hU
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (mesh_pos m).le, Prod.dist_eq] at hd ⊢
  refine max_le ?_ ((le_max_right _ _).trans hd)
  rw [Real.dist_eq, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma ppiece_cover {U : Set Plane} {m : ℕ} (hU : EMetric.diam U ≤ ENNReal.ofReal (mesh m)) :
    ∃ k0 : ℕ, ∀ i, (tv (c i), h i) ∈ U → ∃ j : Fin 5, idx (cpre (c i) m) = k0 + j := by
  by_cases hne : ∃ i0, (tv (c i0), h i0) ∈ U
  · obtain ⟨i0, hi0⟩ := hne
    refine ⟨idx (cpre (c i0) m) - 2, fun i hi => ?_⟩
    have hd : dist (tv (c i), h i) (tv (c i0), h i0) ≤ mesh m := by
      have := (EMetric.edist_le_diam_of_mem hi hi0).trans hU
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (mesh_pos m).le] at this
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hd
    have h1 := tv_col (c i) m
    have h2 := tv_col (c i0) m
    have hm := mesh_pos m
    have e1 : (idx (cpre (c i) m) : ℝ) ≤ idx (cpre (c i0) m) + 2 := by
      have : (idx (cpre (c i) m) : ℝ) * mesh m ≤ (idx (cpre (c i0) m) + 2) * mesh m := by
        nlinarith [h1.1, h2.2, hd.1.1, hd.1.2]
      exact le_of_mul_le_mul_right this hm
    have e2 : (idx (cpre (c i0) m) : ℝ) ≤ idx (cpre (c i) m) + 2 := by
      have : (idx (cpre (c i0) m) : ℝ) * mesh m ≤ (idx (cpre (c i) m) + 2) * mesh m := by
        nlinarith [h1.2, h2.1, hd.1.1, hd.1.2]
      exact le_of_mul_le_mul_right this hm
    have e1' : idx (cpre (c i) m) ≤ idx (cpre (c i0) m) + 2 := by exact_mod_cast e1
    have e2' : idx (cpre (c i0) m) ≤ idx (cpre (c i) m) + 2 := by exact_mod_cast e2
    exact ⟨⟨idx (cpre (c i) m) - (idx (cpre (c i0) m) - 2), by omega⟩, by simp only; omega⟩
  · push Not at hne
    exact ⟨0, fun i hi => absurd hi (hne i)⟩

lemma coverNum_small {P : Set Plane} {r : ℝ} (hr : 0 < r)
    (hP : EMetric.diam P ≤ ENNReal.ofReal (3 * r)) : coverNum P r ≤ 49 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [coverNum_empty]
  obtain ⟨t, htc, ht⟩ := cover_box_card (x0 := p.1 - 3*r) (y0 := p.2 - 3*r) (L := 6*r) hr
    (by linarith)
  have hsub : P ⊆ Icc (p.1 - 3*r) (p.1 - 3*r + 6*r) ×ˢ Icc (p.2 - 3*r) (p.2 - 3*r + 6*r) := by
    intro q hq
    have hd := (EMetric.edist_le_diam_of_mem hq hp).trans hP
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith), Prod.dist_eq, max_le_iff,
      Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hd
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine (coverNum_le t (hsub.trans ht)).trans ?_
  have : (t.card : ℝ) ≤ 49 := by
    refine htc.trans (le_of_eq ?_)
    rw [show 6 * r / r = 6 by field_simp]; norm_num
  exact_mod_cast this

/-- **Covering numbers transfer.** -/
theorem coverNum_Ys_le (hX : Xs c h ⊆ USq) (hY : Ys c h pm ⊆ USq) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) : coverNum (Ys c h pm) r ≤ 245 * coverNum (Xs c h) r := by
  classical
  obtain ⟨m, hm1, hm2⟩ := between_mesh hr.1 hr.2
  obtain ⟨t0, ht0⟩ := usq_cov hX hr.1
  obtain ⟨T, hTc, hT⟩ := exists_cover_of_coverNum t0 ht0
  have hsqd : ∀ q : Plane, EMetric.diam (square q.1 q.2 r) ≤ ENNReal.ofReal (mesh m) :=
    fun q => (square_diam _ _ _).trans (ENNReal.ofReal_le_ofReal hm2)
  choose k0 hk0 using fun q : Plane => ppiece_cover c h (U := square q.1 q.2 r) (hsqd q)
  set A : Plane × Fin 5 → Set Plane := fun x => ppiece c h pm (square x.1.1 x.1.2 r) m (k0 x.1 + x.2)
  have hcov : Ys c h pm ⊆ ⋃ x ∈ T ×ˢ (Finset.univ : Finset (Fin 5)), A x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨q, hq, hiq⟩ := mem_iUnion₂.mp (hT ⟨i, rfl⟩)
    obtain ⟨j, hj⟩ := hk0 q i hiq
    exact mem_iUnion₂.mpr ⟨(q, j), Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩, i, hiq, hj, rfl⟩
  have hpU : ∀ x, A x ⊆ USq := fun x => (ppiece_sub c h pm _ _ _).trans hY
  refine (coverNum_mono hcov (usq_cov (iUnion₂_subset fun x _ => hpU x) hr.1)).trans ?_
  refine (coverNum_biUnion_le _ _ hr.1 fun x _ => hpU x).trans ?_
  have hm3 : mesh m ≤ 3 * r := by rw [mesh_succ' m]; linarith
  calc ∑ x ∈ T ×ˢ (Finset.univ : Finset (Fin 5)), coverNum (A x) r
      ≤ ∑ _x ∈ T ×ˢ (Finset.univ : Finset (Fin 5)), 49 :=
        Finset.sum_le_sum fun x _ => coverNum_small hr.1
          ((ppiece_diam c h pm (hsqd x.1) _).trans (ENNReal.ofReal_le_ofReal hm3))
    _ = 245 * T.card := by rw [Finset.sum_const, Finset.card_product]; simp; ring
    _ ≤ 245 * coverNum (Xs c h) r := Nat.mul_le_mul_left _ hTc

end Transfer

/-! ### Box dimensions from comparable covering numbers -/

lemma frequently_of_lbox_lt {E : Set Plane} {t : ℝ} (h : lbox E < ENNReal.ofReal t) :
    ∃ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 1 ∧ (coverNum E r : ℝ) ≤ r ^ (-t) := by
  refine ((frequently_lt_of_liminf_lt (h := h)).and_eventually eventually_Ioo).mono ?_
  rintro r ⟨hr, hr1⟩
  refine ⟨hr1, ?_⟩
  have hl : 0 < -log r := neg_pos.mpr (log_neg hr1.1 hr1.2)
  have h1 : log (coverNum E r) / -log r < t := by
    by_contra hc; push Not at hc
    exact (ENNReal.ofReal_le_ofReal hc).not_gt hr
  rw [div_lt_iff₀ hl] at h1
  rcases Nat.eq_zero_or_pos (coverNum E r) with h0 | h0
  · rw [h0, Nat.cast_zero]; exact (rpow_pos_of_pos hr1.1 _).le
  · have hN : (0:ℝ) < coverNum E r := by exact_mod_cast h0
    rw [← exp_log hN, ← exp_log (rpow_pos_of_pos hr1.1 (-t)), log_rpow hr1.1]
    exact exp_le_exp.mpr (by linarith)

/-- Comparable covering numbers give comparable box dimensions. -/
theorem box_le_of_cover {A B : Set Plane} {C : ℝ} (hC : 0 < C)
    (h : ∀ r ∈ Ioo (0:ℝ) 1, (coverNum B r : ℝ) ≤ C * coverNum A r) :
    ubox B ≤ ubox A ∧ lbox B ≤ lbox A := by
  constructor
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    rcases eq_top_or_lt_top c with rfl | hct
    · exact le_top
    set t := c.toReal
    have hct' : c = ENNReal.ofReal t := (ENNReal.ofReal_toReal hct.ne).symm
    rw [hct'] at hc ⊢
    refine ubox_le_of_bound (C := C) ENNReal.toReal_nonneg ?_
    filter_upwards [eventually_of_ubox_lt hc, eventually_Ioo] with r h1 hr
    exact (h r hr).trans (mul_le_mul_of_nonneg_left h1 hC.le)
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    rcases eq_top_or_lt_top c with rfl | hct
    · exact le_top
    set t := c.toReal
    have hct' : c = ENNReal.ofReal t := (ENNReal.ofReal_toReal hct.ne).symm
    rw [hct'] at hc ⊢
    refine lbox_le_of_frequently (C := C) ENNReal.toReal_nonneg ?_
    exact (frequently_of_lbox_lt hc).mono fun r ⟨hr, h1⟩ =>
      (h r hr).trans (mul_le_mul_of_nonneg_left h1 hC.le)

section Transfer2
variable {ι : Type*} (c : ι → Code) (h : ι → ℝ) (pm : ℕ → Equiv.Perm Digit)

theorem box_Ys_le (hX : Xs c h ⊆ USq) (hY : Ys c h pm ⊆ USq) :
    ubox (Ys c h pm) ≤ ubox (Xs c h) ∧ lbox (Ys c h pm) ≤ lbox (Xs c h) :=
  box_le_of_cover (C := 245) (by norm_num) fun r hr => by
    exact_mod_cast coverNum_Ys_le c h pm hX hY hr

/-- Restriction to the points of a set. -/
lemma Xs_restrict (F : Set Plane) :
    Xs (fun x : {i // (tv (c i), h i) ∈ F} => c x) (fun x => h x) = Xs c h ∩ F := by
  ext p; constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- **Packing dimension transfers.** -/
theorem packDim_Ys_le (hX : Xs c h ⊆ USq) (hY : Ys c h pm ⊆ USq) :
    packDim (Ys c h pm) ≤ packDim (Xs c h) := by
  refine le_iInf₂ fun F hF => ?_
  set G : ℕ → Set Plane := fun n =>
    Ys (fun x : {i // (tv (c i), h i) ∈ F n} => c x) (fun x => h x) pm
  have hG : Ys c h pm ⊆ ⋃ n, G n := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hF ⟨i, rfl⟩)
    exact mem_iUnion.mpr ⟨n, ⟨⟨i, hn⟩, rfl⟩⟩
  refine (iInf₂_le G hG).trans (iSup_mono fun n => ?_)
  have hGY : G n ⊆ Ys c h pm := by rintro _ ⟨⟨i, -⟩, rfl⟩; exact ⟨i, rfl⟩
  have hXn := Xs_restrict c h (F n)
  calc ubox (Ys c h pm ∩ G n) ≤ ubox (G n) := ubox_mono inter_subset_right (hGY.trans hY)
    _ ≤ ubox (Xs (fun x : {i // (tv (c i), h i) ∈ F n} => c x) (fun x => h x)) :=
        (box_Ys_le _ _ pm (by rw [hXn]; exact inter_subset_left.trans hX) (hGY.trans hY)).1
    _ = ubox (Xs c h ∩ F n) := by rw [hXn]

lemma assouad_two {K : Set Plane} (hK : K ⊆ USq) : AssouadBound K 2 := by
  refine ⟨9, fun z _ r R hr hrR _ => ?_⟩
  obtain ⟨t, htc, ht⟩ := cover_box_card (x0 := z.1 - R) (y0 := z.2 - R) (L := 2*R) hr
    (by linarith)
  have hsub : K ∩ closedBall z R ⊆ ⋃ p ∈ t, square p.1 p.2 r := by
    rintro q ⟨-, hq⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le,
      abs_le] at hq
    exact ht ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  calc (coverNum (K ∩ closedBall z R) r : ℝ) ≤ t.card := by exact_mod_cast coverNum_le t hsub
    _ ≤ (2*R/r + 1)^2 := htc
    _ ≤ (3 * (R/r))^2 := by
        have : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
        have e : 2 * R / r = 2 * (R / r) := by ring
        exact pow_le_pow_left₀ (by have := div_pos (by linarith : (0:ℝ) < 2 * R) hr; linarith) (by linarith) 2
    _ = 9 * (R/r) ^ (2:ℝ) := by rw [rpow_two]; ring

/-- **Assouad bounds transfer.** -/
theorem assouad_Ys (hX : Xs c h ⊆ USq) (hY : Ys c h pm ⊆ USq) {s : ℝ} (hs : 0 ≤ s)
    (hB : AssouadBound (Xs c h) s) : AssouadBound (Ys c h pm) s := by
  classical
  obtain ⟨C0, hC0'⟩ := hB
  set C := max C0 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ z ∈ Xs c h, ∀ r R : ℝ, 0 < r → r < R → R ≤ 1 →
      (coverNum (Xs c h ∩ closedBall z R) r : ℝ) ≤ C * (R / r) ^ s := fun z hz r R hr hrR hR1 =>
    (hC0' z hz r R hr hrR hR1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (rpow_nonneg (div_nonneg (hr.trans hrR).le hr.le) _))
  refine ⟨20 * (245 * (C * 3 ^ s)), fun z hz r R hr hrR hR1 => ?_⟩
  have hR : 0 < R := hr.trans hrR
  obtain ⟨m, hm1, hm2⟩ := between_mesh' hR hR1
  have hm3 : mesh m ≤ 3 * R := by rw [mesh_succ' m]; linarith
  -- the reversed codes
  set c' : ι → Code := fun i => pact pm (c i)
  have hsq : ∀ q : Plane, EMetric.diam (square q.1 q.2 R) ≤ ENNReal.ofReal (mesh m) :=
    fun q => (square_diam _ _ _).trans (ENNReal.ofReal_le_ofReal hm2)
  choose k0 hk0 using fun q : Plane => ppiece_cover c' h (U := square q.1 q.2 R) (hsq q)
  set corners : Fin 4 → Plane := ![(z.1 - R, z.2 - R), (z.1, z.2 - R), (z.1 - R, z.2), z]
  set Ω : Fin 4 × Fin 5 → Set ι := fun x =>
    {i | (tv (c' i), h i) ∈ square (corners x.1).1 (corners x.1).2 R ∧
      idx (cpre (c' i) m) = k0 (corners x.1) + x.2}
  set Yp : Fin 4 × Fin 5 → Set Plane := fun x =>
    Ys (fun i : Ω x => c i) (fun i => h i) pm
  set Xp : Fin 4 × Fin 5 → Set Plane := fun x => Xs (fun i : Ω x => c i) (fun i => h i)
  have hYp : ∀ x, Yp x ⊆ Ys c h pm := by rintro x _ ⟨⟨i, -⟩, rfl⟩; exact ⟨i, rfl⟩
  have hXp : ∀ x, Xp x ⊆ Xs c h := by rintro x _ ⟨⟨i, -⟩, rfl⟩; exact ⟨i, rfl⟩
  have hcov : Ys c h pm ∩ closedBall z R ⊆ ⋃ x ∈ (Finset.univ : Finset (Fin 4 × Fin 5)), Yp x := by
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le,
      abs_le] at hi
    have hq : ∃ q : Fin 4, (tv (c' i), h i) ∈ square (corners q).1 (corners q).2 R := by
      rcases le_total (tv (c' i)) z.1 with h1 | h1 <;> rcases le_total (h i) z.2 with h2 | h2
      · exact ⟨0, ⟨by simp [corners]; linarith, by simp [corners]; linarith⟩,
          ⟨by simp [corners]; linarith, by simp [corners]; linarith⟩⟩
      · exact ⟨2, ⟨by simp [corners]; linarith, by simp [corners]; linarith⟩,
          ⟨by simp [corners]; linarith, by simp [corners]; linarith⟩⟩
      · exact ⟨1, ⟨by simp [corners]; linarith, by simp [corners]; linarith⟩,
          ⟨by simp [corners]; linarith, by simp [corners]; linarith⟩⟩
      · exact ⟨3, ⟨by simp [corners]; linarith, by simp [corners]; linarith⟩,
          ⟨by simp [corners]; linarith, by simp [corners]; linarith⟩⟩
    obtain ⟨q, hqi⟩ := hq
    obtain ⟨j, hj⟩ := hk0 (corners q) i hqi
    exact mem_iUnion₂.mpr ⟨(q, j), Finset.mem_univ _, ⟨⟨i, hqi, hj⟩, rfl⟩⟩
  have hr1 : r ∈ Ioo (0:ℝ) 1 := ⟨hr, hrR.trans_le hR1⟩
  have hbound : ∀ x, (coverNum (Yp x) r : ℝ) ≤ 245 * (C * 3 ^ s * (R / r) ^ s) := by
    intro x
    have h1 := coverNum_Ys_le (fun i : Ω x => c i) (fun i => h i) pm
      ((hXp x).trans hX) ((hYp x).trans hY) hr1
    change coverNum (Yp x) r ≤ 245 * coverNum (Xp x) r at h1
    rcases (Xp x).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
    · rw [he, coverNum_empty, mul_zero] at h1
      have : coverNum (Yp x) r = 0 := Nat.le_zero.mp h1
      rw [this, Nat.cast_zero]; positivity
    -- the reversed ppiece has small diameter
    have hdiam : EMetric.diam (Xp x) ≤ ENNReal.ofReal (mesh m) := by
      have hsub : Xp x ⊆ ppiece c' h (pinv pm) (square (corners x.1).1 (corners x.1).2 R) m
          (k0 (corners x.1) + x.2) := by
        rintro _ ⟨⟨i, hi1, hi2⟩, rfl⟩
        exact ⟨i, hi1, hi2, by simp [c', pinv_pact]⟩
      exact (EMetric.diam_mono hsub).trans (ppiece_diam c' h (pinv pm) (hsq _) _)
    have hball : Xp x ⊆ Xs c h ∩ closedBall p0 (mesh m) := by
      intro p hp
      refine ⟨hXp x hp, ?_⟩
      have := (EMetric.edist_le_diam_of_mem hp hp0).trans hdiam
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (mesh_pos m).le] at this
    have h2 : coverNum (Xp x) r ≤ coverNum (Xs c h ∩ closedBall p0 (mesh m)) r :=
      coverNum_mono hball (usq_cov (inter_subset_left.trans hX) hr)
    have h3 := hC p0 (hXp x hp0) r (mesh m) hr (hrR.trans_le hm2) (mesh_le_one m)
    have h4 : (mesh m / r) ^ s ≤ 3 ^ s * (R / r) ^ s := by
      rw [← mul_rpow (by norm_num) (div_nonneg hR.le hr.le)]
      exact rpow_le_rpow (div_nonneg (mesh_pos m).le hr.le)
        (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hm3 hr.le) hs
    calc (coverNum (Yp x) r : ℝ) ≤ 245 * coverNum (Xp x) r := by exact_mod_cast h1
      _ ≤ 245 * coverNum (Xs c h ∩ closedBall p0 (mesh m)) r := by gcongr
      _ ≤ 245 * (C * (mesh m / r) ^ s) := by gcongr
      _ ≤ 245 * (C * 3 ^ s * (R / r) ^ s) := by
          rw [mul_assoc C]; gcongr
  have hYU : ∀ x ∈ (Finset.univ : Finset (Fin 4 × Fin 5)), Yp x ⊆ USq := fun x _ => (hYp x).trans hY
  calc (coverNum (Ys c h pm ∩ closedBall z R) r : ℝ)
      ≤ coverNum (⋃ x ∈ (Finset.univ : Finset (Fin 4 × Fin 5)), Yp x) r := by
        exact_mod_cast coverNum_mono hcov (usq_cov (iUnion₂_subset hYU) hr)
    _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin 4 × Fin 5)), (coverNum (Yp x) r : ℝ) := by
        exact_mod_cast coverNum_biUnion_le _ _ hr hYU
    _ ≤ ∑ _x ∈ (Finset.univ : Finset (Fin 4 × Fin 5)), 245 * (C * 3 ^ s * (R / r) ^ s) :=
        Finset.sum_le_sum fun x _ => hbound x
    _ = 20 * (245 * (C * 3 ^ s)) * (R / r) ^ s := by
        rw [Finset.sum_const, Finset.card_univ]; simp; ring

theorem assouadDim_Ys_le (hX : Xs c h ⊆ USq) (hY : Ys c h pm ⊆ USq) :
    assouadDim (Ys c h pm) ≤ assouadDim (Xs c h) :=
  csInf_le_csInf ⟨0, fun s hs => hs.1⟩ ⟨2, by norm_num, assouad_two hX⟩
    fun s hs => ⟨hs.1, assouad_Ys c h pm hX hY hs.1 hs.2⟩

end Transfer2

end
end Okamoto
