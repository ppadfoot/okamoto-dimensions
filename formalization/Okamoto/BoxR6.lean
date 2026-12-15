import Okamoto.BoxR5
/-!
# Theorem 20 for heights

For compact `E` of positive length the attainable triples `(dim_H, lbox, ubox)` of `V(E)` are
exactly `d_V ≤ s ≤ t ≤ u ≤ 1`.  The countable parts are ternary grids in `[0, 3^{-k(n)}]`
(here realized as maximal separated subsets of these segments), adjoined through inverse
images under `f_a`, which is onto `[0,1]`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Segments on the axis -/

lemma coverNum_seg_le {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    (coverNum (emb '' Icc 0 L) r : ℝ) ≤ L / r + 1 := by
  classical
  refine (Nat.cast_le.mpr (coverNum_le ((Finset.univ : Finset (Fin (⌊L/r⌋₊+1))).image
    fun i : Fin (⌊L/r⌋₊+1) => (((i:ℕ):ℝ) * r, (0:ℝ))) ?_)).trans ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := grid_cell hr (show x ∈ Icc 0 (0 + L) by simpa using hx)
    refine mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_, ?_⟩
    · simpa [emb] using hi
    · simp [emb, hr.le]
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]; push_cast
    linarith [Nat.floor_le (div_nonneg hL hr.le)]

lemma le_coverNum_seg {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hL1 : L ≤ 1) :
    L / r ≤ coverNum (emb '' Icc 0 L) r := by
  classical
  have hU : emb '' Icc 0 L ⊆ USq := emb_usq (Icc_subset_Icc le_rfl hL1)
  obtain ⟨t0, ht0⟩ := usq_cov hU hr
  obtain ⟨T, hTc, hT⟩ := exists_cover_of_coverNum t0 ht0
  have h := interval_cost T (fun p => p.1) (y := 0) (h := L) hr.le (by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hT ⟨x, by simpa using hx, rfl⟩)
    exact mem_iUnion₂.mpr ⟨p, hp, hxp.1⟩)
  rw [div_le_iff₀ hr]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hTc) hr.le)

lemma ubox_emb_le_one {S : Set ℝ} (hS : S ⊆ Icc 0 1) : ubox (emb '' S) ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine (ubox_mono (image_mono hS) (emb_usq subset_rfl)).trans
    (ubox_le_of_bound (C := 2) zero_le_one ?_)
  filter_upwards [eventually_Ioo] with r hr
  have := coverNum_seg_le zero_le_one hr.1
  rw [rpow_neg_one]
  have h1 : 1 ≤ 1 / r := by rw [le_div_iff₀ hr.1]; linarith [hr.2]
  calc (coverNum (emb '' Icc 0 1) r : ℝ) ≤ 1 / r + 1 := this
    _ ≤ 2 * r⁻¹ := by rw [one_div] at h1 ⊢; linarith

lemma ubox_empty : ubox ∅ = 0 := by
  unfold ubox
  simp [coverNum_empty]

/-! ### The height family -/

/-- **Countable height sets with prescribed box exponents** `0 ≤ v ≤ 1`. -/
theorem height_family {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ Ct Wu : Set Plane, Ct ⊆ emb '' Icc 0 1 ∧ Wu ⊆ emb '' Icc 0 1 ∧
      IsCompact (Prod.fst '' Ct) ∧ IsCompact (Prod.fst '' Wu) ∧
      Ct.Countable ∧ Wu.Countable ∧
      (∃ C' : ℝ, ∀ r ∈ Ioo (0:ℝ) 1, (coverNum Ct r : ℝ) ≤ C' * r ^ (-v)) ∧
      ENNReal.ofReal v ≤ lbox Ct ∧ ubox Wu = ENNReal.ofReal v ∧
      (∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, ∃ᶠ r in 𝓝[>] (0:ℝ), (coverNum Wu r : ℝ) ≤ C' * r ^ (-ε)) := by
  rcases hv0.eq_or_lt with rfl | hv
  · refine ⟨∅, ∅, empty_subset _, empty_subset _, by simp, by simp, countable_empty,
      countable_empty, ⟨0, fun r _ => by simp [coverNum_empty]⟩, by simp, by simp [ubox_empty],
      fun ε _ => ⟨0, Eventually.frequently (Eventually.of_forall fun r => by
        simp [coverNum_empty])⟩⟩
  set τ := 1 - v
  have hτ0 : 0 ≤ τ := by simp only [τ]; linarith
  have hτ1 : τ ≤ 1 := by simp only [τ]; linarith
  set S := fun n => emb '' Icc 0 (mesh (kdep τ n))
  have hU : ∀ n, S n ⊆ USq := fun n => emb_usq (Icc_subset_Icc le_rfl (mesh_le_one _))
  have hS0 : ∀ n, (0:Plane) ∈ S n := fun n => ⟨0, ⟨le_rfl, (mesh_pos _).le⟩, rfl⟩
  have hanti : Antitone S := fun m n hmn =>
    image_mono (Icc_subset_Icc le_rfl (mesh_anti (kdep_mono hτ0 hmn)))
  have hk : ∀ n, mesh (kdep τ n) / mesh n = (3:ℝ) ^ (n - kdep τ n) := by
    intro n
    unfold mesh
    rw [pow_sub₀ _ (by norm_num) (kdep_le τ n)]; field_simp
  have hexp : ∀ n, (3:ℝ) ^ (n - kdep τ n) = exp ((n - kdep τ n) * log 3) := by
    intro n; rw [pow_eq_exp (by norm_num), Nat.cast_sub (kdep_le τ n)]
  have hup : ∀ n, (coverNum (S n) (mesh n) : ℝ) ≤ 2 * ((3:ℝ) ^ v) ^ n := by
    intro n
    refine (coverNum_seg_le (mesh_pos _).le (mesh_pos n)).trans ?_
    rw [hk, hexp]
    have h1 : exp ((n - kdep τ n) * log 3) ≤ ((3:ℝ) ^ v) ^ n := by
      rw [rpow_def_of_pos (by norm_num), ← exp_nat_mul]
      refine exp_le_exp.mpr ?_
      have := le_kdep hτ1 n
      have hl : 0 < log 3 := log_pos (by norm_num)
      simp only [τ] at this
      nlinarith
    have h2 : (1:ℝ) ≤ ((3:ℝ) ^ v) ^ n := one_le_pow₀ (one_le_rpow (by norm_num) hv.le)
    linarith
  have hlow : ∀ ε > 0, ∀ᶠ n in atTop, 4 * ((3:ℝ) ^ (v - ε)) ^ n ≤ coverNum (S n) (mesh n) := by
    intro ε hε
    filter_upwards [subexp (L := log 3) (B := log 4) (ε := ε * log 3) (log_pos (by norm_num)).le
      (by positivity)] with n hn
    refine le_trans ?_ (le_coverNum_seg (mesh_pos _).le (mesh_pos n) (mesh_le_one _))
    rw [hk, hexp, rpow_def_of_pos (by norm_num), ← exp_nat_mul,
      show (4:ℝ) = exp (log 4) from (exp_log (by norm_num)).symm, ← exp_add]
    gcongr
    have := kdep_le' hτ0 n
    simp only [τ] at this
    have hl : 0 < log 3 := log_pos (by norm_num)
    nlinarith
  have hsq : ∀ n, S n ⊆ square 0 0 (mesh (kdep τ n)) := by
    rintro n _ ⟨x, hx, rfl⟩
    exact ⟨by simp only [emb, zero_add]; exact hx, by simp [emb, (mesh_pos _).le]⟩
  have hρ : Tendsto (fun n => mesh (kdep τ n)) atTop (𝓝 0) := mesh_tendsto.comp (kdep_tendsto τ)
  obtain ⟨Ct, Wu, hC1, hW1, -, -, hrest⟩ := family_pack hU hS0 hanti hv hup hlow hsq hρ
  have hsI : insert 0 (⋃ n, S n) ⊆ emb '' Icc 0 1 := by
    rintro z (rfl | hz)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact image_mono (Icc_subset_Icc le_rfl (mesh_le_one _)) hn
  exact ⟨Ct, Wu, hC1.trans hsI, hW1.trans hsI, hrest⟩

/-! ### Inverse images of height sets -/

variable {a : ℝ}

lemma emb_fst {X : Set Plane} (hX : X ⊆ emb '' Icc 0 1) : emb '' (Prod.fst '' X) = X := by
  ext p
  constructor
  · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨y, _, rfl⟩ := hX hq
    exact hq
  · intro hp
    obtain ⟨y, _, rfl⟩ := hX hp
    exact ⟨y, ⟨emb y, hp, rfl⟩, rfl⟩

lemma fst_emb_sub {X : Set Plane} (hX : X ⊆ emb '' Icc 0 1) : Prod.fst '' X ⊆ Icc 0 1 := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hX hp
  exact hy

/-- The inverse image of a compact set of heights. -/
def preH (a : ℝ) (H : Set ℝ) : Set ℝ := vcl a ⁻¹' H ∩ Icc 0 1

lemma preH_compact (ha0 : 0 < a) (ha1 : a < 1) {H : Set ℝ} (hH : IsCompact H) :
    IsCompact (preH a H) :=
  isCompact_Icc.inter_left (hH.isClosed.preimage (continuous_vcl ha0 ha1))

lemma image_preH (ha0 : 0 < a) (ha1 : a < 1) {H : Set ℝ} (hH : H ⊆ Icc 0 1) :
    fn a '' preH a H = H := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxI⟩, rfl⟩
    rw [mem_preimage, vcl_eq hxI] at hx; exact hx
  · intro hy
    have : y ∈ fn a '' Icc 0 1 := by rw [fn_surj ha0 ha1]; exact hH hy
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, ⟨by rw [mem_preimage, vcl_eq hx]; exact hy, hx⟩, rfl⟩

lemma preH_sub (H : Set ℝ) : preH a H ⊆ Icc 0 1 := inter_subset_right

/-- **Height triples `(s,s,s)`.** -/
theorem height_sss (ha0 : 0 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) {s : ℝ} (hs1 : dV ≤ s) (hs2 : s ≤ 1) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
      dimH (fn a '' E) = ENNReal.ofReal s ∧ ubox1 (fn a '' E) ≤ ENNReal.ofReal s := by
  obtain ⟨K, hK, hK1, hKpos, -, -, hKV, hKb⟩ := exists_K_box ha0 ha1 hdG hdV
  have hdV0 := @exactDim_nonneg _ _ _ _ (isProb_dVmeas ha0 ha1) _ hdV
  have hVI : fn a '' K ⊆ Icc 0 1 := by
    rintro _ ⟨x, hx, rfl⟩; exact fn_mem ha0 ha1 (hK1 hx)
  rcases hs1.eq_or_lt with rfl | hlt
  · exact ⟨K, hK, hK1, hKpos, hKV, hKb⟩
  rcases hs2.eq_or_lt with rfl | hlt1
  · refine ⟨Icc 0 1, isCompact_Icc, subset_rfl, by simp, ?_, ?_⟩
    · rw [fn_surj ha0 ha1, dimH_Icc01, ENNReal.ofReal_one]
    · rw [ENNReal.ofReal_one]; exact ubox_emb_le_one (by rw [fn_surj ha0 ha1])
  obtain ⟨C, hC, hC1, hCd, hCb⟩ := exists_cantor_box (lt_of_le_of_lt hdV0 hlt) hlt1
  refine ⟨K ∪ preH a C, hK.union (preH_compact ha0 ha1 hC), union_subset hK1 (preH_sub C),
    hKpos.trans_le (measure_mono subset_union_left), ?_, ?_⟩
  · rw [image_union, image_preH ha0 ha1 hC1, dimH_union, hKV, hCd,
      max_eq_right (ENNReal.ofReal_le_ofReal hlt.le)]
  · unfold ubox1
    rw [image_union, image_preH ha0 ha1 hC1, image_union]
    refine (ubox_union_le (emb_usq hVI) (emb_usq hC1)).trans (max_le ?_ hCb)
    exact hKb.trans (ENNReal.ofReal_le_ofReal hlt.le)

/-- **Theorem 20, heights.** For `0 < a < 1` the attainable triples
`(dim_H V(E), lbox V(E), ubox V(E))` over sets `E ⊆ [0,1]` of positive length are exactly
`d_V ≤ s ≤ t ≤ u ≤ 1`; compact sets suffice. -/
theorem boxrange_height (ha0 : 0 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) (s t u : ℝ≥0∞) :
    ((∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
        dimH (fn a '' E) = s ∧ lbox1 (fn a '' E) = t ∧ ubox1 (fn a '' E) = u) ↔
      (ENNReal.ofReal dV ≤ s ∧ s ≤ t ∧ t ≤ u ∧ u ≤ 1)) ∧
    ((ENNReal.ofReal dV ≤ s ∧ s ≤ t ∧ t ≤ u ∧ u ≤ 1) →
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
        dimH (fn a '' E) = s ∧ lbox1 (fn a '' E) = t ∧ ubox1 (fn a '' E) = u) := by
  have hsuff : (ENNReal.ofReal dV ≤ s ∧ s ≤ t ∧ t ≤ u ∧ u ≤ 1) →
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧
        dimH (fn a '' E) = s ∧ lbox1 (fn a '' E) = t ∧ ubox1 (fn a '' E) = u := by
    rintro ⟨h1, h3, h4, h5⟩
    have hdV0 := @exactDim_nonneg _ _ _ _ (isProb_dVmeas ha0 ha1) _ hdV
    have hu' : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h5
    have ht' : t ≠ ⊤ := ne_top_of_le_ne_top hu' h4
    have hs' : s ≠ ⊤ := ne_top_of_le_ne_top ht' h3
    set s' := s.toReal
    set t' := t.toReal
    set u' := u.toReal
    have es : s = ENNReal.ofReal s' := (ENNReal.ofReal_toReal hs').symm
    have et : t = ENNReal.ofReal t' := (ENNReal.ofReal_toReal ht').symm
    have eu : u = ENNReal.ofReal u' := (ENNReal.ofReal_toReal hu').symm
    have hs1 : dV ≤ s' := (ENNReal.ofReal_le_iff_le_toReal hs').mp h1
    have hst : s' ≤ t' := ENNReal.toReal_mono ht' h3
    have htu : t' ≤ u' := ENNReal.toReal_mono hu' h4
    have hu1 : u' ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top h5; simpa using this
    obtain ⟨EA, hEA, hEA1, hEApos, hEAd, hEAb⟩ :=
      height_sss ha0 ha1 hdG hdV hs1 (hst.trans (htu.trans hu1))
    obtain ⟨Ct, -, hCg, -, hCc, -, hCcount, -, hCb, hCl, -, -⟩ :=
      height_family (v := t') (by linarith) (htu.trans hu1)
    obtain ⟨-, Wu, -, hWg, -, hWc, -, hWcount, -, -, hWb, hWl⟩ :=
      height_family (v := u') (by linarith) hu1
    have hVI : fn a '' EA ⊆ Icc 0 1 := by
      rintro _ ⟨x, hx, rfl⟩; exact fn_mem ha0 ha1 (hEA1 hx)
    have hasm := assemble (emb_usq hVI) (hCg.trans (emb_usq subset_rfl))
      (hWg.trans (emb_usq subset_rfl)) hCcount hWcount hst htu (by linarith)
      (by rw [dimH_emb]; exact hEAd) hEAb hCb hCl hWb hWl
    set E := EA ∪ preH a (Prod.fst '' Ct) ∪ preH a (Prod.fst '' Wu)
    have hVE : emb '' (fn a '' E) = emb '' (fn a '' EA) ∪ Ct ∪ Wu := by
      simp only [E, image_union]
      rw [image_preH ha0 ha1 (fst_emb_sub hCg), image_preH ha0 ha1 (fst_emb_sub hWg),
        emb_fst hCg, emb_fst hWg]
    refine ⟨E, (hEA.union (preH_compact ha0 ha1 hCc)).union (preH_compact ha0 ha1 hWc),
      union_subset (union_subset hEA1 (preH_sub _)) (preH_sub _),
      hEApos.trans_le (measure_mono (subset_union_left.trans subset_union_left)), ?_, ?_, ?_⟩
    · rw [← dimH_emb, hVE, es]; exact hasm.1
    · unfold lbox1; rw [hVE, et]; exact hasm.2.1
    · unfold ubox1; rw [hVE, eu]; exact hasm.2.2
  refine ⟨⟨?_, fun h => ?_⟩, hsuff⟩
  · rintro ⟨E, hE, hE1, hEpos, rfl, rfl, rfl⟩
    have hVI : fn a '' E ⊆ Icc 0 1 := by
      rintro _ ⟨x, hx, rfl⟩; exact fn_mem ha0 ha1 (hE1 hx)
    have hnat := (dimH_ge_natural ha0 ha1 hE hE1 hEpos hdG hdV).2
    refine ⟨hnat, ?_, lbox_le_ubox _, ubox_emb_le_one hVI⟩
    rw [← dimH_emb]; exact dimH_le_lbox (emb_usq hVI)
  · obtain ⟨E, hE, hE1, hEpos, hEs⟩ := hsuff h
    exact ⟨E, hE.measurableSet, hE1, hEpos, hEs⟩

end
end Okamoto
