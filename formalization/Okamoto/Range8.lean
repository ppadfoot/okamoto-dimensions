import Okamoto.Range7
/-!
# Theorem 18: the compact null set `F` with `dim_H F = 1` and `dim_H G(F) = d_G`
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal NNReal

variable {a : ℝ}

/-- Compact graph pieces of every dimension in `(0, D)` for `1/2 < a < 1`. -/
theorem exists_piece_dim (ha12 : 1/2 < a) (ha1 : a < 1) {s : ℝ} (hs0 : 0 < s) (hsD : s < hdim a) :
    ∃ T : Set ℝ, IsCompact T ∧ T ⊆ Icc 0 1 ∧ dimH (Gs a T) = ENNReal.ofReal s := by
  have ha0 : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  obtain ⟨v, ⟨N, hN, P, hP, h1, rfl⟩, hsv, -⟩ := (hdim_isLUB ha12 ha1).exists_between hsD
  haveI := nonempty_BAlph h1
  obtain ⟨w0, hw0⟩ : ∃ w0, 0 < P w0 := by
    obtain ⟨ω⟩ := nonempty_BAlph h1
    exact ⟨ω.1, pos_BAlph ω⟩
  rw [blockSys_eq_vsys ha1 hN hP h1 ha12] at hsv
  obtain ⟨t, ht⟩ := exists_famF_eq hP h1 hw0 ha0 ha1 hh hN hs0 hsv
  have hP' := Pint_nonneg (w0 := w0) hP t.2.1.le t.2.2
  have h1' := Pint_sum (w0 := w0) h1 (t:ℝ)
  haveI := nonempty_BAlph h1'
  have hF : Ffun N (ent (Pint P w0 t) id) (vsys ha0 ha1 hh hN (Pint P w0 t) hP' h1').chi
      (vsys ha0 ha1 hh hN (Pint P w0 t) hP' h1').Istar = s := by
    rw [Ffun_Pint hP h1 hw0 ha0 ha1 hh hN t]; exact ht
  have hex := graph_measure_exact ha0 ha1 hh hN hP' h1'
  rw [hF] at hex
  exact exists_compact_piece ha0 ha1 hh hN hP' h1' hs0.le hex

lemma idx_replicate_zero (j : ℕ) : idx (List.replicate j (0:Digit)) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, idx, ih]

lemma H_replicate_zero (j : ℕ) (x : ℝ) : H (List.replicate j 0) x = x / 3 ^ j := by
  rw [H_eq, idx_replicate_zero, List.length_replicate, mesh]; push_cast; ring

lemma V_replicate_zero (j : ℕ) (y : ℝ) : V a (List.replicate j 0) y = a ^ j * y := by
  induction j with
  | zero => simp [V]
  | succ j ih => rw [List.replicate_succ, V, ih]; simp [vert]; ring

lemma fn_scale (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) {x : ℝ} (hx : x ∈ I) :
    fn a (x / 3 ^ j) = a ^ j * fn a x := by
  rw [← H_replicate_zero, fn_word ha0 ha1 _ hx, V_replicate_zero]

/-- The affine copy into the all-left column of depth `j`. -/
def Lmap (a : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / 3 ^ j, a ^ j * p.2)

lemma Gs_scale (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) {T : Set ℝ} (hT : T ⊆ I) :
    Gs a ((· / 3 ^ j) '' T) = Lmap a j '' Gs a T := by
  unfold Gs; rw [image_image, image_image]
  refine image_congr fun x hx => ?_
  simp only [Lmap, fn_scale ha0 ha1 j (hT hx)]

lemma dimH_Lmap (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) (A : Set (ℝ × ℝ)) :
    dimH (Lmap a j '' A) = dimH A := by
  have h3 : (1:ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  have haj : 0 < a ^ j := pow_pos ha0 j
  have haj1 : a ^ j ≤ 1 := pow_le_one₀ ha0.le ha1.le
  have hL : LipschitzWith 1 (Lmap a j) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [Lmap, Prod.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    refine max_le_max ?_ ?_
    · rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 3 ^ j)]
      exact div_le_self (abs_nonneg _) h3
    · rw [← mul_sub, abs_mul, abs_of_pos haj]
      exact mul_le_of_le_one_left (abs_nonneg _) haj1
  set c : ℝ≥0 := Real.toNNReal (3 ^ j + (a ^ j)⁻¹)
  have hc : (c : ℝ) = 3 ^ j + (a ^ j)⁻¹ := Real.coe_toNNReal _ (by positivity)
  set Linv : ℝ × ℝ → ℝ × ℝ := fun p => (3 ^ j * p.1, (a ^ j)⁻¹ * p.2)
  have hLi : LipschitzWith c Linv := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [Linv, Prod.dist_eq, Real.dist_eq, hc]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3 ^ j),
      abs_of_pos (inv_pos.mpr haj)]
    have hm1 := le_max_left |p.1 - q.1| |p.2 - q.2|
    have hm2 := le_max_right |p.1 - q.1| |p.2 - q.2|
    have hi : 0 < (a ^ j)⁻¹ := inv_pos.mpr haj
    refine max_le ?_ ?_ <;> nlinarith [abs_nonneg (p.1 - q.1), abs_nonneg (p.2 - q.2)]
  have hinv : ∀ p, Linv (Lmap a j p) = p := by
    intro p; simp only [Linv, Lmap]; ext
    · field_simp
    · field_simp
  refine le_antisymm (hL.dimH_image_le A) ?_
  calc dimH A = dimH (Linv '' (Lmap a j '' A)) := by rw [image_image]; simp [hinv]
    _ ≤ dimH (Lmap a j '' A) := hLi.dimH_image_le _

lemma volume_scale_zero (j : ℕ) {T : Set ℝ} (hT : volume T = 0) :
    volume ((· / 3 ^ j) '' T) = 0 := by
  have e : (· / 3 ^ j) '' T = (fun x => (3:ℝ) ^ j * x) ⁻¹' T := by
    ext x; simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [mul_div_cancel₀ _ (by positivity)]
    · intro hx; exact ⟨3 ^ j * x, hx, by field_simp⟩
  rw [e, Real.volume_preimage_mul_left (by positivity), hT, mul_zero]

lemma scale_sub (j : ℕ) {T : Set ℝ} (hT : T ⊆ Icc 0 1) :
    (· / 3 ^ j) '' T ⊆ closedBall (0:ℝ) (1 / 3 ^ j) ∩ Icc 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  have h3 : (1:ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  obtain ⟨h0, h1⟩ := hT hx
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · positivity
  · exact (div_le_self (by linarith) h3).trans h1

/-- **Theorem 18, the null set.** There is a compact set `F ⊆ [0,1]` of length zero with
`dim_H F = 1` and `dim_H G(F) = d_G`. -/
theorem null_set_dG (ha0 : 0 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) :
    ∃ F : Set ℝ, IsCompact F ∧ F ⊆ Icc 0 1 ∧ volume F = 0 ∧ dimH F = 1 ∧
      dimH (Gs a F) = ENNReal.ofReal dG := by
  obtain ⟨-, K, hK, hK1, hKpos, hKG, -⟩ := minima_attained ha0 ha1 hdG hdV
  obtain ⟨F0, hF0K, hF0, hF00, hF0d⟩ := exists_null_dim_one hK hKpos
  have hF01 : F0 ⊆ Icc 0 1 := hF0K.trans hK1
  have hproj : ∀ T : Set ℝ, dimH T ≤ dimH (Gs a T) := fun T => by
    have : Prod.fst '' Gs a T = T := by unfold Gs; rw [image_image]; simp
    calc dimH T = dimH (Prod.fst '' Gs a T) := by rw [this]
      _ ≤ dimH (Gs a T) := LipschitzWith.prod_fst.dimH_image_le _
  have hG0 : dimH (Gs a F0) ≤ ENNReal.ofReal dG := hKG ▸ dimH_mono (image_mono hF0K)
  have h1G : 1 ≤ ENNReal.ofReal dG := one_le_dG ha0 ha1 hdG hdV
  rcases h1G.eq_or_lt with hd1 | hd1
  · refine ⟨F0, hF0, hF01, hF00, hF0d, le_antisymm hG0 ?_⟩
    rw [← hd1, ← hF0d]; exact hproj F0
  -- `d_G > 1`: insert graph pieces of dimensions increasing to `d_G`
  have hdG1 : 1 < dG := by
    rw [← ENNReal.ofReal_one] at hd1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp hd1
  have hdGD : ENNReal.ofReal dG ≤ dimH (graph a) := hKG ▸ dimH_mono (Gs_sub_graph hK1)
  have ha12 : 1/2 < a := by
    by_contra hle; push_neg at hle
    rw [graph_dim_of_mono (fn_mono ha0 hle)] at hdGD
    exact absurd (hd1.trans_le hdGD) (lt_irrefl _)
  have hdGD' : dG ≤ hdim a := by
    unfold hdim
    exact (ENNReal.ofReal_le_iff_le_toReal dimH_graph_ne_top).mp hdGD
  set s : ℕ → ℝ := fun j => dG - (dG - 1) / (j + 2)
  have hs0 : ∀ j, 1 < s j := fun j => by
    have : (dG - 1) / ((j:ℝ) + 2) < dG - 1 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    simp only [s]; linarith
  have hsd : ∀ j, s j < dG := fun j => by
    have : 0 < (dG - 1) / ((j:ℝ) + 2) := by positivity
    simp only [s]; linarith
  have hpiece : ∀ j : ℕ, ∃ T : Set ℝ, IsCompact T ∧ T ⊆ Icc 0 1 ∧
      dimH (Gs a T) = ENNReal.ofReal (s j) :=
    fun j => exists_piece_dim ha12 ha1 (by linarith [hs0 j]) ((hsd j).trans_le hdGD')
  choose T hTc hT1 hTd using hpiece
  have hT0 : ∀ j, volume (T j) = 0 := by
    intro j
    by_contra hne
    have hpos : 0 < volume (T j) := pos_iff_ne_zero.mpr hne
    have := (dimH_ge_natural ha0 ha1 (hTc j).measurableSet (hT1 j) hpos hdG hdV).1
    rw [hTd j] at this
    exact absurd ((ENNReal.ofReal_le_ofReal_iff (by linarith [hs0 j])).mp this) (not_le.mpr (hsd j))
  set T' : ℕ → Set ℝ := fun j => (· / 3 ^ j) '' T j
  have hT'G : ∀ j, dimH (Gs a (T' j)) = ENNReal.ofReal (s j) := fun j => by
    simp only [T']
    rw [Gs_scale ha0 ha1 j (hT1 j), dimH_Lmap ha0 ha1, hTd j]
  set U := insert (0:ℝ) (⋃ j, T' j)
  have hU : IsCompact U :=
    isCompact_insert_iUnion (fun j => (hTc j).image (continuous_id.div_const _))
      (ε := fun j => 1 / 3 ^ j)
      (by have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
          simpa [one_div_pow] using this)
      (fun j => (scale_sub j (hT1 j)).trans inter_subset_left)
  have hU1 : U ⊆ Icc 0 1 :=
    insert_subset ⟨le_rfl, zero_le_one⟩ (iUnion_subset fun j => (scale_sub j (hT1 j)).trans
      inter_subset_right)
  have hU0 : volume U = 0 := by
    simp only [U]
    rw [insert_eq]
    exact measure_union_null Real.volume_singleton
      (measure_iUnion_null fun j => volume_scale_zero j (hT0 j))
  have hUG : dimH (Gs a U) = ENNReal.ofReal dG := by
    unfold Gs at hT'G ⊢
    simp only [U]
    rw [image_insert_eq, insert_eq, dimH_union, dimH_singleton, zero_max, image_iUnion, dimH_iUnion]
    refine le_antisymm (iSup_le fun j => ?_) ?_
    · rw [hT'G j]; exact ENNReal.ofReal_le_ofReal (hsd j).le
    · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
      have hr' : (r:ℝ) < dG := by
        rw [← ENNReal.ofReal_coe_nnreal] at hr
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hr
      obtain ⟨j, hj⟩ := exists_nat_gt ((dG - 1) / (dG - r))
      have hj' : (r:ℝ) < s j := by
        have h1 : 0 < dG - r := by linarith
        have : (dG - 1) / ((j:ℝ) + 2) < dG - r := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ h1] at hj; nlinarith
        simp only [s]; linarith
      calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
        _ ≤ ENNReal.ofReal (s j) := ENNReal.ofReal_le_ofReal hj'.le
        _ = dimH ((fun x => (x, fn a x)) '' T' j) := (hT'G j).symm
        _ ≤ ⨆ j, dimH ((fun x => (x, fn a x)) '' T' j) := le_iSup (fun j => dimH _) j
  refine ⟨F0 ∪ U, hF0.union hU, union_subset hF01 hU1, measure_union_null hF00 hU0, ?_, ?_⟩
  · refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
    rw [← hF0d]; exact dimH_mono subset_union_left
  · unfold Gs at hUG hG0 ⊢
    rw [image_union, dimH_union, hUG]
    exact max_eq_right hG0

end
end Okamoto
