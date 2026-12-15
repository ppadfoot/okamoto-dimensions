import Okamoto.Perm2
/-!
# Theorem 21: permuted branches

`K_σ = {(Σ d_j 3^{-j}, lim V_{σ_1(d_1)} ∘ ⋯ ∘ V_{σ_n(d_n)}(0))}` (both endpoint codes kept) is the
set `Kperm a σ = {(tv ω, f_a(tv (σ ω)))}`.  The transfer of `Perm2` (Hausdorff dimension here)
compares it with the graph of `f_a`, column by column:
* on every nondegenerate interval, `K_σ` has the Hausdorff, upper and lower box, packing and
  Assouad dimensions of `G_a`;
* every horizontal slice of `K_σ` has the Hausdorff dimension of the corresponding level set
  of `f_a`, so the maximal slice dimension is unchanged.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Hausdorff dimension transfers -/

lemma exists_cover_of_hausdorff_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} {A : Set X} (h0 : μH[s] A = 0) {r ε : ℝ≥0∞} (hr : 0 < r)
    (hε : 0 < ε) : ∃ t : ℕ → Set X, A ⊆ ⋃ n, t n ∧ (∀ n, Metric.ediam (t n) ≤ r) ∧
      ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s < ε := by
  rw [Measure.hausdorffMeasure_apply] at h0
  have h1 : (⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← h0]
    exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) => ⨅ (t : ℕ → Set X)
      (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s) r hr
  rw [← h1] at hε
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp (h1 ▸ hε : (⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n)
    (_ : ∀ n, Metric.ediam (t n) ≤ r), ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s) < ε)
  obtain ⟨hcov, ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨hdiam, ht⟩ := iInf_lt_iff.mp ht
  exact ⟨t, hcov, hdiam, ht⟩

section Transfer3
variable {ι : Type*} (c : ι → Code) (h : ι → ℝ) (pm : ℕ → Equiv.Perm Digit)

/-- Null sets for `μH[s]` transfer. -/
theorem hausdorff_Ys_zero {s : ℝ} (hs : 0 < s) (h0 : μH[s] (Xs c h) = 0) :
    μH[s] (Ys c h pm) = 0 := by
  classical
  have key : ∀ k : ℕ, ∃ T : ℕ × Fin 5 → Set Plane, Ys c h pm ⊆ ⋃ x, T x ∧
      (∀ x, Metric.ediam (T x) ≤ ENNReal.ofReal (3 * (1 / ((k:ℝ) + 2)))) ∧
      ∑' x, Metric.ediam (T x) ^ s ≤
        5 * ENNReal.ofReal (3 ^ s) * (ENNReal.ofReal (1/((k:ℝ)+1)) +
          ENNReal.ofReal (1/((k:ℝ)+1))) := by
    intro k
    set δ : ℝ := 1 / ((k:ℝ) + 2)
    have hδ : 0 < δ := by positivity
    have hδ1 : δ < 1 := by
      simp only [δ]; rw [div_lt_one (by positivity)]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    obtain ⟨t, hcov, hdiam, hsum⟩ := exists_cover_of_hausdorff_zero h0
      (r := ENNReal.ofReal δ) (ε := ENNReal.ofReal (1/((k:ℝ)+1))) (by simpa using hδ)
      (by simp only [ENNReal.ofReal_pos]; positivity)
    obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable
      (ε := ENNReal.ofReal (1/((k:ℝ)+1))) (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) ℕ
    set e : ℕ → ℝ := fun n => min (((ε' n : ℝ)) ^ (1/s)) δ
    have he0 : ∀ n, 0 < e n := fun n =>
      lt_min (rpow_pos_of_pos (by exact_mod_cast hε'0 n) _) hδ
    have hes : ∀ n, e n ^ s ≤ ε' n := by
      intro n
      calc e n ^ s ≤ ((ε' n : ℝ) ^ (1/s)) ^ s :=
            rpow_le_rpow (he0 n).le (min_le_left _ _) hs.le
        _ = ε' n := by rw [← rpow_mul (NNReal.coe_nonneg _), one_div_mul_cancel hs.ne', rpow_one]
    have hfin : ∀ n, Metric.ediam (t n) ≠ ⊤ := fun n =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
    set ρ : ℕ → ℝ := fun n => max (Metric.ediam (t n)).toReal (e n)
    have hρ0 : ∀ n, 0 < ρ n := fun n => lt_max_of_lt_right (he0 n)
    have hρδ : ∀ n, ρ n ≤ δ := fun n =>
      max_le (ENNReal.toReal_le_of_le_ofReal hδ.le (hdiam n)) (min_le_right _ _)
    have hm : ∀ n, ∃ m : ℕ, mesh (m+1) ≤ ρ n ∧ ρ n ≤ mesh m := fun n =>
      between_mesh (hρ0 n) ((hρδ n).trans_lt hδ1)
    choose m hm1 hm2 using hm
    have hdm : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (mesh (m n)) := by
      intro n
      rw [← ENNReal.ofReal_toReal (hfin n)]
      exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hm2 n))
    choose k0 hk0 using fun n => ppiece_cover c h (hdm n)
    set T : ℕ × Fin 5 → Set Plane := fun x => ppiece c h pm (t x.1) (m x.1) (k0 x.1 + x.2)
    refine ⟨T, ?_, fun x => ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov ⟨i, rfl⟩)
      obtain ⟨j, hj⟩ := hk0 n i hn
      exact mem_iUnion.mpr ⟨(n, j), i, hn, hj, rfl⟩
    · refine (ppiece_diam c h pm (hdm x.1) _).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mesh_succ']; linarith [hm1 x.1, hρδ x.1]
    -- the sum
    have hpiece : ∀ n, ∑' j : Fin 5, Metric.ediam (T (n, j)) ^ s ≤
        5 * ENNReal.ofReal (3 ^ s) * ((⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s) +
          ε' n) := by
      intro n
      rw [tsum_fintype]
      rcases (t n).eq_empty_or_nonempty with he | hne
      · have hT : ∀ j : Fin 5, T (n, j) = ∅ := fun j => by
          ext p; simp only [T, ppiece, he, mem_empty_iff_false, false_and, exists_false,
            mem_setOf_eq]
        simp only [hT, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs, Finset.sum_const_zero]
        exact zero_le
      · have hb : ∀ j : Fin 5, Metric.ediam (T (n, j)) ^ s ≤
            ENNReal.ofReal (3 ^ s) * (Metric.ediam (t n) ^ s + ε' n) := by
          intro j
          have h1 : Metric.ediam (T (n, j)) ≤ ENNReal.ofReal (3 * ρ n) :=
            (ppiece_diam c h pm (hdm n) _).trans
              (ENNReal.ofReal_le_ofReal (by rw [mesh_succ']; linarith [hm1 n]))
          calc Metric.ediam (T (n, j)) ^ s ≤ ENNReal.ofReal (3 * ρ n) ^ s :=
                ENNReal.rpow_le_rpow h1 hs.le
            _ = ENNReal.ofReal (3 ^ s) * ENNReal.ofReal (ρ n ^ s) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [hρ0 n]) hs.le,
                  mul_rpow (by norm_num) (hρ0 n).le, ENNReal.ofReal_mul (by positivity)]
            _ ≤ ENNReal.ofReal (3 ^ s) * (Metric.ediam (t n) ^ s + ε' n) := by
                gcongr
                have hmax : ρ n ^ s ≤ (Metric.ediam (t n)).toReal ^ s + e n ^ s := by
                  rcases le_total (Metric.ediam (t n)).toReal (e n) with hle | hle
                  · rw [show ρ n = e n from max_eq_right hle]
                    linarith [rpow_nonneg (ENNReal.toReal_nonneg (a := Metric.ediam (t n))) s]
                  · rw [show ρ n = (Metric.ediam (t n)).toReal from max_eq_left hle]
                    linarith [rpow_nonneg (he0 n).le s]
                calc ENNReal.ofReal (ρ n ^ s)
                    ≤ ENNReal.ofReal ((Metric.ediam (t n)).toReal ^ s) + ENNReal.ofReal (e n ^ s) :=
                      (ENNReal.ofReal_le_ofReal hmax).trans ENNReal.ofReal_add_le
                  _ ≤ Metric.ediam (t n) ^ s + ε' n := by
                      gcongr
                      · rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.le,
                          ENNReal.ofReal_toReal (hfin n)]
                      · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hes n)
        have hsup : (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s) = Metric.ediam (t n) ^ s :=
          ciSup_pos hne
        rw [hsup]
        calc ∑ j : Fin 5, Metric.ediam (T (n, j)) ^ s
            ≤ ∑ _j : Fin 5, ENNReal.ofReal (3 ^ s) * (Metric.ediam (t n) ^ s + ε' n) :=
              Finset.sum_le_sum fun j _ => hb j
          _ = 5 * ENNReal.ofReal (3 ^ s) * (Metric.ediam (t n) ^ s + ε' n) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    calc ∑' x, Metric.ediam (T x) ^ s = ∑' n, ∑' j : Fin 5, Metric.ediam (T (n, j)) ^ s :=
          ENNReal.tsum_prod (f := fun n (j : Fin 5) => Metric.ediam (T (n, j)) ^ s)
      _ ≤ ∑' n, 5 * ENNReal.ofReal (3 ^ s) *
            ((⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s) + ε' n) :=
          ENNReal.tsum_le_tsum hpiece
      _ = 5 * ENNReal.ofReal (3 ^ s) * (∑' n, (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s) +
            ∑' n, (ε' n : ℝ≥0∞)) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ _ := by gcongr
  choose T hT1 hT2 hT3 using key
  have hr : Tendsto (fun k : ℕ => ENNReal.ofReal (3 * (1 / ((k:ℝ) + 2)))) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => 3 * (1 / ((k:ℝ) + 2))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using h2.const_mul 3
    simpa using ENNReal.tendsto_ofReal this
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun _ => ℕ × Fin 5) s (Ys c h pm)
    _ hr T (Eventually.of_forall hT2) (Eventually.of_forall hT1)
  have hb : Tendsto (fun k : ℕ => 5 * ENNReal.ofReal (3 ^ s) *
      (ENNReal.ofReal (1/((k:ℝ)+1)) + ENNReal.ofReal (1/((k:ℝ)+1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (1/((k:ℝ)+1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have := ENNReal.Tendsto.const_mul (a := 5 * ENNReal.ofReal (3 ^ s)) (h1.add h1)
      (Or.inr (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    simpa using this
  refine le_antisymm (hle.trans ?_) zero_le
  rw [← hb.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hT3)

/-- **Hausdorff dimension transfers.** -/
theorem dimH_Ys_le : dimH (Ys c h pm) ≤ dimH (Xs c h) := by
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  obtain ⟨t, htX, htd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  have ht0 : (0:ℝ) < t := by
    have : (0 : ℝ≥0∞) < t := lt_of_le_of_lt zero_le htX
    exact_mod_cast this
  have h0 := hausdorff_Ys_zero c h pm ht0 (hausdorffMeasure_of_dimH_lt htX)
  exact (dimH_le_of_hausdorffMeasure_ne_top (by rw [h0]; exact ENNReal.zero_ne_top)).trans htd.le

/-- All five dimensions agree for `Xs` and `Ys`. -/
theorem dims_Xs_Ys (hX : Xs c h ⊆ USq) (hY : Ys c h pm ⊆ USq) :
    dimH (Xs c h) = dimH (Ys c h pm) ∧ ubox (Xs c h) = ubox (Ys c h pm) ∧
      lbox (Xs c h) = lbox (Ys c h pm) ∧ packDim (Xs c h) = packDim (Ys c h pm) ∧
      assouadDim (Xs c h) = assouadDim (Ys c h pm) := by
  set c' : ι → Code := fun i => pact pm (c i)
  have e1 : Ys c h pm = Xs c' h := Ys_eq_Xs c h pm
  have e2 : Xs c h = Ys c' h (pinv pm) := Xs_eq_Ys c h pm
  have hX' : Xs c' h ⊆ USq := e1 ▸ hY
  have hY' : Ys c' h (pinv pm) ⊆ USq := e2 ▸ hX
  have b1 := box_Ys_le c h pm hX hY
  have b2 := box_Ys_le c' h (pinv pm) hX' hY'
  rw [← e1, ← e2] at b2
  refine ⟨le_antisymm ?_ (dimH_Ys_le c h pm), le_antisymm b2.1 b1.1, le_antisymm b2.2 b1.2,
    le_antisymm ?_ (packDim_Ys_le c h pm hX hY), le_antisymm ?_ (assouadDim_Ys_le c h pm hX hY)⟩
  · have := dimH_Ys_le c' h (pinv pm); rwa [← e1, ← e2] at this
  · have := packDim_Ys_le c' h (pinv pm) hX' hY'; rwa [← e1, ← e2] at this
  · have := assouadDim_Ys_le c' h (pinv pm) hX' hY'; rwa [← e1, ← e2] at this

end Transfer3

lemma assouadDim_mono {K K' : Set Plane} (h : K ⊆ K') (hK' : K' ⊆ USq) :
    assouadDim K ≤ assouadDim K' := by
  refine csInf_le_csInf ⟨0, fun s hs => hs.1⟩ ⟨2, by norm_num, assouad_two hK'⟩ ?_
  rintro s ⟨hs, C, hC⟩
  refine ⟨hs, C, fun z hz r R hr hrR hR => ?_⟩
  have hm : coverNum (K ∩ closedBall z R) r ≤ coverNum (K' ∩ closedBall z R) r :=
    coverNum_mono (inter_subset_inter_left _ h) (usq_cov (inter_subset_left.trans hK') hr)
  exact (Nat.cast_le.mpr hm).trans (hC z (h hz) r R hr hrR hR)

lemma lbox_of_tendsto {E : Set Plane} {c : ℝ}
    (h : Tendsto (fun r : ℝ => log (coverNum E r) / -log r) (𝓝[>] 0) (𝓝 c)) :
    lbox E = ENNReal.ofReal c :=
  ((ENNReal.continuous_ofReal.tendsto c).comp h).liminf_eq

/-! ### The permuted set -/

variable {a : ℝ}

/-- `K_σ`: times of codes against heights of permuted codes. -/
def Kperm (a : ℝ) (pm : ℕ → Equiv.Perm Digit) : Set Plane :=
  range fun ω : Code => (tv ω, fn a (tv (pact pm ω)))

/-- The heights are the limits `lim V_{σ_1(d_1)} ∘ ⋯ ∘ V_{σ_n(d_n)}(0)`. -/
theorem Kperm_height (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) (ω : Code) :
    Tendsto (fun n => V a (cpre (pact pm ω) n) 0) atTop (𝓝 (fn a (tv (pact pm ω)))) := by
  set ω' := pact pm ω
  have hr : Tendsto (fun n : ℕ => rho a ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left ha0.le) (by
      unfold rho; exact max_lt ha1 (by rw [abs_lt]; constructor <;> linarith))
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hr)
  rw [tv_pre ω' n, fn_word ha0 ha1 _ (tv_mem _), Real.dist_eq, V_dist]
  have hm := fn_mem ha0 ha1 (tv_mem (cshift ω' n))
  have hsc : ∀ w : Block, scale a w ≤ rho a ^ w.length := by
    intro w
    induction w with
    | nil => simp [scale]
    | cons i w ih =>
      rw [scale, List.length_cons, pow_succ]
      have hc : |coeff a i| ≤ rho a := by
        unfold coeff rho; split_ifs
        · exact le_max_right _ _
        · rw [abs_of_pos ha0]; exact le_max_left _ _
      have h0 : 0 ≤ rho a := le_max_of_le_left ha0.le
      calc |coeff a i| * scale a w ≤ rho a * rho a ^ w.length :=
            mul_le_mul hc ih (scale_nonneg a w) h0
        _ = rho a ^ w.length * rho a := mul_comm _ _
  have h1 := hsc (cpre ω' n)
  rw [cpre_length] at h1
  calc scale a (cpre ω' n) * |0 - fn a (tv (cshift ω' n))|
      ≤ rho a ^ n * 1 := mul_le_mul h1 (by rw [zero_sub, abs_neg, abs_of_nonneg hm.1]; exact hm.2)
          (abs_nonneg _) (pow_nonneg (le_max_of_le_left ha0.le) n)
    _ = rho a ^ n := mul_one _

lemma Kperm_usq (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) : Kperm a pm ⊆ USq := by
  rintro _ ⟨ω, rfl⟩; exact ⟨tv_mem ω, fn_mem ha0 ha1 (tv_mem _)⟩

lemma H_image (v : Block) : H v '' I = Icc (H v 0) (H v 1) := by
  have e : H v = fun x => mesh v.length * x + idx v * mesh v.length := by
    funext x; rw [H_eq]; ring
  rw [e, image_affine_Icc' (mesh_pos _)]

/-- **Theorem 21, intervals.** On every nondegenerate interval, `K_σ` has the Hausdorff,
upper and lower box, packing and Assouad dimensions of `G_a`. -/
theorem perm_interval (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) {c d : ℝ}
    (hcd : c < d) {J : Set ℝ} (hJ1 : Icc c d ⊆ J) (hJ2 : J ⊆ I) :
    dimH (Kperm a pm ∩ J ×ˢ univ) = dimH (graph a) ∧
      ubox (Kperm a pm ∩ J ×ˢ univ) = ENNReal.ofReal (fullBox a) ∧
      lbox (Kperm a pm ∩ J ×ˢ univ) = ENNReal.ofReal (fullBox a) ∧
      packDim (Kperm a pm ∩ J ×ˢ univ) = ENNReal.ofReal (fullBox a) ∧
      assouadDim (Kperm a pm ∩ J ×ˢ univ) = assouadDim (graph a) := by
  have hGU := graph_sub_usq ha0 ha1
  set ht : Code → ℝ := fun ω => fn a (tv (pact pm ω))
  -- the whole interval
  set cJ : {ω : Code // tv ω ∈ J} → Code := fun ω => ω.1
  have hXJ : Xs cJ (fun ω => ht ω.1) = Kperm a pm ∩ J ×ˢ univ := by
    ext p; constructor
    · rintro ⟨⟨ω, hω⟩, rfl⟩; exact ⟨⟨ω, rfl⟩, hω, mem_univ _⟩
    · rintro ⟨⟨ω, rfl⟩, hω, -⟩; exact ⟨⟨ω, hω⟩, rfl⟩
  have hYJ : Ys cJ (fun ω => ht ω.1) pm ⊆ graph a := by
    rintro _ ⟨ω, rfl⟩; exact ⟨_, tv_mem _, rfl⟩
  have hXJU : Xs cJ (fun ω => ht ω.1) ⊆ USq := hXJ ▸ inter_subset_left.trans (Kperm_usq ha0 ha1 pm)
  obtain ⟨dJ, uJ, lJ, pJ, aJ⟩ := dims_Xs_Ys cJ (fun ω => ht ω.1) pm hXJU (hYJ.trans hGU)
  rw [hXJ] at dJ uJ lJ pJ aJ
  -- a ternary column inside
  obtain ⟨hc0, hd1⟩ := c_d_mem ha0 ha1 hcd hJ1 hJ2
  obtain ⟨w, hw⟩ := exists_word_in hcd hc0 hd1
  set v := cpre (pact pm (ccat w fun _ => 0)) w.length
  have hvlen : v.length = w.length := cpre_length _ _
  set cw : {ω : Code // cpre ω w.length = w} → Code := fun ω => ω.1
  have hpre_v : ∀ ω : Code, cpre ω w.length = w → cpre (pact pm ω) w.length = v :=
    fun ω hω => cpre_pact_eq (by rw [hω, cpre_ccat])
  have hYw : Ys cw (fun ω => ht ω.1) pm = Gs a (Icc (H v 0) (H v 1)) := by
    rw [← H_image]
    ext p; constructor
    · rintro ⟨⟨ω, hω⟩, rfl⟩
      have := tv_mem_H (pact pm ω) w.length
      rw [hpre_v ω hω] at this
      exact ⟨_, this, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨ω', hω'1, rfl⟩ := exists_code_pre hx
      rw [hvlen] at hω'1
      refine ⟨⟨pact (pinv pm) ω', ?_⟩, by simp only [cw, ht, pact_pinv]⟩
      have : cpre (pact (pinv pm) ω') w.length =
          cpre (pact (pinv pm) (pact pm (ccat w fun _ => 0))) w.length := cpre_pact_eq hω'1
      rw [this, pinv_pact, cpre_ccat]
  have hXw : Xs cw (fun ω => ht ω.1) ⊆ Kperm a pm ∩ J ×ˢ univ := by
    rintro _ ⟨⟨ω, hω⟩, rfl⟩
    refine ⟨⟨ω, rfl⟩, hJ1 ?_, mem_univ _⟩
    show tv ω ∈ Icc c d
    obtain ⟨t, ht', he⟩ := tv_mem_H ω w.length
    rw [hω] at he; rw [← he]; exact hw t ht'
  have hXwU : Xs cw (fun ω => ht ω.1) ⊆ USq := hXw.trans (inter_subset_left.trans
    (Kperm_usq ha0 ha1 pm))
  have hv01 : H v 0 < H v 1 := by rw [H_eq, H_eq]; nlinarith [mesh_pos v.length]
  have hvI : Icc (H v 0) (H v 1) ⊆ I := by
    rw [← H_image]; rintro _ ⟨t, ht', rfl⟩; exact H_mem v ht'
  have hGw : Gs a (Icc (H v 0) (H v 1)) ⊆ USq := Gs_usq ha0 ha1 hv01 subset_rfl hvI
  obtain ⟨dw, uw, lw, pw, aw⟩ := dims_Xs_Ys cw (fun ω => ht ω.1) pm hXwU (hYw ▸ hGw)
  rw [hYw] at dw uw lw pw aw
  have hKU : Kperm a pm ∩ J ×ˢ univ ⊆ USq := inter_subset_left.trans (Kperm_usq ha0 ha1 pm)
  have hYJs : Ys cJ (fun ω => ht ω.1) pm ⊆ USq := hYJ.trans hGU
  have hbox := box_Gs ha0 ha1 hv01 subset_rfl hvI
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_,
    le_antisymm ?_ ?_⟩
  · rw [dJ]; exact dimH_mono hYJ
  · rw [← dimH_Gs ha0 ha1 hv01 subset_rfl hvI, ← dw]; exact dimH_mono hXw
  · rw [uJ, ← ubox_graph ha0 ha1]; exact ubox_mono hYJ hGU
  · rw [← ubox_Gs ha0 ha1 hv01 subset_rfl hvI, ← uw]; exact ubox_mono hXw hKU
  · rw [lJ]; exact (lbox_le_ubox _).trans (by rw [← ubox_graph ha0 ha1]; exact ubox_mono hYJ hGU)
  · rw [← lbox_of_tendsto hbox, ← lw]; exact lbox_mono hXw hKU
  · rw [pJ, ← (packing_eq_box ha0 ha1).1]; exact packDim_mono hYJ hGU
  · rw [← packDim_Gs ha0 ha1 hv01 subset_rfl hvI, ← pw]; exact packDim_mono hXw hKU
  · rw [aJ]; exact assouadDim_mono hYJ hGU
  · rw [← assouadDim_Gs ha0 ha1 hv01 subset_rfl hvI, ← aw]; exact assouadDim_mono hXw hKU

/-- A horizontal slice of `K_σ`. -/
def Kslice (a : ℝ) (pm : ℕ → Equiv.Perm Digit) (y : ℝ) : Set ℝ := {x | (x, y) ∈ Kperm a pm}

/-- **Theorem 21, slices.** Every horizontal slice of `K_σ` has the Hausdorff dimension of the
corresponding level set of `f_a`. -/
theorem perm_slice (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) (y : ℝ) :
    dimH (Kslice a pm y) = dimH (fn a ⁻¹' {y} ∩ I) := by
  set cy : {ω : Code // fn a (tv (pact pm ω)) = y} → Code := fun ω => ω.1
  have hemb : ∀ S : Set ℝ, dimH ((fun x => (x, y)) '' S) = dimH S := fun S =>
    (Isometry.of_dist_eq fun x x' => by simp [Prod.dist_eq]).dimH_image S
  have hX : Xs cy (fun _ => y) = (fun x => (x, y)) '' Kslice a pm y := by
    ext p; constructor
    · rintro ⟨⟨ω, hω⟩, rfl⟩
      exact ⟨tv ω, show (tv ω, y) ∈ Kperm a pm from ⟨ω, by
        show (tv ω, fn a (tv (pact pm ω))) = (tv ω, y); rw [hω]⟩, rfl⟩
    · rintro ⟨x, ⟨ω, hω⟩, rfl⟩
      simp only [Prod.mk.injEq] at hω
      exact ⟨⟨ω, hω.2⟩, by simp [cy, hω.1]⟩
  have hY : Ys cy (fun _ => y) pm = (fun x => (x, y)) '' (fn a ⁻¹' {y} ∩ I) := by
    ext p; constructor
    · rintro ⟨⟨ω, hω⟩, rfl⟩
      exact ⟨tv (pact pm ω), ⟨hω, tv_mem _⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxI⟩, rfl⟩
      obtain ⟨ω', rfl⟩ := exists_code x hxI
      exact ⟨⟨pact (pinv pm) ω', by rw [pact_pinv]; exact hx⟩, by simp [cy, pact_pinv]⟩
  have := dimH_Ys_le cy (fun _ => y) pm
  have e1 : Ys cy (fun _ => y) pm = Xs (fun ω => pact pm (cy ω)) (fun _ => y) := rfl
  have e2 : Xs cy (fun _ => y) = Ys (fun ω => pact pm (cy ω)) (fun _ => y) (pinv pm) :=
    Xs_eq_Ys cy _ pm
  have := dimH_Ys_le (fun ω => pact pm (cy ω)) (fun _ => y) (pinv pm)
  rw [← e1, ← e2] at this
  have hle := dimH_Ys_le cy (fun _ => y) pm
  rw [hX, hY, hemb, hemb] at hle this
  exact le_antisymm this hle

/-- **Theorem 21, maximal slice dimension.** -/
theorem perm_max_slice (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) :
    (⨆ y, dimH (Kslice a pm y)) = ⨆ y, dimH (fn a ⁻¹' {y} ∩ I) := by
  simp_rw [perm_slice ha0 ha1 pm]

end
end Okamoto
