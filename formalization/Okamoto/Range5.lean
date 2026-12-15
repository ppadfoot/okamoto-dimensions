import Okamoto.Range4
/-!
# Theorem 18, ranges for images, and the complete ranges

Height sets of any dimension `0 < s < 1`: the attractor `C_s` of the two maps
`y ↦ ρy`, `y ↦ 1-ρ+ρy` with `ρ = 2^{-1/s}` is compact, its natural measure is exact
dimensional of dimension `log 2 / log(1/ρ) = s` (Theorem 13, tail with `b = 0`, and distinct
exact maps), and its level covers give the upper bound.

Consequently, for every `0 < a < 1`,
`{dim_H G(E) : |E| > 0} = [d_G, D]` and `{dim_H V(E) : |E| > 0} = [d_V, 1]`,
with compact sets sufficing.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal NNReal

/-- The two-map Cantor system with ratio `ρ`. -/
def cantorSys {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1/2) : AffSys Bool where
  u b := if b then 1 - ρ else 0
  l _ := ρ
  p _ := 1/2
  l_ne _ := hρ0.ne'
  l_lt _ := by rw [abs_of_pos hρ0]; linarith
  maps b x hx := by
    obtain ⟨h0, h1⟩ := hx
    cases b <;> simp <;> constructor <;> nlinarith
  p_pos _ := by norm_num
  p_sum := by norm_num [Fintype.univ_bool]

variable {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1/2)

lemma cantor_trn_inj (n : ℕ) : Function.Injective fun w : Fin n → Bool =>
    (cantorSys hρ0 hρ).trn (List.ofFn w) := by
  set S := cantorSys hρ0 hρ
  induction n with
  | zero => intro w w' _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro w w' h
    simp only [List.ofFn_succ, AffSys.trn] at h
    have t1 := S.trn_mem (List.ofFn fun i => w i.succ)
    have t2 := S.trn_mem (List.ofFn fun i => w' i.succ)
    have h0 : w 0 = w' 0 := by
      by_contra hne
      have hu : ∀ b, S.u b = if b then 1 - ρ else 0 := fun _ => rfl
      have hl : ∀ b, S.l b = ρ := fun _ => rfl
      rw [hu, hu, hl, hl] at h
      cases hw : w 0 <;> cases hw' : w' 0 <;> simp_all <;> nlinarith [t1.1, t1.2, t2.1, t2.2]
    rw [h0] at h
    have h' : S.trn (List.ofFn fun i => w i.succ) = S.trn (List.ofFn fun i => w' i.succ) := by
      have hl : S.l (w' 0) = ρ := rfl
      rw [hl] at h
      exact mul_left_cancel₀ hρ0.ne' (add_left_cancel h)
    have := ih h'
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun this j

lemma cantor_hrate : (cantorSys hρ0 hρ).hrate = log 2 := by
  rw [hrate_of_inj]
  · unfold AffSys.Hp
    rw [Fintype.sum_bool]
    show negMulLog (1/2) + negMulLog (1/2) = log 2
    rw [negMulLog, one_div, log_inv]; ring
  · intro n w w' h
    exact cantor_trn_inj hρ0 hρ n (congrArg Prod.snd h)

lemma cantor_chi : (cantorSys hρ0 hρ).chi = log (1 / ρ) := by
  unfold AffSys.chi
  rw [Fintype.sum_bool]
  show 1/2 * log (1 / |ρ|) + 1/2 * log (1 / |ρ|) = log (1 / ρ)
  rw [abs_of_pos hρ0]; ring

lemma continuous_Tout_cantor : Continuous (cantorSys hρ0 hρ).Tout := by
  set S := cantorSys hρ0 hρ
  refine TendstoUniformly.continuous (F := fun n ω => S.trn (pre ω n)) (p := atTop) ?_ ?_
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one).eventually
      (gt_mem_nhds hε)] with n hn ω
    rw [Real.dist_eq]; exact (S.dist_Tout ω n).trans_lt hn
  · refine (Eventually.of_forall fun n => ?_).frequently
    have : (fun ω : ℕ → Bool => S.trn (pre ω n)) =
        (fun v : Fin n → Bool => S.trn (List.ofFn v)) ∘ fun ω k => ω k := rfl
    rw [this]
    exact continuous_of_discreteTopology.comp (continuous_pi fun k => continuous_apply _)

/-- The Cantor height set. -/
def cantorSet : Set ℝ := range (cantorSys hρ0 hρ).Tout

lemma isCompact_cantorSet : IsCompact (cantorSet hρ0 hρ) :=
  isCompact_range (continuous_Tout_cantor hρ0 hρ)

lemma cantorSet_sub : cantorSet hρ0 hρ ⊆ Icc 0 1 := by
  rintro _ ⟨ω, rfl⟩; exact (cantorSys hρ0 hρ).Tout_mem ω

/-- **Dimension of the Cantor height set.** -/
theorem dimH_cantorSet : dimH (cantorSet hρ0 hρ) = ENNReal.ofReal (log 2 / log (1 / ρ)) := by
  set S := cantorSys hρ0 hρ
  have hL : 0 < log (1 / ρ) := log_pos (by rw [one_div, one_lt_inv₀ hρ0]; linarith)
  have hl2 : log 2 < log (1 / ρ) := log_lt_log (by norm_num) (by rw [one_div, lt_inv_comm₀ (by norm_num) hρ0]; linarith)
  set x := log 2 / log (1 / ρ)
  have hx0 : 0 < x := div_pos (log_pos (by norm_num)) hL
  have hx1 : x < 1 := (div_lt_one hL).mpr hl2
  refine le_antisymm ?_ ?_
  · -- level covers
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set x' := x + ε
    have hx' : x < x' := by simp only [x']; exact_mod_cast lt_add_of_pos_right x hε
    have hq : 2 * ρ ^ x' < 1 := by
      have : ρ ^ x' < ρ ^ x := rpow_lt_rpow_of_exponent_gt hρ0 (by linarith) hx'
      have e : 2 * ρ ^ x = 1 := by
        rw [show ρ = (1 / ρ)⁻¹ by field_simp, inv_rpow (by positivity), ← exp_log (show 0 < 1 / ρ by positivity),
          ← exp_mul, show log (1 / ρ) * x = log 2 by simp only [x]; field_simp, exp_log (by norm_num)]
        norm_num
      linarith
    have hmeas : μH[x'] (cantorSet hρ0 hρ) = 0 := by
      have key := Measure.hausdorffMeasure_le_liminf_sum (X := ℝ) x' (cantorSet hρ0 hρ) (l := atTop)
        (fun n => ENNReal.ofReal (ρ ^ n))
        (by have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le (by linarith))
            rw [ENNReal.ofReal_zero] at this; exact this)
        (fun n (w : Fin n → Bool) => Icc (S.trn (List.ofFn w)) (S.trn (List.ofFn w) + ρ ^ n))
        (Eventually.of_forall fun n w => by rw [Real.ediam_Icc]; ring_nf; exact le_rfl)
        (Eventually.of_forall fun n => by
          rintro _ ⟨ω, rfl⟩
          refine mem_iUnion.mpr ⟨fun k => ω k, ?_⟩
          have hT := S.Tout_eq ω n
          have hslp : S.slp (pre ω n) = ρ ^ n := by
            have : ∀ w : List Bool, S.slp w = ρ ^ w.length := by
              intro w; induction w with
              | nil => simp [AffSys.slp]
              | cons b w ih =>
                rw [AffSys.slp, ih, List.length_cons, pow_succ]
                show ρ * ρ ^ w.length = ρ ^ w.length * ρ
                ring
            rw [this, length_pre]
          have hm := S.Tout_mem (sh n ω)
          have hp : (List.ofFn fun k : Fin n => ω k) = pre ω n := rfl
          rw [hp, hT, hslp]
          constructor <;> nlinarith [hm.1, hm.2, pow_pos hρ0 n])
      refine le_antisymm (key.trans ?_) zero_le
      have hs : ∀ n : ℕ, ∑ w : Fin n → Bool, Metric.ediam (Icc (S.trn (List.ofFn w))
          (S.trn (List.ofFn w) + ρ ^ n)) ^ x' = ENNReal.ofReal ((2 * ρ ^ x') ^ n) := by
        intro n
        simp only [Real.ediam_Icc, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), mul_pow,
          ← rpow_natCast (ρ ^ x'), ← rpow_mul hρ0.le, mul_comm x', rpow_mul hρ0.le, rpow_natCast,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
      simp_rw [hs]
      have ht := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq)
      rw [ENNReal.ofReal_zero] at ht
      rw [ht.liminf_eq]
    have : dimH (cantorSet hρ0 hρ) ≤ (Real.toNNReal x' : ℝ≥0∞) := by
      refine dimH_le_of_hausdorffMeasure_ne_top ?_
      rw [Real.coe_toNNReal _ (by linarith), hmeas]; exact ENNReal.zero_ne_top
    refine this.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal, ENNReal.ofReal_add hx0.le (by positivity), ENNReal.ofReal_coe_nnreal]
  · -- the natural measure
    have hex := S.nu_exact
    have hI : S.Istar / S.chi = x := by
      rw [S.Istar_eq_min, cantor_hrate, cantor_chi, min_eq_right hl2.le]
    rw [hI] at hex
    refine dimH_ge_of_exact (ν := S.nu) le_rfl ?_ (isCompact_cantorSet hρ0 hρ).isClosed ?_ hex
    · exact IsProbabilityMeasure.ne_zero _
    · rw [S.nu_apply (isCompact_cantorSet hρ0 hρ).isClosed.measurableSet.compl]
      convert measure_empty (μ := S.seqM)
      ext ω; simp only [cantorSet, mem_preimage, mem_compl_iff, mem_range, mem_empty_iff_false,
        iff_false, not_not]
      exact ⟨ω, rfl⟩

/-- Height sets of every dimension in `(0,1)`. -/
theorem exists_cantor {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : Set ℝ, IsCompact C ∧ C ⊆ Icc 0 1 ∧ dimH C = ENNReal.ofReal s := by
  set ρ := (1/2:ℝ) ^ (1/s)
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ < 1/2 := by
    have : (1/2:ℝ) ^ (1/s) < (1/2) ^ (1:ℝ) :=
      rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by rw [lt_div_iff₀ hs0]; linarith)
    rw [rpow_one] at this; exact this
  refine ⟨cantorSet hρ0 hρ, isCompact_cantorSet hρ0 hρ, cantorSet_sub hρ0 hρ, ?_⟩
  rw [dimH_cantorSet]
  congr 1
  have e : log (1 / ρ) = log 2 / s := by
    simp only [ρ]
    rw [one_div ((1/2:ℝ) ^ (1/s)), log_inv, log_rpow (by norm_num), one_div (2:ℝ), log_inv]
    ring
  rw [e]; field_simp

variable {a : ℝ}

lemma one_le_dimH_of_vol {K : Set ℝ} (hK : MeasurableSet K) (hpos : 0 < volume K) : 1 ≤ dimH K := by
  have h : μH[((1:ℝ≥0) : ℝ)] K ≠ 0 := by
    rw [NNReal.coe_one, hausdorffMeasure_real]; exact hpos.ne'
  simpa using le_dimH_of_hausdorffMeasure_ne_zero h

lemma dimH_Icc01 : dimH (Icc (0:ℝ) 1) = 1 := by
  rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact nonempty_Ioo.mpr one_pos)]
  simp

/-- `d_G ≥ 1`: graphs project onto their time sets. -/
lemma one_le_dG (ha0 : 0 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) : 1 ≤ ENNReal.ofReal dG := by
  obtain ⟨-, K, hK, hK1, hKpos, hKG, -⟩ := minima_attained ha0 ha1 hdG hdV
  rw [← hKG]
  have hfst : Prod.fst '' Gs a K = K := by
    unfold Gs; rw [image_image]; simp
  calc (1:ℝ≥0∞) ≤ dimH K := one_le_dimH_of_vol hK.measurableSet hKpos
    _ = dimH (Prod.fst '' Gs a K) := by rw [hfst]
    _ ≤ dimH (Gs a K) := LipschitzWith.prod_fst.dimH_image_le _

/-- **Theorem 18, image range.** The Hausdorff dimensions of images of sets of positive length
are exactly `[d_V, 1]`, and compact sets suffice. -/
theorem image_range (ha0 : 0 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) (e : ℝ≥0∞) :
    ((∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧ dimH (fn a '' E) = e) ↔
      e ∈ Icc (ENNReal.ofReal dV) 1) ∧
    (e ∈ Icc (ENNReal.ofReal dV) 1 →
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧ dimH (fn a '' E) = e) := by
  have hdV0 := @exactDim_nonneg _ _ _ _ (isProb_dVmeas ha0 ha1) _ hdV
  have hcomp : e ∈ Icc (ENNReal.ofReal dV) 1 →
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧ dimH (fn a '' E) = e := by
    rintro ⟨he1, he2⟩
    obtain ⟨-, K, hK, hK1, hKpos, -, hKV⟩ := minima_attained ha0 ha1 hdG hdV
    have het : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top he2
    set x := e.toReal
    have hex : e = ENNReal.ofReal x := (ENNReal.ofReal_toReal het).symm
    rcases he1.eq_or_lt with h | hlt
    · exact ⟨K, hK, hK1, hKpos, by rw [hKV, h]⟩
    rcases he2.eq_or_lt with h' | hlt'
    · refine ⟨Icc 0 1, isCompact_Icc, subset_rfl, by simp, ?_⟩
      rw [fn_surj ha0 ha1, dimH_Icc01, h']
    have hx0 : dV < x := by
      rw [hex] at hlt; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hdV0).mp hlt
    have hx1 : x < 1 := by
      rw [hex, ← ENNReal.ofReal_one] at hlt'
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hlt'
    obtain ⟨C, hC, hC1, hCd⟩ := exists_cantor (lt_of_le_of_lt hdV0 hx0) hx1
    set T := Icc (0:ℝ) 1 ∩ vcl a ⁻¹' C
    have hT : IsCompact T := isCompact_Icc.inter_right (hC.isClosed.preimage (continuous_vcl ha0 ha1))
    have hVT : fn a '' T = C := by
      ext y; constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        rw [mem_preimage, vcl_eq hx1] at hx2; exact hx2
      · intro hy
        have : y ∈ fn a '' I := by rw [fn_surj ha0 ha1]; exact hC1 hy
        obtain ⟨x, hx, rfl⟩ := this
        exact ⟨x, ⟨hx, by rw [mem_preimage, vcl_eq hx]; exact hy⟩, rfl⟩
    refine ⟨K ∪ T, hK.union hT, union_subset hK1 inter_subset_left,
      lt_of_lt_of_le hKpos (measure_mono subset_union_left), ?_⟩
    rw [image_union, dimH_union, hKV, hVT, hCd, hex]
    exact max_eq_right (ENNReal.ofReal_le_ofReal hx0.le)
  refine ⟨⟨?_, fun he => ?_⟩, hcomp⟩
  · rintro ⟨E, hE, hE1, hpos, rfl⟩
    refine ⟨(dimH_ge_natural ha0 ha1 hE hE1 hpos hdG hdV).2, ?_⟩
    exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  · obtain ⟨E, hE, hE1, hpos, hd⟩ := hcomp he
    exact ⟨E, hE.measurableSet, hE1, hpos, hd⟩

/-- **Theorem 18, graph range.** The Hausdorff dimensions of graphs over sets of positive
length are exactly `[d_G, D]`, and compact sets suffice. -/
theorem graph_range_full (ha0 : 0 < a) (ha1 : a < 1) {dG dV : ℝ} (hdG : ExactDim (dGmeas a) dG)
    (hdV : ExactDim (dVmeas a) dV) (e : ℝ≥0∞) :
    ((∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧ dimH (Gs a E) = e) ↔
      e ∈ Icc (ENNReal.ofReal dG) (dimH (graph a))) ∧
    (e ∈ Icc (ENNReal.ofReal dG) (dimH (graph a)) →
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧ dimH (Gs a E) = e) := by
  have hdG0 := @exactDim_nonneg _ _ _ _ (isProb_dGmeas ha0 ha1) _ hdG
  have hcomp : e ∈ Icc (ENNReal.ofReal dG) (dimH (graph a)) →
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧ 0 < volume E ∧ dimH (Gs a E) = e := by
    rintro ⟨he1, he2⟩
    obtain ⟨-, K, hK, hK1, hKpos, hKG, -⟩ := minima_attained ha0 ha1 hdG hdV
    have het : e ≠ ⊤ := ne_top_of_le_ne_top dimH_graph_ne_top he2
    set x := e.toReal
    have hex : e = ENNReal.ofReal x := (ENNReal.ofReal_toReal het).symm
    rcases he1.eq_or_lt with h | hlt
    · exact ⟨K, hK, hK1, hKpos, by rw [hKG, h]⟩
    rcases he2.eq_or_lt with h' | hlt'
    · exact ⟨Icc 0 1, isCompact_Icc, subset_rfl, by simp, by rw [h']; rfl⟩
    have hx0 : dG < x := by
      rw [hex] at hlt; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hdG0).mp hlt
    rcases lt_or_ge (1/2) a with ha12 | ha12
    · exact hex ▸ graph_range ha12 ha1 hdG hdV hx0 (hex ▸ hlt')
    · exfalso
      have h1 := one_le_dG ha0 ha1 hdG hdV
      rw [graph_dim_of_mono (fn_mono ha0 ha12)] at hlt'
      exact absurd (h1.trans_lt (hlt.trans hlt')) (lt_irrefl _)
  refine ⟨⟨?_, fun he => ?_⟩, hcomp⟩
  · rintro ⟨E, hE, hE1, hpos, rfl⟩
    exact ⟨(dimH_ge_natural ha0 ha1 hE hE1 hpos hdG hdV).1, dimH_mono (Gs_sub_graph hE1)⟩
  · obtain ⟨E, hE, hE1, hpos, hd⟩ := hcomp he
    exact ⟨E, hE.measurableSet, hE1, hpos, hd⟩

end
end Okamoto
