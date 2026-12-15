import Okamoto.Natural1
import Okamoto.Alg
import Okamoto.AssouadLow
/-!
# Corollary 14: the dimensions of the natural measures

`d_V(a)` and `d_G(a)` are the dimensions of the images of normalized length on `[0,1]`
under `f_a` and `x ↦ (x, f_a(x))`. For `0 < a < 1`, `a ≠ 1/2`, both images are exact
dimensional with
`d_V = min(1, h_0/Y_0)` and `d_G = 1 + (1 - Y_0/log 3)_+ d_V`,
where `Y_0 = -(1/3) log(a²|1-2a|)` and `h_0 = inf_n H(V_{W_1} ∘ ⋯ ∘ V_{W_n})/n` for
independent uniform digits. Below `1/2`, and above `1/2` when `2a` is not an algebraic
integer, `h_0 = log 3`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal

/-- Exact dimensionality of a measure. -/
def ExactDim {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) (d : ℝ) :
    Prop :=
  ∀ᵐ z ∂μ, Tendsto (fun r => log (μ.real (closedBall z r)) / log r) (𝓝[>] 0) (𝓝 d)

/-- Image of normalized length under `f_a`. -/
def dVmeas (a : ℝ) : Measure ℝ := (volume.restrict (Icc (0:ℝ) 1)).map (fn a)

/-- Image of normalized length under `x ↦ (x, f_a(x))`. -/
def dGmeas (a : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0:ℝ) 1)).map (fun x => (x, fn a x))

/-- `Y_0 = -(1/3) log(a²|1-2a|)`. -/
def Y0 (a : ℝ) : ℝ := -(1/3) * log (a ^ 2 * |1 - 2 * a|)

variable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2)

/-- The vertical system of uniform digits. -/
abbrev usys : AffSys (BAlph dunifP) := vsys ha0 ha1 hh le_rfl dunifP dunifP_nonneg dunifP_sum

/-- `h_0`: the infimum over `n` of `H(V_{W_1} ∘ ⋯ ∘ V_{W_n})/n` for uniform digits. -/
def h0 : ℝ := (usys ha0 ha1 hh).hrate

include ha0 ha1 hh in
lemma dGmeas_eq : dGmeas a = gmeas ha0 ha1 hh le_rfl dunifP_nonneg dunifP_sum := by
  unfold dGmeas gmeas
  rw [← lebesgue_eq]
  have hg : AEMeasurable (fun x => (x, fn a x)) (hunif.seqM.map tcode) := by
    rw [lebesgue_eq]
    exact (continuousOn_id.prodMk (fn_cont ha0 ha1)).aemeasurable measurableSet_Icc
  rw [AEMeasurable.map_map_of_aemeasurable hg measurable_tcode.aemeasurable]
  rfl

include ha0 ha1 hh in
lemma dVmeas_eq : dVmeas a = (usys ha0 ha1 hh).nu := by
  unfold dVmeas AffSys.nu
  rw [← lebesgue_eq]
  have hg : AEMeasurable (fn a) (hunif.seqM.map tcode) := by
    rw [lebesgue_eq]
    exact (fn_cont ha0 ha1).aemeasurable measurableSet_Icc
  rw [AEMeasurable.map_map_of_aemeasurable hg measurable_tcode.aemeasurable]
  congr 1
  funext ω
  exact fn_tcode ha0 ha1 hh le_rfl dunifP_nonneg dunifP_sum ω

lemma sum_BAlph_unif (f : (Fin 1 → Digit) → ℝ) :
    ∑ ω : BAlph dunifP, f ω.1 = f (fun _ => 0) + f (fun _ => 1) + f (fun _ => 2) := by
  rw [Finset.sum_coe_sort (bsupp dunifP) f,
    show bsupp dunifP = Finset.univ from Finset.eq_univ_of_forall mem_bsupp_dunif]
  rw [← (Equiv.funUnique (Fin 1) Digit).symm.sum_comp]
  have e : ∀ d : Digit, (Equiv.funUnique (Fin 1) Digit).symm d = fun _ => d := by
    intro d; funext i; fin_cases i; rfl
  simp only [e, Fin.sum_univ_three]

include ha0 ha1 hh in
lemma chi_usys : (usys ha0 ha1 hh).chi = Y0 a := by
  unfold AffSys.chi Y0
  simp only [usys, vsys]
  rw [sum_BAlph_unif (fun ω => dunifP ω * log (1 / |sl a (List.ofFn ω)|))]
  simp only [dunifP, List.ofFn_succ, List.ofFn_zero, sl, coeff, mul_one]
  have h01 : (0 : Digit) ≠ 1 := by decide
  have h21 : (2 : Digit) ≠ 1 := by decide
  simp only [h01, h21, if_false, if_true]
  have ha' : |a| ≠ 0 := by positivity
  have hb : |1 - 2 * a| ≠ 0 := by
    rw [abs_ne_zero]; intro h; apply hh; linarith
  rw [log_mul (by positivity) hb, show a ^ 2 = |a| * |a| by rw [abs_of_pos ha0]; ring,
    log_mul ha' ha', one_div, one_div, one_div, log_inv, log_inv]
  ring

lemma ent_dunifP : ent dunifP id = log 3 := by
  rw [ent_id_eq]
  rw [← (Equiv.funUnique (Fin 1) Digit).symm.sum_comp]
  simp only [dunifP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [negMulLog, one_div, log_inv]; push_cast; ring

include ha0 ha1 hh in
lemma Hp_usys : (usys ha0 ha1 hh).Hp = log 3 := by
  rw [Hp_vsys ha0 ha1 hh le_rfl dunifP_nonneg dunifP_sum, ent_dunifP]

include ha0 ha1 hh in
lemma Y0_pos : 0 < Y0 a := by rw [← chi_usys ha0 ha1 hh]; exact (usys ha0 ha1 hh).chi_pos

include ha0 ha1 hh in
/-- **Corollary 14.** For `0 < a < 1`, `a ≠ 1/2`, the images of normalized length are exact
dimensional, with `d_V = min(1, h_0/Y_0)` and `d_G = 1 + (1 - Y_0/log 3)_+ d_V`. -/
theorem natural_dims :
    ExactDim (dVmeas a) (min 1 (h0 ha0 ha1 hh / Y0 a)) ∧
      ExactDim (dGmeas a) (1 + max 0 (1 - Y0 a / log 3) * min 1 (h0 ha0 ha1 hh / Y0 a)) := by
  set S := usys ha0 ha1 hh
  have hχ := S.chi_pos
  have hY : S.chi = Y0 a := chi_usys ha0 ha1 hh
  have hdV : S.Istar / S.chi = min 1 (h0 ha0 ha1 hh / Y0 a) := by
    rw [S.Istar_eq_min, ← min_div_div_right hχ.le, div_self hχ.ne', hY]; rfl
  constructor
  · unfold ExactDim
    rw [dVmeas_eq ha0 ha1 hh, ← hdV]
    exact S.nu_exact
  · unfold ExactDim
    rw [dGmeas_eq ha0 ha1 hh]
    have h := graph_measure_exact ha0 ha1 hh le_rfl dunifP_nonneg dunifP_sum
    convert h using 4
    rw [← hdV, ← hY]
    unfold Ffun
    rw [ent_dunifP, min_eq_left S.Istar_le_chi]
    have hX : X 1 = log 3 := by simp [X]
    rw [hX, div_self (log_pos (by norm_num : (1:ℝ) < 3)).ne']
    have hL := log_pos (by norm_num : (1:ℝ) < 3)
    congr 1
    rcases le_total S.chi (log 3) with h | h
    · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hL).mpr h)),
        max_eq_right (sub_nonneg.mpr (one_div_le_one_div_of_le hχ h))]
      field_simp
    · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hL).mpr h)),
        max_eq_left (sub_nonpos.mpr (one_div_le_one_div_of_le hL h))]
      simp

/-! ### When the exact maps are distinct -/

lemma hrate_of_inj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
    (hinj : ∀ n, Function.Injective (S.emapS n)) : S.hrate = S.Hp := by
  have hS : ∀ n : ℕ, 1 ≤ n → S.hS n / n = S.Hp := by
    intro n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    unfold AffSys.hS
    rw [show S.emapS n = S.emapS n ∘ id from rfl, ent_comp_injective (hinj n),
      ent_iid_word S.p_nonneg S.p_sum n]
    unfold AffSys.Hp
    field_simp
  have hset : (fun n : ℕ => S.hS n / n) '' Set.Ici 1 = {S.Hp} := by
    ext x; simp only [mem_image, mem_Ici, mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact hS n hn
    · rintro rfl; exact ⟨1, le_rfl, hS 1 le_rfl⟩
  unfold AffSys.hrate
  rw [hset, csInf_singleton]

include ha0 ha1 hh in
lemma emapS_usys (n : ℕ) (w : Fin n → BAlph dunifP) :
    (usys ha0 ha1 hh).emapS n w = (sl a (bflat (List.ofFn w)), V a (bflat (List.ofFn w)) 0) := by
  simp only [AffSys.emapS, slp_vsys, trn_vsys]

include ha0 ha1 hh in
/-- Below `1/2`, and above `1/2` when `2a` is not an algebraic integer, `h_0 = log 3`. -/
theorem h0_eq_log3 (hcase : a < 1/2 ∨ (1/2 < a ∧ ¬ IsIntegral ℤ (2 * a))) :
    h0 ha0 ha1 hh = log 3 := by
  unfold h0
  rw [hrate_of_inj, Hp_usys ha0 ha1 hh]
  intro n w w' heq
  rw [emapS_usys ha0 ha1 hh, emapS_usys ha0 ha1 hh, Prod.mk.injEq] at heq
  obtain ⟨hsl, hV⟩ := heq
  set u := bflat (List.ofFn w)
  set v := bflat (List.ofFn w')
  have hl : u.length = v.length := by
    simp only [u, v, length_bflat, List.length_ofFn]
  suffices huv : u = v from bflat_injective huv
  rcases hcase with h2 | ⟨h12, hni⟩
  · -- strictly increasing function
    have hI : (1/2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    have hf : fn a (H u (1/2)) = fn a (H v (1/2)) := by
      rw [fn_word ha0 ha1 _ hI, fn_word ha0 ha1 _ hI, V_affine, V_affine a v, hsl, hV]
    have hH := (fn_strictMono ha0 h2).injOn (H_mem u hI) (H_mem v hI) hf
    rw [H_eq, H_eq, hl] at hH
    have hm := mesh_pos v.length
    have : (idx u : ℝ) = idx v := by
      have := mul_right_cancel₀ hm.ne' hH; linarith
    exact idx_inj hl (by exact_mod_cast this)
  · by_contra hne
    exact hni (overlap_integral h12 ha1 hne hl hsl hV)

end
end Okamoto
