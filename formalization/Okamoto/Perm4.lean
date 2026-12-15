import Okamoto.Perm3
/-!
# Theorem 21, the uniform coding law: the uniform measure on codes

`unifC` is the law of independent uniform ternary digits.  Its time law is normalized length,
so the natural measures are its images, and every level-wise digit permutation preserves it.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory Info Info.AffSys
open scoped ENNReal NNReal Topology

/-- The digit of a one-letter block. -/
def dec (b : BAlph dunifP) : Digit := b.1 0

/-- Digit codes from one-letter blocks. -/
def decode (ω : ℕ → BAlph dunifP) : Code := fun j => dec (ω j)

lemma measurable_dec : Measurable dec := measurable_of_countable _

lemma measurable_decode : Measurable decode :=
  measurable_pi_lambda _ fun j => measurable_dec.comp (measurable_pi_apply j)

/-- The uniform law on digits. -/
def uD : Measure Digit := hunif.letterM.map dec

/-- The law of independent uniform digits. -/
def unifC : Measure Code := hunif.seqM.map decode

instance : IsProbabilityMeasure uD := Measure.isProbabilityMeasure_map measurable_dec.aemeasurable

instance : IsProbabilityMeasure unifC :=
  Measure.isProbabilityMeasure_map measurable_decode.aemeasurable

lemma unifC_eq : unifC = Measure.infinitePi fun _ : ℕ => uD := by
  unfold unifC uD seqM decode
  exact Measure.infinitePi_map_pi (fun _ => hunif.letterM) (fun _ => measurable_dec)

lemma uD_singleton (d : Digit) : uD {d} = ENNReal.ofReal (1/3) := by
  set bd : BAlph dunifP := ⟨fun _ => d, mem_bsupp_dunif _⟩
  have e : dec ⁻¹' {d} = {bd} := by
    ext b; simp only [mem_preimage, mem_singleton_iff, dec]
    constructor
    · intro h; apply Subtype.ext; funext i; rw [Subsingleton.elim i 0]; exact h
    · rintro rfl; rfl
  rw [uD, Measure.map_apply measurable_dec (measurableSet_singleton d), e,
    letterM_singleton]
  rfl

lemma uD_perm (e : Equiv.Perm Digit) : uD.map e = uD := by
  refine Measure.ext_of_singleton fun d => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d),
    show (e : Digit → Digit) ⁻¹' {d} = {e.symm d} by ext x; simp [Equiv.eq_symm_apply],
    uD_singleton, uD_singleton]

lemma measurable_pact (pm : ℕ → Equiv.Perm Digit) : Measurable (pact pm) :=
  measurable_pi_lambda _ fun j => (measurable_of_countable _).comp (measurable_pi_apply j)

/-- **Digit permutations preserve the uniform law.** -/
theorem unifC_pact (pm : ℕ → Equiv.Perm Digit) : unifC.map (pact pm) = unifC := by
  rw [unifC_eq]
  unfold pact
  rw [Measure.infinitePi_map_pi (fun _ => uD) (fun j => measurable_of_countable (pm j))]
  simp_rw [uD_perm]

lemma measurePreserving_pact (pm : ℕ → Equiv.Perm Digit) :
    MeasurePreserving (pact pm) unifC unifC :=
  ⟨measurable_pact pm, unifC_pact pm⟩

lemma bflat_pre (ω : ℕ → BAlph dunifP) (n : ℕ) : bflat (pre ω n) = cpre (decode ω) n := by
  induction n with
  | zero => simp [bflat, pre, cpre]
  | succ n ih =>
    have h1 : pre ω (n+1) = pre ω n ++ [ω n] := by
      simp only [pre, List.ofFn_succ', List.concat_eq_append]; rfl
    rw [h1, cpre_succ, ← ih]
    simp only [bflat, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    simp [decode, dec, List.ofFn_succ]

lemma tendsto_H_tv (ω : Code) : Tendsto (fun n => H (cpre ω n) 0) atTop (𝓝 (tv ω)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    mesh_tendsto)
  rw [tv_pre ω n, H_eq, H_eq, cpre_length, Real.dist_eq]
  have hm := tv_mem (cshift ω n)
  rw [show (↑(idx (cpre ω n)) + 0) * mesh n - (↑(idx (cpre ω n)) + tv (cshift ω n)) * mesh n =
    -(tv (cshift ω n) * mesh n) by ring, abs_neg, abs_of_nonneg (mul_nonneg hm.1 (mesh_pos n).le)]
  exact mul_le_of_le_one_left (mesh_pos n).le hm.2

lemma tcode_decode (ω : ℕ → BAlph dunifP) : tcode ω = tv (decode ω) := by
  unfold tcode
  simp_rw [bflat_pre]
  exact (tendsto_H_tv (decode ω)).limUnder_eq

/-- The time law of uniform digits is normalized length. -/
theorem unifC_tv : unifC.map tv = volume.restrict (Icc (0:ℝ) 1) := by
  rw [unifC, Measure.map_map continuous_tv.measurable measurable_decode, ← lebesgue_eq]
  congr 1
  funext ω; exact (tcode_decode ω).symm

variable {a : ℝ}

lemma dGmeas_unifC (ha0 : 0 < a) (ha1 : a < 1) :
    dGmeas a = unifC.map fun ω => (tv ω, fn a (tv ω)) := by
  rw [dGmeas_eq_restr, restrG_eq measurableSet_Icc subset_rfl, ← unifC_tv,
    Measure.map_map (continuous_gcl ha0 ha1).measurable continuous_tv.measurable]
  congr 1; funext ω; exact gcl_eq (tv_mem ω)

lemma dVmeas_unifC (ha0 : 0 < a) (ha1 : a < 1) :
    dVmeas a = unifC.map fun ω => fn a (tv ω) := by
  rw [dVmeas_eq_restr, restrV_eq measurableSet_Icc subset_rfl, ← unifC_tv,
    Measure.map_map (continuous_vcl ha0 ha1).measurable continuous_tv.measurable]
  congr 1; funext ω; exact vcl_eq (tv_mem ω)

lemma measurable_fn_tv (ha0 : 0 < a) (ha1 : a < 1) : Measurable fun ω : Code => fn a (tv ω) := by
  have : (fun ω : Code => fn a (tv ω)) = fun ω => vcl a (tv ω) :=
    funext fun ω => (vcl_eq (tv_mem ω)).symm
  rw [this]; exact ((continuous_vcl ha0 ha1).comp continuous_tv).measurable

/-- The uniform coding law of `K_σ`. -/
def Kmeas (a : ℝ) (pm : ℕ → Equiv.Perm Digit) : Measure Plane :=
  unifC.map fun ω => (tv ω, fn a (tv (pact pm ω)))

/-- **Theorem 21, heights.** The height law of the uniform coding law of `K_σ` is the natural
height law; in particular it is exact dimensional of dimension `d_V`. -/
theorem Kmeas_heights (ha0 : 0 < a) (ha1 : a < 1) (pm : ℕ → Equiv.Perm Digit) :
    (Kmeas a pm).map Prod.snd = dVmeas a := by
  have hm : Measurable fun ω : Code => (tv ω, fn a (tv (pact pm ω))) :=
    continuous_tv.measurable.prodMk ((measurable_fn_tv ha0 ha1).comp (measurable_pact pm))
  rw [Kmeas, Measure.map_map measurable_snd hm, dVmeas_unifC ha0 ha1]
  have : (Prod.snd ∘ fun ω : Code => (tv ω, fn a (tv (pact pm ω)))) =
      (fun ω => fn a (tv ω)) ∘ pact pm := rfl
  rw [this, ← Measure.map_map (measurable_fn_tv ha0 ha1) (measurable_pact pm), unifC_pact]

end
end Okamoto
