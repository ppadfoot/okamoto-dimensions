import Okamoto.RateMain
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
/-!
# Coded outputs of an affine system under independent letters

For an affine system `S` with probabilities, the letters `ω 0, ω 1, …` are
independent with law `p`.  The output `Tout ω = lim_n G_{ω₀…ω_{n-1}}(0)` lies in
`[0,1]`, and its law is the stationary measure `ν`.  We record the recursion of
the output, the invariance of the product measure under shifts, and the product
formula for a cylinder followed by an arbitrary tail event.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Law of one letter. -/
def letterM : Measure ι := ∑ i, ENNReal.ofReal (S.p i) • Measure.dirac i

lemma letterM_apply (A : Set ι) : S.letterM A = ∑ i, ENNReal.ofReal (S.p i) * A.indicator 1 i := by
  simp [letterM, Measure.dirac_apply' _ (A.toFinite.measurableSet)]

lemma letterM_singleton (i : ι) : S.letterM {i} = ENNReal.ofReal (S.p i) := by
  rw [letterM_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

instance : IsProbabilityMeasure S.letterM := by
  constructor
  rw [letterM_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => S.p_nonneg i, S.p_sum, ENNReal.ofReal_one]

/-- Law of the letter sequence. -/
def seqM : Measure (ℕ → ι) := Measure.infinitePi fun _ => S.letterM

instance : IsProbabilityMeasure S.seqM := by unfold seqM; infer_instance

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The first `n` letters. -/
def pre (ω : ℕ → ι) (n : ℕ) : List ι := List.ofFn fun k : Fin n => ω k

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Shift of a sequence. -/
def sh (j : ℕ) (ω : ℕ → ι) : ℕ → ι := fun k => ω (j + k)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma pre_add (ω : ℕ → ι) (n m : ℕ) : pre ω (n + m) = pre ω n ++ pre (sh n ω) m := by
  simp only [pre, sh, List.ofFn_add]
  congr 1

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma length_pre (ω : ℕ → ι) (n : ℕ) : (pre ω n).length = n := by simp [pre]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma sh_sh (j k : ℕ) (ω : ℕ → ι) : sh j (sh k ω) = sh (k + j) ω := by
  ext i; simp [sh, add_assoc]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSingletonClass ι] in
lemma measurable_sh (j : ℕ) : Measurable (sh (ι := ι) j) :=
  measurable_pi_lambda _ fun k => measurable_pi_apply (j + k)

/-- The product measure is invariant under shifts. -/
theorem seqM_sh (j : ℕ) : S.seqM.map (sh j) = S.seqM :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => S.letterM) (f := (j + ·))
    (add_right_injective j)

lemma seqM_sh_preimage (j : ℕ) {A : Set (ℕ → ι)} (hA : MeasurableSet A) :
    S.seqM (sh j ⁻¹' A) = S.seqM A := by
  rw [← Measure.map_apply (measurable_sh j) hA, S.seqM_sh]

/-! ### The output -/

lemma trn_pre_add (ω : ℕ → ι) (n m : ℕ) :
    S.trn (pre ω (n + m)) = S.trn (pre ω n) + S.slp (pre ω n) * S.trn (pre (sh n ω) m) := by
  rw [pre_add, trn_append]

lemma abs_slp_pre (ω : ℕ → ι) (n : ℕ) : |S.slp (pre ω n)| ≤ S.rmax ^ n := by
  simpa [length_pre] using S.abs_slp_le (pre ω n)

lemma dist_trn_pre (ω : ℕ → ι) (n m : ℕ) :
    dist (S.trn (pre ω n)) (S.trn (pre ω (n + m))) ≤ S.rmax ^ n := by
  rw [trn_pre_add, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul]
  have h1 := S.abs_slp_pre ω n
  have h2 := S.trn_mem (pre (sh n ω) m)
  calc |S.slp (pre ω n)| * |S.trn (pre (sh n ω) m)| ≤ S.rmax ^ n * 1 :=
        mul_le_mul h1 (by rw [abs_of_nonneg h2.1]; exact h2.2) (abs_nonneg _)
          (pow_nonneg S.rmax_nonneg n)
    _ = S.rmax ^ n := mul_one _

lemma cauchy_trn_pre (ω : ℕ → ι) : CauchySeq fun n => S.trn (pre ω n) :=
  cauchySeq_of_le_geometric S.rmax 1 S.rmax_lt_one fun n => by
    simpa using S.dist_trn_pre ω n 1

/-- The coded output. -/
def Tout (ω : ℕ → ι) : ℝ := limUnder atTop fun n => S.trn (pre ω n)

lemma tendsto_Tout (ω : ℕ → ι) : Tendsto (fun n => S.trn (pre ω n)) atTop (𝓝 (S.Tout ω)) :=
  (S.cauchy_trn_pre ω).tendsto_limUnder

lemma Tout_mem (ω : ℕ → ι) : S.Tout ω ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (S.tendsto_Tout ω) (Eventually.of_forall fun n => S.trn_mem _)

/-- Recursion of the output. -/
theorem Tout_eq (ω : ℕ → ι) (n : ℕ) :
    S.Tout ω = S.trn (pre ω n) + S.slp (pre ω n) * S.Tout (sh n ω) := by
  have h1 : Tendsto (fun m => S.trn (pre ω (n + m))) atTop (𝓝 (S.Tout ω)) :=
    (S.tendsto_Tout ω).comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
      fun b => ⟨b, by omega⟩)
  have h2 : Tendsto (fun m => S.trn (pre ω (n + m))) atTop
      (𝓝 (S.trn (pre ω n) + S.slp (pre ω n) * S.Tout (sh n ω))) := by
    simp_rw [trn_pre_add]
    exact ((S.tendsto_Tout (sh n ω)).const_mul _).const_add _
  exact tendsto_nhds_unique h1 h2

lemma dist_Tout (ω : ℕ → ι) (n : ℕ) : |S.Tout ω - S.trn (pre ω n)| ≤ S.rmax ^ n := by
  rw [S.Tout_eq ω n, add_sub_cancel_left, abs_mul]
  have h := S.Tout_mem (sh n ω)
  calc |S.slp (pre ω n)| * |S.Tout (sh n ω)| ≤ S.rmax ^ n * 1 :=
        mul_le_mul (S.abs_slp_pre ω n) (by rw [abs_of_nonneg h.1]; exact h.2) (abs_nonneg _)
          (pow_nonneg S.rmax_nonneg n)
    _ = _ := mul_one _

omit [DecidableEq ι] [Nonempty ι] in
lemma measurable_pre_fun {β : Type*} (n : ℕ) (F : List ι → β) [MeasurableSpace β] :
    Measurable fun ω : ℕ → ι => F (pre ω n) := by
  have hm : Measurable fun ω : ℕ → ι => (fun k : Fin n => ω k) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hF : Measurable fun v : Fin n → ι => F (List.ofFn v) := measurable_of_finite _
  exact hF.comp hm

lemma measurable_Tout : Measurable S.Tout :=
  measurable_of_tendsto_metrizable (fun n => measurable_pre_fun n S.trn)
    (tendsto_pi_nhds.mpr S.tendsto_Tout)

/-- The stationary measure. -/
def nu : Measure ℝ := S.seqM.map S.Tout

instance : IsProbabilityMeasure S.nu :=
  Measure.isProbabilityMeasure_map S.measurable_Tout.aemeasurable

lemma nu_apply {A : Set ℝ} (hA : MeasurableSet A) : S.nu A = S.seqM (S.Tout ⁻¹' A) :=
  Measure.map_apply S.measurable_Tout hA

/-- The tail output has the stationary law. -/
lemma seqM_Tout_sh (j : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    S.seqM {ω | S.Tout (sh j ω) ∈ A} = S.nu A := by
  rw [S.nu_apply hA]
  exact S.seqM_sh_preimage j (S.measurable_Tout hA)

/-! ### Cylinders followed by tail events -/

omit [DecidableEq ι] [Nonempty ι] in
lemma measurableSet_cyl (m : ℕ) (c : Fin m → ι) :
    MeasurableSet {ω : ℕ → ι | ∀ k : Fin m, ω k = c k} := by
  have : {ω : ℕ → ι | ∀ k : Fin m, ω k = c k} = ⋂ k : Fin m, (fun ω : ℕ → ι => ω k) ⁻¹' {c k} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun k => measurable_pi_apply _ (measurableSet_singleton _)

/-- Product formula for a cylinder followed by a tail event. -/
theorem cyl_prod (m : ℕ) (c : Fin m → ι) {A : Set (ℕ → ι)} (hA : MeasurableSet A) :
    S.seqM {ω | (∀ k : Fin m, ω k = c k) ∧ sh m ω ∈ A} =
      (∏ k, ENNReal.ofReal (S.p (c k))) * S.seqM A := by
  classical
  set C := {ω : ℕ → ι | ∀ k : Fin m, ω k = c k}
  set w : ℝ≥0∞ := ∏ k, ENNReal.ofReal (S.p (c k))
  have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
    (ENNReal.ofReal_pos.mpr (S.p_pos _)).ne'
  have hwt : w ≠ ⊤ := ENNReal.prod_ne_top fun k _ => ENNReal.ofReal_ne_top
  -- the conditional tail measure is the product measure
  set μ' : Measure (ℕ → ι) := w⁻¹ • (S.seqM.restrict C).map (sh m)
  have key : μ' = S.seqM := by
    refine Measure.eq_infinitePi (μ := fun _ => S.letterM) fun s t ht => ?_
    set s' : Finset ℕ := Finset.range m ∪ s.image (m + ·)
    set t' : ℕ → Set ι := fun k => if h : k < m then {c ⟨k, h⟩} else t (k - m)
    have hset : C ∩ sh m ⁻¹' Set.pi (↑s) t = Set.pi (↑s') t' := by
      ext ω
      simp only [C, s', t', mem_inter_iff, mem_setOf_eq, mem_preimage, Set.mem_pi,
        Finset.coe_union, Finset.coe_range, Finset.coe_image, mem_union, mem_Iio, mem_image,
        Finset.mem_coe, sh]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases hk with hk | ⟨i, hi, rfl⟩
        · rw [dif_pos hk]; exact h1 ⟨k, hk⟩
        · rw [dif_neg (by omega), show m + i - m = i by omega]; exact h2 i hi
      · intro h
        refine ⟨fun k => ?_, fun i hi => ?_⟩
        · have := h k (Or.inl k.2)
          rw [dif_pos k.2] at this; exact this
        · have := h (m + i) (Or.inr ⟨i, hi, rfl⟩)
          rw [dif_neg (by omega), show m + i - m = i by omega] at this; exact this
    have hmt : ∀ k ∈ s', MeasurableSet (t' k) := fun k _ => by
      simp only [t']; split_ifs
      · exact measurableSet_singleton _
      · exact ht _
    have hdisj : Disjoint (Finset.range m) (s.image (m + ·)) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk'
      simp at hk
    have hpi : S.seqM (Set.pi (↑s') t') = w * ∏ i ∈ s, S.letterM (t i) := by
      rw [seqM, Measure.infinitePi_pi (fun _ => S.letterM) hmt, Finset.prod_union hdisj,
        Finset.prod_image (fun i _ j _ h => by simpa using h)]
      congr 1
      · rw [Finset.prod_range (fun k => S.letterM (t' k))]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [t', dif_pos k.2, Fin.eta]
        exact S.letterM_singleton _
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp only [t', dif_neg (show ¬ m + i < m by omega), show m + i - m = i by omega]
    rw [Measure.smul_apply, Measure.map_apply (measurable_sh m) (MeasurableSet.pi
      (Finset.countable_toSet s) fun i _ => ht i), Measure.restrict_apply
      ((measurable_sh m) (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i)),
      inter_comm, hset, hpi, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hw0 hwt, one_mul]
  have hcyl : {ω | (∀ k : Fin m, ω k = c k) ∧ sh m ω ∈ A} = C ∩ sh m ⁻¹' A := by
    ext ω; simp [C]
  rw [hcyl, show S.seqM A = μ' A by rw [key], Measure.smul_apply,
    Measure.map_apply (measurable_sh m) hA,
    Measure.restrict_apply ((measurable_sh m) hA), inter_comm, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hw0 hwt, one_mul]

end AffSys
end
end Okamoto.Info
