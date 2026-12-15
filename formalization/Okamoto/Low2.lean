import Okamoto.Low1
/-!
# Theorem 10, lower certificate: coupling of finite depth with the coded output

The joint masses of the first letter and a label of the finite-depth output are compared with
those of the coded output.  Both are read off the sequence space, the finite depth through the
law of the first window and the limit through the coding map.  They can differ only where the
two labels differ, which by hypothesis happens only near a finite set of points.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal

/-- Two sets whose differences lie in a third set have close measures. -/
lemma abs_real_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {A B C : Set α} (h1 : A \ B ⊆ C) (h2 : B \ A ⊆ C) : |μ.real A - μ.real B| ≤ μ.real C := by
  have hA : μ.real A ≤ μ.real B + μ.real C :=
    (measureReal_mono fun x hx => by
      by_cases hB : x ∈ B
      · exact Or.inl hB
      · exact Or.inr (h1 ⟨hx, hB⟩)).trans (measureReal_union_le B C)
  have hB : μ.real B ≤ μ.real A + μ.real C :=
    (measureReal_mono fun x hx => by
      by_cases hA : x ∈ A
      · exact Or.inl hA
      · exact Or.inr (h2 ⟨hx, hA⟩)).trans (measureReal_union_le A C)
  rw [abs_sub_le_iff]
  constructor <;> linarith

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The probability of a set of words of length `m`, read off the sequence space. -/
lemma sum_iidP_eq (m : ℕ) (Q : (Fin m → ι) → Prop) [DecidablePred Q] :
    ∑ w ∈ Finset.univ.filter Q, iidP S.p m w = S.seqM.real (win m 0 ⁻¹' {w | Q w}) := by
  have hA : MeasurableSet {w | Q w} := (Set.toFinite _).measurableSet
  rw [Measure.real, ← Measure.map_apply (measurable_win m 0) hA, map_win]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]
  rw [ENNReal.toReal_sum fun v _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
    rw [Set.indicator_apply]; split_ifs <;> simp), Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (iidP_nonneg S.p_nonneg m v), Set.indicator_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Joint masses of the first letter and a label of the remaining word. -/
lemma mass_first {κ : Type*} [DecidableEq κ] (m : ℕ) (Λ : ι → (Fin m → ι) → κ) (i : ι) (n : κ) :
    mass (prodW S.p (iidP S.p m)) (pr (fun q => q.1) fun q => Λ q.1 q.2) (i, n) =
      S.p i * ∑ w ∈ Finset.univ.filter fun w => Λ i w = n, iidP S.p m w := by
  classical
  rw [mass, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.mul_sum]
  simp only [pr, prodW, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun w _ => by simp [hj])
    (by simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [true_and]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma ofFn_win (m : ℕ) (ω : ℕ → ι) : List.ofFn (win m 0 ω) = pre ω m := by
  rw [pre]; congr 1; funext k; simp [win]

/-- **Coupling of the joint masses.** -/
theorem mass_close {κ : Type*} [DecidableEq κ] (m : ℕ) (la lb : ι → ℝ → κ)
    (hlb : ∀ i n, MeasurableSet {y | lb i y = n}) (Bs : Finset ℝ) (R : ℝ)
    (hcl : ∀ i y z, z ∈ Icc (0:ℝ) 1 → |y - z| ≤ S.rmax ^ m → la i y ≠ lb i z →
      ∃ e ∈ Bs, |z - e| ≤ R)
    (i : ι) (n : κ) :
    |mass (prodW S.p (iidP S.p m))
        (pr (fun q => q.1) fun q => la q.1 (S.u q.1 + S.l q.1 * S.Tvar m q.2)) (i, n) -
      S.p i * S.nu.real {x | lb i (S.u i + S.l i * x) = n}| ≤
      S.p i * ∑ e ∈ Bs, S.nu.real {x | |S.u i + S.l i * x - e| ≤ R} := by
  classical
  have haff : Measurable fun x : ℝ => S.u i + S.l i * x := by fun_prop
  rw [S.mass_first m (fun j w => la j (S.u j + S.l j * S.Tvar m w)) i n,
    S.sum_iidP_eq m (fun w => la i (S.u i + S.l i * S.Tvar m w) = n), ← mul_sub, abs_mul,
    abs_of_pos (S.p_pos i)]
  refine mul_le_mul_of_nonneg_left ?_ (S.p_nonneg i)
  have hB : MeasurableSet {x | lb i (S.u i + S.l i * x) = n} := haff (hlb i n)
  have hball : ∀ e : ℝ, MeasurableSet {x | |S.u i + S.l i * x - e| ≤ R} := fun e =>
    measurableSet_le (by fun_prop) measurable_const
  have hnu : ∀ {E : Set ℝ}, MeasurableSet E → S.nu.real E = S.seqM.real (S.Tout ⁻¹' E) :=
    fun hE => by rw [Measure.real, Measure.real, S.nu_apply hE]
  rw [hnu hB]
  refine (abs_real_sub_le S.seqM (C := ⋃ e ∈ Bs, S.Tout ⁻¹' {x | |S.u i + S.l i * x - e| ≤ R})
    ?_ ?_).trans ?_
  rotate_left 2
  · refine (measureReal_biUnion_finset_le Bs _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun e _ => (hnu (hball e)).symm
  all_goals
    rintro ω ⟨h1, h2⟩
    simp only [mem_preimage, mem_ofPred_eq] at h1 h2
    have hd : |S.u i + S.l i * S.Tvar m (win m 0 ω) - (S.u i + S.l i * S.Tout ω)| ≤ S.rmax ^ m := by
      rw [show S.u i + S.l i * S.Tvar m (win m 0 ω) - (S.u i + S.l i * S.Tout ω) =
        S.l i * (S.Tvar m (win m 0 ω) - S.Tout ω) by ring, abs_mul, abs_sub_comm, Tvar,
        ofFn_win]
      calc |S.l i| * |S.Tout ω - S.trn (pre ω m)| ≤ 1 * S.rmax ^ m :=
            mul_le_mul (S.l_lt i).le (S.dist_Tout ω m) (abs_nonneg _) zero_le_one
        _ = S.rmax ^ m := one_mul _
    simp only [mem_iUnion, mem_preimage, mem_ofPred_eq, exists_prop]
  · exact hcl i _ _ (S.maps i _ (S.Tout_mem ω)) hd (by rw [h1]; exact fun h => h2 h.symm)
  · exact hcl i _ _ (S.maps i _ (S.Tout_mem ω)) hd (by rw [h1]; exact fun h => h2 h)

/-- The coded output has uniformly small mass near any point, at every letter. -/
theorem nu_affine_small (hna : ∀ x, S.nu {x} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R0 > 0, ∀ R ≤ R0, ∀ i e, S.nu.real {x | |S.u i + S.l i * x - e| ≤ R} ≤ ε := by
  obtain ⟨δ, hδ, hball⟩ := ball_unif isCompact_Icc S.nu_compl_Icc hna hε
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ (fun i => |S.l i|)
    Finset.univ_nonempty
  have hc0 : 0 < |S.l i0| := abs_pos.mpr (S.l_ne i0)
  refine ⟨δ * |S.l i0|, mul_pos hδ hc0, fun R hR i e => ?_⟩
  have hli : 0 < |S.l i| := abs_pos.mpr (S.l_ne i)
  refine (measureReal_mono fun x hx => ?_).trans (hball ((e - S.u i) / S.l i))
  rw [mem_ofPred_eq] at hx
  rw [mem_closedBall, Real.dist_eq]
  have he : x - (e - S.u i) / S.l i = (S.u i + S.l i * x - e) / S.l i := by
    field_simp [S.l_ne i]; ring
  rw [he, abs_div, div_le_iff₀ hli]
  calc |S.u i + S.l i * x - e| ≤ δ * |S.l i0| := hx.trans hR
    _ ≤ δ * |S.l i| := mul_le_mul_of_nonneg_left (hi0 i (Finset.mem_univ _)) hδ.le

end AffSys
end
end Okamoto.Info
