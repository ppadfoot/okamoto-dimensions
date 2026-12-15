import Okamoto.Low1
/-!
# Corollary 15: conditional entropy of mixtures

For a nonnegative column `a`, `φ(a) = Σ_i η(a_i) - η(Σ_i a_i)` is the unnormalized entropy of
`a/Σa`.  It is homogeneous of degree one and, by concavity of `η`, superadditive.  Hence if the
joint masses `M(i,n)` are a sum over hidden states `z` of nonnegative masses `W_z(i,n)`, the
conditional entropy of the first coordinate given the second is at least the sum of the
`φ(W_z(·,n))`.  When `W_z(i,n) = R_z(n) T(i,z)` with `Σ_n R_z(n) = 1` this is the conditional
entropy given the hidden state.
-/
namespace Okamoto.Info
noncomputable section
open Real Finset

variable {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [Fintype ζ]

/-- The unnormalized entropy of a column. -/
def φc (a : ι → ℝ) : ℝ := (∑ i, negMulLog (a i)) - negMulLog (∑ i, a i)

omit [Fintype κ] in
lemma Φc_eq_sum [Fintype κ] (t : ι → κ → ℝ) : Φc t = ∑ n, φc (fun i => t i n) := rfl

/-- Homogeneity. -/
lemma φc_smul (c : ℝ) (a : ι → ℝ) : φc (fun i => c * a i) = c * φc a := by
  unfold φc
  simp only [negMulLog_mul, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma φc_zero : φc (fun _ : ι => (0:ℝ)) = 0 := by simp [φc]

lemma φc_norm {a : ι → ℝ} (hA : 0 < ∑ i, a i) :
    φc a = (∑ i, a i) * ∑ i, negMulLog (a i / ∑ j, a j) := by
  have h := φc_smul (∑ i, a i) (fun i => a i / ∑ j, a j)
  have e : (fun i => (∑ i, a i) * (a i / ∑ j, a j)) = a := funext fun i => by field_simp
  rw [e] at h
  rw [h]
  congr 1
  unfold φc
  rw [← Finset.sum_div, div_self hA.ne', negMulLog_one, sub_zero]

lemma eq_zero_of_sum {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hA : ∑ i, a i = 0) : a = fun _ => 0 :=
  funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).mp hA i (Finset.mem_univ i)

/-- **Superadditivity.** -/
lemma φc_add {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    φc a + φc b ≤ φc (fun i => a i + b i) := by
  have hA0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hB0 : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
  rcases hA0.eq_or_lt with hA | hA
  · rw [eq_zero_of_sum ha hA.symm, φc_zero, zero_add]; simp
  rcases hB0.eq_or_lt with hB | hB
  · rw [eq_zero_of_sum hb hB.symm, φc_zero, add_zero]; simp
  have hAB : ∑ i, (a i + b i) = (∑ i, a i) + ∑ i, b i := Finset.sum_add_distrib
  rw [φc_norm hA, φc_norm hB, φc_norm (by rw [hAB]; linarith), hAB]
  set A := ∑ i, a i with hAd
  set B := ∑ i, b i with hBd
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw : A / (A + B) + B / (A + B) = 1 := by field_simp
  have hc := concaveOn_negMulLog.2 (Set.mem_Ici.mpr (div_nonneg (ha i) hA.le))
    (Set.mem_Ici.mpr (div_nonneg (hb i) hB.le)) (div_nonneg hA.le (by linarith))
    (div_nonneg hB.le (by linarith)) hw
  have e : (A / (A + B)) • (a i / A) + (B / (A + B)) • (b i / B) = (a i + b i) / (A + B) := by
    simp only [smul_eq_mul]; field_simp
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  have hpos : (0:ℝ) < A + B := by linarith
  have := mul_le_mul_of_nonneg_left hc hpos.le
  have e2 : (A + B) * (A / (A + B) * negMulLog (a i / A) + B / (A + B) * negMulLog (b i / B)) =
      A * negMulLog (a i / A) + B * negMulLog (b i / B) := by field_simp
  linarith

omit [Fintype ζ] in
lemma φc_sum (s : Finset ζ) (W : ζ → ι → ℝ) (hW : ∀ z i, 0 ≤ W z i) :
    ∑ z ∈ s, φc (W z) ≤ φc (fun i => ∑ z ∈ s, W z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [φc_zero]
  | insert z s hz ih =>
    rw [Finset.sum_insert hz]
    have e : (fun i => ∑ y ∈ insert z s, W y i) = fun i => W z i + ∑ y ∈ s, W y i := by
      funext i; rw [Finset.sum_insert hz]
    rw [e]
    calc φc (W z) + ∑ y ∈ s, φc (W y) ≤ φc (W z) + φc (fun i => ∑ y ∈ s, W y i) := by
          linarith
      _ ≤ _ := φc_add (hW z) fun i => Finset.sum_nonneg fun y _ => hW y i

/-- **Conditioning on hidden states.** -/
theorem Φc_mix (W : ζ → ι → κ → ℝ) (hW : ∀ z i n, 0 ≤ W z i n) :
    ∑ z, ∑ n, φc (fun i => W z i n) ≤ Φc (fun i n => ∑ z, W z i n) := by
  rw [Φc_eq_sum, Finset.sum_comm]
  exact Finset.sum_le_sum fun n _ => φc_sum Finset.univ (fun z i => W z i n) fun z i => hW z i n

omit [Fintype ζ] in
/-- Product form. -/
lemma sum_φc_prod (R : κ → ℝ) (T : ι → ℝ) (hR : ∑ n, R n = 1) :
    ∑ n, φc (fun i => R n * T i) = φc T := by
  simp only [φc_smul, ← Finset.sum_mul, hR, one_mul]

end
end Okamoto.Info
