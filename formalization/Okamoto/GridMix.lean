import Okamoto.GridInfo

/-! # Mixtures: conditional laws and concavity (Section 3)

`condP P C c` is the conditional law given the label `C = c`. The entropy of a
mixture exceeds the average entropy of its components by the mutual
information with the label, and the same holds for the averaged grid entropy
with `Jinfo`. Consequently `𝓗_s - 𝓗_{Ms}` is concave in the law. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral

variable {Ω α γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq γ]

/-- The conditional law given `C = c`. -/
def condP (P : Ω → ℝ) (C : Ω → γ) (c : γ) (ω : Ω) : ℝ :=
  if C ω = c then P ω / mass P C c else 0

variable {P : Ω → ℝ} {C : Ω → γ}

lemma condP_nonneg (hP : ∀ ω, 0 ≤ P ω) (c : γ) (ω : Ω) : 0 ≤ condP P C c ω := by
  unfold condP; split_ifs
  · exact div_nonneg (hP ω) (mass_nonneg hP c)
  · exact le_rfl

lemma condP_sum (c : γ) (hc : mass P C c ≠ 0) : ∑ ω, condP P C c ω = 1 := by
  simp only [condP]
  rw [← sum_filter, ← sum_div]
  exact div_self hc

lemma mass_mul_condP (hP : ∀ ω, 0 ≤ P ω) (c : γ) (ω : Ω) :
    mass P C c * condP P C c ω = if C ω = c then P ω else 0 := by
  unfold condP
  split_ifs with h
  · rcases (mass_nonneg (X := C) hP c).lt_or_eq with hm | hm
    · field_simp
    · have : P ω ≤ mass P C c := by rw [← h]; exact le_mass hP ω
      have h0 : P ω = 0 := le_antisymm (hm ▸ this) (hP ω)
      rw [← hm, h0]; simp
  · simp

lemma mass_condP (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (c : γ) (x : α) :
    mass P C c * mass (condP P C c) X x = mass P (pr C X) (c, x) := by
  have h : ∀ ω, mass P C c * condP P C c ω = if C ω = c then P ω else 0 := mass_mul_condP hP c
  calc mass P C c * mass (condP P C c) X x
      = ∑ ω ∈ univ.filter (fun ω => X ω = x), mass P C c * condP P C c ω := by
        rw [show mass (condP P C c) X x = ∑ ω ∈ univ.filter (fun ω => X ω = x), condP P C c ω
          from rfl, mul_sum]
    _ = ∑ ω ∈ univ.filter (fun ω => X ω = x), (if C ω = c then P ω else 0) :=
        sum_congr rfl fun ω _ => h ω
    _ = mass P (pr C X) (c, x) := by
        rw [mass, sum_filter, sum_filter]
        refine sum_congr rfl fun ω _ => ?_
        simp only [pr, Prod.mk.injEq]
        by_cases h1 : X ω = x <;> by_cases h2 : C ω = c <;> simp [h1, h2]

/-- The average entropy of the components is the conditional entropy. -/
theorem sum_mass_ent_condP (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) :
    ∑ c ∈ univ.image C, mass P C c * ent (condP P C c) X = ent P (pr C X) - ent P C := by
  rw [ent_eq P (pr C X), ent_eq P C, ← sum_sub_distrib]
  have hrhs : ∀ ω, P ω * -log (mass P (pr C X) (pr C X ω)) - P ω * -log (mass P C (C ω)) =
      ∑ c ∈ univ.image C, (if C ω = c then P ω else 0) *
        -log (mass P (pr C X) (c, X ω) / mass P C c) := by
    intro ω
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (mem_image_of_mem C (mem_univ ω))]
    rcases (hP ω).lt_or_eq with h | h
    · have hm1 : 0 < mass P (pr C X) (C ω, X ω) := mass_pos (X := pr C X) hP h
      simp only [pr] at hm1 ⊢
      rw [log_div hm1.ne' (mass_pos hP h).ne']; ring
    · rw [← h]; simp
  simp_rw [hrhs]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [ent_eq, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_assoc, mass_mul_condP hP]
  by_cases hω : C ω = c
  · simp only [hω, if_true]
    rcases (mass_nonneg (X := C) hP c).lt_or_eq with hm | hm
    · rw [← mass_condP hP X c (X ω), mul_div_cancel_left₀ _ hm.ne']
    · have : P ω ≤ mass P C c := by rw [← hω]; exact le_mass hP ω
      rw [le_antisymm (hm ▸ this) (hP ω)]; simp
  · simp [hω]

/-- Entropy of a mixture: `H(X) = Σ_c P(C=c) H(X | C=c) + I(C;X)`. -/
theorem ent_eq_mix (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) :
    ent P X = ∑ c ∈ univ.image C, mass P C c * ent (condP P C c) X + minfo P C X := by
  rw [sum_mass_ent_condP hP X]; unfold minfo; ring

/-- Averaged grid entropy of a mixture. -/
theorem avgEnt_eq_mix (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (U : Ω → ℝ) {s : ℝ}
    (hs : 0 < s) :
    avgEnt P U s = ∑ c ∈ univ.image C, mass P C c * avgEnt (condP P C c) U s + Jinfo P C U s := by
  have hpt : ∀ b, gridEnt P U s b = ∑ c ∈ univ.image C, mass P C c *
      gridEnt (condP P C c) U s b + minfo P C (lab U s b) := fun b => ent_eq_mix hP _
  have hcint : ∀ c ∈ univ.image C, IntervalIntegrable (fun b => mass P C c *
      gridEnt (condP P C c) U s b) volume 0 s := by
    intro c _
    refine IntervalIntegrable.const_mul ?_ _
    rcases (mass_nonneg (X := C) hP c).lt_or_eq with hm | hm
    · exact intervalIntegrable_gridEnt (condP_nonneg hP c) (condP_sum c hm.ne') s 0 s
    · have : condP P C c = fun _ => 0 := funext fun ω => by simp [condP, ← hm]
      rw [this]
      have : gridEnt (fun _ : Ω => (0:ℝ)) U s = fun _ => 0 := funext fun b => by
        rw [gridEnt, ent_eq]; simp
      rw [this]; exact intervalIntegrable_const
  have hsumfun : (fun b => ∑ c ∈ univ.image C, mass P C c * gridEnt (condP P C c) U s b) =
      ∑ c ∈ univ.image C, (fun b => mass P C c * gridEnt (condP P C c) U s b) := by
    funext b; simp only [Finset.sum_apply]
  have hsumint : IntervalIntegrable (fun b => ∑ c ∈ univ.image C, mass P C c *
      gridEnt (condP P C c) U s b) volume 0 s := by
    rw [hsumfun]; exact IntervalIntegrable.sum _ hcint
  rw [avgEnt, intervalIntegral.integral_congr (fun b _ => hpt b),
    integral_add hsumint (intervalIntegrable_minfo_lab hP h1 s 0 s),
    intervalIntegral.integral_finsetSum hcint, add_div, sum_div, Jinfo]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [intervalIntegral.integral_const_mul, avgEnt, mul_div_assoc]

/-- Concavity: `𝓖_{s,Ms}` of a mixture is at least the average over components. -/
theorem gap_concave (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (U : Ω → ℝ) {s : ℝ} (hs : 0 < s)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ c ∈ univ.image C, mass P C c *
        (avgEnt (condP P C c) U s - avgEnt (condP P C c) U (M * s)) ≤
      avgEnt P U s - avgEnt P U (M * s) := by
  have hMs : 0 < M * s := mul_pos (by exact_mod_cast hM) hs
  rw [avgEnt_eq_mix (C := C) hP h1 U hs, avgEnt_eq_mix (C := C) hP h1 U hMs]
  simp only [mul_sub, sum_sub_distrib]
  linarith [Jinfo_mul_le (C := C) (U := U) hP h1 hs hM]

end
end Okamoto.Info
