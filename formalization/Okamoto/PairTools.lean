import Okamoto.PairCost

/-! # Tools for the deterministic refinement (Section 3)

Five children of a cell around a centre, the binary entropy bound
`h₂(q) ≤ 3√q`, and independent copies: masses and conditional laws of
coordinatewise labels are products. -/

namespace Okamoto.Info
noncomputable section
open Real Finset

/-- Index of the child of a cell around the centre `z` at width `s`: cuts at
`z ± s/4` and `z ± 3s/4`. -/
def childIdx (z s x : ℝ) : Fin 5 :=
  if x < z - 3 * s / 4 then 0 else if x < z - s / 4 then 1 else if x < z + s / 4 then 2
  else if x < z + 3 * s / 4 then 3 else 4

lemma childIdx_central {z s x : ℝ} (hs : 0 ≤ s) (h : |x - z| < s / 4) : childIdx z s x = 2 := by
  rw [abs_lt] at h
  unfold childIdx
  rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]

lemma le_abs_of_childIdx_ne {z s x : ℝ} (hs : 0 ≤ s) (h : childIdx z s x ≠ 2) :
    s / 4 ≤ |x - z| := by
  by_contra h'; push Not at h'; exact h (childIdx_central hs h')

/-- Width of the children: two points of a cell of radius `< s` around `z` with the
same child index are at distance `< s/2`. -/
lemma childIdx_width {z s x y : ℝ} (hx : |x - z| < s) (hy : |y - z| < s)
    (h : childIdx z s x = childIdx z s y) : |x - y| < s / 2 := by
  rw [abs_lt] at hx hy ⊢
  unfold childIdx at h
  split_ifs at h <;> first | (constructor <;> linarith) | (exact absurd h (by decide))

/-- `h₂(q) ≤ 3 √q`. -/
lemma binEnt_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    negMulLog q + negMulLog (1 - q) ≤ 3 * sqrt q := by
  have hs0 : 0 ≤ sqrt q := sqrt_nonneg q
  have hs1 : sqrt q ≤ 1 := sqrt_le_one.mpr hq1
  have hsq : sqrt q ^ 2 = q := sq_sqrt hq0
  have hqs : q ≤ sqrt q := by nlinarith
  -- `-q log q = 2 √q (-√q log √q) ≤ 2 √q`
  have h1 : negMulLog q ≤ 2 * sqrt q := by
    rcases hs0.lt_or_eq with hp | hp
    · have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [log_inv] at hl
      have hlq : log q = 2 * log (sqrt q) := by
        have := congrArg log hsq; rw [log_pow] at this; push_cast at this; linarith
      have : negMulLog q = 2 * sqrt q * (-(sqrt q * log (sqrt q))) := by
        rw [negMulLog, hlq]; nth_rewrite 1 [← hsq]; ring
      rw [this]
      have : -(sqrt q * log (sqrt q)) ≤ 1 := by
        have e : sqrt q * (sqrt q)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
        nlinarith
      nlinarith
    · have : q = 0 := by rw [← hsq, ← hp]; ring
      rw [this]; simp
  have h2 : negMulLog (1 - q) ≤ q := by
    rcases (sub_nonneg.mpr hq1).lt_or_eq with hp | hp
    · have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [log_inv] at hl
      have e : (1 - q) * (1 - q)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
      rw [negMulLog]; nlinarith
    · rw [← hp]; simp; linarith
  linarith

/-- Entropy of a Boolean variable. -/
lemma ent_bool {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ} (hQ1 : ∑ ω, Q ω = 1) (F : Ω → Bool) :
    ent Q F = negMulLog (mass Q F true) + negMulLog (1 - mass Q F true) := by
  have hsub : univ.image F ⊆ univ := subset_univ _
  rw [ent_eq_sum_of_subset univ hsub, Fintype.sum_bool]
  have := sum_mass_of_subset (P := Q) (X := F) univ hsub
  rw [Fintype.sum_bool, hQ1] at this
  rw [show mass Q F false = 1 - mass Q F true by linarith]

section copies
variable {Ω γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq γ] {P : Ω → ℝ} {k : ℕ}

/-- Expectation of a product of coordinate functions under product weights. -/
lemma sum_prod_coord (Q f : Fin k → Ω → ℝ) :
    ∑ w : Fin k → Ω, (∏ i, Q i (w i)) * ∏ i, f i (w i) = ∏ i, ∑ ω, Q i ω * f i ω := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun w _ => by rw [← prod_mul_distrib]

lemma mass_iid_coord (L : Ω → γ) (c : Fin k → γ) :
    mass (iidP P k) (fun w i => L (w i)) c = ∏ i, mass P L (c i) := by
  rw [mass_eq_sum_ind]
  simp_rw [mass_eq_sum_ind P L]
  rw [← sum_prod_coord]
  refine sum_congr rfl fun w _ => ?_
  simp only [iidP]
  congr 1
  by_cases h : (fun i => L (w i)) = c
  · rw [if_pos h]; symm; refine prod_eq_one fun i _ => ?_; rw [if_pos (congrFun h i)]
  · rw [if_neg h]; symm
    have : ∃ i, L (w i) ≠ c i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- The conditional law of independent copies given their labels is a product. -/
lemma condP_iid_coord (L : Ω → γ) (c : Fin k → γ) (w : Fin k → Ω) :
    condP (iidP P k) (fun w i => L (w i)) c w = ∏ i, condP P L (c i) (w i) := by
  unfold condP
  rw [mass_iid_coord]
  by_cases h : (fun i => L (w i)) = c
  · rw [if_pos h]
    simp only [iidP]
    rw [← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    have : ∃ i, L (w i) ≠ c i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

/-- Under product weights of probabilities, a coordinate function has the
expectation of its factor. -/
lemma sum_prod_one (Q : Fin k → Ω → ℝ) (hQ1 : ∀ i, ∑ ω, Q i ω = 1) (i₀ : Fin k) (f : Ω → ℝ) :
    ∑ w : Fin k → Ω, (∏ i, Q i (w i)) * f (w i₀) = ∑ ω, Q i₀ ω * f ω := by
  have := sum_prod_coord Q (fun i ω => if i = i₀ then f ω else 1)
  have e1 : ∀ w : Fin k → Ω, ∏ i, (if i = i₀ then f (w i) else 1) = f (w i₀) := fun w => by
    rw [prod_ite_eq' univ i₀ (fun i => f (w i))]; simp
  have e2 : ∏ i, ∑ ω, Q i ω * (if i = i₀ then f ω else 1) = ∑ ω, Q i₀ ω * f ω := by
    have : ∀ i, ∑ ω, Q i ω * (if i = i₀ then f ω else 1) =
        if i = i₀ then ∑ ω, Q i₀ ω * f ω else 1 := fun i => by
      split_ifs with h
      · subst h; simp
      · simp [hQ1 i]
    simp_rw [this]
    rw [prod_ite_eq' univ i₀]; simp
  simp only [e1] at this
  rw [this, e2]

lemma sum_prod_two (Q : Fin k → Ω → ℝ) (hQ1 : ∀ i, ∑ ω, Q i ω = 1) {i₀ i₁ : Fin k}
    (hne : i₀ ≠ i₁) (f : Ω → ℝ) :
    ∑ w : Fin k → Ω, (∏ i, Q i (w i)) * (f (w i₀) * f (w i₁)) =
      (∑ ω, Q i₀ ω * f ω) * ∑ ω, Q i₁ ω * f ω := by
  have := sum_prod_coord Q (fun i ω => (if i = i₀ then f ω else 1) * (if i = i₁ then f ω else 1))
  have e1 : ∀ w : Fin k → Ω, ∏ i, ((if i = i₀ then f (w i) else 1) *
      (if i = i₁ then f (w i) else 1)) = f (w i₀) * f (w i₁) := fun w => by
    rw [prod_mul_distrib, prod_ite_eq' univ i₀ (fun i => f (w i)),
      prod_ite_eq' univ i₁ (fun i => f (w i))]; simp
  have e2 : ∏ i, ∑ ω, Q i ω * ((if i = i₀ then f ω else 1) * (if i = i₁ then f ω else 1)) =
      (∑ ω, Q i₀ ω * f ω) * ∑ ω, Q i₁ ω * f ω := by
    have : ∀ i, ∑ ω, Q i ω * ((if i = i₀ then f ω else 1) * (if i = i₁ then f ω else 1)) =
        (if i = i₀ then ∑ ω, Q i₀ ω * f ω else 1) *
          (if i = i₁ then ∑ ω, Q i₁ ω * f ω else 1) := fun i => by
      by_cases h0 : i = i₀
      · subst h0; simp [hne]
      · by_cases h1 : i = i₁
        · subst h1; simp [h0]
        · simp [h0, h1, hQ1 i]
    simp_rw [this]
    rw [prod_mul_distrib, prod_ite_eq' univ i₀, prod_ite_eq' univ i₁]; simp
  simp only [e1] at this
  rw [this, e2]

/-- Entropy of independent copies of a variable. -/
theorem ent_iid_map {β : Type*} [DecidableEq β] (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    (X : Ω → β) (n : ℕ) : ent (iidP P n) (fun w i => X (w i)) = n * ent P X := by
  induction n with
  | zero =>
    rw [ent_eq_zero_of_const (iidP_sum h1 0) (fun x y => by funext i; exact Fin.elim0 i)]; simp
  | succ n ih =>
    rw [ent_iid_append n 1]
    have hinj : ent (prodW (iidP P n) (iidP P 1))
        (fun q => (fun i => X (appendEquiv n 1 Ω q i))) =
        ent (prodW (iidP P n) (iidP P 1)) (fun q => ((fun i => X (q.1 i)), (fun i => X (q.2 i)))) :=
      ent_congr fun x y => by
        constructor
        · intro h
          simp only [Prod.mk.injEq]
          constructor
          · funext i; have := congrFun h (Fin.castAdd 1 i)
            simpa [appendEquiv, Fin.append_left] using this
          · funext i; have := congrFun h (Fin.natAdd n i)
            simpa [appendEquiv, Fin.append_right] using this
        · intro h
          simp only [Prod.mk.injEq] at h
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa [appendEquiv, Fin.append_left] using congrFun h.1 j
          · simpa [appendEquiv, Fin.append_right] using congrFun h.2 j
    have hpair := ent_prodW_pair (iidP_nonneg hP n) (iidP_nonneg hP 1) (iidP_sum h1 n)
      (iidP_sum h1 1) (X := fun w i => X (w i)) (Y := fun w i => X (w i))
    rw [hinj, hpair, ih]
    have h1' : ent (iidP P 1) (fun w i => X (w i)) = ent P X := by
      set e := (Equiv.funUnique (Fin 1) Ω).symm
      rw [← ent_equiv e (iidP P 1)]
      have hpe : iidP P 1 ∘ e = P := by funext a; simp [iidP, e]
      rw [hpe]
      have : ((fun w i => X (w i)) ∘ e) = (fun x : β => fun _ : Fin 1 => x) ∘ X := by
        funext a; simp [e]
      rw [this, ent_comp_injective (fun x y h => congrFun h 0)]
    rw [h1']; push_cast; ring

end copies

end
end Okamoto.Info
