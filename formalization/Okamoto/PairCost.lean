import Okamoto.Gain

/-! # The cost of a pair (Section 3, display (3.8))

Averaged grid entropies depend only on the law. `𝓖_{s/M,Ms}` is concave in the
law, so convolution never lowers it; and drawing two points of one cell and choosing
one by a fair bit shows `G(s, A+U) - G(s, U) ≥ η e`, where `e` is the probability
that two independent points of a cell are at distance at least `s/16k`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter Topology

section law
variable {Ω Ω' α β : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq α] [DecidableEq β]
  {P : Ω → ℝ} {P' : Ω' → ℝ} {X : Ω → α} {X' : Ω' → α}

lemma mass_eq_zero_of_not_mem' (P : Ω → ℝ) (X : Ω → α) {a : α} (ha : a ∉ univ.image X) :
    mass P X a = 0 := by
  rw [mass]; refine sum_eq_zero fun ω hω => absurd ?_ ha
  rw [← (mem_filter.mp hω).2]; exact mem_image_of_mem X (mem_univ ω)

lemma sum_mass_mul_of_subset (T : Finset α) (hT : univ.image X ⊆ T) (F : α → ℝ) :
    ∑ a ∈ T, mass P X a * F a = ∑ ω, P ω * F (X ω) := by
  rw [sum_fiber]
  exact (sum_subset hT fun a _ ha => by rw [mass_eq_zero_of_not_mem' P X ha, zero_mul]).symm

lemma mass_eq_sum_ind (P : Ω → ℝ) (X : Ω → α) (a : α) :
    mass P X a = ∑ ω, P ω * (if X ω = a then 1 else 0) := by
  rw [mass, sum_filter]; refine sum_congr rfl fun ω _ => ?_; split_ifs <;> simp

/-- Equal laws give equal laws of every function of the value. -/
theorem mass_comp_eq (h : ∀ x, mass P X x = mass P' X' x) (g : α → β) (y : β) :
    mass P (g ∘ X) y = mass P' (g ∘ X') y := by
  classical
  set T := univ.image X ∪ univ.image X'
  rw [mass_eq_sum_ind, mass_eq_sum_ind]
  have e1 := sum_mass_mul_of_subset (P := P) (X := X) T subset_union_left
    (fun a => if g a = y then 1 else 0)
  have e2 := sum_mass_mul_of_subset (P := P') (X := X') T subset_union_right
    (fun a => if g a = y then 1 else 0)
  simp only [Function.comp] at e1 e2 ⊢
  rw [← e1, ← e2]
  exact sum_congr rfl fun a _ => by rw [h a]

theorem ent_comp_eq (h : ∀ x, mass P X x = mass P' X' x) (g : α → β) :
    ent P (g ∘ X) = ent P' (g ∘ X') := by
  classical
  rw [ent_eq_sum_of_subset (univ.image (g ∘ X) ∪ univ.image (g ∘ X')) subset_union_left,
    ent_eq_sum_of_subset (univ.image (g ∘ X) ∪ univ.image (g ∘ X')) subset_union_right]
  exact sum_congr rfl fun y _ => by rw [mass_comp_eq h g y]

theorem avgEnt_eq_of_law {X : Ω → ℝ} {X' : Ω' → ℝ} (h : ∀ x, mass P X x = mass P' X' x)
    (s : ℝ) : avgEnt P X s = avgEnt P' X' s := by
  unfold avgEnt gridEnt
  congr 1
  refine intervalIntegral.integral_congr fun b _ => ?_
  exact ent_comp_eq h (fun x => ⌊(x + b) / s⌋)

theorem Gm_eq_of_law {X : Ω → ℝ} {X' : Ω' → ℝ} (h : ∀ x, mass P X x = mass P' X' x)
    (M : ℕ) (s : ℝ) : Gm P X M s = Gm P' X' M s := by
  unfold Gm; rw [avgEnt_eq_of_law h, avgEnt_eq_of_law h]

end law

section mix
variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- Concavity of `G` in the law, for a mixture indexed by the second coordinate. -/
theorem Gm_mix_concave {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) (hQ1 : ∑ ω, Q ω = 1) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (Y : I → Ω → ℝ) {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 < s)
    (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * Gm Q (Y i) M s ≤ Gm (prodW Q w) (fun q => Y q.2 q.1) M s := by
  classical
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hP : ∀ q, 0 ≤ prodW Q w q := prodW_nonneg hQ hw
  have hP1 : ∑ q, prodW Q w q = 1 := by rw [sum_prodW, hQ1, hw1, one_mul]
  have hMM : 1 ≤ M * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := gap_concave (C := fun q : Ω × I => q.2) hP hP1 (fun q => Y q.2 q.1)
    (by positivity : 0 < s / M) hMM
  have hsc : ((M * M : ℕ) : ℝ) * (s / M) = M * s := by push_cast; field_simp
  rw [hsc] at h
  have hne : Nonempty Ω := nonempty_of_sum hQ1
  have himg : univ.image (fun q : Ω × I => q.2) = univ := by
    ext i; simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨(Classical.arbitrary Ω, i), rfl⟩
  rw [himg] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ => ?_
  have hm : mass (prodW Q w) (fun q : Ω × I => q.2) i = w i := by
    have := mass_prodW_snd (P₁ := Q) (P₂ := w) hQ1 id i
    simp only [id] at this
    rw [this, mass, sum_filter]; simp
  rw [hm]
  rcases (hw i).lt_or_eq with hwi | hwi
  · congr 1
    have hlaw : ∀ x, mass Q (Y i) x =
        mass (condP (prodW Q w) (fun q : Ω × I => q.2) i) (fun q => Y q.2 q.1) x := by
      intro x
      rw [mass_eq_sum_ind, mass_eq_sum_ind, Fintype.sum_prod_type, sum_comm]
      rw [sum_eq_single i]
      · refine sum_congr rfl fun ω _ => ?_
        simp only [condP, hm, prodW, if_true]
        rw [mul_div_cancel_right₀ _ hwi.ne']
      · intro j _ hj; refine sum_eq_zero fun ω _ => ?_; simp [condP, hj]
      · simp
    unfold Gm
    rw [avgEnt_eq_of_law hlaw, avgEnt_eq_of_law hlaw]
  · rw [← hwi]; simp

end mix

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {U : Ω → ℝ}

lemma Gm_add_const {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Gm P (fun ω => c + U ω) M s = Gm P U M s := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  unfold Gm
  simp_rw [add_comm c]
  rw [avgEnt_add_const (by positivity), avgEnt_add_const (by positivity)]

/-- Convolution with a bit never lowers `G`. -/
theorem Gm_bit_ge (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {M : ℕ} (hM : 1 ≤ M) {s : ℝ}
    (hs : 0 < s) (v : ℝ) : Gm P U M s ≤ Gm (prodW P half) (addBit U v) M s := by
  have h := Gm_mix_concave hP h1 half_nonneg (fun c ω => U ω + v * (if c then 1 else 0)) hM hs
    half_sum
  have e : ∀ c : Bool, Gm P (fun ω => U ω + v * (if c then 1 else 0)) M s = Gm P U M s := by
    intro c
    have := Gm_add_const (P := P) (U := U) hM hs (v * (if c then 1 else 0))
    rw [← this]; congr 1; funext ω; ring
  simp only [e, Fintype.sum_bool, half] at h
  refine le_trans (le_of_eq (by ring)) h

section pair
variable {ΩA ΩU γ : Type*} [Fintype ΩA] [Fintype ΩU] [DecidableEq ΩA] [DecidableEq γ]
  {PA : ΩA → ℝ} {A : ΩA → ℝ} {C : ΩA → γ} {PU : ΩU → ℝ} {U : ΩU → ℝ}

/-- Weight of drawing a cell with its mass and two independent points in it. -/
def pairW (PA : ΩA → ℝ) (C : ΩA → γ) (q : ΩA × ΩA) : ℝ :=
  if C q.1 = C q.2 then PA q.1 * PA q.2 / mass PA C (C q.1) else 0

lemma pairW_nonneg (hP : ∀ ω, 0 ≤ PA ω) (q : ΩA × ΩA) : 0 ≤ pairW PA C q := by
  unfold pairW; split_ifs
  · exact div_nonneg (mul_nonneg (hP _) (hP _)) (mass_nonneg hP _)
  · exact le_rfl

/-- Summing out the second point. -/
lemma sum_pairW_snd (hP : ∀ ω, 0 ≤ PA ω) (ω : ΩA) : ∑ ω', pairW PA C (ω, ω') = PA ω := by
  unfold pairW
  rcases (hP ω).lt_or_eq with h | h
  · have hm : 0 < mass PA C (C ω) := mass_pos hP h
    rw [← sum_filter]
    have : ∑ ω' ∈ univ.filter (fun ω' => C ω = C ω'), PA ω * PA ω' / mass PA C (C ω) =
        PA ω * (∑ ω' ∈ univ.filter (fun ω' => C ω' = C ω), PA ω') / mass PA C (C ω) := by
      rw [mul_sum, sum_div]
      exact sum_congr (by ext; simp [eq_comm]) fun _ _ => rfl
    rw [this, ← mass]; field_simp
  · rw [← h]; refine sum_eq_zero fun x _ => ?_; simp [← h]

lemma sum_pairW_fst (hP : ∀ ω, 0 ≤ PA ω) (ω' : ΩA) : ∑ ω, pairW PA C (ω, ω') = PA ω' := by
  have : ∀ ω, pairW PA C (ω, ω') = pairW PA C (ω', ω) := by
    intro ω; unfold pairW; simp only
    by_cases h : C ω = C ω'
    · rw [if_pos h, if_pos h.symm, h, mul_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  simp only [this]; exact sum_pairW_snd hP ω'

lemma sum_pairW (hP : ∀ ω, 0 ≤ PA ω) (h1 : ∑ ω, PA ω = 1) : ∑ q, pairW PA C q = 1 := by
  rw [Fintype.sum_prod_type]; simp only [sum_pairW_snd hP, h1]

/-- The probability that two points of one cell are at distance at least `r`. -/
def pairExc (PA : ΩA → ℝ) (A : ΩA → ℝ) (C : ΩA → γ) (r : ℝ) : ℝ :=
  ∑ q, pairW PA C q * (if r ≤ |A q.2 - A q.1| then 1 else 0)

lemma sum_pairW_mul_snd (hP : ∀ ω, 0 ≤ PA ω) (f : ΩA → ℝ) :
    ∑ q, pairW PA C q * f q.2 = ∑ ω, PA ω * f ω := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  simp only
  rw [← sum_mul, sum_pairW_fst hP]

lemma sum_pairW_mul_fst (hP : ∀ ω, 0 ≤ PA ω) (f : ΩA → ℝ) :
    ∑ q, pairW PA C q * f q.1 = ∑ ω, PA ω * f ω := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  simp only
  rw [← sum_mul, sum_pairW_snd hP]

/-- The law of the chosen point plus `U` is that of `A + U`. -/
lemma pair_law (hP : ∀ ω, 0 ≤ PA ω) (x : ℝ) :
    mass (prodW (prodW PU half) (pairW PA C))
        (fun q => A q.2.1 + addBit U (A q.2.2 - A q.2.1) q.1) x =
      mass (prodW PA PU) (fun q => A q.1 + U q.2) x := by
  rw [mass_eq_sum_ind, mass_eq_sum_ind, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, sum_comm (s := univ) (t := univ) (γ := ΩA)]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool]
  have et : ∀ q : ΩA × ΩA, A q.1 + addBit U (A q.2 - A q.1) (u, true) = A q.2 + U u :=
    fun q => by simp [addBit]; ring
  have ef : ∀ q : ΩA × ΩA, A q.1 + addBit U (A q.2 - A q.1) (u, false) = A q.1 + U u :=
    fun q => by simp [addBit]
  simp only [prodW, et, ef]
  have s1 := sum_pairW_mul_snd (C := C) hP
    (fun ω => PU u * half true * (if A ω + U u = x then (1:ℝ) else 0))
  have s2 := sum_pairW_mul_fst (C := C) hP
    (fun ω => PU u * half false * (if A ω + U u = x then (1:ℝ) else 0))
  rw [show (∑ q : ΩA × ΩA, PU u * half true * pairW PA C q *
      (if A q.2 + U u = x then (1:ℝ) else 0)) = ∑ q, pairW PA C q *
      (PU u * half true * (if A q.2 + U u = x then (1:ℝ) else 0)) from
      sum_congr rfl fun q _ => by ring,
    show (∑ q : ΩA × ΩA, PU u * half false * pairW PA C q *
      (if A q.1 + U u = x then (1:ℝ) else 0)) = ∑ q, pairW PA C q *
      (PU u * half false * (if A q.1 + U u = x then (1:ℝ) else 0)) from
      sum_congr rfl fun q _ => by ring, s1, s2, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  simp only [half]; ring

/-- **(3.8)** If a bit of size `|v| ∈ [r, s]` raises `G(s, ·)` of `U` by `η`, and cells
have diameter at most `s`, then `G(s, A+U) - G(s, U) ≥ η · pairExc`. -/
theorem pair_cost (hP : ∀ ω, 0 ≤ PA ω) (h1 : ∑ ω, PA ω = 1) (hPU : ∀ u, 0 ≤ PU u)
    (hPU1 : ∑ u, PU u = 1) {M : ℕ} (hM : 1 ≤ M) {s r η : ℝ} (hs : 0 < s) (hη : 0 ≤ η)
    (hwidth : ∀ ω ω', C ω = C ω' → |A ω' - A ω| ≤ s)
    (hgain : ∀ v, r ≤ |v| → |v| ≤ s → η ≤ Gm (prodW PU half) (addBit U v) M s - Gm PU U M s) :
    η * pairExc PA A C r ≤ Gm (prodW PA PU) (fun q => A q.1 + U q.2) M s - Gm PU U M s := by
  have hw := pairW_nonneg (C := C) hP
  have hw1 := sum_pairW (C := C) hP h1
  have hQ := prodW_half_nonneg hPU
  have hQ1 := prodW_half_sum hPU1
  have hmix := Gm_mix_concave hQ hQ1 hw
    (fun q z => A q.1 + addBit U (A q.2 - A q.1) z) hM hs hw1
  rw [Gm_eq_of_law (pair_law (A := A) (U := U) hP)] at hmix
  have hterm : ∀ q : ΩA × ΩA, pairW PA C q * (Gm PU U M s + η *
      (if r ≤ |A q.2 - A q.1| then 1 else 0)) ≤
      pairW PA C q * Gm (prodW PU half) (fun z => A q.1 + addBit U (A q.2 - A q.1) z) M s := by
    intro q
    by_cases hc : C q.1 = C q.2
    · refine mul_le_mul_of_nonneg_left ?_ (hw q)
      have htr : Gm (prodW PU half) (fun z => A q.1 + addBit U (A q.2 - A q.1) z) M s =
          Gm (prodW PU half) (addBit U (A q.2 - A q.1)) M s := Gm_add_const hM hs _
      rw [htr]
      split_ifs with hr
      · have := hgain _ hr (hwidth _ _ hc); linarith
      · have := Gm_bit_ge (U := U) hPU hPU1 hM hs (A q.2 - A q.1); linarith
    · have h0 : pairW PA C q = 0 := by unfold pairW; rw [if_neg hc]
      rw [h0, zero_mul, zero_mul]
  have hsum := sum_le_sum fun q (_ : q ∈ univ) => hterm q
  simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul] at hsum
  unfold pairExc
  have : ∑ q, pairW PA C q * (η * (if r ≤ |A q.2 - A q.1| then 1 else 0)) =
      η * ∑ q, pairW PA C q * (if r ≤ |A q.2 - A q.1| then 1 else 0) := by
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  linarith

end pair

end
end Okamoto.Info
