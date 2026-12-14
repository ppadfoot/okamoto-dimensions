import Okamoto.PairRefine

/-! # Deterministic refinement after observing a sum (Section 3, display (3.7))

The adaptive cells of all stages, their widths, and the chain rule over the stages
for `k` independent copies with their exact sum revealed:
`k (H(A) - H⁰_ρ(A)) ≤ log |kF| + (k(3 + k log 5)/η) Σ_j D_j`
whenever `η · pairExc_j ≤ D_j` at every stage. -/

namespace Okamoto.Info
noncomputable section
open Real Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The width at stage `j`. -/
def scl (ρ : ℝ) (j : ℕ) : ℝ := ρ / 2 ^ j

lemma scl_pos {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) : 0 < scl ρ j := by unfold scl; positivity

lemma scl_succ (ρ : ℝ) (j : ℕ) : scl ρ (j + 1) = scl ρ j / 2 := by
  unfold scl; rw [pow_succ, div_div]

/-- The labels of the adaptive cells at stage `j`: the cell of width `ρ`, then the
list of child indices. -/
def labS (P : Ω → ℝ) (A : Ω → ℝ) (ρ : ℝ) (k : ℕ) : ℕ → Ω → ℤ × List (Fin 5)
  | 0 => fun ω => (⌊A ω / ρ⌋, [])
  | j + 1 => fun ω => ((labS P A ρ k j ω).1,
      childIdx (centre P A (labS P A ρ k j) (scl ρ j / (16 * k)) (labS P A ρ k j ω)) (scl ρ j)
        (A ω) :: (labS P A ρ k j ω).2)

variable {P : Ω → ℝ} {A : Ω → ℝ} {ρ : ℝ} {k : ℕ}

lemma labS_succ_eq_iff (j : ℕ) (ω ω' : Ω) :
    labS P A ρ k (j + 1) ω = labS P A ρ k (j + 1) ω' ↔
      labS P A ρ k j ω = labS P A ρ k j ω' ∧
        chI A (labS P A ρ k j) (centre P A (labS P A ρ k j) (scl ρ j / (16 * k))) (scl ρ j) ω =
          chI A (labS P A ρ k j) (centre P A (labS P A ρ k j) (scl ρ j / (16 * k))) (scl ρ j) ω' := by
  simp only [labS, chI, Prod.mk.injEq, List.cons.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hp : labS P A ρ k j ω = labS P A ρ k j ω' := Prod.ext h1 h3
    exact ⟨hp, by rw [← hp] at h2 ⊢; exact h2⟩
  · rintro ⟨hp, hc⟩
    rw [hp] at hc ⊢; exact ⟨rfl, hc, rfl⟩

lemma labS_congr (j : ℕ) {ω ω' : Ω} (h : A ω = A ω') : labS P A ρ k j ω = labS P A ρ k j ω' := by
  induction j with
  | zero => simp [labS, h]
  | succ j ih => simp only [labS, ih, h]

/-- Cells at stage `j` have width `< s_j`. -/
theorem labS_width (hρ : 0 < ρ) (j : ℕ) {ω ω' : Ω} (h : labS P A ρ k j ω = labS P A ρ k j ω') :
    |A ω - A ω'| < scl ρ j := by
  induction j generalizing ω ω' with
  | zero =>
    simp only [labS, Prod.mk.injEq, and_true] at h
    have := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ] at this
    simpa [scl] using this
  | succ j ih =>
    obtain ⟨hp, hc⟩ := (labS_succ_eq_iff j ω ω').mp h
    obtain ⟨ω₁, h₁, hz, -⟩ := centre_spec (P := P) (A := A) (r := scl ρ j / (16 * k))
      (rfl : labS P A ρ k j ω = labS P A ρ k j ω)
    have a1 := ih h₁.symm
    have a2 := ih (hp.symm.trans h₁.symm)
    rw [scl_succ]
    unfold chI at hc
    rw [← hp, hz] at hc
    exact childIdx_width a1 a2 hc

/-- **(3.7)** The chain rule over the stages. -/
theorem pair_ineq (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (hρ : 0 < ρ) (hk : 1 ≤ k) (J : ℕ)
    (hJ : ∀ ω ω', A ω ≠ A ω' → scl ρ J ≤ |A ω - A ω'|)
    (T : Finset ℝ) (hT : ∀ w : Fin k → Ω, (∀ i, 0 < P (w i)) → ∑ i, A (w i) ∈ T)
    {η : ℝ} (hη : 0 < η) (D : ℕ → ℝ)
    (hD : ∀ j < J, η * pairExc P A (labS P A ρ k j) (scl ρ j / (16 * k)) ≤ D j) :
    k * (ent P A - ent P (fun ω => ⌊A ω / ρ⌋)) ≤
      log T.card + k * (3 + k * log 5) / η * ∑ j ∈ range J, D j := by
  classical
  set W := iidP P k
  have hW : ∀ w, 0 ≤ W w := iidP_nonneg hP k
  have hW1 : ∑ w, W w = 1 := iidP_sum h1 k
  set Pt : ℕ → (Fin k → Ω) → Fin k → ℤ × List (Fin 5) := fun j w i => labS P A ρ k j (w i)
  set Y := fun w : Fin k → Ω => ∑ i, A (w i)
  have e1 : ent W (fun w i => A (w i)) = k * ent P A := ent_iid_map hP h1 A k
  have e0 : ent W (Pt 0) = k * ent P (fun ω => ⌊A ω / ρ⌋) := by
    rw [ent_iid_map hP h1 (labS P A ρ k 0) k]
    congr 1
    have : labS P A ρ k 0 = (fun a : ℤ => (a, ([] : List (Fin 5)))) ∘ (fun ω => ⌊A ω / ρ⌋) := rfl
    rw [this]; exact ent_comp_injective (fun a b h => congrArg Prod.fst h)
  have e2 : ent W (fun w i => A (w i)) = ent W (Pt J) := ent_congr fun w w' => by
    constructor
    · intro h; funext i; exact labS_congr J (congrFun h i)
    · intro h; funext i
      by_contra hne
      have := labS_width (P := P) (A := A) (k := k) hρ J (congrFun h i)
      linarith [hJ _ _ hne]
  have e3 : ent W (Pt J) ≤ ent W (pr (Pt J) Y) := ent_le_pr hW
  have e4 := sum_range_sub (fun j => ent W (pr (Pt j) Y)) J
  have e5 : ent W (pr (Pt 0) Y) ≤ ent W (Pt 0) + ent W Y := ent_pr_le hW hW1
  have e6 : ent W Y ≤ log T.card := ent_le_log_card hW hW1 T fun w hw => hT w fun i => by
    have hne : ∏ j, P (w j) ≠ 0 := hw.ne'
    exact lt_of_le_of_ne (hP _) (Ne.symm ((prod_ne_zero_iff.mp hne) i (mem_univ i)))
  have hC : 0 ≤ (k:ℝ) * (3 + k * log 5) := by
    have := log_pos (by norm_num : (1:ℝ) < 5); positivity
  have e7 : ∀ j ∈ range J, ent W (pr (Pt (j + 1)) Y) - ent W (pr (Pt j) Y) ≤
      k * (3 + k * log 5) / η * D j := by
    intro j hj
    set L := labS P A ρ k j
    set z := centre P A L (scl ρ j / (16 * k))
    have hs := stage_bound A L z hP h1 (scl_pos hρ j) hk
    have hcongr : ent W (pr (Pt (j + 1)) Y) =
        ent W (pr (fun w : Fin k → Ω => fun i => (L (w i), chI A L z (scl ρ j) (w i))) Y) :=
      ent_congr fun w w' => by
        simp only [pr, Prod.mk.injEq, Pt]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨funext fun i => ?_, h2⟩
          obtain ⟨a, b⟩ := (labS_succ_eq_iff j (w i) (w' i)).mp (congrFun h1 i)
          exact Prod.ext a b
        · rintro ⟨h1, h2⟩
          refine ⟨funext fun i => ?_, h2⟩
          have := congrFun h1 i
          exact (labS_succ_eq_iff j (w i) (w' i)).mpr
            ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have hexc := exc_le_pairExc (A := A) (L := L) hP (scl ρ j / (16 * k))
    have hDj := hD j (mem_range.mp hj)
    have hpe : pairExc P A L (scl ρ j / (16 * k)) ≤ D j / η := by
      rw [le_div_iff₀ hη]; linarith
    rw [hcongr]
    calc _ ≤ k * (3 + k * log 5) * ∑ ω, P ω * excR A L z (scl ρ j / (16 * k)) ω := hs
      _ ≤ k * (3 + k * log 5) * (D j / η) := mul_le_mul_of_nonneg_left (hexc.trans hpe) hC
      _ = k * (3 + k * log 5) / η * D j := by ring
  have hsum := sum_le_sum e7
  rw [e4, ← mul_sum] at hsum
  have : ent W (Pt J) = ent W (fun w i => A (w i)) := e2.symm
  linarith

end
end Okamoto.Info
