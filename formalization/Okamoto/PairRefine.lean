import Okamoto.PairStage

/-! # Adaptive cells (Section 3, deterministic refinement)

Start with cells of width `ρ`. At stage `j` each cell of width `< s_j = ρ/2^j` is
cut around a centre chosen among its points to minimize the mass at distance
`≥ s_j/16k`; the five children have width `< s_j/2`. The mean exceptional mass about
the centres is at most the probability that two independent points of a cell are
`s_j/16k` apart. -/

namespace Okamoto.Info
noncomputable section
open Real Finset

variable {Ω γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]

/-- Unnormalized mass of a cell at distance at least `r` from `z`. -/
def cellExc (P : Ω → ℝ) (A : Ω → ℝ) (L : Ω → γ) (c : γ) (r z : ℝ) : ℝ :=
  ∑ ω, (if L ω = c then P ω else 0) * (if r ≤ |A ω - z| then 1 else 0)

/-- The centre of a cell: a point of the cell minimizing the exceptional mass. -/
def centre (P : Ω → ℝ) (A : Ω → ℝ) (L : Ω → γ) (r : ℝ) (c : γ) : ℝ :=
  if h : (univ.filter fun ω => L ω = c).Nonempty then
    A (Classical.choose ((univ.filter fun ω => L ω = c).exists_min_image
      (fun ω => cellExc P A L c r (A ω)) h))
  else 0

variable {P : Ω → ℝ} {A : Ω → ℝ} {L : Ω → γ}

lemma centre_spec {r : ℝ} {c : γ} {ω₀ : Ω} (h0 : L ω₀ = c) :
    ∃ ω₁, L ω₁ = c ∧ centre P A L r c = A ω₁ ∧
      ∀ ω', L ω' = c → cellExc P A L c r (centre P A L r c) ≤ cellExc P A L c r (A ω') := by
  have hne : (univ.filter fun ω => L ω = c).Nonempty := ⟨ω₀, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  have hs := Classical.choose_spec ((univ.filter fun ω => L ω = c).exists_min_image
      (fun ω => cellExc P A L c r (A ω)) hne)
  refine ⟨_, (mem_filter.mp hs.1).2, by rw [centre, dif_pos hne], fun ω' hω' => ?_⟩
  rw [centre, dif_pos hne]
  exact hs.2 ω' (mem_filter.mpr ⟨mem_univ _, hω'⟩)

/-- The mean exceptional mass about the centres is at most `pairExc`. -/
theorem exc_le_pairExc (hP : ∀ ω, 0 ≤ P ω) (r : ℝ) :
    ∑ ω, P ω * excR A L (centre P A L r) r ω ≤ pairExc P A L r := by
  classical
  set z := centre P A L r
  set G : γ → ℝ := fun c => cellExc P A L c r (z c)
  have hG0 : ∀ c, 0 ≤ G c := fun c => sum_nonneg fun ω _ => mul_nonneg
    (by split_ifs <;> simp [hP ω]) (by split_ifs <;> norm_num)
  have hGm : ∀ c, G c ≤ mass P L c := fun c => by
    simp only [G, cellExc, mass, sum_filter]
    refine sum_le_sum fun ω _ => ?_
    split_ifs <;> simp [hP ω]
  -- the left side is the sum of `G` over cells
  have hleft : ∑ ω, P ω * excR A L z r ω = ∑ c ∈ univ.image L, G c := by
    simp only [G, cellExc]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_image_of_mem L (mem_univ ω))]
    simp only [excR]
  -- the pair sum, by the second point
  have hpair : pairExc P A L r =
      ∑ ω', P ω' / mass P L (L ω') * cellExc P A L (L ω') r (A ω') := by
    unfold pairExc
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun ω' _ => ?_
    simp only [cellExc, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    unfold pairW
    simp only
    rw [abs_sub_comm (A ω')]
    by_cases h : L ω = L ω'
    · rw [if_pos h, if_pos h, h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [hleft, hpair]
  have hmin : ∀ ω', P ω' / mass P L (L ω') * G (L ω') ≤
      P ω' / mass P L (L ω') * cellExc P A L (L ω') r (A ω') := by
    intro ω'
    obtain ⟨-, -, -, hm⟩ := centre_spec (P := P) (A := A) (r := r) (rfl : L ω' = L ω')
    exact mul_le_mul_of_nonneg_left (hm ω' rfl) (div_nonneg (hP ω') (mass_nonneg hP _))
  refine le_trans (le_of_eq ?_) (sum_le_sum fun ω' _ => hmin ω')
  have hfib := sum_fiber P L (fun c => G c / mass P L c)
  rw [show (∑ ω', P ω' / mass P L (L ω') * G (L ω')) = ∑ ω', P ω' * (G (L ω') / mass P L (L ω'))
    from sum_congr rfl fun ω' _ => by ring, hfib]
  refine sum_congr rfl fun c _ => ?_
  rcases (mass_nonneg (X := L) hP c).lt_or_eq with hm | hm
  · field_simp
  · have : G c = 0 := le_antisymm (hm ▸ hGm c) (hG0 c)
    rw [this, ← hm]; simp

end
end Okamoto.Info
