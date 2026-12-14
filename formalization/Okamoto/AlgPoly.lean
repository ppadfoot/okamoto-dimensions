import Okamoto.Crit

/-! # Corollary 7, the polynomial of an exact overlap

Conjugate by `y ↦ (2y-1)/(1-a)`: the outer maps become `y ↦ ay ∓ 1` and the middle
map `y ↦ (1-2a)y`. With `z = 2a`, the scaled translation of a word is an integer
polynomial in `z`, computed from the last letter backwards. Two different words of
the same length and middle count give a difference `2^e Q` with `Q` of unit leading
coefficient; a common value at `z = 2a` therefore makes `2a` an algebraic integer. -/

namespace Okamoto
noncomputable section
open Real Finset Polynomial

local notation "Xp" => (Polynomial.X : Polynomial ℤ)

/-- Sign of the conjugated translation of a letter. -/
def sgnD (i : Digit) : ℤ := if i = 0 then -1 else if i = 2 then 1 else 0

/-- Number of outer letters. -/
def outc (r : List Digit) : ℕ := r.length - mid r

/-- The scaled conjugated translation, on the reversed word (last letter first). -/
def Pt : List Digit → ℤ[X]
  | [] => 0
  | i :: r => if i = 1 then Pt r else 2 * Pt r + C (sgnD i) * Xp ^ outc r * (1 - Xp) ^ mid r

lemma mid_cons_eq (i : Digit) (r : List Digit) : mid (i :: r) = mid r + if i = 1 then 1 else 0 := by
  simp only [mid]; split_ifs <;> rfl

lemma outc_add_mid (r : List Digit) : outc r + mid r = r.length := by
  have := mid_le r; unfold outc; omega

lemma degree_one_sub_X : degree (1 - Xp) = 1 := by
  rw [show (1 - Xp) = -(Xp - C 1) by simp, degree_neg, degree_X_sub_C]

lemma leadingCoeff_one_sub_X : leadingCoeff (1 - Xp) = -1 := by
  rw [show (1 - Xp) = -(Xp - C 1) by simp, leadingCoeff_neg, leadingCoeff_X_sub_C]

lemma degree_term_le (c : ℤ) (o k : ℕ) :
    degree (C c * Xp ^ o * (1 - Xp) ^ k : ℤ[X]) ≤ (o + k : ℕ) := by
  refine (degree_mul_le _ _).trans ?_
  refine (add_le_add ((degree_mul_le _ _).trans (add_le_add degree_C_le (degree_X_pow_le o)))
    (degree_pow_le _ _)).trans ?_
  rw [degree_one_sub_X]
  simp only [zero_add, nsmul_eq_mul, mul_one]
  push_cast; exact le_rfl

lemma term_lead {c : ℤ} (hc : c ≠ 0) (o k : ℕ) :
    degree (C c * Xp ^ o * (1 - Xp) ^ k : ℤ[X]) = (o + k : ℕ) ∧
      leadingCoeff (C c * Xp ^ o * (1 - Xp) ^ k : ℤ[X]) = c * (-1) ^ k := by
  have h1 : (1 - Xp) ≠ 0 := by
    intro h; have := degree_one_sub_X; rw [h, degree_zero] at this; exact absurd this (by decide)
  constructor
  · rw [degree_mul, degree_mul, degree_C hc, degree_X_pow, degree_pow, degree_one_sub_X]
    simp only [zero_add, nsmul_eq_mul, mul_one]; push_cast; rfl
  · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, leadingCoeff_pow,
      leadingCoeff_one_sub_X, mul_one]

lemma degree_Pt_lt (r : List Digit) : degree (Pt r) < (r.length : ℕ) := by
  induction r with
  | nil => simp [Pt]
  | cons i r ih =>
    rw [Pt, List.length_cons]
    split_ifs with h
    · exact ih.trans (by exact_mod_cast Nat.lt_succ_self _)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        have : degree (2 : ℤ[X]) ≤ 0 := by
          rw [show (2 : ℤ[X]) = C 2 from rfl]; exact degree_C_le
        refine lt_of_le_of_lt (add_le_add this le_rfl) ?_
        rw [zero_add]; exact ih.trans (by exact_mod_cast Nat.lt_succ_self _)
      · refine lt_of_le_of_lt (degree_term_le _ _ _) ?_
        rw [outc_add_mid]; exact_mod_cast Nat.lt_succ_self _

lemma sgnD_unit {i : Digit} (h : i ≠ 1) : IsUnit (sgnD i) := by
  fin_cases i
  · simp [sgnD]
  · exact absurd rfl h
  · simp [sgnD]

/-- **Structure of a difference.** Two different reversed words of the same length and middle
count give `Pt r - Pt r' = 2^e Q` with `Q` of unit leading coefficient. -/
theorem Pt_sub_struct : ∀ (r r' : List Digit), r.length = r'.length → mid r = mid r' → r ≠ r' →
    ∃ (e : ℕ) (Q : ℤ[X]), Pt r - Pt r' = C (2 ^ e) * Q ∧ IsUnit Q.leadingCoeff
  | [], [], _, _, hne => absurd rfl hne
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | i :: s, i' :: s', hl, hm, hne => by
    have hls : s.length = s'.length := by simpa using hl
    rw [mid_cons_eq, mid_cons_eq] at hm
    by_cases hii : i = i'
    · subst hii
      have hms : mid s = mid s' := by omega
      have hss : s ≠ s' := fun h => hne (by rw [h])
      obtain ⟨e, Q, hQ, hu⟩ := Pt_sub_struct s s' hls hms hss
      have ho : outc s = outc s' := by unfold outc; rw [hls, hms]
      by_cases h1 : i = 1
      · refine ⟨e, Q, ?_, hu⟩
        simp only [Pt, if_pos h1]; exact hQ
      · refine ⟨e + 1, Q, ?_, hu⟩
        simp only [Pt, if_neg h1]
        rw [ho, hms]
        have : 2 * Pt s + C (sgnD i) * Xp ^ outc s' * (1 - Xp) ^ mid s' -
            (2 * Pt s' + C (sgnD i) * Xp ^ outc s' * (1 - Xp) ^ mid s') = 2 * (Pt s - Pt s') := by
          ring
        rw [this, hQ, pow_succ, C_mul, show (C 2 : ℤ[X]) = 2 from rfl]; ring
    · have hdeg := degree_Pt_lt s
      have hdeg' := degree_Pt_lt s'
      by_cases h1 : i = 1
      · -- `i` middle, `i'` outer
        have h1' : i' ≠ 1 := fun h => hii (h1.trans h.symm)
        have hsum : outc s' + mid s' = s.length := by rw [outc_add_mid, hls]
        have hc : sgnD i' ≠ 0 := (sgnD_unit h1').ne_zero
        obtain ⟨hdT, hlT⟩ := term_lead (-(sgnD i') ≠ 0 |> fun _ => neg_ne_zero.mpr hc) (outc s') (mid s')
        refine ⟨0, Pt s - 2 * Pt s' + C (-(sgnD i')) * Xp ^ outc s' * (1 - Xp) ^ mid s', ?_, ?_⟩
        · simp only [Pt, if_pos h1, if_neg h1', pow_zero, C_1, one_mul, C_neg]; ring
        · have hlow : degree (Pt s - 2 * Pt s') < degree (C (-(sgnD i')) * Xp ^ outc s' *
              (1 - Xp) ^ mid s' : ℤ[X]) := by
            rw [hdT, hsum]
            refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg ?_)
            refine lt_of_le_of_lt (degree_mul_le _ _) ?_
            have : degree (2 : ℤ[X]) ≤ 0 := by
              rw [show (2 : ℤ[X]) = C 2 from rfl]; exact degree_C_le
            refine lt_of_le_of_lt (add_le_add this le_rfl) ?_
            rw [zero_add, hls]; exact hdeg'
          rw [leadingCoeff_add_of_degree_lt hlow, hlT]
          exact (sgnD_unit h1').neg.mul ((isUnit_neg_one).pow _)
      · by_cases h1' : i' = 1
        · -- `i` outer, `i'` middle
          have hsum : outc s + mid s = s.length := outc_add_mid s
          have hc : sgnD i ≠ 0 := (sgnD_unit h1).ne_zero
          obtain ⟨hdT, hlT⟩ := term_lead hc (outc s) (mid s)
          refine ⟨0, 2 * Pt s - Pt s' + C (sgnD i) * Xp ^ outc s * (1 - Xp) ^ mid s, ?_, ?_⟩
          · simp only [Pt, if_neg h1, if_pos h1', pow_zero, C_1, one_mul]; ring
          · have hlow : degree (2 * Pt s - Pt s') < degree (C (sgnD i) * Xp ^ outc s *
                (1 - Xp) ^ mid s : ℤ[X]) := by
              rw [hdT, hsum]
              refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
              · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
                have : degree (2 : ℤ[X]) ≤ 0 := by
                  rw [show (2 : ℤ[X]) = C 2 from rfl]; exact degree_C_le
                refine lt_of_le_of_lt (add_le_add this le_rfl) ?_
                rw [zero_add]; exact hdeg
              · rw [hls]; exact hdeg'
            rw [leadingCoeff_add_of_degree_lt hlow, hlT]
            exact (sgnD_unit h1).mul ((isUnit_neg_one).pow _)
        · -- both outer, different signs
          have hms : mid s = mid s' := by simp [h1, h1'] at hm; omega
          have ho : outc s = outc s' := by unfold outc; rw [hls, hms]
          have hsg : sgnD i - sgnD i' = 2 * sgnD i := by
            fin_cases i <;> fin_cases i' <;> simp_all [sgnD]
          have hsum : outc s + mid s = s.length := outc_add_mid s
          have hc : sgnD i ≠ 0 := (sgnD_unit h1).ne_zero
          obtain ⟨hdT, hlT⟩ := term_lead hc (outc s) (mid s)
          refine ⟨1, Pt s - Pt s' + C (sgnD i) * Xp ^ outc s * (1 - Xp) ^ mid s, ?_, ?_⟩
          · simp only [Pt, if_neg h1, if_neg h1', pow_one]
            rw [← ho, ← hms]
            have : C (sgnD i) * Xp ^ outc s * (1 - Xp) ^ mid s - C (sgnD i') * Xp ^ outc s *
                (1 - Xp) ^ mid s = 2 * (C (sgnD i) * Xp ^ outc s * (1 - Xp) ^ mid s) := by
              rw [← sub_mul, ← sub_mul, ← C_sub, hsg, C_mul, show (C 2 : ℤ[X]) = 2 from rfl]; ring
            rw [show (C (2 : ℤ) : ℤ[X]) = 2 from rfl]
            linear_combination this
          · have hlow : degree (Pt s - Pt s') < degree (C (sgnD i) * Xp ^ outc s *
                (1 - Xp) ^ mid s : ℤ[X]) := by
              rw [hdT, hsum]
              exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg (by rw [hls]; exact hdeg'))
            rw [leadingCoeff_add_of_degree_lt hlow, hlT]
            exact (sgnD_unit h1).mul ((isUnit_neg_one).pow _)

end
end Okamoto
