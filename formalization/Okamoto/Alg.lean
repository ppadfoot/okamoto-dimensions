import Okamoto.AlgPoly
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Corollary 7: a strict drop forces `2a` to be an algebraic integer

By Theorem 6 a drop gives `h_N < Nχ` for some `N`, so two different words of length
`N` have the same exact map. Their scaled conjugated translations agree at `z = 2a`,
and the structure of the difference polynomial shows that `2a` is integral over `ℤ`.
In particular every rational and every transcendental parameter in `(1/2, 1)` has
`dim_H G_a = D_B(a)`. -/

namespace Okamoto
noncomputable section
open Real Finset Polynomial Info

variable {a : ℝ}

lemma mid_eq_count (w : Block) : mid w = w.count 1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [mid, List.count_cons, ih]
    by_cases h : i = 1 <;> simp [h]

lemma mid_reverse (w : Block) : mid w.reverse = mid w := by
  rw [mid_eq_count, mid_eq_count, List.count_reverse]

/-- The conjugated translation `φ(V_w(φ⁻¹ 0))` with `φ(y) = (2y-1)/(1-a)`. -/
def Tc (a : ℝ) (w : Block) : ℝ := (2 * V a w (1/2) - 1) / (1 - a)

lemma sl_formula (a : ℝ) (w : Block) : sl a w = a ^ (w.length - mid w) * (1 - 2*a) ^ mid w := by
  induction w with
  | nil => simp [sl, mid]
  | cons i w ih =>
    have hle := mid_le w
    rw [sl, ih, coeff, mid, List.length_cons]
    split_ifs with h
    · rw [show w.length + 1 - (mid w + 1) = w.length - mid w by omega, pow_succ]; ring
    · rw [show w.length + 1 - mid w = w.length - mid w + 1 by omega, pow_succ]; ring

lemma Tc_snoc (ha1 : a < 1) (u : Block) (i : Digit) :
    Tc a (u ++ [i]) = Tc a u + sl a u * sgnD i := by
  have h1 : (1 - a) ≠ 0 := by linarith
  unfold Tc
  rw [V_append, V_affine a u, V_affine a u (1/2)]
  simp only [V]
  fin_cases i <;> simp [vert, sgnD] <;> field_simp <;> ring

lemma aeval_Pt (ha1 : a < 1) (r : List Digit) :
    2 * aeval (2 * a) (Pt r) = 2 ^ outc r * Tc a r.reverse := by
  induction r with
  | nil => simp [Pt, outc, Tc, V]
  | cons i r ih =>
    rw [List.reverse_cons, Tc_snoc ha1, sl_formula, List.length_reverse, mid_reverse]
    have hle := mid_le r
    by_cases h : i = 1
    · subst h
      simp only [Pt, if_true, sgnD, show (1 : Digit) ≠ 0 by decide, show (1 : Digit) ≠ 2 by decide,
        if_false, Int.cast_zero, mul_zero, add_zero]
      rw [ih]
      congr 1
      simp only [outc, mid, if_true, List.length_cons]
      congr 1; omega
    · simp only [Pt, if_neg h, map_add, map_mul, aeval_C, algebraMap_int_eq, eq_intCast,
        map_pow, aeval_X, map_sub, map_one]
      have ho : outc (i :: r) = outc r + 1 := by
        simp only [outc, mid, if_neg h, List.length_cons]; omega
      rw [ho, pow_succ]
      have e2 : aeval (2 * a) (2 : ℤ[X]) = 2 := by
        rw [show (2 : ℤ[X]) = C 2 from rfl, aeval_C]; simp
      rw [e2, map_intCast]
      have hO : r.length - mid r = outc r := rfl
      rw [hO]
      rw [show (2:ℝ) * (2 * aeval (2 * a) (Pt r) + (sgnD i : ℝ) * (2 * a) ^ outc r *
        (1 - 2 * a) ^ mid r) = 2 * (2 * aeval (2 * a) (Pt r)) + 2 * ((sgnD i : ℝ) * (2 * a) ^ outc r *
        (1 - 2 * a) ^ mid r) by ring, ih, mul_pow]
      ring

lemma height_inj (ha12 : 1/2 < a) (ha1 : a < 1) {n k k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n)
    (h : height a n k = height a n k') : k = k' := by
  by_contra hne
  have hc : 0 < 2*a-1 := by linarith
  have ha : 0 < a := by linarith
  have key : ∀ {k k' : ℕ}, k < k' → k' ≤ n → height a n k' < height a n k := by
    intro k k' hlt hk'
    unfold height
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have e1 : n - k = (n - (k + d + 1)) + (d + 1) := by omega
    have hlt' : (2*a-1) ^ (d+1) < a ^ (d+1) := pow_lt_pow_left₀ (by linarith) hc.le (by omega)
    have hp : 0 < a ^ (n - (k + d + 1)) * (2*a-1) ^ k := by positivity
    have e2 : a ^ (n - (k + d + 1)) * (2*a-1) ^ (k + d + 1) =
        (a ^ (n - (k + d + 1)) * (2*a-1) ^ k) * (2*a-1) ^ (d+1) := by
      rw [show k + d + 1 = k + (d + 1) by ring, pow_add]; ring
    have e3 : a ^ (n - k) * (2*a-1) ^ k = (a ^ (n - (k + d + 1)) * (2*a-1) ^ k) * a ^ (d+1) := by
      rw [e1, pow_add]; ring
    rw [e2, e3]
    exact mul_lt_mul_of_pos_left hlt' hp
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact absurd h (key hl hk').ne'
  · exact absurd h (key hl hk).ne

/-- **An exact overlap makes `2a` an algebraic integer.** -/
theorem overlap_integral (ha12 : 1/2 < a) (ha1 : a < 1) {w w' : Block} (hne : w ≠ w')
    (hl : w.length = w'.length) (hsl : sl a w = sl a w') (hV : V a w 0 = V a w' 0) :
    IsIntegral ℤ (2 * a) := by
  -- the middle counts agree
  have hm : mid w = mid w' := by
    have h := congrArg abs hsl
    rw [abs_sl ha12, abs_sl ha12, scale_eq ha12, scale_eq ha12, ← hl] at h
    exact height_inj ha12 ha1 (mid_le w) (by rw [hl]; exact mid_le w') h
  -- the conjugated translations agree
  have hT : Tc a w = Tc a w' := by
    unfold Tc; rw [V_affine a w, V_affine a w', hsl, hV]
  have hr := aeval_Pt ha1 w.reverse
  have hr' := aeval_Pt ha1 w'.reverse
  rw [List.reverse_reverse] at hr hr'
  have ho : outc w.reverse = outc w'.reverse := by
    simp only [outc, List.length_reverse, mid_reverse, hl, hm]
  have hzero : aeval (2 * a) (Pt w.reverse - Pt w'.reverse) = 0 := by
    rw [map_sub]
    have : 2 * aeval (2 * a) (Pt w.reverse) = 2 * aeval (2 * a) (Pt w'.reverse) := by
      rw [hr, hr', ho, hT]
    linarith
  obtain ⟨e, Q, hQ, hu⟩ := Pt_sub_struct w.reverse w'.reverse (by simp [hl])
    (by rw [mid_reverse, mid_reverse, hm]) (by intro h; exact hne (List.reverse_injective h))
  rw [hQ, map_mul, aeval_C] at hzero
  have hQz : aeval (2 * a) Q = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exfalso; simp at h
    · exact h
  have hint := isIntegral_leadingCoeff_smul Q (2 * a) hQz
  rcases Int.isUnit_iff.mp hu with h | h
  · rw [h, one_smul] at hint; exact hint
  · rw [h, neg_smul, one_smul] at hint
    simpa using hint.neg

/-- **Corollary 7.** A strict drop `dim_H G_a < D_B(a)` forces `2a` to be an algebraic integer. -/
theorem drop_integral (ha12 : 1/2 < a) (ha1 : a < 1) (hdrop : hdim a < boxD a) :
    IsIntegral ℤ (2 * a) := by
  have hnot : ¬ ∀ n : ℕ, 1 ≤ n → n * chiA a ≤ hN a n := fun h =>
    hdrop.ne ((crit ha12 ha1).mpr h)
  push Not at hnot
  obtain ⟨N, hN1, hlt⟩ := hnot
  -- the exact map is not injective
  have hninj : ¬ Function.Injective (emap a (n := N)) := by
    intro hinj
    have e1 : hN a N = N * Hp a := by
      unfold hN
      rw [show emap a = emap a ∘ id from rfl, ent_comp_injective hinj,
        ent_iid_word (pvec_nonneg ha12) (pvec_sum ha12)]
      rfl
    have := Hp_eq ha12
    have : 0 < log (4*a-1) := log_pos (by linarith)
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
    rw [e1] at hlt
    nlinarith
  obtain ⟨ω, ω', heq, hne⟩ : ∃ ω ω', emap a ω = emap a ω' ∧ ω ≠ ω' := by
    by_contra h; push Not at h; exact hninj fun ω ω' he => h ω ω' he
  simp only [emap, Prod.mk.injEq] at heq
  exact overlap_integral ha12 ha1 (fun h => hne (List.ofFn_injective h)) (by simp) heq.1 heq.2

/-- **Corollary 7.** Every rational parameter in `(1/2, 1)` has the box formula. -/
theorem box_of_rat (q : ℚ) (ha12 : 1/2 < (q : ℝ)) (ha1 : (q : ℝ) < 1) :
    hdim q = boxD q := by
  by_contra hne
  have hdrop : hdim q < boxD q :=
    lt_of_le_of_ne (by have := hdim_le_box (a := q) (by linarith) ha1; rwa [fullBox_high ha12] at this)
      hne
  have hint := drop_integral ha12 ha1 hdrop
  have h2 : (2 * (q : ℝ)) = algebraMap ℚ ℝ (2 * q) := by push_cast; rfl
  rw [h2, isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective] at hint
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hn' : ((n : ℚ) : ℝ) = 2 * (q : ℝ) := by
    rw [show ((n : ℚ) : ℝ) = ((algebraMap ℤ ℚ n : ℚ) : ℝ) from rfl, hn]; push_cast; ring
  push_cast at hn'
  have h1 : (1:ℝ) < n := by linarith
  have h2' : (n:ℝ) < 2 := by linarith
  have : (1:ℤ) < n := by exact_mod_cast h1
  have : n < (2:ℤ) := by exact_mod_cast h2'
  omega

/-- **Corollary 7.** Every transcendental parameter in `(1/2, 1)` has the box formula. -/
theorem box_of_transcendental (ha12 : 1/2 < a) (ha1 : a < 1) (htr : Transcendental ℤ a) :
    hdim a = boxD a := by
  by_contra hne
  have hdrop : hdim a < boxD a :=
    lt_of_le_of_ne (by have := hdim_le_box (a := a) (by linarith) ha1; rwa [fullBox_high ha12] at this)
      hne
  obtain ⟨p, hp0, hp⟩ := (drop_integral ha12 ha1 hdrop).isAlgebraic
  apply htr
  refine ⟨p.comp (C 2 * Polynomial.X), ?_, ?_⟩
  · intro h
    rw [comp_eq_zero_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact hp0 h
    · have := congrArg (fun f => Polynomial.coeff f 1) h
      simp only [coeff_C_mul, coeff_X_one, mul_one, coeff_C, one_ne_zero, if_false] at this
      norm_num at this
  · rw [aeval_comp]
    have : aeval a (C 2 * Polynomial.X : ℤ[X]) = 2 * a := by simp [map_ofNat]
    rw [this]; exact hp

end
end Okamoto
