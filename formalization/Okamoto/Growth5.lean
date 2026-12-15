import Okamoto.Growth4
import Okamoto.Limit
/-!
# Theorem 19, part 5: counting outer words above a height

`Ncnt a n y` counts the words of length `n` without middle letter whose vertical
interval contains `y`.  Its logarithm satisfies a recursion in which every visit
of the random threshold map to the switching window contributes `log 2`.  Hence
its mean over `[0,1)` is at least `log 2` times the expected number of visits.
-/
namespace Okamoto
namespace Growth
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- Number of outer words of length `n` whose vertical interval contains `y`. -/
def Ncnt (a : ℝ) (n : ℕ) (y : ℝ) : ℕ :=
  ((W n 0).filter fun w => low a w ≤ y ∧ y ≤ low a w + a ^ n).card

lemma low_cons0 {a : ℝ} (ha : 0 < a) (w : Block) : low a ((0:Digit) :: w) = a * low a w := by
  simp only [low, V, vert, if_true]
  rcases le_total (V a w 0) (V a w 1) with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h ha.le)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h ha.le)]

lemma low_cons2 {a : ℝ} (ha : 0 < a) (w : Block) :
    low a ((2:Digit) :: w) = 1 - a + a * low a w := by
  simp only [low, V, vert, show (2:Digit) ≠ 0 by decide, show (2:Digit) ≠ 1 by decide, if_false]
  rcases le_total (V a w 0) (V a w 1) with h | h
  · rw [min_eq_left h, min_eq_left (by nlinarith)]
  · rw [min_eq_right h, min_eq_right (by nlinarith)]

lemma Ncnt_cast (a : ℝ) (n : ℕ) (y : ℝ) : (Ncnt a n y : ℝ) =
    ∑ w ∈ words n, (if mid w = 0 ∧ low a w ≤ y ∧ y ≤ low a w + a ^ n then (1:ℝ) else 0) := by
  rw [Ncnt, W, Finset.filter_filter, Finset.card_filter]
  push_cast
  rfl

lemma Ncnt_succ {a : ℝ} (ha : 0 < a) (n : ℕ) (y : ℝ) :
    Ncnt a (n + 1) y = Ncnt a n (y / a) + Ncnt a n ((y - 1 + a) / a) := by
  have h : (Ncnt a (n + 1) y : ℝ) = Ncnt a n (y / a) + Ncnt a n ((y - 1 + a) / a) := by
    rw [Ncnt_cast, Ncnt_cast, Ncnt_cast, sum_words]
    have h1 : ∀ w : Block, mid ((1:Digit) :: w) ≠ 0 := fun w => by simp [mid]
    have m0 : ∀ w : Block, mid ((0:Digit) :: w) = mid w := fun w => by simp [mid]
    have m2 : ∀ w : Block, mid ((2:Digit) :: w) = mid w := fun w => by
      simp [mid, show (2:Digit) ≠ 1 by decide]
    simp only [h1, false_and, if_false, Finset.sum_const_zero, add_zero, m0, m2, low_cons0 ha,
      low_cons2 ha]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      apply propext
      rw [le_div_iff₀ ha, div_le_iff₀ ha, pow_succ]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by nlinarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by nlinarith⟩
    · refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      apply propext
      rw [le_div_iff₀ ha, div_le_iff₀ ha, pow_succ]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by nlinarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by nlinarith⟩
  exact_mod_cast h

lemma one_le_Ncnt {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    1 ≤ Ncnt a n y := by
  have ha0 : 0 < a := by linarith
  induction n generalizing y with
  | zero =>
    rw [Ncnt, Finset.one_le_card]
    refine ⟨[], ?_⟩
    simp [W, words, mid, low, V, hy.1, hy.2]
  | succ n ih =>
    rw [Ncnt_succ ha0]
    rcases le_or_gt y a with h | h
    · have := ih (y := y / a) ⟨div_nonneg hy.1 ha0.le, by rw [div_le_one ha0]; exact h⟩
      omega
    · have := ih (y := (y - 1 + a) / a) ⟨div_nonneg (by linarith) ha0.le, by
        rw [div_le_one ha0]; linarith [hy.2]⟩
      omega

lemma measurable_Ncnt (a : ℝ) (n : ℕ) : Measurable fun y => (Ncnt a n y : ℝ) := by
  have e : (fun y => (Ncnt a n y : ℝ)) = fun y =>
      ∑ w ∈ words n, (if mid w = 0 ∧ low a w ≤ y ∧ y ≤ low a w + a ^ n then (1:ℝ) else 0) :=
    funext (Ncnt_cast a n)
  rw [e]
  refine Finset.measurable_sum _ fun w _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hm : mid w = 0
  · simp only [hm, true_and]
    exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · simp [hm]

/-- Logarithm of the count. -/
def phi (a : ℝ) (n : ℕ) (y : ℝ) : ℝ := Real.log (Ncnt a n y)

lemma phi_nonneg (a : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ phi a n y := Real.log_natCast_nonneg _

lemma measurable_phi (a : ℝ) (n : ℕ) : Measurable (phi a n) :=
  Real.measurable_log.comp (measurable_Ncnt a n)

lemma phi_zero (a : ℝ) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : phi a 0 y = 0 := by
  have : Ncnt a 0 y = 1 := by
    rw [Ncnt]
    have : (W 0 0).filter (fun w => low a w ≤ y ∧ y ≤ low a w + a ^ 0) = {[]} := by
      ext w
      simp only [W, words, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h, _⟩, _⟩; exact h
      · rintro rfl; simp [mid, low, V, hy.1, hy.2]
    rw [this, Finset.card_singleton]
  simp [phi, this]

lemma log_add_ge (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    Real.log 2 + (Real.log A + Real.log B) / 2 ≤ Real.log (A + B) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have h : 2 * Real.sqrt (A * B) ≤ A + B := by
    nlinarith [Real.sq_sqrt (mul_nonneg hA0.le hB0.le), sq_nonneg (Real.sqrt A - Real.sqrt B),
      Real.sq_sqrt hA0.le, Real.sq_sqrt hB0.le, Real.sqrt_mul hA0.le B]
  have hs : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA0 hB0)
  calc Real.log 2 + (Real.log A + Real.log B) / 2 = Real.log (2 * Real.sqrt (A * B)) := by
        rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (mul_nonneg hA0.le hB0.le),
          Real.log_mul hA0.ne' hB0.ne']
    _ ≤ Real.log (A + B) := Real.log_le_log (by positivity) h

namespace Thr
variable {a b0 b1 : ℝ} (T : Thr a b0 b1)
include T

/-- Branch value of a function, as seen from the threshold `b`. -/
def br (a b : ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ := if y < b then ψ (y / a) else ψ ((y - 1 + a) / a)

/-- Pointwise recursion inequality for the logarithmic count. -/
lemma phi_succ_ge (n : ℕ) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) :
    (br a b0 (phi a n) y + br a b1 (phi a n) y) / 2 +
      Real.log 2 * (if b0 ≤ y ∧ y < b1 then 1 else 0) ≤ phi a (n + 1) y := by
  have ha := T.apos
  have hA : y < a → 1 ≤ Ncnt a n (y / a) := fun h =>
    one_le_Ncnt T.ha T.ha1 n ⟨div_nonneg hy.1 ha.le, by rw [div_le_one ha]; exact h.le⟩
  have hB : 1 - a ≤ y → 1 ≤ Ncnt a n ((y - 1 + a) / a) := fun h =>
    one_le_Ncnt T.ha T.ha1 n ⟨div_nonneg (by linarith) ha.le, by
      rw [div_le_one ha]; linarith [hy.2]⟩
  simp only [phi, br, Ncnt_succ ha]
  push_cast
  have h01 := T.h01
  rcases lt_or_ge y b0 with h0 | h0
  · have h1 : y < b1 := h0.trans h01
    simp only [h0, h1, if_true, not_le.mpr h0, false_and, if_false, mul_zero, add_zero]
    have hA' := hA (h1.trans T.h1)
    have := Real.log_le_log (show (0:ℝ) < (Ncnt a n (y / a) : ℝ) by
        exact_mod_cast (show 0 < Ncnt a n (y / a) by omega))
      (le_add_of_nonneg_right (Nat.cast_nonneg (Ncnt a n ((y - 1 + a) / a))))
    linarith
  · rcases lt_or_ge y b1 with h1 | h1
    · simp only [not_lt.mpr h0, h0, h1, if_true, if_false, and_self, mul_one]
      have hA' := hA (h1.trans T.h1)
      have hB' := hB (le_trans T.h0.le h0)
      have := log_add_ge (Ncnt a n (y / a)) (Ncnt a n ((y - 1 + a) / a))
        (by exact_mod_cast hA') (by exact_mod_cast hB')
      linarith
    · simp only [not_lt.mpr h0, not_lt.mpr h1, if_false, and_false, mul_zero, add_zero]
      have hB' := hB (le_trans (T.h0.trans h01).le h1)
      have := Real.log_le_log (show (0:ℝ) < (Ncnt a n ((y - 1 + a) / a) : ℝ) by
          exact_mod_cast (show 0 < Ncnt a n ((y - 1 + a) / a) by omega))
        (le_add_of_nonneg_left (Nat.cast_nonneg (Ncnt a n (y / a))))
      linarith

/-- Transfer identity with a weight. -/
theorem lint_Pb_mul (c : Bool) {g ψ : ℝ → ℝ} (hg : Measurable g) (hψ : Measurable ψ)
    (g0 : ∀ x, 0 ≤ g x) (ψ0 : ∀ x, 0 ≤ ψ x) :
    ∫⁻ z in Ico (0:ℝ) 1, ENNReal.ofReal (Pb a (thr b0 b1 c) g z * ψ z) =
      ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (g y * br a (thr b0 b1 c) ψ y) := by
  have ha := T.apos
  set b := thr b0 b1 c
  have hb1 := T.thr_gt c
  have hb2 := T.thr_lt c
  set F1 : ℝ → ℝ := fun y => if y < b then g y * ψ (y / a) else 0
  set F2 : ℝ → ℝ := fun y => if b ≤ y then g y * ψ ((y - 1 + a) / a) else 0
  have hF1 : Measurable F1 := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (hg.mul (hψ.comp (measurable_id.div_const a))) measurable_const
  have hF2 : Measurable F2 := Measurable.ite (measurableSet_le measurable_const measurable_id)
    (hg.mul (hψ.comp (((measurable_id.sub_const 1).add_const a).div_const a))) measurable_const
  have F10 : ∀ y, 0 ≤ F1 y := fun y => by
    simp only [F1]; split_ifs <;> simp [mul_nonneg (g0 y) (ψ0 _)]
  have F20 : ∀ y, 0 ≤ F2 y := fun y => by
    simp only [F2]; split_ifs <;> simp [mul_nonneg (g0 y) (ψ0 _)]
  have e : ∀ z, ENNReal.ofReal (Pb a b g z * ψ z) =
      ENNReal.ofReal a * ENNReal.ofReal (F1 (a * z + 0)) +
      ENNReal.ofReal a * ENNReal.ofReal (F2 (a * z + (1 - a))) := by
    intro z
    have e1 : F1 (a * z + 0) = (if a * z < b then g (a * z) else 0) * ψ z := by
      show (if a * z + 0 < b then g (a * z + 0) * ψ ((a * z + 0) / a) else 0) = _
      rw [add_zero, mul_div_cancel_left₀ z ha.ne']
      split_ifs <;> ring
    have e2 : F2 (a * z + (1 - a)) = (if b ≤ a * z + 1 - a then g (a * z + 1 - a) else 0) * ψ z := by
      show (if b ≤ a * z + (1 - a) then g (a * z + (1 - a)) * ψ ((a * z + (1 - a) - 1 + a) / a)
        else 0) = _
      rw [show a * z + (1 - a) = a * z + 1 - a by ring,
        show (a * z + 1 - a - 1 + a) / a = z by
          rw [show a * z + 1 - a - 1 + a = a * z by ring, mul_div_cancel_left₀ z ha.ne']]
      split_ifs <;> ring
    rw [← mul_add, ← ENNReal.ofReal_add (F10 _) (F20 _), ← ENNReal.ofReal_mul ha.le]
    congr 1
    rw [e1, e2, Pb]; ring
  simp_rw [e]
  rw [lintegral_add_left (f := fun z => ENNReal.ofReal a * ENNReal.ofReal (F1 (a * z + 0)))
    ((ENNReal.measurable_ofReal.comp (hF1.comp ((measurable_const_mul a).add_const 0))).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lint_affine (fun y => ENNReal.ofReal (F1 y)) ha 0 0 1,
    lint_affine (fun y => ENNReal.ofReal (F2 y)) ha (1 - a) 0 1]
  simp only [mul_zero, add_zero, mul_one, zero_add, show a + (1 - a) = (1:ℝ) by ring]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul, one_mul]
  have s1 : ∫⁻ y in Ico (0:ℝ) a, ENNReal.ofReal (F1 y) = ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (F1 y) := by
    rw [← Ico_union_Ico_eq_Ico ha.le T.ha1.le,
      lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
    have z1 : ∫⁻ y in Ico a 1, ENNReal.ofReal (F1 y) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) (fun y hy => by
        simp only [F1, show ¬ y < b by linarith [hy.1], if_false, ENNReal.ofReal_zero])]
      simp
    rw [z1, add_zero]
  have s2 : ∫⁻ y in Ico (1 - a) 1, ENNReal.ofReal (F2 y) =
      ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (F2 y) := by
    rw [← Ico_union_Ico_eq_Ico (show (0:ℝ) ≤ 1 - a by linarith [T.ha1]) (by linarith [T.ha]),
      lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
    have z1 : ∫⁻ y in Ico (0:ℝ) (1 - a), ENNReal.ofReal (F2 y) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) (fun y hy => by
        simp only [F2, show ¬ b ≤ y by linarith [hy.2], if_false, ENNReal.ofReal_zero])]
      simp
    rw [z1, zero_add]
  rw [s1, s2, ← lintegral_add_left (f := fun y => ENNReal.ofReal (F1 y))
    (ENNReal.measurable_ofReal.comp hF1)]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_add (F10 y) (F20 y)]
  congr 1
  simp only [F1, F2, br]
  by_cases h : y < b
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

/-- Integrated recursion. -/
theorem lint_phi_succ (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) (g0 : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (Real.log 2) * (∫⁻ y in Ico b0 b1, ENNReal.ofReal (g y)) +
      (∫⁻ z in Ico (0:ℝ) 1, ENNReal.ofReal (P a b0 b1 g z * phi a n z)) ≤
    ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (g y * phi a (n + 1) y) := by
  have ha := T.apos
  have hmφ := measurable_phi a n
  have eP : ∀ z, ENNReal.ofReal (P a b0 b1 g z * phi a n z) =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Pb a (thr b0 b1 false) g z * phi a n z) +
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Pb a (thr b0 b1 true) g z * phi a n z) := by
    intro z
    rw [← mul_add, ← ENNReal.ofReal_add (mul_nonneg (Pb_nonneg ha _ g0 z) (phi_nonneg a n z))
      (mul_nonneg (Pb_nonneg ha _ g0 z) (phi_nonneg a n z)), ← ENNReal.ofReal_mul (by norm_num)]
    simp only [P, thr]; ring_nf
  simp_rw [eP]
  rw [lintegral_add_left (f := fun z => ENNReal.ofReal (1 / 2) *
      ENNReal.ofReal (Pb a (thr b0 b1 false) g z * phi a n z))
      ((ENNReal.measurable_ofReal.comp ((measurable_Pb _ hg).mul hmφ)).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    T.lint_Pb_mul false hg hmφ g0 (phi_nonneg a n), T.lint_Pb_mul true hg hmφ g0 (phi_nonneg a n)]
  have hJ : ∫⁻ y in Ico b0 b1, ENNReal.ofReal (g y) =
      ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (g y * (if b0 ≤ y ∧ y < b1 then 1 else 0)) := by
    have hsub : Ico b0 b1 ⊆ Ico (0:ℝ) 1 := Ico_subset_Ico (by linarith [T.h0, T.ha1])
      (by linarith [T.h1, T.ha1])
    have hpt : ∀ y, ENNReal.ofReal (g y * (if b0 ≤ y ∧ y < b1 then 1 else 0)) =
        (Ico b0 b1).indicator (fun y => ENNReal.ofReal (g y)) y := by
      intro y
      by_cases h : b0 ≤ y ∧ y < b1
      · rw [if_pos h, mul_one, indicator_of_mem (show y ∈ Ico b0 b1 from h)]
      · rw [if_neg h, mul_zero, ENNReal.ofReal_zero,
          indicator_of_notMem (show y ∉ Ico b0 b1 from h)]
    simp_rw [hpt]
    rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr hsub]
  rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm1 : Measurable fun y => ENNReal.ofReal (Real.log 2) *
      ENNReal.ofReal (g y * (if b0 ≤ y ∧ y < b1 then 1 else 0)) := by
    refine (ENNReal.measurable_ofReal.comp (hg.mul ?_)).const_mul _
    exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) measurable_const measurable_const
  have hbr : ∀ c : Bool, Measurable (br a (thr b0 b1 c) (phi a n)) := fun c =>
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (hmφ.comp (measurable_id.div_const a))
      (hmφ.comp (((measurable_id.sub_const 1).add_const a).div_const a))
  have hmB : Measurable fun y => ENNReal.ofReal (1 / 2) *
      ENNReal.ofReal (g y * br a (thr b0 b1 false) (phi a n) y) :=
    (ENNReal.measurable_ofReal.comp (hg.mul (hbr false))).const_mul _
  rw [← lintegral_add_left hmB, ← lintegral_add_left hm1]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
  have hp := T.phi_succ_ge n hy
  have gy := g0 y
  have hb0 := phi_nonneg a n
  have e0 : 0 ≤ br a b0 (phi a n) y := by simp only [br]; split_ifs <;> exact hb0 _
  have e1 : 0 ≤ br a b1 (phi a n) y := by simp only [br]; split_ifs <;> exact hb0 _
  have e2 : (0:ℝ) ≤ if b0 ≤ y ∧ y < b1 then 1 else 0 := by split_ifs <;> norm_num
  simp only [thr]
  rw [← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num)), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_left hp gy]

/-- Iterated recursion: the mean logarithmic count dominates `log 2` times the visits. -/
theorem lint_phi_ge (n j : ℕ) :
    ENNReal.ofReal (Real.log 2) * (∑ i ∈ Finset.range n,
        (∫⁻ y in Ico b0 b1, ENNReal.ofReal (hseq a b0 b1 (j + i) y))) ≤
      ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (hseq a b0 b1 j y * phi a n y) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', mul_add, add_comm]
    refine le_trans ?_ (T.lint_phi_succ n (hseq_meas j) (T.hseq_nonneg j))
    gcongr
    · simp
    · have hP : P a b0 b1 (hseq a b0 b1 j) = hseq a b0 b1 (j + 1) := by
        simp only [hseq, Function.iterate_succ_apply']
      rw [hP]
      refine le_trans (le_of_eq ?_) (ih (j + 1))
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by ring]

end Thr

end
end Growth
end Okamoto
