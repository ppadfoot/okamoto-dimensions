import Okamoto.Growth3
/-!
# Theorem 19, part 4: the visit lemma

The Cesàro averages of the densities of the random threshold map give the
switching window `[b0,b1)` a mass bounded below, uniformly for large times.
-/
namespace Okamoto
namespace Growth
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Thr
variable {a b0 b1 : ℝ} (T : Thr a b0 b1)
include T

/-- Cesàro averages of the densities. -/
def hbar (a b0 b1 : ℝ) (n : ℕ) (z : ℝ) : ℝ := (∑ j ∈ Finset.range n, hseq a b0 b1 j z) / n

omit T in
lemma P_avg (n : ℕ) (F : ℕ → ℝ → ℝ) (z : ℝ) :
    P a b0 b1 (fun x => (∑ j ∈ Finset.range n, F j x) / n) z =
      (∑ j ∈ Finset.range n, P a b0 b1 (F j) z) / n := by
  simp only [P, Pb_div, Pb_sum]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  ring

lemma hbar_nonneg (n : ℕ) (z : ℝ) : 0 ≤ hbar a b0 b1 n z :=
  div_nonneg (Finset.sum_nonneg fun j _ => T.hseq_nonneg j z) (Nat.cast_nonneg _)

omit T in
lemma hbar_meas (n : ℕ) : Measurable (hbar a b0 b1 n) :=
  (Finset.measurable_sum _ fun j _ => hseq_meas j).div_const _

lemma P_hbar (n : ℕ) (hn : 0 < n) (z : ℝ) :
    P a b0 b1 (hbar a b0 b1 n) z ≤ hbar a b0 b1 n z + hseq a b0 b1 n z / n := by
  have hP : ∀ j, P a b0 b1 (hseq a b0 b1 j) = hseq a b0 b1 (j + 1) := fun j => by
    simp only [hseq, Function.iterate_succ_apply']
  change P a b0 b1 (fun x => (∑ j ∈ Finset.range n, hseq a b0 b1 j x) / n) z ≤
    (∑ j ∈ Finset.range n, hseq a b0 b1 j z) / n + hseq a b0 b1 n z / n
  rw [P_avg]
  simp only [hP]
  have hs := Finset.sum_range_succ (fun j => hseq a b0 b1 j z) n
  have hs' := Finset.sum_range_succ' (fun j => hseq a b0 b1 j z) n
  have h0 : 0 ≤ hseq a b0 b1 0 z := T.hseq_nonneg 0 z
  rw [← add_div]
  gcongr
  linarith

lemma lint_hbar (n : ℕ) (hn : 0 < n) :
    ∫⁻ z in Ico (0:ℝ) 1, ENNReal.ofReal (hbar a b0 b1 n z) = 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : ∀ z, ENNReal.ofReal (hbar a b0 b1 n z) =
      (∑ j ∈ Finset.range n, ENNReal.ofReal (hseq a b0 b1 j z)) * ENNReal.ofReal (n:ℝ)⁻¹ := by
    intro z
    rw [hbar, div_eq_mul_inv, ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => T.hseq_nonneg j z),
      ENNReal.ofReal_sum_of_nonneg fun j _ => T.hseq_nonneg j z]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_finset_sum (f := fun j z => ENNReal.ofReal (hseq a b0 b1 j z)) _
      fun j _ => (ENNReal.measurable_ofReal.comp (hseq_meas j))]
  simp only [T.lint_hseq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast,
    ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (by simp)]

lemma lint_err (n : ℕ) (hn : 0 < n) :
    ∫⁻ z in Ico (0:ℝ) 1, ENNReal.ofReal (hseq a b0 b1 n z / n) = ENNReal.ofReal (1 / n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : ∀ z, ENNReal.ofReal (hseq a b0 b1 n z / n) =
      ENNReal.ofReal (hseq a b0 b1 n z) * ENNReal.ofReal (n:ℝ)⁻¹ := by
    intro z; rw [div_eq_mul_inv, ENNReal.ofReal_mul (T.hseq_nonneg n z)]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, T.lint_hseq, one_mul, one_div]

lemma var_hbar {B : ℝ≥0∞} (hB : ∀ j, eVariationOn (hseq a b0 b1 j) (Ico 0 1) ≤ B) (n : ℕ)
    (hn : 0 < n) : eVariationOn (hbar a b0 b1 n) (Ico 0 1) ≤ B := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : hbar a b0 b1 n = fun x => (∑ j ∈ Finset.range n, hseq a b0 b1 j x) / n := rfl
  rw [e]
  refine (evar_div_const _ _ _ hn').trans ?_
  refine (mul_le_mul_of_nonneg_left (evar_finsetSum_le _ _ _) zero_le).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hB j) zero_le).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast,
    ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp), one_mul]

/-- The visit lemma. -/
theorem visits : ∃ η > (0:ℝ), ∃ N0 : ℕ, ∀ n ≥ N0,
    ENNReal.ofReal η < ∫⁻ z in Ico b0 b1, ENNReal.ofReal (hbar a b0 b1 n z) := by
  have ha := T.apos
  have ha1 := T.ha1
  obtain ⟨B, hBt, hB⟩ := T.var_hseq_bdd
  set V := B.toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hBV : B = ENNReal.ofReal V := (ENNReal.ofReal_toReal hBt).symm
  obtain ⟨ℓ, hℓ, hgood⟩ := exists_good_interval V hV
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ℓ / 2 by positivity) ha1
  set cm : ℝ := 1 / 4 * (a / 2) ^ m
  have hcm : 0 < cm := by positivity
  set D : ℝ := min (ℓ * (1 - a) / 2) ((b1 - b0) / 2)
  have hD : 0 < D := lt_min (by nlinarith) (by linarith [T.h01])
  set Δ : ℝ := D / 2
  set η : ℝ := cm * D / 4
  have hη : 0 < η := by positivity
  have ham : 0 < a ^ m := pow_pos ha m
  set N0 : ℕ := ⌈8 * (m:ℝ) / (a * cm * a ^ m * D)⌉₊ + 1
  refine ⟨η, hη, N0, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hnN : 8 * (m:ℝ) / (a * cm * a ^ m * D) < n := by
    have h1 := Nat.le_ceil (8 * (m:ℝ) / (a * cm * a ^ m * D))
    have h2 : (N0 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [N0, Nat.cast_add, Nat.cast_one] at h2
    linarith
  set κ : ℝ := 2 / (n * a * cm)
  have hκ : 0 < κ := by positivity
  have hκm : κ * m / a ^ m ≤ D / 4 := by
    simp only [κ]
    rw [div_le_iff₀ ham, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hnN
    nlinarith
  by_contra! hJ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔle : Δ ≤ ℓ * (1 - a) / 4 := by
    have := min_le_left (ℓ * (1 - a) / 2) ((b1 - b0) / 2)
    show D / 2 ≤ _
    linarith
  set g := hbar a b0 b1 n
  have hg := hbar_meas (a := a) (b0 := b0) (b1 := b1) n
  have hg0 := T.hbar_nonneg n
  -- invariant of the transport
  have inv : ∀ i ≤ m, ∃ p q, 0 ≤ p ∧ q ≤ 1 ∧
      (ℓ - Δ * (1 - a ^ i) / (1 - a)) / a ^ i ≤ q - p ∧
      volume {x | x ∈ Ico p q ∧ g x < 1 / 4 * (a / 2) ^ i} ≤ ENNReal.ofReal (κ * i / a ^ i) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨p, hp, hpl, hpos⟩ := hgood g hg hg0 (T.lint_hbar n hn0)
        (hBV ▸ T.var_hbar hB n hn0)
      refine ⟨p, p + ℓ, hp, hpl, by simp, ?_⟩
      have : {x | x ∈ Ico p (p + ℓ) ∧ g x < 1 / 4 * (a / 2) ^ 0} = ∅ := by
        ext x; simp only [pow_zero, mul_one, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and,
          not_lt]
        exact hpos x
      rw [this, measure_empty]; exact zero_le
    | succ i ih =>
      intro hi
      obtain ⟨p, q, hp, hq, hlen, hvol⟩ := ih (by omega)
      have hai : 0 < a ^ i := pow_pos ha i
      set c : ℝ := 1 / 4 * (a / 2) ^ i
      have hc : 0 < c := by positivity
      have hcc : cm ≤ c := by
        have := pow_le_pow_of_le_one (show 0 ≤ a / 2 by positivity) (show a / 2 ≤ 1 by linarith)
          (show i ≤ m by omega)
        simp only [cm, c]
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      have hεi : κ * i / a ^ i ≤ D / 4 := by
        refine le_trans ?_ hκm
        rw [div_le_div_iff₀ hai ham]
        have h1 : a ^ m ≤ a ^ i := pow_le_pow_of_le_one ha.le ha1.le (by omega)
        have h2 : (i:ℝ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
        nlinarith [mul_le_mul h2 h1 (pow_pos ha m).le (Nat.cast_nonneg m)]
      have hηc : η / c ≤ D / 4 := by
        rw [div_le_iff₀ hc]
        have := mul_le_mul_of_nonneg_right hcc (show 0 ≤ D / 4 by positivity)
        show cm * D / 4 ≤ D / 4 * c
        linarith
      have hδ : η / c + κ * i / a ^ i ≤ Δ := by show _ ≤ D / 2; linarith
      have hgeo : 0 ≤ (1 - a ^ i) / (1 - a) :=
        div_nonneg (by linarith [pow_le_one₀ ha.le ha1.le (n := i)]) (by linarith)
      have hgeo1 : (1 - a ^ i) / (1 - a) ≤ 1 / (1 - a) :=
        div_le_div_of_nonneg_right (by linarith [pow_pos ha i]) (by linarith)
      have hΔℓ : Δ * (1 - a ^ i) / (1 - a) ≤ ℓ / 4 := by
        rw [div_le_iff₀ (by linarith)]
        have h2 : 1 - a ^ i ≤ 1 := by linarith [pow_pos ha i]
        nlinarith [mul_le_mul_of_nonneg_left h2 hΔ0]
      have hlen' : ℓ / 2 ≤ q - p := by
        refine le_trans ?_ hlen
        rw [le_div_iff₀ hai]
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ ha.le ha1.le (n := i))
          (show 0 ≤ ℓ / 2 by positivity)]
      have hd1 : η / c + κ * i / a ^ i < q - p := by
        have : Δ < ℓ / 2 := by nlinarith
        linarith
      have hd2 : η / c + κ * i / a ^ i < b1 - b0 := by
        have : Δ < b1 - b0 := by
          have := min_le_right (ℓ * (1 - a) / 2) ((b1 - b0) / 2)
          show D / 2 < _
          linarith [T.h01]
        linarith
      obtain ⟨p', q', hp', hq', hlen'', hvol'⟩ := T.step hg
        ((hseq_meas n).div_const _) (fun z => div_nonneg (T.hseq_nonneg n z) hn'.le) hg0
        (T.P_hbar n hn0) hc (by positivity) (by positivity) hη.le
        (T.lint_err n hn0).le hJ hp hq hvol hd1 hd2
      refine ⟨p', q', hp', hq', ?_, ?_⟩
      · have hX : (ℓ - Δ * (1 - a ^ (i + 1)) / (1 - a)) / a ^ (i + 1) =
            ((ℓ - Δ * (1 - a ^ i) / (1 - a)) / a ^ i - Δ) / a := by
          have h1a : (1:ℝ) - a ≠ 0 := by linarith
          have h2a : a ^ i ≠ 0 := hai.ne'
          have h3a : a ≠ 0 := ha.ne'
          rw [pow_succ]; field_simp; ring
        rw [hX]
        exact le_trans (div_le_div_of_nonneg_right (by linarith) ha.le) hlen''
      · have hac : a * c / 2 = 1 / 4 * (a / 2) ^ (i + 1) := by simp only [c]; ring
        rw [← hac]
        refine hvol'.trans (ENNReal.ofReal_le_ofReal ?_)
        have e1 : 2 * (1 / (n:ℝ)) / (a * c) ≤ κ := by
          have : 2 * (1 / (n:ℝ)) / (a * c) = 2 / (n * a * c) := by field_simp
          rw [this]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hcc (by positivity))
        have e2 : κ ≤ κ / a ^ (i + 1) := by
          rw [le_div_iff₀ (pow_pos ha _)]
          exact mul_le_of_le_one_right hκ.le (pow_le_one₀ ha.le ha1.le)
        have e3 : κ * i / a ^ i / a = κ * i / a ^ (i + 1) := by rw [pow_succ]; field_simp
        rw [e3]
        have e4 : κ * ((i + 1 : ℕ) : ℝ) / a ^ (i + 1) = κ * i / a ^ (i + 1) + κ / a ^ (i + 1) := by
          push_cast; ring
        rw [e4]
        linarith
  obtain ⟨p, q, hp, hq, hlen, -⟩ := inv m le_rfl
  have hΔℓ : Δ * (1 - a ^ m) / (1 - a) ≤ ℓ / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : 1 - a ^ m ≤ 1 := by linarith [pow_pos ha m]
    nlinarith [mul_le_mul_of_nonneg_left h2 hΔ0]
  have : ℓ / 2 / a ^ m ≤ q - p := le_trans (div_le_div_of_nonneg_right (by linarith) ham.le) hlen
  rw [div_le_iff₀ ham] at this
  nlinarith

end Thr

end
end Growth
end Okamoto
