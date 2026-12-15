import Okamoto.Growth5
/-!
# Theorem 19: strict dimension growth above one

For every `1/2 < a < 1` the Okamoto graph has Hausdorff dimension strictly larger
than one.  The counting limit of Theorem 1 is bounded below through the rows of
the outer words: by the visit lemma their logarithmic multiplicities grow
linearly, and the weighted arithmetic–geometric mean inequality converts this
growth into a fixed gain in the row pressure.
-/
namespace Okamoto
namespace Growth
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {a : ℝ}

lemma height_zero (a : ℝ) (n : ℕ) : height a n 0 = a ^ n := by simp [height]

lemma log_nat_add_le (x y : ℕ) :
    Real.log ((x + y : ℕ) : ℝ) ≤ Real.log 2 + Real.log x + Real.log y := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; simp; linarith [Real.log_natCast_nonneg y]
  rcases Nat.eq_zero_or_pos y with hy | hy
  · subst hy; simp; linarith [Real.log_natCast_nonneg x]
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
  rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith

/-- Words above a height lie in two consecutive rows. -/
lemma row_mem (ha : 1 / 2 < a) (ha1 : a < 1) {n : ℕ} {w : Block} (hw : w ∈ W n 0) {y : ℝ}
    (h1 : low a w ≤ y) (h2 : y ≤ low a w + a ^ n) :
    row a n 0 w = ⌊y / a ^ n⌋₊ ∨ row a n 0 w + 1 = ⌊y / a ^ n⌋₊ := by
  have ha0 : 0 < a := by linarith
  have hA : 0 < a ^ n := pow_pos ha0 n
  have hl := low_nonneg ha0 ha1 w
  have hy : 0 ≤ y := hl.trans h1
  simp only [row, height_zero]
  have r1 : ⌊low a w / a ^ n⌋₊ ≤ ⌊y / a ^ n⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right h1 hA.le)
  have r2 : ⌊y / a ^ n⌋₊ ≤ ⌊low a w / a ^ n⌋₊ + 1 := by
    have e1 : (⌊y / a ^ n⌋₊ : ℝ) ≤ y / a ^ n := Nat.floor_le (div_nonneg hy hA.le)
    have e2 : low a w / a ^ n < ⌊low a w / a ^ n⌋₊ + 1 := Nat.lt_floor_add_one _
    have e3 : y / a ^ n ≤ low a w / a ^ n + 1 := by
      rw [div_le_iff₀ hA, add_mul, div_mul_cancel₀ _ hA.ne', one_mul]; exact h2
    have : (⌊y / a ^ n⌋₊ : ℝ) < ⌊low a w / a ^ n⌋₊ + 2 := by linarith
    have : ⌊y / a ^ n⌋₊ < ⌊low a w / a ^ n⌋₊ + 2 := by exact_mod_cast this
    omega
  omega

lemma Ncnt_le (ha : 1 / 2 < a) (ha1 : a < 1) (n : ℕ) (y : ℝ) :
    Ncnt a n y ≤ M a n 0 ⌊y / a ^ n⌋₊ + M a n 0 (⌊y / a ^ n⌋₊ - 1) := by
  classical
  rw [Ncnt, M, M]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro w hw
  obtain ⟨hwW, h1, h2⟩ := Finset.mem_filter.mp hw
  rcases row_mem ha ha1 hwW h1 h2 with h | h
  · exact Finset.mem_union_left _ (mem_fiber.mpr ⟨hwW, h⟩)
  · exact Finset.mem_union_right _ (mem_fiber.mpr ⟨hwW, by omega⟩)

lemma M_eq_zero {n j : ℕ} (hj : j ∉ rows a n 0) : M a n 0 j = 0 := by
  rw [M, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  exact hj (Finset.mem_image.mpr ⟨w, (mem_fiber.mp hw).1, (mem_fiber.mp hw).2⟩)

/-- Upper bound for the mean logarithmic count. -/
theorem lint_phi_le (ha : 1 / 2 < a) (ha1 : a < 1) (n : ℕ) :
    ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (phi a n y) ≤
      ENNReal.ofReal (2 * Real.log 2 + 3 * a ^ n * ∑ j ∈ rows a n 0, Real.log (M a n 0 j)) := by
  have ha0 : 0 < a := by linarith
  have hA : 0 < a ^ n := pow_pos ha0 n
  have hA1 : a ^ n ≤ 1 := pow_le_one₀ ha0.le ha1.le
  set K := ⌊1 / a ^ n⌋₊
  set c : ℕ → ℝ := fun j => Real.log 2 + Real.log (M a n 0 j) + Real.log (M a n 0 (j - 1))
  have c0 : ∀ j, 0 ≤ c j := fun j => by
    simp only [c]; linarith [Real.log_natCast_nonneg (M a n 0 j),
      Real.log_natCast_nonneg (M a n 0 (j - 1)), Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  set Q : ℕ → Set ℝ := fun j => Ico (j * a ^ n) ((j + 1) * a ^ n)
  have hpt : ∀ y ∈ Ico (0:ℝ) 1, ENNReal.ofReal (phi a n y) ≤
      ∑ j ∈ Finset.range (K + 1), (Q j).indicator (fun _ => ENNReal.ofReal (c j)) y := by
    intro y hy
    set j := ⌊y / a ^ n⌋₊
    have hjK : j < K + 1 := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right hy.2.le hA.le))
    have hyQ : y ∈ Q j := by
      refine ⟨?_, ?_⟩
      · rw [← le_div_iff₀ hA]; exact Nat.floor_le (div_nonneg hy.1 hA.le)
      · rw [← div_lt_iff₀ hA]; exact Nat.lt_floor_add_one _
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => (Q i).indicator
      (fun _ => ENNReal.ofReal (c i)) y) (fun i _ => zero_le) (Finset.mem_range.mpr hjK))
    rw [indicator_of_mem hyQ]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [phi, c]
    have h := Ncnt_le ha ha1 n y
    have hN : (Ncnt a n y : ℝ) ≤ ((M a n 0 j + M a n 0 (j - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos (Ncnt a n y) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      linarith [Real.log_natCast_nonneg (M a n 0 j), Real.log_natCast_nonneg (M a n 0 (j - 1)),
        Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
    · exact (Real.log_le_log (by exact_mod_cast h0) hN).trans (log_nat_add_le _ _)
  have hint : ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (phi a n y) ≤
      ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (c j) * ENNReal.ofReal (a ^ n) := by
    calc ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (phi a n y)
        ≤ ∫⁻ y in Ico (0:ℝ) 1, ∑ j ∈ Finset.range (K + 1),
            (Q j).indicator (fun _ => ENNReal.ofReal (c j)) y := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy using hpt y hy
      _ = ∑ j ∈ Finset.range (K + 1), ∫⁻ y in Ico (0:ℝ) 1,
            (Q j).indicator (fun _ => ENNReal.ofReal (c j)) y :=
          lintegral_finsetSum _ fun j _ => measurable_const.indicator measurableSet_Ico
      _ ≤ ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (c j) * ENNReal.ofReal (a ^ n) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [lintegral_indicator_const measurableSet_Ico, Measure.restrict_apply measurableSet_Ico]
          gcongr
          refine (measure_mono inter_subset_left).trans ?_
          rw [Real.volume_Ico]; apply le_of_eq; congr 1; ring
  refine hint.trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => c0 j),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => c0 j)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- arithmetic
  set S := ∑ j ∈ rows a n 0, Real.log (M a n 0 j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Real.log_natCast_nonneg _
  have hsumM : ∑ j ∈ Finset.range (K + 1), Real.log (M a n 0 j) ≤ S := by
    rw [← Finset.sum_filter_of_ne (p := fun j => j ∈ rows a n 0) (fun j _ hne => by
      by_contra hj; exact hne (by rw [M_eq_zero hj]; simp))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.mp hj).2)
      fun j _ _ => Real.log_natCast_nonneg _
  have hsumM' : ∑ j ∈ Finset.range (K + 1), Real.log (M a n 0 (j - 1)) ≤ 2 * S := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.zero_sub]
    have h1 : ∑ i ∈ Finset.range K, Real.log (M a n 0 i) ≤
        ∑ i ∈ Finset.range (K + 1), Real.log (M a n 0 i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.le_succ K))
        fun _ _ _ => Real.log_natCast_nonneg _
    have h2 : Real.log (M a n 0 0) ≤ ∑ i ∈ Finset.range (K + 1), Real.log (M a n 0 i) :=
      Finset.single_le_sum (f := fun i => Real.log (M a n 0 i))
        (fun _ _ => Real.log_natCast_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos K))
    linarith
  have hK : ((K + 1 : ℕ) : ℝ) * a ^ n ≤ 2 := by
    have : (K : ℝ) ≤ 1 / a ^ n := Nat.floor_le (by positivity)
    push_cast
    have := mul_le_mul_of_nonneg_right this hA.le
    rw [div_mul_cancel₀ _ hA.ne'] at this
    linarith
  have hsplit : ∑ j ∈ Finset.range (K + 1), c j = ((K + 1 : ℕ) : ℝ) * Real.log 2 +
      ∑ j ∈ Finset.range (K + 1), Real.log (M a n 0 j) +
      ∑ j ∈ Finset.range (K + 1), Real.log (M a n 0 (j - 1)) := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsplit]
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hsumM hA.le, mul_le_mul_of_nonneg_left hsumM' hA.le,
    mul_le_mul_of_nonneg_right hK l2]

/-- The outer rows cover the unit interval. -/
lemma rows_card_ge (ha : 1 / 2 < a) (ha1 : a < 1) (n : ℕ) :
    1 ≤ 2 * ((rows a n 0).card : ℝ) * a ^ n := by
  classical
  have ha0 : 0 < a := by linarith
  have hA : 0 < a ^ n := pow_pos ha0 n
  set R := rows a n 0
  have hsub : Finset.range ⌈1 / a ^ n⌉₊ ⊆ R ∪ R.image (· + 1) := by
    intro j hj
    have hj' : (j : ℝ) * a ^ n < 1 := by
      have := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
      rw [lt_div_iff₀ hA] at this; exact this
    have hy : (j : ℝ) * a ^ n ∈ Icc (0:ℝ) 1 := ⟨by positivity, hj'.le⟩
    have h1 := one_le_Ncnt ha ha1 n hy
    rw [Ncnt, Finset.one_le_card] at h1
    obtain ⟨w, hw⟩ := h1
    obtain ⟨hwW, h1, h2⟩ := Finset.mem_filter.mp hw
    have hfl : ⌊(j : ℝ) * a ^ n / a ^ n⌋₊ = j := by
      rw [mul_div_cancel_right₀ _ hA.ne', Nat.floor_natCast]
    have hR : row a n 0 w ∈ R := Finset.mem_image_of_mem _ hwW
    rcases row_mem ha ha1 hwW h1 h2 with h | h
    · rw [hfl] at h; rw [← h]; exact Finset.mem_union_left _ hR
    · rw [hfl] at h; rw [← h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hR)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc2 := hc.trans ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le))
  have : (1:ℝ) / a ^ n ≤ 2 * R.card := by
    calc (1:ℝ) / a ^ n ≤ ⌈1 / a ^ n⌉₊ := Nat.le_ceil _
      _ ≤ ((R.card + R.card : ℕ) : ℝ) := by exact_mod_cast hc2
      _ = 2 * R.card := by push_cast; ring
  rw [div_le_iff₀ hA] at this
  linarith

/-- Row pressure through the weighted arithmetic–geometric mean inequality. -/
lemma log_pressure_ge (ha : 1 / 2 < a) (ha1 : a < 1) (n : ℕ) :
    Real.log ((rows a n 0).card) + theta a n 0 / (rows a n 0).card *
      ∑ j ∈ rows a n 0, Real.log (M a n 0 j) ≤ Real.log (pressure a n 0) := by
  set R := rows a n 0
  have hR : 0 < R.card := by
    have := rows_card_ge ha ha1 n
    rcases Nat.eq_zero_or_pos R.card with h | h
    · rw [h] at this; norm_num at this
    · exact h
  have hR' : (0:ℝ) < R.card := by exact_mod_cast hR
  set θ := theta a n 0
  have hM : ∀ j ∈ R, (1:ℝ) ≤ M a n 0 j := fun j hj => by exact_mod_cast M_pos hj
  have hamgm := Real.geom_mean_le_arith_mean_weighted R (fun _ => 1 / (R.card : ℝ))
    (fun j => (M a n 0 j : ℝ) ^ θ) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpos : ∀ j ∈ R, 0 < ((M a n 0 j : ℝ) ^ θ) ^ (1 / (R.card : ℝ)) := fun j hj =>
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by linarith [hM j hj]) _) _
  have hlog := Real.log_le_log (Finset.prod_pos hpos) hamgm
  rw [Real.log_prod (fun j hj => (hpos j hj).ne')] at hlog
  have e1 : ∀ j ∈ R, Real.log (((M a n 0 j : ℝ) ^ θ) ^ (1 / (R.card : ℝ))) =
      1 / R.card * (θ * Real.log (M a n 0 j)) := fun j hj => by
    rw [Real.log_rpow (Real.rpow_pos_of_pos (by linarith [hM j hj]) _),
      Real.log_rpow (by linarith [hM j hj])]
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hlog
  have e2 : 1 / (R.card : ℝ) * ∑ j ∈ R, (M a n 0 j : ℝ) ^ θ = pressure a n 0 / R.card := by
    rw [pressure]; ring
  rw [e2, Real.log_div (by
    have : 0 < pressure a n 0 := Finset.sum_pos (fun j hj => Real.rpow_pos_of_pos
      (by linarith [hM j hj]) _) ⟨_, (Finset.card_pos.mp hR).choose_spec⟩
    exact this.ne') hR'.ne'] at hlog
  have : θ / R.card * ∑ j ∈ R, Real.log (M a n 0 j) =
      1 / R.card * (θ * ∑ j ∈ R, Real.log (M a n 0 j)) := by ring
  rw [this]
  linarith

namespace Thr
variable {b0 b1 : ℝ} (T : Thr a b0 b1)
include T

lemma lint_J_hbar (n : ℕ) (hn : 0 < n) :
    ∫⁻ z in Ico b0 b1, ENNReal.ofReal (hbar a b0 b1 n z) =
      (∑ j ∈ Finset.range n, ∫⁻ z in Ico b0 b1, ENNReal.ofReal (hseq a b0 b1 j z)) *
        ENNReal.ofReal (n:ℝ)⁻¹ := by
  have e : ∀ z, ENNReal.ofReal (hbar a b0 b1 n z) =
      (∑ j ∈ Finset.range n, ENNReal.ofReal (hseq a b0 b1 j z)) * ENNReal.ofReal (n:ℝ)⁻¹ := by
    intro z
    rw [hbar, div_eq_mul_inv, ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => T.hseq_nonneg j z),
      ENNReal.ofReal_sum_of_nonneg fun j _ => T.hseq_nonneg j z]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum (f := fun j z => ENNReal.ofReal (hseq a b0 b1 j z)) _
      fun j _ => (ENNReal.measurable_ofReal.comp (hseq_meas j))]

/-- Linear growth of the mean logarithmic count. -/
theorem mean_log_count : ∃ η > (0:ℝ), ∃ N0 : ℕ, ∀ n ≥ N0, 0 < n ∧
    Real.log 2 * (n * η) ≤ 2 * Real.log 2 + 3 * a ^ n * ∑ j ∈ rows a n 0, Real.log (M a n 0 j) := by
  obtain ⟨η, hη, N0, hv⟩ := T.visits
  refine ⟨η, hη, N0 + 1, fun n hn => ⟨by omega, ?_⟩⟩
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  set X := ∑ j ∈ Finset.range n, ∫⁻ z in Ico b0 b1, ENNReal.ofReal (hseq a b0 b1 j z)
  have h1 := hv n (by omega)
  rw [T.lint_J_hbar n hn0] at h1
  have h2 : ENNReal.ofReal (n * η) ≤ X := by
    rw [ENNReal.ofReal_mul hn'.le]
    calc ENNReal.ofReal n * ENNReal.ofReal η ≤ ENNReal.ofReal n * (X * ENNReal.ofReal (n:ℝ)⁻¹) := by
          gcongr
      _ = X := by
          rw [mul_comm, mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hn'.ne',
            ENNReal.ofReal_one, mul_one]
  have h3 := T.lint_phi_ge n 0
  have h0 : ∀ y, hseq a b0 b1 0 y = 1 := fun y => rfl
  simp only [zero_add, h0, one_mul] at h3
  have h4 := (mul_le_mul_of_nonneg_left h2 (zero_le (a := ENNReal.ofReal (Real.log 2)))).trans
    (h3.trans (lint_phi_le T.ha T.ha1 n))
  rw [← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num)),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg zero_le_two
      (Real.log_nonneg (by norm_num))) (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg T.apos.le n)) (Finset.sum_nonneg fun j _ => Real.log_natCast_nonneg (M a n 0 j))))] at h4
  exact h4

end Thr

/-- **Theorem 19.** For every `1/2 < a < 1` the graph has Hausdorff dimension
strictly larger than one. -/
theorem growth (ha : 1 / 2 < a) (ha1 : a < 1) : 1 < dimH (graph a) := by
  have ha0 : 0 < a := by linarith
  have T : Thr a ((2 - a) / 3) ((1 + a) / 3) :=
    ⟨ha, ha1, by linarith, by linarith, by linarith⟩
  obtain ⟨η, hη, N0, hmain⟩ := T.mean_log_count
  have hL : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha0 ha1)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set L := -Real.log a
  set c := η * Real.log 2 / (6 * Real.log 3)
  set C := Real.log 2 / L + Real.log 2 / (3 * Real.log 3)
  have hc : 0 < c := by positivity
  have hLX : L < Real.log 3 := by
    simp only [L]
    rw [← Real.log_inv]
    exact Real.log_lt_log (by positivity) (by rw [inv_lt_comm₀ ha0 (by norm_num)]; linarith)
  -- the lower bound for the counting quantities
  have hD : ∀ n ≥ N0, 1 + c - C / n ≤ D a n := by
    intro n hn
    obtain ⟨hn0, hcount⟩ := hmain n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    have hA : 0 < a ^ n := pow_pos ha0 n
    set R := rows a n 0
    set S := ∑ j ∈ R, Real.log (M a n 0 j)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Real.log_natCast_nonneg _
    have hR1 := rows_card_ge ha ha1 n
    have hR2 : (R.card : ℝ) * a ^ n ≤ 2 := by
      have := rows_card ha ha1 (Nat.zero_le n) (a := a)
      rwa [height_zero] at this
    have hRpos : (0:ℝ) < R.card := by
      rcases Nat.eq_zero_or_pos R.card with h | h
      · rw [h] at hR1; norm_num at hR1
      · exact_mod_cast h
    have hY : Y a n 0 = n * L := by
      simp only [Y, height_zero, Real.log_pow, L]; ring
    have hX : X n = n * Real.log 3 := rfl
    have hYX : Y a n 0 < X n := by
      rw [hY, hX]; exact mul_lt_mul_of_pos_left hLX hn'
    have hθ : theta a n 0 = L / Real.log 3 := by
      rw [theta, hY, hX]; field_simp
    have hP := log_pressure_ge ha ha1 n
    rw [hθ] at hP
    have hlogR : n * L - Real.log 2 ≤ Real.log R.card := by
      have : 1 / (2 * a ^ n) ≤ (R.card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h := Real.log_le_log (by positivity) this
      rw [Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_mul (by norm_num)
        hA.ne', Real.log_pow] at h
      simp only [L]; linarith
    have hSR : S / R.card ≥ (Real.log 2 * (n * η) - 2 * Real.log 2) / 6 := by
      rw [ge_iff_le, le_div_iff₀ hRpos]
      nlinarith [mul_le_mul_of_nonneg_left hR2 hS0]
    have hcontr : contribution a n 0 = Real.log (pressure a n 0) / Y a n 0 := by
      simp [contribution, hYX]
    have hDc : contribution a n 0 ≤ D a n :=
      le_max_of_le_right (Finset.le_sup' (contribution a n) (Finset.mem_range.mpr (Nat.succ_pos n)))
    refine le_trans ?_ hDc
    rw [hcontr, hY, le_div_iff₀ (by positivity)]
    have e1 : L / Real.log 3 / R.card * S = L / Real.log 3 * (S / R.card) := by ring
    rw [e1] at hP
    have h5 := mul_le_mul_of_nonneg_left hSR.le (show 0 ≤ L / Real.log 3 by positivity)
    have e2 : (1 + c - C / n) * (n * L) = n * L + η * Real.log 2 / (6 * Real.log 3) * n * L -
        Real.log 2 - Real.log 2 / (3 * Real.log 3) * L := by
      simp only [c, C]; field_simp; ring
    rw [e2]
    have e3 : L / Real.log 3 * ((Real.log 2 * (n * η) - 2 * Real.log 2) / 6) =
        η * Real.log 2 / (6 * Real.log 3) * n * L - Real.log 2 / (3 * Real.log 3) * L := by
      field_simp; ring
    linarith
  -- pass to the limit
  have hlim := dimension_limit ha ha1
  have hlow : Tendsto (fun n : ℕ => 1 + c - C / n) atTop (𝓝 (1 + c)) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat C).const_sub (1 + c)
    simpa using this
  have hge : 1 + c ≤ (dimH (graph a)).toReal :=
    le_of_tendsto_of_tendsto hlow hlim (eventually_atTop.mpr ⟨N0, hD⟩)
  have hfin := dim_finite ha ha1
  rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)


end
end Growth
end Okamoto
