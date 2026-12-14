import Okamoto.AssouadLow
import Okamoto.SliceLower

/-! # Corollary 17: the Assouad dimension at the golden parameter

For `g² + g = 1` the multiplicities `m_n(y)` (`mcount g n y`) satisfy a
three-branch recursion through the inverses `y ↦ y/g`, `y ↦ (g-y)/g³`,
`y ↦ (y-g²)/g`.  Only on `C = [g², g]` are all three branches available.
With `u > 1` the root of `u³ = u² + 2` this gives `L_n ≤ 20 uⁿ` and
`m_n(1/2) ≥ u^{n-2}`, so `ρ = u`, and the level set at height `1/2` has
dimension `log u / log 3`, the largest possible. -/

namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

variable {a : ℝ}

open Classical in
lemma card_ext_eq (ha : 0 < a) (hh : a ≠ 1/2) (u : Block) (k : ℕ) (y : ℝ) :
    ((words k).filter (fun v => y ∈ J a (u ++ v))).card =
      mcount a k ((y - V a u 0) / sl a u) := by
  set z0 := (y - V a u 0) / sl a u with hz0
  have hz : ∀ t, V a u t = y ↔ t = z0 := by
    intro t
    rw [V_affine, hz0, eq_div_iff (sl_ne ha hh u)]
    constructor <;> intro h <;> linarith
  unfold mcount
  congr 1
  apply Finset.filter_congr
  intro v _
  rw [mem_J_iff, mem_J_iff]
  simp only [V_append]
  constructor
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (hz _).mp h⟩
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (hz _).mpr h⟩

open Classical in
/-- The multiplicity recursion through the three inverse branches. -/
lemma mcount_succ (ha : 0 < a) (hh : a ≠ 1/2) (n : ℕ) (y : ℝ) :
    mcount a (n+1) y = ∑ i : Digit, mcount a n ((y - vert a i 0) / coeff a i) := by
  have h1 : mcount a (n+1) y =
      ∑ i : Digit, ((words n).filter (fun v => y ∈ J a ([i] ++ v))).card := by
    unfold mcount
    rw [Finset.card_filter, words, Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]; rfl
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [card_ext_eq ha hh]
  simp [V, sl]

lemma mcount_eq_zero (ha : 0 < a) (ha1 : a < 1) {n : ℕ} {z : ℝ} (hz : z ∉ I) :
    mcount a n z = 0 := by
  classical
  unfold mcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun w _ h => hz (J_sub ha ha1 w h)

lemma one_le_mcount (ha : 0 < a) (ha1 : a < 1) (n : ℕ) {z : ℝ} (hz : z ∈ I) :
    1 ≤ mcount a n z := by
  classical
  rw [← fn_surj ha ha1] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨w, hw, t, ht, rfl⟩ := H_surj n hx
  have hJ : fn a (H w t) ∈ J a w := by
    rw [fn_word ha ha1 w ht, mem_J_iff]; exact ⟨fn a t, fn_mem ha ha1 ht, rfl⟩
  unfold mcount
  exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hJ⟩⟩

lemma mcount_zero_of_mem (ha : 0 < a) (ha1 : a < 1) {z : ℝ} (hz : z ∈ I) :
    mcount a 0 z = 1 := by
  classical
  refine le_antisymm ?_ (one_le_mcount ha ha1 0 hz)
  unfold mcount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Lower bound on a slice dimension from explicit multiplicity counts at a
fixed height (the prefix-mass argument of Theorem 16 at a fixed height). -/
theorem slice_dim_ge_of_counts (ha : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (y : ℝ)
    {u C0 c0 : ℝ} (hu1 : 1 < u) (hu3 : u ≤ 3) (hc0 : 0 < c0)
    (hup : ∀ m, (Lmax a m : ℝ) ≤ C0 * u^m) (hlow : ∀ n, c0 * u^n ≤ mcount a n y) :
    ENNReal.ofReal (log u / log 3) ≤ dimH (slice a y) := by
  classical
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hlu : 0 < log u := log_pos hu1
  have hu0 : 0 < u := by linarith
  set d := log u / log 3 with hd_def
  have hd : 0 < d := div_pos hlu hl3
  have hd1 : d ≤ 1 := by rw [div_le_one hl3]; exact log_le_log hu0 hu3
  have hC0 : 1 ≤ C0 := by
    have h := hup 0
    have h1 : (1:ℝ) ≤ Lmax a 0 := by exact_mod_cast one_le_Lmax 0
    simp only [pow_zero, mul_one] at h; linarith
  set C := 12 * C0 / c0 + 2 with hC_def
  have hCpos : 0 < 12 * C0 / c0 := by positivity
  refine le_dimH_of_samples (isCompact_slice ha ha1 y) hd (C := C) (by positivity) ?_
  intro V hV hKV δ hδ
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((mesh_tendsto).eventually (ge_mem_nhds hδ))
  replace hn := hn n le_rfl
  set F := (words n).filter (fun w => y ∈ J a w)
  have hFcard : F.card = mcount a n y := rfl
  have hFpos : (0:ℝ) < F.card := by
    rw [hFcard]; exact (mul_pos hc0 (pow_pos hu0 n)).trans_le (hlow n)
  have hpt : ∀ w : Block, ∃ x : ℝ, y ∈ J a w → x ∈ H w '' I ∧ x ∈ I ∧ fn a x = y := by
    intro w
    by_cases hw : y ∈ J a w
    · have := cylinder_range ha ha1 w
      rw [show Icc (low a w) (low a w + scale a w) = J a w from rfl] at this
      rw [← this] at hw
      obtain ⟨t, ht, hft⟩ := hw
      exact ⟨H w t, fun _ => ⟨⟨t, ht, rfl⟩, H_mem w ht, hft⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose xw hxw using hpt
  set T := F.image xw
  set wt : ℝ → ℝ := fun x => ((F.filter (fun w => xw w = x)).card : ℝ) / F.card
  have hfib : ∀ T' : Finset ℝ, T' ⊆ T →
      ∑ x ∈ T', ((F.filter (fun w => xw w = x)).card : ℝ) =
        ((F.filter (fun w => xw w ∈ T')).card : ℝ) := by
    intro T' _
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact_mod_cast Finset.sum_ite_eq T' (xw w) (fun _ => (1:ℕ))
  refine ⟨T, wt, fun x _ => by positivity, ?_, ?_, ?_⟩
  · simp only [wt, ← Finset.sum_div]
    rw [hfib T le_rfl, div_eq_one_iff_eq hFpos.ne',
      Finset.filter_true_of_mem fun w hw => Finset.mem_image_of_mem xw hw]
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hxI, hfx⟩ := hxw w (Finset.mem_filter.mp hw).2
    exact hKV ⟨hxI, hfx⟩
  · intro z r hr hr1
    have hr0 : 0 < r := hδ.trans_le hr
    have hsum : ∑ x ∈ T.filter (fun x => dist x z < r), wt x =
        ((F.filter (fun w => dist (xw w) z < r)).card : ℝ) / F.card := by
      simp only [wt, ← Finset.sum_div]
      rw [hfib _ (Finset.filter_subset _ _)]
      congr 3
      apply Finset.filter_congr
      intro w hw
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_image_of_mem xw hw)
    rw [hsum]
    have hCr : 2 * r^d ≤ C * r^d := by
      have := rpow_nonneg hr0.le d
      nlinarith
    by_cases hbig : 1 < 2 * r
    · have hcnt : ((F.filter (fun w => dist (xw w) z < r)).card : ℝ) ≤ F.card := by
        exact_mod_cast Finset.card_filter_le _ _
      have : (1:ℝ)/2 ≤ r^d := by
        calc (1:ℝ)/2 = (1/2)^(1:ℝ) := by norm_num
          _ ≤ (1/2)^d := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hd1
          _ ≤ r^d := rpow_le_rpow (by norm_num) (by linarith) hd.le
      calc _ ≤ (1:ℝ) := by rw [div_le_one hFpos]; exact hcnt
        _ ≤ 2 * r^d := by linarith
        _ ≤ C * r^d := hCr
    · push Not at hbig
      obtain ⟨k, hk1, hk2⟩ := exists_pow_scale hr0 hbig
      have hkn : k ≤ n := by
        by_contra hlt; push Not at hlt
        have : mesh k ≤ mesh n := by
          unfold mesh
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) hlt.le)
        linarith [mesh_pos k]
      have hcnt := count_ball_le ha ha1 hh hkn hk1 y z xw (fun w _ hw => (hxw w hw).1)
      rw [show (words n).filter (fun w => y ∈ J a w ∧ dist (xw w) z < r) =
        F.filter (fun w => dist (xw w) z < r) by rw [Finset.filter_filter]] at hcnt
      have hcntR : ((F.filter (fun w => dist (xw w) z < r)).card : ℝ) ≤ 2 * (C0 * u^(n-k)) := by
        have h1 : ((F.filter (fun w => dist (xw w) z < r)).card : ℝ) ≤ 2 * (Lmax a (n-k) : ℝ) := by
          exact_mod_cast hcnt
        linarith [hup (n-k)]
      have hun : u^n = u^(n-k) * u^k := by rw [← pow_add, Nat.sub_add_cancel hkn]
      have hratio : ((F.filter (fun w => dist (xw w) z < r)).card : ℝ) / F.card ≤
          (2 * C0 / c0) * (1 / u^k) := by
        rw [div_le_iff₀ hFpos]
        have hF : c0 * u^n ≤ F.card := by rw [hFcard]; exact hlow n
        have heq : (2 * C0 / c0) * (1 / u^k) * (c0 * u^n) = 2 * (C0 * u^(n-k)) := by
          rw [hun]; field_simp
        have hpos : 0 ≤ (2 * C0 / c0) * (1 / u^k) := by positivity
        calc _ ≤ 2 * (C0 * u^(n-k)) := hcntR
          _ = (2 * C0 / c0) * (1 / u^k) * (c0 * u^n) := heq.symm
          _ ≤ (2 * C0 / c0) * (1 / u^k) * F.card := mul_le_mul_of_nonneg_left hF hpos
      have h3d : (3:ℝ)^d = u := by
        rw [rpow_def_of_pos (by norm_num), hd_def, mul_div_cancel₀ _ hl3.ne', exp_log hu0]
      have hmk : (mesh k)^d = 1 / u^k := by
        rw [mesh, div_rpow zero_le_one (by positivity), one_rpow, ← rpow_natCast,
          ← rpow_mul (by norm_num), mul_comm (k:ℝ) d, rpow_mul (by norm_num), h3d, rpow_natCast]
      have hexp : 1 / u^k ≤ 6 * r^d := by
        rw [← hmk]
        calc (mesh k)^d ≤ (6*r)^d := rpow_le_rpow (mesh_pos k).le hk2.le hd.le
          _ = 6^d * r^d := mul_rpow (by norm_num) hr0.le
          _ ≤ 6^(1:ℝ) * r^d := mul_le_mul_of_nonneg_right
                (rpow_le_rpow_of_exponent_le (by norm_num) hd1) (rpow_nonneg hr0.le d)
          _ = 6 * r^d := by norm_num
      have hpos : 0 ≤ 2 * C0 / c0 := by positivity
      calc _ ≤ (2 * C0 / c0) * (1 / u^k) := hratio
        _ ≤ (2 * C0 / c0) * (6 * r^d) := mul_le_mul_of_nonneg_left hexp hpos
        _ = (12 * C0 / c0) * r^d := by ring
        _ ≤ C * r^d := by
          have := rpow_nonneg hr0.le d
          rw [hC_def]; nlinarith

/-! ## The golden parameter -/

lemma u_ge {u : ℝ} (hu1 : 1 < u) (hu : u^3 = u^2 + 2) : 1.4 ≤ u := by
  by_contra h; push Not at h
  nlinarith [mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr hu1)) (show (0:ℝ) < 1.4 + u by linarith)]

lemma u_le {u : ℝ} (hu1 : 1 < u) (hu : u^3 = u^2 + 2) : u ≤ 3 := by
  by_contra h; push Not at h
  nlinarith [mul_pos (mul_pos (sub_pos.mpr h) (show (0:ℝ) < u + 3 by linarith))
    (show (0:ℝ) < u - 1 by linarith)]

/-- The growth constant of Corollary 17 exists. -/
lemma exists_u : ∃ u : ℝ, 1 < u ∧ u^3 = u^2 + 2 := by
  have hc : ContinuousOn (fun u : ℝ => u^3 - u^2 - 2) (Icc 1 2) := by fun_prop
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hc
    (show (0:ℝ) ∈ Icc ((1:ℝ)^3 - 1^2 - 2) (2^3 - 2^2 - 2) by norm_num)
  simp only at hu0
  refine ⟨u, ?_, by linarith⟩
  rcases hu.1.lt_or_eq with h | h
  · exact h
  · subst h; norm_num at hu0

section Golden

variable {g : ℝ} (hg : 0 < g) (he : g^2 + g = 1)
include hg he

lemma gb : 0.618 < g ∧ g < 0.6181 := by constructor <;> nlinarith

/-- The golden multiplicity recursion. -/
lemma grec (n : ℕ) (y : ℝ) :
    mcount g (n+1) y = mcount g n ((1+g)*y) + mcount g n ((3+2*g)*(g-y)) +
      mcount g n ((1+g)*(y-(1-g))) := by
  obtain ⟨g1, g2⟩ := gb hg he
  have hh : g ≠ 1/2 := by intro h; linarith
  have h12 : 1 - 2*g ≠ 0 := by intro h; linarith
  rw [mcount_succ hg hh, Fin.sum_univ_three]
  have v0 : vert g 0 0 = 0 := by simp [vert]
  have v1 : vert g 1 0 = g := by simp [vert]
  have v2 : vert g 2 0 = 1 - g := by simp [vert]
  have c0 : coeff g 0 = g := by simp [coeff]
  have c1 : coeff g 1 = 1 - 2*g := by simp [coeff]
  have c2 : coeff g 2 = g := by simp [coeff]
  have e0 : (y - 0) / g = (1+g)*y := by rw [div_eq_iff hg.ne']; grind
  have e1 : (y - g) / (1 - 2*g) = (3+2*g)*(g-y) := by rw [div_eq_iff h12]; grind
  have e2 : (y - (1 - g)) / g = (1+g)*(y-(1-g)) := by rw [div_eq_iff hg.ne']; grind
  rw [v0, v1, v2, c0, c1, c2, e0, e1, e2]

lemma gzero {n : ℕ} {z : ℝ} (hz : z < 0 ∨ 1 < z) : mcount g n z = 0 := by
  obtain ⟨g1, g2⟩ := gb hg he
  refine mcount_eq_zero hg (by linarith) fun h => ?_
  rcases hz with hz | hz <;> linarith [h.1, h.2]

/-- Below `C` only the branch `y ↦ y/g` is available. -/
lemma forced_low {n : ℕ} {y : ℝ} (hy : y < 1 - g) :
    mcount g (n+1) y = mcount g n ((1+g)*y) := by
  obtain ⟨g1, g2⟩ := gb hg he
  have h1 : (3+2*g)*(2*g-1) = 1 := by grind
  have p1 : 1 < (3+2*g)*(g-y) := by
    nlinarith [mul_lt_mul_of_pos_left (show 2*g-1 < g-y by linarith) (show 0 < 3+2*g by linarith)]
  have p2 : (1+g)*(y-(1-g)) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [grec hg he, gzero hg he (Or.inr p1), gzero hg he (Or.inl p2)]; simp

/-- Above `C` only the branch `y ↦ (y-g²)/g` is available. -/
lemma forced_high {n : ℕ} {y : ℝ} (hy : g < y) :
    mcount g (n+1) y = mcount g n ((1+g)*(y-(1-g))) := by
  obtain ⟨g1, g2⟩ := gb hg he
  have p0 : 1 < (1+g)*y := by
    nlinarith [mul_lt_mul_of_pos_left hy (show 0 < 1+g by linarith)]
  have p1 : (3+2*g)*(g-y) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [grec hg he, gzero hg he (Or.inr p0), gzero hg he (Or.inl p1)]; simp

/-- At the endpoints of `C` the multiplicity grows linearly: `m_k = 2k+1`. -/
lemma gbd (k : ℕ) : mcount g k g = 2*k+1 ∧ mcount g k (1-g) = 2*k+1 := by
  obtain ⟨g1, g2⟩ := gb hg he
  have ha1 : g < 1 := by linarith
  have h0 : ∀ k, mcount g k 0 = 1 := by
    intro k
    induction k with
    | zero => exact mcount_zero_of_mem hg ha1 ⟨le_rfl, zero_le_one⟩
    | succ k ih => rw [forced_low hg he (by linarith), mul_zero, ih]
  have h1 : ∀ k, mcount g k 1 = 1 := by
    intro k
    induction k with
    | zero => exact mcount_zero_of_mem hg ha1 ⟨zero_le_one, le_rfl⟩
    | succ k ih =>
      rw [forced_high hg he (by linarith), show (1+g)*(1-(1-g)) = 1 by grind, ih]
  induction k with
  | zero =>
    exact ⟨mcount_zero_of_mem hg ha1 ⟨hg.le, ha1.le⟩,
      mcount_zero_of_mem hg ha1 ⟨by linarith, by linarith⟩⟩
  | succ k ih =>
    constructor
    · rw [grec hg he, show (1+g)*g = 1 by grind, sub_self, mul_zero,
        show (1+g)*(g-(1-g)) = 1-g by grind, h0, h1, ih.2]; ring
    · rw [grec hg he, show (1+g)*(1-g) = g by grind, show (3+2*g)*(g-(1-g)) = 1 by grind,
        sub_self, mul_zero, h0, h1, ih.1]; ring

/-- Inside `C`: one middle branch and two outer branches, each forced once more. -/
lemma interior_split {n : ℕ} {y : ℝ} (h1 : 1 - g < y) (h2 : y < g) :
    mcount g (n+3) y = mcount g (n+2) ((3+2*g)*(g-y)) +
      mcount g (n+1) (g*(1-(3+2*g)*(g-y)) + (1-g)) +
      mcount g (n+1) (g*(1-(3+2*g)*(g-y))) := by
  obtain ⟨g1, g2⟩ := gb hg he
  have hA : g < (1+g)*y := by
    nlinarith [mul_lt_mul_of_pos_left h1 (show 0 < 1+g by linarith)]
  have hB : (1+g)*(y-(1-g)) < 1 - g := by
    nlinarith [mul_lt_mul_of_pos_left h2 (show 0 < 1+g by linarith)]
  rw [grec hg he (n+2) y, forced_high hg he hA, forced_low hg he hB]
  have eA : (1+g)*((1+g)*y - (1-g)) = g*(1-(3+2*g)*(g-y)) + (1-g) := by grind
  have eB : (1+g)*((1+g)*(y-(1-g))) = g*(1-(3+2*g)*(g-y)) := by grind
  rw [eA, eB]; ring

/-- When the middle branch lands inside `C`, both outer branches return to `1 - t`. -/
lemma interior_a {n : ℕ} {y : ℝ} (h1 : 1 - g < y) (h2 : y < g)
    (ht1 : 1 - g < (3+2*g)*(g-y)) (ht2 : (3+2*g)*(g-y) < g) :
    mcount g (n+3) y = mcount g (n+2) ((3+2*g)*(g-y)) +
      2 * mcount g n (1 - (3+2*g)*(g-y)) := by
  obtain ⟨g1, g2⟩ := gb hg he
  rw [interior_split hg he h1 h2]
  obtain ⟨t, ht⟩ : ∃ t, (3+2*g)*(g-y) = t := ⟨_, rfl⟩
  rw [ht] at ht1 ht2 ⊢
  have hB : g*(1-t) < 1 - g := by nlinarith
  have hA : g < g*(1-t) + (1-g) := by nlinarith
  rw [forced_high hg he hA, forced_low hg he hB]
  have eA : (1+g)*(g*(1-t) + (1-g) - (1-g)) = 1 - t := by grind
  have eB : (1+g)*(g*(1-t)) = 1 - t := by grind
  rw [eA, eB]; ring

/-- The recursion `m_{n+3}(1/2) = m_{n+2}(1/2) + 2 m_n(1/2)`. -/
lemma half_rec (n : ℕ) :
    mcount g (n+3) (1/2) = mcount g (n+2) (1/2) + 2 * mcount g n (1/2) := by
  obtain ⟨g1, g2⟩ := gb hg he
  have ht : (3+2*g)*(g-1/2) = 1/2 := by grind
  rw [interior_a hg he (by linarith) (by linarith) (by rw [ht]; linarith) (by rw [ht]; linarith),
    ht]
  norm_num

/-- Upper bound `L_n ≤ 20 uⁿ - 2n - 9`, absorbing the linear boundary costs. -/
theorem gold_upper {u : ℝ} (hu1 : 1 < u) (hu : u^3 = u^2 + 2) :
    ∀ n y, (mcount g n y : ℝ) ≤ 20 * u^n - 2*n - 9 := by
  obtain ⟨g1, g2⟩ := gb hg he
  have hu14 := u_ge hu1 hu
  set F : ℕ → ℝ := fun k => 20 * u^k - 2*k - 9 with hF
  have hpow1 : ∀ k : ℕ, 1 ≤ u^k := fun k => one_le_pow₀ hu1.le
  have bern : ∀ k : ℕ, 1 + k * (u - 1) ≤ u^k := fun k => by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ u - 1 by linarith) k
    simpa using this
  have F_bd : ∀ k : ℕ, (2*k+1 : ℝ) ≤ F k := fun k => by
    have := bern k
    have hk : (0:ℝ) ≤ k := k.cast_nonneg
    simp only [hF]; nlinarith
  have F_mono : ∀ k : ℕ, F k ≤ F (k+1) := fun k => by
    have := hpow1 k
    simp only [hF]; push_cast; rw [pow_succ]; nlinarith
  have F_a : ∀ m : ℕ, F (m+2) + 2 * F m ≤ F (m+3) := fun m => by
    have e : u^(m+3) = u^(m+2) + 2 * u^m := by rw [pow_add, pow_add, hu]; ring
    have hm : (0:ℝ) ≤ m := m.cast_nonneg
    simp only [hF]; push_cast; rw [e]; linarith
  have F_b : ∀ m : ℕ, 2 * F (m+1) + F m + (2*m+5) ≤ F (m+3) := fun m => by
    have e : u^(m+3) - 2 * u^(m+1) - u^m = u^m * (u-1)^2 := by
      rw [pow_add, pow_add]; linear_combination u^m * hu
    have hsq : 0 ≤ u^m * (u-1)^2 := by positivity
    have hm : (0:ℝ) ≤ m := m.cast_nonneg
    simp only [hF]; push_cast; nlinarith
  have F_nn : ∀ k : ℕ, 0 ≤ F k := fun k => by
    have := F_bd k; have hk : (0:ℝ) ≤ k := k.cast_nonneg; linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y
  show (mcount g n y : ℝ) ≤ F n
  rcases (show n < 3 ∨ 3 ≤ n by omega) with hn | hn
  · have hb : (mcount g n y : ℝ) ≤ 3^n := by
      exact_mod_cast (mcount_le_Lmax n y).trans (Lmax_le n)
    interval_cases n
    · have h0 : (mcount g 0 y : ℝ) ≤ 1 := by simpa using hb
      simp only [hF, pow_zero, Nat.cast_zero]; linarith
    · simp only [hF]; norm_num; nlinarith [hb, show ((3:ℝ))^1 = 3 by norm_num]
    · simp only [hF]; norm_num; nlinarith [hb, show ((3:ℝ))^2 = 9 by norm_num]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have IH : ∀ k, k < m + 3 → ∀ z, (mcount g k z : ℝ) ≤ F k := fun k hk z => ih k hk z
  rcases lt_trichotomy y (1-g) with hy | hy | hy
  · have h := forced_low hg he (n := m+2) hy
    rw [show m+2+1 = m+3 from rfl] at h
    rw [h]; exact (IH (m+2) (by omega) _).trans (F_mono (m+2))
  · rw [hy, (gbd hg he (m+3)).2]; push_cast; exact_mod_cast F_bd (m+3)
  rcases lt_trichotomy y g with hy' | hy' | hy'
  · obtain ⟨t, ht⟩ : ∃ t, (3+2*g)*(g-y) = t := ⟨_, rfl⟩
    by_cases hint : 1 - g < t ∧ t < g
    · rw [interior_a hg he hy hy' (by rw [ht]; exact hint.1) (by rw [ht]; exact hint.2), ht]
      push_cast
      have := IH (m+2) (by omega) t
      have := IH m (by omega) (1 - t)
      linarith [F_a m]
    · rw [interior_split hg he hy hy', ht]
      push_cast
      have hT : (mcount g (m+2) t : ℝ) ≤ F (m+1) + (2*m+5) := by
        rcases lt_trichotomy t (1-g) with h | h | h
        · have h' := forced_low hg he (n := m+1) h
          rw [show m+1+1 = m+2 from rfl] at h'
          rw [h']
          have hm : (0:ℝ) ≤ m := m.cast_nonneg
          linarith [IH (m+1) (by omega) ((1+g)*t)]
        · rw [h, (gbd hg he (m+2)).2]; push_cast; linarith [F_nn (m+1)]
        · have hgt : g ≤ t := by
            by_contra hc; push Not at hc; exact hint ⟨h, hc⟩
          rcases hgt.lt_or_eq with h2 | h2
          · have h' := forced_high hg he (n := m+1) h2
            rw [show m+1+1 = m+2 from rfl] at h'
            rw [h']
            have hm : (0:ℝ) ≤ m := m.cast_nonneg
            linarith [IH (m+1) (by omega) ((1+g)*(t-(1-g)))]
          · rw [← h2, (gbd hg he (m+2)).1]; push_cast; linarith [F_nn (m+1)]
      have hAB : (mcount g (m+1) (g*(1-t) + (1-g)) : ℝ) + mcount g (m+1) (g*(1-t)) ≤
          F (m+1) + F m := by
        by_cases hB : g*(1-t) < 1 - g
        · rw [forced_low hg he hB]
          linarith [IH (m+1) (by omega) (g*(1-t) + (1-g)), IH m (by omega) ((1+g)*(g*(1-t)))]
        · push Not at hB
          have hA : g < g*(1-t) + (1-g) := by linarith
          rw [forced_high hg he hA]
          linarith [IH (m+1) (by omega) (g*(1-t)),
            IH m (by omega) ((1+g)*(g*(1-t) + (1-g)-(1-g)))]
      linarith [F_b m]
  · rw [hy', (gbd hg he (m+3)).1]; push_cast; exact_mod_cast F_bd (m+3)
  · have h := forced_high hg he (n := m+2) hy'
    rw [show m+2+1 = m+3 from rfl] at h
    rw [h]; exact (IH (m+2) (by omega) _).trans (F_mono (m+2))

/-- Lower bound `m_n(1/2) ≥ u^{n-2}` from the exact recursion at height `1/2`. -/
theorem gold_lower {u : ℝ} (hu1 : 1 < u) (hu : u^3 = u^2 + 2) :
    ∀ n, u^n / u^2 ≤ (mcount g n (1/2) : ℝ) := by
  obtain ⟨g1, g2⟩ := gb hg he
  have hu0 : 0 < u := by linarith
  have h12 : (1/2:ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases (show n < 3 ∨ 3 ≤ n by omega) with hn | hn
  · have h1 : (1:ℝ) ≤ mcount g n (1/2) := by
      exact_mod_cast one_le_mcount hg (by linarith) n h12
    have : u^n ≤ u^2 := pow_le_pow_right₀ hu1.le (by omega)
    rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos hu0 2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [half_rec hg he]; push_cast
  have e : u^(m+3) = u^(m+2) + 2 * u^m := by rw [pow_add, pow_add, hu]; ring
  have i1 := ih (m+2) (by omega)
  have i2 := ih m (by omega)
  rw [e, add_div, mul_div_assoc]; linarith

/-- `ρ = u` at the golden parameter. -/
theorem lrate_gold {u : ℝ} (hu1 : 1 < u) (hu : u^3 = u^2 + 2) : lrate g = log u := by
  obtain ⟨g1, g2⟩ := gb hg he
  have ha1 : g < 1 := by linarith
  have hh : g ≠ 1/2 := by intro h; linarith
  have hu0 : 0 < u := by linarith
  have hL : ∀ n, (Lmax g n : ℝ) ≤ 20 * u^n := by
    intro n
    obtain ⟨w, -, hw⟩ := exists_Lmax (a := g) n
    rw [← hw]
    have := gold_upper hg he hu1 hu n (low g w)
    have : (0:ℝ) ≤ 2*n + 9 := by positivity
    linarith
  have hl : ∀ n, u^n / u^2 ≤ (Lmax g n : ℝ) := fun n =>
    (gold_lower hg he hu1 hu n).trans (by exact_mod_cast mcount_le_Lmax n (1/2))
  apply le_antisymm
  · have key : ∀ n : ℕ, 1 ≤ n → lrate g ≤ log 20 / n + log u := by
      intro n hn
      have h := lrate_le hg ha1 hh (show n ≠ 0 by omega)
      have hlog := log_le_log (Lmax_pos' n) (hL n)
      rw [log_mul (by norm_num) (by positivity), log_pow] at hlog
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      calc lrate g ≤ log (Lmax g n) / n := h
        _ ≤ (log 20 + n * log u) / n := div_le_div_of_nonneg_right hlog hn0.le
        _ = log 20 / n + log u := by field_simp
    have hlim : Tendsto (fun n : ℕ => log 20 / n + log u) atTop (𝓝 (0 + log u)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add_const _
    rw [zero_add] at hlim
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, key⟩)
  · have key : ∀ n : ℕ, 1 ≤ n → log u - 2 * log u / n ≤ log (Lmax g n) / n := by
      intro n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      have hlog := log_le_log (by positivity) (hl n)
      rw [log_div (by positivity) (by positivity), log_pow, log_pow] at hlog
      have he' : (log u - 2 * log u / n) * n = n * log u - 2 * log u := by field_simp
      rw [le_div_iff₀ hn0, he']; push_cast at hlog; linarith
    have hlim : Tendsto (fun n : ℕ => log u - 2 * log u / n) atTop (𝓝 (log u - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at hlim
    exact le_of_tendsto_of_tendsto hlim (lrate_tendsto hg ha1 hh)
      (eventually_atTop.mpr ⟨1, key⟩)

/-- **Corollary 17**: at the golden parameter, with `u > 1` solving `u³ = u² + 2`,
the level set at height `1/2` has the largest level-set dimension `log u / log 3`,
and `dim_A G_g = 1 + log u / log 3`. -/
theorem goldA {u : ℝ} (hu1 : 1 < u) (hu : u^3 = u^2 + 2) :
    dimH (slice g (1/2)) = ENNReal.ofReal (log u / log 3) ∧
    (∀ y, dimH (slice g y) ≤ ENNReal.ofReal (log u / log 3)) ∧
    assouadDim (graph g) = 1 + log u / log 3 := by
  obtain ⟨g1, g2⟩ := gb hg he
  have ha1 : g < 1 := by linarith
  have hh : g ≠ 1/2 := by intro h; linarith
  have hu0 : 0 < u := by linarith
  have hl := lrate_gold hg he hu1 hu
  have hmax : ∀ y, dimH (slice g y) ≤ ENNReal.ofReal (log u / log 3) := fun y => by
    have := slice_dim_le hg ha1 hh y; rwa [hl] at this
  refine ⟨le_antisymm (hmax _) ?_, hmax, ?_⟩
  · refine slice_dim_ge_of_counts hg ha1 hh (1/2) hu1 (u_le hu1 hu) (C0 := 20) (c0 := 1/u^2)
      (by positivity) (fun m => ?_) (fun n => ?_)
    · obtain ⟨w, -, hw⟩ := exists_Lmax (a := g) m
      rw [← hw]
      have := gold_upper hg he hu1 hu m (low g w)
      have : (0:ℝ) ≤ 2*m + 9 := by positivity
      linarith
    · rw [one_div_mul_eq_div]; exact gold_lower hg he hu1 hu n
  · rw [(assouad_slices (by linarith) ha1).1, rhoA, hl, exp_log hu0]

end Golden

end
end Okamoto
