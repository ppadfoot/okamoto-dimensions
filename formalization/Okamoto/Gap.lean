import Okamoto.Pressure

namespace Okamoto
noncomputable section
open Real Filter
open scoped ENNReal Topology
variable {a : ℝ} {n k : ℕ}

lemma pressure_identity (a : ℝ) (hn : 0<n) (k : ℕ) :
    Y a n k + theta a n k * log ((4*a-1)^n) = boxD a * Y a n k := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<3)
  have he := (X_pos hn).ne'
  unfold X at he
  rw [Real.log_pow,theta,X,boxD]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  try ring

lemma pressure_upper (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (hn : 0<n)
    (hy : Y a n k<X n) : log (pressure a n k) ≤ boxD a * Y a n k + log 3 := by
  have hz : 0 < 4*a-1 := by linarith
  have ht := basic_pressure ha ha1 hk hn hy (by positivity) (mass_bound ha n k)
  rwa [pressure_identity a hn] at ht

namespace Golden
variable {g p q : ℝ} (h : Parameters g p q)
def eta (g : ℝ) := 1-g^9/128
def gap (g : ℝ) := min (boxD g-5/4) (-log (eta g)/(40*log 3))

include h
lemma eta_bounds : 0<eta g ∧ eta g < 1 := by
  have hp := h.pos
  unfold eta
  constructor
  · linarith [pow_le_one₀ hp.le h.hi (n:=9)]
  · linarith [pow_pos hp 9]

lemma lower_quarter : log 3 / 4 < - log g := by
  have gu : g ≤ 6181/10000 := by
    by_contra! h'
    nlinarith [h.eq,mul_pos (sub_pos.mpr h') h.pos]
  have hp := h.pos
  have ht : 3*g^4 < 1 := by
    linarith [pow_le_pow_left₀ hp.le gu 4]
  have hl := Real.log_neg (by positivity) ht
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  norm_num at hl
  linarith

lemma box_gt : 5/4 < boxD g := by
  have gl : 618/1000 ≤ g := by
    by_contra! h'
    nlinarith [h.eq,mul_neg_of_neg_of_pos (sub_neg.mpr h') h.pos]
  have ht : 3 < (4*g-1)^4 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4*(618/1000)-1)
      (by linarith : 4*(618/1000)-1 ≤ 4*g-1) 4]
  have hl := Real.log_lt_log (by norm_num) ht
  rw [Real.log_pow] at hl
  norm_num at hl
  rw [boxD,← sub_lt_iff_lt_add',lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3))]
  linarith

lemma gap_pos : 0 < gap g := by
  have he := neg_pos.mpr (Real.log_neg (eta_bounds h).1 (eta_bounds h).2)
  have hp := Real.log_pos (by norm_num : (1:ℝ)<3)
  exact lt_min (sub_pos.mpr (box_gt h)) (by positivity)

lemma theta_quarter (hn : 0<n) (hk : k≤n) : 1/4 ≤ theta g n k := by
  rw [theta,le_div_iff₀ (X_pos hn)]
  apply le_trans _ (Y_ge h.half h.lt_one hk)
  unfold X
  linarith [mul_le_mul_of_nonneg_left (lower_quarter h).le (Nat.cast_nonneg (α:=ℝ) n)]

lemma pressure_drop (hn : 0<n) (hk : k≤n) (hu : theta g n k ≤ 3/4) :
    log (pressure g n k) ≤ boxD g * Y g n k + log 3 +
      (((n+2*k)/10:ℕ):ℝ)*log (eta g)/2 := by
  have hr := height_pos h.half n k
  have hz := h.Zpos
  have hp := pressure_pos g hk
  have he := (eta_bounds h).1
  let L := (n+2*k)/10
  have hu' (i : ℕ) (hi : i ∈ rows g n k) : 0 < rowWeight g n k ((4*g-1)^n) i := by
    have hc := M_pos hi
    unfold rowWeight
    positivity
  have hm := sum_mix hu' hr (theta_quarter h hn hk) hu (mass_bound h.half n k)
    (rows_card h.half h.lt_one hk)
  rw [normalized h.half (by positivity)] at hm
  have hh : (pressure g n k * height g n k / ((4*g-1)^n)^theta g n k)^2 ≤
      (3:ℝ)^2 * eta g ^ L := by
    apply hm.trans
    have hs := golden_row_affinity h.pos h.eq n k hk
    unfold rowWeight
    unfold eta L
    linarith
  have ht := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,log_normalized h.half (by positivity) hk,Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow] at ht
  norm_num at ht
  unfold L at ht
  have hi := pressure_identity g hn k
  rw [Real.log_pow] at hi
  linarith

lemma gap_cost (hn : 20≤n) (hy : Y g n k < X n) :
    gap g * Y g n k ≤ -((((n+2*k)/10:ℕ):ℝ)*log (eta g)/2) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hg := gap_pos h
  have he := neg_pos.mpr (Real.log_neg (eta_bounds h).1 (eta_bounds h).2)
  have hc : gap g * (40*log 3) ≤ -log (eta g) :=
    (le_div_iff₀ (by positivity : 0<40*log 3)).mp (min_le_right _ _)
  have hd : (n:ℝ) ≤ 20 * (((n+2*k)/10:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 20*((n+2*k)/10) by omega)
  unfold X at hy
  linarith only [mul_le_mul_of_nonneg_left hy.le hg.le,
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right hd he.le]

lemma all_types_drop (hn : 20≤n) (hk : k≤n) (hy : Y g n k < X n) :
    log (pressure g n k) ≤ (boxD g-gap g)*Y g n k + log 3 := by
  have hn' : 0<n := by omega
  by_cases hu : theta g n k ≤ 3/4
  · linarith [pressure_drop h hn' hk hu,gap_cost h hn hy]
  · have hb := tall_pressure h.half h.lt_one hk hn' hy
    have hd : gap g ≤ boxD g-5/4 := min_le_left _ _
    have hl : 2-theta g n k ≤ boxD g-gap g := by linarith
    linarith [mul_le_mul_of_nonneg_right hl (Y_pos h.half h.lt_one hn' hk).le]

lemma eventual_drop :
    ∀ᶠ n in atTop, D g n ≤ boxD g - gap g / 2 := by
  have hh := gap_pos h
  have hl := neg_pos.mpr (Real.log_neg h.pos h.lt_one)
  have hp := mul_pos (half_pos hh) hl
  obtain ⟨N,hN⟩ := exists_nat_gt (log 3 / (gap g/2 * -log g))
  filter_upwards [eventually_ge_atTop 20,eventually_ge_atTop N] with n hn hn'
  rw [D_le_iff]
  have hd : gap g ≤ boxD g-5/4 := min_le_left _ _
  refine ⟨by linarith,?_⟩
  intro k hk hy
  rw [div_le_iff₀ (Y_pos h.half h.lt_one (by omega) hk)]
  have he := (div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hn'))
  linarith only [he,all_types_drop h hn hk hy,
    mul_le_mul_of_nonneg_left (Y_ge h.half h.lt_one hk) (half_pos hh).le]

omit h in
theorem golden_D_gap {g : ℝ} (hg : 0<g) (he : g^2+g=1) :
    0 < gap g ∧ ∀ᶠ n in atTop, D g n ≤ boxD g - gap g / 2 := by
  have par : Parameters g (g/(4*g-1)) (1-2*(g/(4*g-1))) := ⟨hg,he,rfl,rfl⟩
  exact ⟨gap_pos par,eventual_drop par⟩
end Golden
end
end Okamoto
