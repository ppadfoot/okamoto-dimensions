import Okamoto.Transfer
import Mathlib.Analysis.MeanInequalities
namespace Okamoto
noncomputable section
open Real

def mix (t u r : ℝ) := u^t * r^(1-t)
lemma mix_le {t u r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    mix t u r ≤ u+r := by
  apply (geom_mean_le_arith_mean2_weighted ht (sub_nonneg.mpr ht') hu hr (by ring)).trans
  nlinarith
lemma mix_sq {t u r : ℝ} (ht : 1/4 ≤ t) (ht' : t ≤ 3/4) (hu : 0 < u) (hr : 0 < r) :
    (mix t u r)^2 ≤ (√u * √r) * (u+r) := by
  have he : (mix t u r)^2 = (√u * √r) * mix (2*t-1/2) u r := by
    unfold mix
    rw [sq,mul_mul_mul_comm,← rpow_add hu,← rpow_add hr,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      mul_mul_mul_comm (u^(1/2:ℝ)),← rpow_add hu,← rpow_add hr]
    congr 2 <;> ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (mix_le (by linarith) (by linarith) hu.le hr.le) (by positivity)

lemma sum_mix {s : Finset ℕ} {u : ℕ → ℝ} {r t : ℝ} (hu : ∀ i ∈ s, 0<u i) (hr : 0<r)
    (ht : 1/4 ≤ t) (ht' : t ≤ 3/4)
    (h1 : ∑ i ∈ s, u i ≤ 1) (h2 : (s.card:ℝ)*r ≤ 2) :
    (∑ i ∈ s, mix t (u i) r)^2 ≤ (∑ i ∈ s, √(u i)*√r) * 3 := by
  let f (i : ℕ) := √(√(u i)*√r)
  let g (i : ℕ) := √(u i + r)
  have he (i : ℕ) (hi : i ∈ s) : mix t (u i) r ≤ f i * g i := by
    rw [show f i * g i = √((√(u i)*√r)*(u i+r)) from
      (Real.sqrt_mul (by positivity) _).symm]
    exact Real.le_sqrt_of_sq_le (mix_sq ht ht' (hu i hi) hr)
  have hn : 0 ≤ ∑ i ∈ s, mix t (u i) r :=
    Finset.sum_nonneg fun i hi => mul_nonneg (Real.rpow_nonneg (hu i hi).le _)
      (Real.rpow_nonneg hr.le _)
  apply (pow_le_pow_left₀ hn (Finset.sum_le_sum he) 2).trans
  apply (Finset.sum_mul_sq_le_sq_mul_sq s f g).trans
  have hf (i : ℕ) : f i ^ 2 = √(u i)*√r := Real.sq_sqrt (by positivity)
  have hg (i : ℕ) (hi : i ∈ s) : g i ^ 2 = u i + r := Real.sq_sqrt (add_pos (hu i hi) hr).le
  simp_rw [hf]
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => by positivity)
  rw [Finset.sum_congr rfl hg, Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith

variable {a K : ℝ} {n k : ℕ}

lemma W_nonempty (hk : k≤n) : (W n k).Nonempty := by
  have h0 (m : ℕ) : mid (List.replicate m 0) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,mid,ih]
  have h1 (m : ℕ) : mid (List.replicate m 1) = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,mid,ih]
  refine ⟨List.replicate (n-k) 0 ++ List.replicate k 1,mem_W.mpr ⟨?_,?_⟩⟩
  · simp [Nat.sub_add_cancel hk]
  · simp [mid_append,h0,h1]

lemma pressure_pos (a : ℝ) (hk : k≤n) : 0 < pressure a n k :=
  Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (by exact_mod_cast M_pos hi) _)
    ((W_nonempty hk).image _)

def rowWeight (a : ℝ) (n k : ℕ) (K : ℝ) (i : ℕ) := (M a n k i:ℝ) * height a n k / K

lemma mass_bound (ha : 1/2<a) (n k : ℕ) : ∑ i ∈ rows a n k,
    rowWeight a n k ((4*a-1)^n) i ≤ 1 := by
  have hz : 0<4*a-1 := by linarith
  unfold rowWeight
  rw [← Finset.sum_div,← Finset.sum_mul,← Nat.cast_sum,M_sum,div_le_one (by positivity)]
  have he : (∑ w ∈ W n k, scale a w) = ((W n k).card:ℝ)*height a n k := by
    rw [Finset.sum_congr rfl (fun _ hw => scale_W ha hw),Finset.sum_const,nsmul_eq_mul]
  rw [← he,← total_scale ha]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => scale_nonneg _ _)

lemma uniform_bound (ha : 1/2<a) (n k : ℕ) : ∑ i ∈ rows a n k,
    rowWeight a n k (3^n*height a n k) i ≤ 1 := by
  have hr := height_pos ha n k
  unfold rowWeight
  rw [← Finset.sum_div,← Finset.sum_mul,← Nat.cast_sum,M_sum,div_le_one (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast W_bound n k) hr.le

lemma normalized (ha : 1/2<a) (hK : 0<K) (n k : ℕ) :
    (∑ i ∈ rows a n k, mix (theta a n k) (rowWeight a n k K i) (height a n k)) =
    pressure a n k * height a n k / K ^ theta a n k := by
  have hr := height_pos ha n k
  rw [pressure,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mix,rowWeight,Real.div_rpow (by positivity) hK.le,Real.mul_rpow (by positivity) hr.le]
  have he : (height a n k)^theta a n k * (height a n k)^(1-theta a n k) = height a n k := by
    rw [← Real.rpow_add hr,add_sub_cancel,Real.rpow_one]
  rw [div_mul_eq_mul_div, mul_assoc,he]

lemma log_normalized (ha : 1/2<a) (hK : 0<K) (hk : k≤n) :
    log (pressure a n k * height a n k / K ^ theta a n k) =
        log (pressure a n k) - Y a n k - theta a n k * log K := by
  have h1 := pressure_pos a hk
  have h2 := height_pos ha n k
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul h1.ne' h2.ne',
    Real.log_rpow hK,Y,sub_neg_eq_add]

lemma basic_pressure (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (hn : 0<n)
    (hy : Y a n k<X n) (hK : 0<K) (hm : ∑ i ∈ rows a n k, rowWeight a n k K i ≤ 1) :
    log (pressure a n k) ≤ Y a n k + theta a n k * log K + log 3 := by
  obtain ⟨hl,hu⟩ := theta_bounds ha ha1 hn hk hy
  have hr := height_pos ha n k
  have hp := pressure_pos a hk
  have he : pressure a n k * height a n k / K ^ theta a n k ≤ 3 := by
    rw [← normalized ha hK]
    apply (Finset.sum_le_sum (fun i (_ : i ∈ rows a n k) =>
      mix_le hl.le hu.le (show 0≤rowWeight a n k K i by unfold rowWeight; positivity) hr.le)).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    linarith [rows_card ha ha1 hk]
  have hh := Real.log_le_log (by positivity) he
  rw [log_normalized ha hK hk] at hh
  linarith

lemma tall_pressure (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (hn : 0<n)
    (hy : Y a n k<X n) :
    log (pressure a n k) ≤ (2-theta a n k)*Y a n k + log 3 := by
  have hr := height_pos ha n k
  have hb := basic_pressure ha ha1 hk hn hy (by positivity) (uniform_bound ha n k)
  rw [Real.log_mul (by positivity) hr.ne',Real.log_pow] at hb
  have he : theta a n k * X n = Y a n k := div_mul_cancel₀ _ (X_pos hn).ne'
  unfold X at he
  unfold Y at he hb ⊢
  linarith
end
end Okamoto
