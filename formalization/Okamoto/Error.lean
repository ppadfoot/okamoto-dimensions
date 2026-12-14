import Okamoto.Lower
import Okamoto.Exception
namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology

def err (a : ℝ) (n : ℕ) := log (32*(2*(n:ℝ)+1)) / (n * (-log a))
def hdim (a : ℝ) := (dimH (graph a)).toReal
variable {a d : ℝ} {n k T L : ℕ}

lemma dim_finite (ha : 1/2<a) (ha1 : a<1) : dimH (graph a) ≠ ∞ :=
  ((graph_dim_upper ha ha1).trans_lt ENNReal.ofReal_lt_top).ne
lemma hdim_eq (ha : 1/2<a) (ha1 : a<1) : ENNReal.ofReal (hdim a) = dimH (graph a) :=
  ENNReal.ofReal_toReal (dim_finite ha ha1)
lemma hdim_ge (ha : 1/2<a) (ha1 : a<1) : 1 ≤ hdim a := by
  simpa [hdim] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top (dim_finite ha ha1)).mpr
    (graph_dim_lower a)

lemma exponent_id (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (hn : 0<n) (T L : ℕ) :
    exponent a n k T L * Y a n k =
      log T + (theta a n k - 1) * log (10*(L:ℝ)) - theta a n k * log 3 := by
  rw [exponent,add_mul,div_mul_cancel₀ _ (Y_pos ha ha1 hn hk).ne', theta]
  ring

lemma selected_bound (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (hn : 0<n)
    (hy : Y a n k<X n) (ht : 0<T) (hl : 0<L)
    (hp : pressure a n k ≤ (2*(n:ℝ)+1) * (T:ℝ) * (L:ℝ)^(theta a n k - 1)) :
    log (pressure a n k) ≤ exponent a n k T L * Y a n k + log (32*(2*(n:ℝ)+1)) := by
  have hh := log_le_log (pressure_pos a hk) hp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity)] at hh
  rw [exponent_id ha ha1 hk hn,log_mul (by norm_num) (by positivity),
    log_mul (by norm_num : (32:ℝ) ≠ 0) (by positivity)]
  have he := (theta_bounds ha ha1 hn hk hy).1
  have h1 := mul_nonneg he.le (sub_nonneg.mpr (Real.log_le_log
    (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤10)))
  linarith only [hh,h1,Real.log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ)≤32)]

lemma D_bound (ha : 1/2<a) (ha1 : a<1) (hn : 0<n) (hd : 1≤d)
    (hb : ∀ k≤n, Y a n k<X n → ∀ S L, Family a n k S L → exponent a n k S.card L ≤ d) :
    D a n ≤ d + err a n := by
  have hl := neg_pos.mpr (Real.log_neg (by linarith : 0<a) ha1)
  have he : 0 ≤ log (32*(2*(n:ℝ)+1)) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hm : 0 < (n:ℝ)* -log a := by positivity
  rw [D_le_iff]
  refine ⟨hd.trans (le_add_of_nonneg_right (div_nonneg he hm.le)),?_⟩
  intro k hk hy
  obtain ⟨S,L,h,hp⟩ := select_rows a hk (theta_bounds ha ha1 hn hk hy).2
  have hY := Y_pos ha ha1 hn hk
  apply (div_le_div_of_nonneg_right (selected_bound ha ha1 hk hn hy h.size h.pos hp) hY.le).trans
  rw [add_div,mul_div_cancel_right₀ _ hY.ne']
  exact add_le_add (hb k hk hy S L h) (div_le_div_of_nonneg_left he hm (Y_ge ha ha1 hk))

theorem finite_error (ha : 1/2<a) (ha1 : a<1) (hn : 0<n) :
    D a n ≤ (dimH (graph a)).toReal + log (32*(2*(n:ℝ)+1)) / (n * log (1/a)) := by
  rw [one_div,Real.log_inv]
  apply D_bound ha ha1 hn (hdim_ge ha ha1)
  intro k hk hy S L h
  exact (ENNReal.ofReal_le_iff_le_toReal (dim_finite ha ha1)).mp (h.dim_le ha ha1 hk hn hy)

lemma err_small (ha : 1/2<a) (ha1 : a<1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, err a n < ε := by
  have hp := neg_pos.mpr (Real.log_neg (by linarith : 0<a) ha1)
  obtain ⟨hq,hq'⟩ := ratio_bounds ha ha1 hε
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq.le hq'
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
  have he : Tendsto (fun n : ℕ => 32*(2*(n:ℝ)+1)*ratio a ε^n) atTop (𝓝 0) := by
    have H := ((ht.const_mul 64).add (hu.const_mul 32))
    simp only [pow_one,mul_zero,add_zero] at H
    exact H.congr' (.of_forall fun _ => by ring)
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hh hn
  have hl := Real.log_neg (by positivity : 0<32*(2*(n:ℝ)+1)*ratio a ε^n) hh
  unfold ratio at hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp] at hl
  rw [err,div_lt_iff₀ (by positivity)]
  linarith

theorem exists_family (ha : 1/2<a) (ha1 : a<1) (hd : 1≤d) (hd' : d < hdim a) :
    ∃ n k S L, 0<n ∧ k≤n ∧ Y a n k < X n ∧ Family a n k S L ∧ d < exponent a n k S.card L := by
  by_contra! h
  let ε := (hdim a-d)/2
  have he : 0<ε := by unfold ε; linarith
  have hb : ∀ᶠ n in atTop, D a n ≤ d + ε := by
    filter_upwards [err_small ha ha1 he,eventually_gt_atTop 0] with n hh hn
    exact (D_bound ha ha1 hn hd (fun k hk hy S L hS => h n k S L hn hk hy hS)).trans
      (add_le_add_right hh.le _)
  have hu := dimension_upper ha ha1 hb
  rw [← hdim_eq ha ha1] at hu
  have hl : ENNReal.ofReal (d+ε) < ENNReal.ofReal (hdim a) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by unfold ε; linarith)
  exact (not_le.mpr hl) hu
end
end Okamoto
