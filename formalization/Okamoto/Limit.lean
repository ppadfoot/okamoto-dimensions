import Okamoto.Persistence

namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology

variable {a d : ℝ} {S : Finset Block} {n k L : ℕ}

lemma linear_ratio (x y : ℝ) :
    Tendsto (fun m : ℕ => ((m:ℝ)*x+y)/m) atTop (𝓝 x) := by
  have ht : Tendsto (fun m : ℕ => y/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ht.const_add x
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [add_div,mul_comm (m:ℝ),mul_div_cancel_right₀ _ (by positivity : (m:ℝ) ≠ 0)]

lemma Family.persist_residue (h : Family a n k S L) (ha : 1/2<a) (ha1 : a<1)
    (hn : 0<n) (hk : k≤n) (hy : Y a n k < X n) (hd : d < exponent a n k S.card L) (b : ℕ) :
    ∀ᶠ m in atTop, d < D a (m*n+b) := by
  have hx : Tendsto (fun m : ℕ => X (m*n+b) / m) atTop (𝓝 (X n)) := by
    simp_rw [X_repeat]
    exact linear_ratio _ _
  have hv : Tendsto (fun m : ℕ => Y a (m*n+b) (m*k) / m) atTop (𝓝 (Y a n k)) := by
    simp_rw [Y_repeat ha hk]
    exact linear_ratio _ _
  have ht : Tendsto (fun m : ℕ => theta a (m*n+b) (m*k)) atTop (𝓝 (theta a n k)) := by
    apply (hv.div hx (X_pos hn).ne').congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Pi.div_apply,theta]
    exact div_div_div_cancel_right₀ (by positivity : (m:ℝ) ≠ 0) _ _
  have he : d * Y a n k < log S.card + (theta a n k-1) * log (10*(L:ℝ)) := by
    have hh := mul_lt_mul_of_pos_right hd (Y_pos ha ha1 hn hk)
    rw [exponent_id ha ha1 hk hn] at hh
    linarith [mul_pos (theta_bounds ha ha1 hn hk hy).1 (log_pos (by norm_num : (1:ℝ)<3))]
  have hl := (hv.const_mul d).eventually_lt
    (((ht.sub_const 1).mul_const (log (10*(L:ℝ)))).const_add (log S.card)) he
  filter_upwards [hl,hv.eventually_lt hx hy,eventually_gt_atTop 0] with m hh hu hm
  have hm' : (0:ℝ)<m := by positivity
  have hk' : m*k ≤ m*n+b := (Nat.mul_le_mul_left m hk).trans (Nat.le_add_right _ _)
  have hn' : 0<m*n+b := by positivity
  have hy' := (div_lt_div_iff_of_pos_right hm').mp hu
  obtain ⟨hl',hu'⟩ := theta_bounds ha ha1 hn' hk' hy'
  have hb := hh.trans_le (h.repeat_log ha ha1 hk hm hl'.le hu')
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hm'] at hb
  have H := (D_le_iff (a:=a) (n:=m*n+b) (D a (m*n+b))).mp le_rfl
  exact ((lt_div_iff₀ (Y_pos ha ha1 hn' hk')).mpr hb).trans_le (H.2 _ hk' hy')

theorem Family.persist (h : Family a n k S L) (ha : 1/2<a) (ha1 : a<1)
    (hn : 0<n) (hk : k≤n) (hy : Y a n k < X n) (hd : d < exponent a n k S.card L) :
    ∀ᶠ N in atTop, d < D a N := by
  have ht : ∀ᶠ m in atTop, ∀ b ∈ Finset.range n, d < D a (m*n+b) :=
    (Finset.range n).eventually_all.mpr (fun b _ => h.persist_residue ha ha1 hn hk hy hd b)
  obtain ⟨m,hm⟩ := eventually_atTop.1 ht
  filter_upwards [eventually_ge_atTop (m*n)] with N hN
  have he := hm (N/n) ((Nat.le_div_iff_mul_le hn).mpr hN) (N%n)
    (Finset.mem_range.mpr (Nat.mod_lt N hn))
  rwa [mul_comm (N/n),Nat.div_add_mod] at he

theorem dimension_limit (ha : 1/2<a) (ha1 : a<1) :
    Tendsto (D a) atTop (𝓝 (dimH (graph a)).toReal) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd
    by_cases h : d<1
    · exact .of_forall fun n => h.trans_le (one_le_D _ n)
    obtain ⟨n,k,S,L,hn,hk,hy,hS,he⟩ := exists_family ha ha1 (le_of_not_gt h) hd
    exact hS.persist ha ha1 hn hk hy he
  · intro d hd
    filter_upwards [err_small ha ha1 (sub_pos.mpr hd),eventually_gt_atTop 0] with n he hn
    have hb := finite_error ha ha1 hn
    rw [one_div,Real.log_inv] at hb
    unfold err at he
    linarith

theorem okamoto_dimension (ha : 1/2<a) (ha1 : a<1) :
    Tendsto (fun n => ENNReal.ofReal (D a n)) atTop (𝓝 (dimH (graph a))) ∧
    (∀ n : ℕ, 0<n → D a n ≤ (dimH (graph a)).toReal +
      log (32*(2*(n:ℝ)+1)) / (n * log (1/a))) := by
  have ht := ENNReal.tendsto_ofReal (dimension_limit ha ha1)
  rw [ENNReal.ofReal_toReal (dim_finite ha ha1)] at ht
  exact ⟨ht,fun _ hn => finite_error ha ha1 hn⟩

end
end Okamoto
