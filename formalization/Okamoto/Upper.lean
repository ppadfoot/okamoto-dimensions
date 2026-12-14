import Okamoto.Descent
import Okamoto.Gap
namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology

variable {a d s δ : ℝ} {m n k N A : ℕ}

def ratio (a δ : ℝ) := exp (-δ * (-log a))

lemma ratio_bounds (ha : 1/2<a) (ha1 : a<1) (hd : 0<δ) : 0 < ratio a δ ∧ ratio a δ < 1 := by
  have hp := neg_pos.mpr (log_neg (by linarith : 0<a) ha1)
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hp)⟩

lemma layer_cost (ha : 1/2<a) (ha1 : a<1) (hd : 0<δ) (hs : s=d+2*δ)
    (hm : 0<m) (hb : D a m ≤ d) (hk : k ∈ eligible a m) :
    height a m k ^ s * exp (δ*Y a m k) * pressure a m k ≤ ratio a δ ^ m := by
  obtain ⟨hk,hy⟩ := Finset.mem_filter.mp hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he := (div_le_iff₀ (Y_pos ha ha1 hm hk')).mp ((D_le_iff d).mp hb |>.2 k hk' hy)
  have hr := height_pos ha m k
  have hp := pressure_pos a hk'
  unfold ratio
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity) (exp_pos _).ne',Real.log_rpow hr,Real.log_pow,
    Real.log_exp,Real.log_exp,hs]
  have hl := mul_le_mul_of_nonneg_left (Y_ge ha ha1 hk') hd.le
  unfold Y at *
  linarith

lemma mesh_le (ha : 1/2<a) (m : ℕ) : mesh m ≤ a^m := by
  rw [mesh,one_div,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) _

lemma flat_cost (ha : 1/2<a) (hd : 0<δ) (hs : s=d+2*δ) (hb : 1≤d) (m : ℕ) :
    (3:ℝ)^m * mesh m^s ≤ ratio a δ ^ m := by
  have hr := mesh_pos m
  have h := Real.log_le_log hr (mesh_le ha m)
  rw [log_mesh,Real.log_pow] at h
  have hp : 0 ≤ m * log 3 := mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num)).le
  unfold ratio
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_rpow hr,log_mesh,Real.log_pow,Real.log_pow,Real.log_exp,hs]
  linarith [mul_le_mul_of_nonneg_left h hd.le,mul_nonneg (sub_nonneg.mpr hb) hp,mul_nonneg hd.le hp]

lemma stage_cost (ha : 1/2<a) (ha1 : a<1) (hd : 0<δ) (hs : s=d+2*δ) (hN : 0<N)
    (hm : N≤m) (hb : D a m ≤ d) :
    Wrap s (3*a^N) ((1+5*(3:ℝ)^s)*((m:ℝ)+1)^2 * ratio a δ ^ m) (stage a δ m) := by
  have hp : 0<a := by linarith
  have hpos := (ratio_bounds ha ha1 hd).1
  have hu := pow_le_pow_of_le_one hp.le ha1.le hm
  have hf := cover_flat a s m (r:=3*a^N)
    (by linarith [mesh_le ha m,pow_pos hp N])
  let cost := ((m:ℝ)+1)*5*(3:ℝ)^s * ratio a δ ^ m
  have hl (k : ℕ) (hk : k ∈ eligible a m) : Wrap s (3*a^N) cost (layer a δ m k) := by
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have h := cover_layer (s:=s) (δ:=δ) ha ha1 hk' (hN.trans_le hm)
      (mul_le_mul_of_nonneg_left ((height_le ha ha1 hk').trans hu) (by norm_num : (0:ℝ)≤3))
    apply h.mono (Subset.refl _)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (height_pos ha m k).le]
    apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left
      (layer_cost ha ha1 hd hs (hN.trans_le hm) hb hk) (by positivity : 0≤((m:ℝ)+1)*5*(3:ℝ)^s))
    ring
  apply (hf.union (Wrap.uniformly _ _ hl)).mono (Subset.refl _)
  have hw : ((eligible a m).card:ℝ) ≤ m+1 := by
    exact_mod_cast (show (eligible a m).card ≤ m+1 from (Finset.card_filter_le _ _).trans_eq
      (Finset.card_range _))
  have hc : 0 ≤ cost := by unfold cost; positivity
  have hh := flat_cost ha hd hs ((one_le_D a m).trans hb) m
  apply (add_le_add hh (mul_le_mul_of_nonneg_right hw hc)).trans
  unfold cost
  have hh' : 1 ≤ ((m:ℝ)+1)^2 := one_le_pow₀ (by simp)
  linarith only [mul_le_mul_of_nonneg_right hh' (pow_pos hpos m).le]

def budget (a δ s : ℝ) (A N : ℕ) :=
  ((A:ℝ)+1)^3 * (1+5*(3:ℝ)^s) * ((N:ℝ)^3 * ratio a δ ^ N)
lemma band_cost (ha : 1/2<a) (ha1 : a<1) (hd : 0<δ) (hs : s=d+2*δ) (hN : 0<N)
    (hb : ∀ m≥N, D a m ≤ d) (A : ℕ) :
    Wrap s (3*a^N) (budget a δ s A N) (band a δ N (A*N)) := by
  let B := ((A:ℝ)+1)*N
  have hB : 0≤B := by unfold B; positivity
  have hr := ratio_bounds ha ha1 hd
  have hq := hr.1
  have hc : ((A*N:ℕ):ℝ)+1 ≤ B := by
    unfold B
    push_cast
    linarith [show (1:ℝ) ≤ (N:ℝ) by exact_mod_cast hN]
  have hstage (m : ℕ) (hm : m ∈ Finset.Icc N (A*N)) :
      Wrap s (3*a^N) ((1+5*(3:ℝ)^s)*B^2 * ratio a δ ^ N) (stage a δ m) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
    have hm' : (m:ℝ)+1 ≤ B := le_trans (add_le_add_right (Nat.cast_le.mpr hu) _) hc
    apply (stage_cost ha ha1 hd hs hN hl (hb m hl)).mono (Subset.refl _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' _) (by positivity))
      (pow_le_pow_of_le_one hq.le hr.2.le hl) (by positivity) (by positivity)
  apply (Wrap.uniformly _ _ hstage).mono (Subset.refl _)
  have hh : ((Finset.Icc N (A*N)).card:ℝ) ≤ B := by
    rw [Nat.card_Icc]
    exact le_trans (by exact_mod_cast (Nat.sub_le (A*N+1) N)) hc
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0≤(1+5*(3:ℝ)^s)*B^2 * ratio a δ ^ N)).trans_eq
  unfold budget B
  ring

theorem dimension_upper_slack (ha : 1/2<a) (ha1 : a<1) (hd : 0<δ)
    (hb : ∀ᶠ n in atTop, D a n ≤ d) :
    dimH (graph a) ≤ ENNReal.ofReal (d+2*δ) := by
  have hp : 0<a := by linarith
  have hl := neg_pos.mpr (log_neg hp ha1)
  obtain ⟨C,hC⟩ := exists_nat_gt (log 3/(-log a))
  have hα := ((div_lt_iff₀ hl).mp hC).le
  have hc : 1≤C := Nat.pos_of_ne_zero (by
    intro he
    rw [he,Nat.cast_zero,zero_mul] at hα
    exact (not_le.mpr (log_pos (by norm_num : (1:ℝ)<3))) hα)
  obtain ⟨L,hL⟩ := exists_nat_gt (1/δ)
  have hL' := (div_lt_iff₀ hd).mp hL
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hb
  have hh := (one_le_D a N₀).trans (hN₀ N₀ le_rfl)
  let s := d+2*δ
  have hr : Tendsto (fun N : ℕ => 3*a^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le ha1).const_mul 3
  have hq := ratio_bounds ha ha1 hd
  have ht : Tendsto (budget a δ s (C^L)) atTop (𝓝 0) := by
    unfold budget
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 3 hq.1.le hq.2).const_mul
      ((((C^L:ℕ):ℝ)+1)^3 * (1+5*(3:ℝ)^s))
  apply Wrap.dim_bound (by linarith) hr ht
  filter_upwards [eventually_ge_atTop N₀,eventually_gt_atTop 0] with N hN hpos
  exact (band_cost ha ha1 hd rfl hpos (fun m hm => hN₀ m (hN.trans hm)) (C^L)).mono
    (cover_band ha ha1 hd hc hα hL' hpos) le_rfl
end
end Okamoto
