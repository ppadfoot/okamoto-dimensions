import Okamoto.Mass
import Okamoto.Multiplicity
namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology

def exponent (a : ℝ) (n k T L : ℕ) :=
  (log T - log (10*(L:ℝ))) / Y a n k + (log (10*(L:ℝ)) - log 3) / X n
def lossFactor (s : ℝ) (T L : ℕ) :=
  exp (|log T - log (10*(L:ℝ))| + |log (10*(L:ℝ))-log 3| + s * log 2)
lemma floor_cost {t x : ℝ} (ht : 0≤t) (hx : 0<x) (b : ℝ) :
    b/x*t ≤ (⌊t/x⌋₊:ℝ)*b + |b| := by
  have he := Nat.floor_le (div_nonneg ht hx.le)
  have hl := Nat.lt_floor_add_one (t/x)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hl.le hb]
  · linarith [mul_le_mul_of_nonpos_left he hb,abs_nonneg b]

lemma geom_scale {r x : ℝ} (hr : 0<r) (hx : 0<x) (hl : log r = -x)
    {t : ℝ} (ht : 0≤t) : exp (-t) ≤ r^⌊t/x⌋₊ := by
  rw [← Real.log_le_log_iff (exp_pos _) (by positivity),Real.log_exp,Real.log_pow,hl]
  linarith [(le_div_iff₀ hx).mp (Nat.floor_le (div_nonneg ht hx.le))]

variable {a s r : ℝ} {S : Finset Block} {T n k L : ℕ}
lemma sample_cost {u v m : ℕ} (ht : 0<T) (hl : 0<L) (hr : 0<r)
    (hx : 0<X n) (hy : 0<Y a n k) (h0 : 0 ≤ -log (2*r))
    (hu : u=⌊-log (2*r)/X n⌋₊) (hv : u+v=⌊-log (2*r)/Y a n k⌋₊)
    (hs : s=exponent a n k T L) :
    (3:ℝ)^u * ((10*(L:ℝ))^v * (T:ℝ)^m) ≤
      (T:ℝ)^(u+v+m) * (lossFactor s T L * r^s) := by
  have hb : s*(-log (2*r)) ≤ ((u+v:ℕ):ℝ)*(log T-log (10*(L:ℝ))) +
      (u:ℝ)*(log (10*(L:ℝ))-log 3) + |log T-log (10*(L:ℝ))| + |log (10*(L:ℝ))-log 3| := by
    rw [hv,hu,hs,exponent,add_mul]
    linarith only [floor_cost h0 hy (log T-log (10*(L:ℝ))),floor_cost h0 hx (log (10*(L:ℝ))-log 3)]
  rw [Real.log_mul (by norm_num) hr.ne'] at hb
  unfold lossFactor
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_rpow hr,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast at hb ⊢
  linarith

def sample (a : ℝ) (w : Block) : Plane := (H w 0,V a w 0)
variable (h : Family a n k S L)
include h
lemma Family.sample_estimate (ha : 1/2<a) (ha1 : a<1) (hk : k≤n)
    (hn : 0<n) (hy : Y a n k < X n) (hs : s=exponent a n k S.card L) (hs' : 1≤s)
    (z : Plane) (r : ℝ) (hr : 0<r) :
    ∀ᶠ m in atTop, (((runs S [] m).filter (fun w => dist (sample a w) z < r)).card:ℝ) ≤
      (runs S [] m).card * (lossFactor s S.card L * r^s) := by
  have ht := h.size
  have hl := h.pos
  have hC : 0<lossFactor s S.card L := exp_pos _
  by_cases hlarge : 1 ≤ 2*r
  · have hc : 1 ≤ lossFactor s S.card L * r^s := by
      rw [← log_le_log_iff zero_lt_one (by positivity),log_one,lossFactor,
        Real.log_mul (exp_pos _).ne' (by positivity),Real.log_exp,Real.log_rpow hr]
      have h' := Real.log_nonneg hlarge
      rw [Real.log_mul (by norm_num) hr.ne'] at h'
      linarith [mul_nonneg (by linarith : 0≤s) h',
        abs_nonneg (log S.card-log (10*(L:ℝ))),abs_nonneg (log (10*(L:ℝ))-log 3)]
    apply Eventually.of_forall
    intro m
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hc)
  let t := -log (2*r)
  have ht0 : 0≤t := (neg_pos.mpr (Real.log_neg (by positivity) (lt_of_not_ge hlarge))).le
  have hX := X_pos hn
  have hY := Y_pos ha ha1 hn hk
  let u := ⌊t/X n⌋₊
  let v := ⌊t/Y a n k⌋₊ - u
  have hu : u ≤ ⌊t/Y a n k⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_left ht0 hY hy.le)
  have hv : u+v = ⌊t/Y a n k⌋₊ := Nat.add_sub_of_le hu
  have he : exp (-t) = 2*r := by rw [show -t=log (2*r) by dsimp [t];ring,exp_log (by positivity)]
  have hx : 2*r ≤ mesh n ^ u := by
    rw [← he]
    exact geom_scale (mesh_pos _) hX (log_mesh _) ht0
  have hy' : 2*r ≤ height a n k ^ (u+v) := by
    rw [← he,hv]
    exact geom_scale (height_pos ha n k) hY (by simp [Y]) ht0
  filter_upwards [eventually_ge_atTop (u+v)] with m hm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hm
  let B := (runs S [] (u+v+m)).filter (fun w => dist (sample a w) z < r)
  have hB (w : Block) (hw : w ∈ B) (w' : Block) (hw' : w' ∈ B) :
      |H w 0-H w' 0| ≤ 2*r ∧ |V a w 0-V a w' 0| ≤ 2*r := by
    have hh := dist_triangle_right (sample a w) (sample a w') z
    have h1 := (Finset.mem_filter.mp hw).2
    have h2 := (Finset.mem_filter.mp hw').2
    have hd : dist (sample a w) (sample a w') ≤ 2*r := by linarith
    rwa [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at hd
  have hmul := h.multiplicity (u:=u) (v:=v) (m:=m) (b:=[]) (T:=B) ha ha1 hk
    (Finset.filter_subset _ _) (fun w hw w' hw' => (hB w hw w' hw').1.trans hx)
    (fun w hw w' hw' => (hB w hw w' hw').2.trans (by linarith))
  rw [h.card_runs]
  push_cast
  apply le_trans _ (sample_cost ht hl hr hX hY ht0 (u:=u) (v:=v) (m:=m) rfl hv hs)
  exact_mod_cast hmul

theorem Family.dim_le (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (hn : 0<n)
    (hy : Y a n k < X n) :
    ENNReal.ofReal (exponent a n k S.card L) ≤ dimH (graph a) := by
  rcases le_total (exponent a n k S.card L) 1 with hlow|hs
  · exact (ENNReal.ofReal_le_ofReal hlow).trans (by simpa using graph_dim_lower a)
  have ha0 : 0<a := by linarith
  apply lower_from_samples (graph_compact ha0 ha1) hs
    (C:=lossFactor (exponent a n k S.card L) S.card L) (exp_pos _) (runs S []) (sample a)
  · intro m
    rw [h.card_runs]
    exact pow_pos h.size _
  · intro m w _
    have hz : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
    exact ⟨H w 0,H_mem _ hz,by simp [sample,fn_word ha0 ha1 w hz,fn_zero ha0 ha1]⟩
  · exact h.sample_estimate ha ha1 hk hn hy rfl hs
end
end Okamoto
