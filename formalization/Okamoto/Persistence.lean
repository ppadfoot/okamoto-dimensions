import Okamoto.Error
namespace Okamoto
noncomputable section
open Real Set Filter Metric
open scoped ENNReal NNReal Topology
variable {a : ℝ} {S : Finset Block} {n k L m b : ℕ}

lemma pressure_subfamily (ht0 : 0 ≤ theta a n k) (ht : theta a n k < 1) (hs : S ⊆ W n k) {B : ℕ} (_hB : 0<B)
    (hb : ∀ j, (S.filter (fun w => row a n k w=j)).card ≤ B) :
    (S.card:ℝ)*(B:ℝ)^(theta a n k-1) ≤ pressure a n k := by
  let c (j : ℕ) := (S.filter (fun w => row a n k w=j)).card
  have he := Finset.sum_fiberwise_of_maps_to (s:=S) (t:=rows a n k) (g:=row a n k)
    (fun _ hw => Finset.mem_image_of_mem _ (hs hw)) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at he
  rw [← he,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  change (c j:ℝ)*(B:ℝ)^(theta a n k-1) ≤ (M a n k j:ℝ)^theta a n k
  rcases Nat.eq_zero_or_pos (c j) with e|e
  · rw [e,Nat.cast_zero,zero_mul]
    positivity
  have hc : c j ≤ M a n k j := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hw
    exact mem_fiber.mpr ⟨hs h1,h2⟩
  have hm : 0 < (c j:ℝ) := by positivity
  calc
    _ ≤ (c j:ℝ)*(c j:ℝ)^(theta a n k-1) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm
        (by exact_mod_cast hb j) (sub_nonpos.mpr ht.le)) hm.le
    _ = (c j:ℝ)^theta a n k := by rw [Real.rpow_sub hm,Real.rpow_one,mul_div_cancel₀ _ hm.ne']
    _ ≤ _ := Real.rpow_le_rpow hm.le (by exact_mod_cast hc) (by assumption)

lemma pad_zero (b : ℕ) : mid (List.replicate b 0) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [List.replicate_succ,mid,ih]

lemma height_repeat (a : ℝ) (hk : k≤n) (m b : ℕ) :
    height a (m*n+b) (m*k) = (height a n k)^m * a^b := by
  have h := Nat.mul_le_mul_left m hk
  unfold height
  rw [show m*n+b-m*k=(n-k)*m+b by rw [Nat.sub_mul,mul_comm n,mul_comm k];omega,
    pow_add,mul_pow,← pow_mul,← pow_mul,mul_comm m k]
  ring

lemma Y_repeat (ha : 1/2<a) (hk : k≤n) (m b : ℕ) :
    Y a (m*n+b) (m*k) = (m:ℝ)*Y a n k + b*(-log a) := by
  have hp : 0<a := by linarith
  have hr := height_pos ha n k
  rw [Y,height_repeat a hk,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Y]
  ring
lemma X_repeat (n m b : ℕ) : X (m*n+b) = (m:ℝ)*X n + X b := by
  unfold X
  push_cast
  ring

variable (h : Family a n k S L)
include h
lemma Family.runs_W (m b : ℕ) : runs S (List.replicate b 0) m ⊆ W (m*n+b) (m*k) := by
  simpa only [List.length_replicate,pad_zero,add_zero] using h.type_runs (List.replicate b 0) m

lemma Family.fiber_runs (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (m b j : ℕ) :
    ((runs S (List.replicate b 0) m).filter (fun w => row a (m*n+b) (m*k) w=j)).card ≤ (10*L)^m := by
  let T := (runs S (List.replicate b 0) m).filter (fun w => row a (m*n+b) (m*k) w=j)
  have he (w : Block) (hw : w ∈ T) :
      V a w 0 ∈ strip a (m*n+b) (m*k) j := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hw
    exact V_row ha ha1 (mem_fiber.mpr ⟨h.runs_W m b h1,h2⟩) ⟨le_rfl,zero_le_one⟩
  have hl : height a (m*n+b) (m*k) ≤ height a n k ^ m := by
    rw [height_repeat a hk]
    exact mul_le_of_le_one_right (pow_pos (height_pos ha n k) m).le
      (pow_le_one₀ (by linarith : 0≤a) ha1.le)
  have hy : narrowY a n k m T := by
    intro w hw t ht
    obtain ⟨h1,h2⟩ := he w hw
    obtain ⟨h3,h4⟩ := he t ht
    rw [abs_le]
    constructor <;> linarith
  have hc := h.vert_runs (m:=0) (b:=List.replicate b 0) ha ha1 hk (Finset.filter_subset _ _) hy
  simpa only [pow_zero,mul_one,add_zero] using hc

lemma Family.repeat_log (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (hm : 0<m)
    (ht : 0 ≤ theta a (m*n+b) (m*k)) (ht' : theta a (m*n+b) (m*k)<1) :
    log S.card + (theta a (m*n+b) (m*k)-1) * log (10*(L:ℝ)) ≤
      log (pressure a (m*n+b) (m*k)) / (m:ℝ) := by
  have hl := h.pos
  have hs := h.size
  have hp := pressure_subfamily ht ht' (h.runs_W m b) (by positivity) (h.fiber_runs ha ha1 hk m b)
  rw [h.card_runs] at hp
  push_cast at hp
  have he := log_le_log (by positivity) hp
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),log_pow,log_pow] at he
  rw [le_div_iff₀ (by positivity : 0<(m:ℝ))]
  linarith
end
end Okamoto
