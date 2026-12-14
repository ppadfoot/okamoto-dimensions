import Okamoto.Cover
namespace Okamoto
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

lemma interval_cost {ι : Type} (s : Finset ι) (v : ι → ℝ) {y h r : ℝ} (hr : 0 ≤ r)
    (hc : Icc y (y+h) ⊆ ⋃ j ∈ s, Icc (v j) (v j+r)) :
    h ≤ (s.card:ℝ)*r := by
  have H := (measure_mono (μ:=volume) hc).trans
    (measure_biUnion_finset_le s (fun j => Icc (v j) (v j+r)))
  simp only [Real.volume_Icc,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul] at H
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H

def touches (n : ℕ) (u : ℝ) (w : Block) : Prop :=
  idx w * mesh n ≤ u + mesh n ∧ u ≤ idx w * mesh n + mesh n

open Classical in
def columns (n : ℕ) (u : ℝ) := (words n).filter (touches n u)

lemma small_spread {α : Type} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (inj : InjOn f s) (h : ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j + k) :
    s.card ≤ k+1 := by
  rcases s.eq_empty_or_nonempty with he | hn
  · simp [he]
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image _ f hn
  rw [← Finset.card_range (k+1)]
  apply Finset.card_le_card_of_injOn (fun i => f i - f j)
  · intro i hi
    simp only [Finset.coe_range, Set.mem_Iio]
    have := h i hi j hj
    omega
  · intro i hi l hl he
    apply inj hi hl
    have := hmin i hi
    have := hmin l hl
    dsimp at he
    omega

lemma columns_le (n : ℕ) (u : ℝ) : (columns n u).card ≤ 3 := by
  classical
  apply small_spread _ idx 2
  · intro i hi j hj
    exact idx_inj (((mem_words.mp (Finset.mem_filter.mp hi).1)).trans
      (mem_words.mp (Finset.mem_filter.mp hj).1).symm)
  · intro i hi j hj
    have hl := (Finset.mem_filter.mp hi).2.1
    have hr := (Finset.mem_filter.mp hj).2.2
    have hh : (idx i:ℝ) ≤ idx j + 2 := by
      apply le_of_mul_le_mul_right _ (mesh_pos n)
      linarith
    exact_mod_cast hh

variable {a : ℝ}
theorem squares_lower (ha : 1/2 < a) (ha1 : a < 1) (n : ℕ)
    {ι : Type} [Fintype ι] (p : ι → Plane)
    (hc : graph a ⊆ ⋃ i, square (p i).1 (p i).2 (mesh n)) :
    (3*(4*a-1))^n ≤ 3 * (Fintype.card ι : ℝ) := by
  classical
  have ha0 : 0<a := by linarith
  let S := fun w => Finset.univ.filter (fun i => touches n (p i).1 w)
  have hc' (w : Block) (hw : w ∈ words n) :
      scale a w ≤ ((S w).card:ℝ) * mesh n := by
    apply interval_cost _ (fun i => (p i).2) (y:=low a w) (mesh_pos n).le
    intro y hy
    rw [← cylinder_range ha0 ha1] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ⟨H w t,H_mem w ht,rfl⟩)
    obtain ⟨hp,hq⟩ := hj.1
    obtain ⟨h1,h2⟩ := col_H hw ht
    have hj' : j ∈ S w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1.trans hq,hp.trans h2⟩
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj',hj.2⟩⟩
  have hb : (∑ w ∈ words n, (S w).card) ≤ 3 * Fintype.card ι := by
    calc
      _ = ∑ i : ι, (columns n (p i).1).card := by
        simp only [S,columns,Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _i : ι, 3 := Finset.sum_le_sum (fun i _ => columns_le _ _)
      _ = _ := by simp [mul_comm]
  have h := Finset.sum_le_sum hc'
  rw [total_scale ha,← Finset.sum_mul,← Nat.cast_sum] at h
  have he : (4*a-1)^n ≤ (3*(Fintype.card ι:ℝ)) * mesh n :=
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (mesh_pos n).le)
  rw [mesh,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm] at he
  rwa [mul_pow]

def Covers (a r : ℝ) (m : ℕ) := ∃ p : Fin m → Plane, graph a ⊆ ⋃ i, square (p i).1 (p i).2 r
theorem covers_mono {r t : ℝ} {m : ℕ} (h : Covers a r m) (hrt : r ≤ t) : Covers a t m := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,hp.trans (iUnion_mono (fun i => ?_))⟩
  exact Set.prod_mono (Icc_subset_Icc le_rfl (by gcongr)) (Icc_subset_Icc le_rfl (by gcongr))

lemma has_cover (ha : 0<a) (ha1 : a<1) (n : ℕ) :
    Covers a (mesh n) (Fintype.card (Cells a n)) := by
  let e := (Fintype.equivFin (Cells a n)).symm
  refine ⟨fun i => origin a n (e i),?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp (graph_cover ha ha1 n hz)
  exact mem_iUnion.mpr ⟨e.symm j, by simp only [e.apply_symm_apply]; exact hj⟩

open Classical in
def countSquares (a r : ℝ) : ℕ :=
  if h : ∃ m, Covers a r m then Nat.find h else 0
theorem count_min {r : ℝ} {m : ℕ} (h : Covers a r m) :
    Covers a r (countSquares a r) ∧ countSquares a r ≤ m := by
  classical
  have he : ∃ m, Covers a r m := ⟨m,h⟩
  rw [countSquares,dif_pos he]
  exact ⟨Nat.find_spec he,Nat.find_min' he h⟩

lemma square_bounds (ha : 1/2<a) (ha1 : a<1) {r : ℝ} {n : ℕ}
    (h1 : mesh (n+1) ≤ r) (h2 : r ≤ mesh n) :
    (3*(4*a-1))^n ≤ 3 * (countSquares a r:ℝ) ∧
    (countSquares a r:ℝ) ≤ 2*(3*(4*a-1))^(n+1) := by
  obtain ⟨h,h'⟩ := count_min (covers_mono (has_cover (by linarith : 0<a) ha1 (n+1)) h1)
  obtain ⟨p,hp⟩ := covers_mono h h2
  exact ⟨by simpa using squares_lower ha ha1 n p hp,
    le_trans (Nat.cast_le.mpr h') (cells_bound ha _)⟩
lemma between_mesh {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ n : ℕ, mesh (n+1) ≤ r ∧ r ≤ mesh n := by
  have he : ∃ n, mesh n ≤ r := (mesh_tendsto.eventually (ge_mem_nhds hr)).exists
  have hp := Nat.find_spec he
  cases h : Nat.find he with
  | zero =>
    rw [h] at hp
    simp [mesh] at hp
    linarith
  | succ n =>
    rw [h] at hp
    exact ⟨n,hp,le_of_not_ge (Nat.find_min he (show n < Nat.find he by omega))⟩

lemma log_mesh (n : ℕ) : Real.log (mesh n) = -(n * Real.log 3) := by
  rw [mesh,one_div,Real.log_inv,Real.log_pow]

lemma log_error (ha : 1/2<a) (ha1 : a<1) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    let b := Real.log (3*(4*a-1))
    let l := Real.log (countSquares a r)
    boxD a - (b + Real.log 3)/(-Real.log r) ≤ l / (-Real.log r) ∧
      l / (-Real.log r) ≤ boxD a + (b + Real.log 2)/(-Real.log r) := by
  dsimp only
  obtain ⟨n,h1,h2⟩ := between_mesh hr hr1
  obtain ⟨hl,hu⟩ := square_bounds ha ha1 h1 h2
  have h3 : 0 < 3*(4*a-1) := by linarith
  have hC : 0 < (countSquares a r:ℝ) := by
    have := lt_of_lt_of_le (pow_pos h3 n) hl
    linarith
  have h4 := Real.log_le_log (mesh_pos _) h1
  have h5 := Real.log_le_log hr h2
  rw [log_mesh,Nat.cast_add,Nat.cast_one] at h4
  rw [log_mesh] at h5
  have h6 := Real.log_le_log (pow_pos h3 n) hl
  have h7 := Real.log_le_log hC hu
  rw [Real.log_pow,Real.log_mul (by norm_num) hC.ne'] at h6
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ h3.ne'),Real.log_pow,Nat.cast_add,Nat.cast_one] at h7
  have hp : 0 < - Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  have he : boxD a * Real.log 3 = Real.log (3*(4*a-1)) := by
    rw [← boxD_power ha,Real.log_rpow (by norm_num : (0:ℝ)<3)]
  constructor
  · rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    have h := mul_le_mul_of_nonneg_left h4 (boxD_pos ha).le
    rw [← he] at h6 ⊢
    linarith
  · rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    have h := mul_le_mul_of_nonneg_left h5 (boxD_pos ha).le
    rw [← he] at h7 ⊢
    linarith

/-- Box dimension using arbitrary positive side lengths and the smallest
number of closed axis-parallel squares covering the graph. -/
theorem box_dimension (ha : 1/2<a) (ha1 : a<1) :
    Tendsto (fun r : ℝ => Real.log (countSquares a r) / (-Real.log r))
      (𝓝[>] 0) (𝓝 (boxD a)) := by
  have ht : Tendsto (fun r => -Real.log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hz (c : ℝ) : Tendsto (fun r => c/(-Real.log r)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h := (hz (Real.log (3*(4*a-1)) + Real.log 3)).const_sub (boxD a)
  have k := (hz (Real.log (3*(4*a-1)) + Real.log 2)).const_add (boxD a)
  rw [sub_zero] at h
  rw [add_zero] at k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h k
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with r hr hr'
    exact (log_error ha ha1 hr hr').1
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with r hr hr'
    exact (log_error ha ha1 hr hr').2
end
end Okamoto
