import Okamoto.Scales
namespace Okamoto
noncomputable section
open Real Set
variable {a δ : ℝ} {m n k j : ℕ} {z : Plane}

def eligible (a : ℝ) (m : ℕ) := (Finset.range (m+1)).filter (fun k => Y a m k < X m)
def stage (a δ : ℝ) (m : ℕ) : Set Plane := flat a m ∪ ⋃ k ∈ eligible a m, layer a δ m k
def band (a δ : ℝ) (N H : ℕ) : Set Plane := ⋃ m ∈ Finset.Icc N H, stage a δ m

structure Hit (a : ℝ) (z : Plane) (m k j : ℕ) : Prop where
  le : k≤m
  row : j ∈ rows a m k
  vert : z.2 ∈ strip a m k j
  col : ∃ w ∈ fiber a m k j, z.1 ∈ columnI m w ∧ z.2 ∈ Icc (low a w) (low a w+scale a w)

lemma has_hit (ha : 1/2<a) (ha1 : a<1) (hz : z ∈ graph a) (m : ℕ) :
    ∃ k j, Hit a z m k j := by
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨w,hw,t,ht,rfl⟩ := H_surj m hx
  have ha0 : 0<a := by linarith
  have hW : w ∈ W m (mid w) := mem_W.mpr ⟨mem_words.mp hw,rfl⟩
  have hf : w ∈ fiber a m (mid w) (row a m (mid w) w) := mem_fiber.mpr ⟨hW,rfl⟩
  have hv := V_row ha ha1 hf (fn_mem ha0 ha1 ht)
  have hc := V_bounds a w (fn_mem ha0 ha1 ht)
  rw [← fn_word ha0 ha1 w ht] at hv hc
  exact ⟨mid w,row a m (mid w) w, (mid_le w).trans_eq (mem_words.mp hw),
    Finset.mem_image_of_mem _ hW,hv,w,hf,col_H hw ht,hc⟩

lemma Hit.active (h : Hit a z m k j) (ha : 1/2<a) (hz : z ∉ stage a δ m) :
    Y a m k < X m := by
  by_contra! hle
  obtain ⟨w,hw,hc,hv⟩ := h.col
  have hr : height a m k ≤ mesh m := by
    rw [← Real.log_le_log_iff (height_pos ha _ _) (mesh_pos _),log_mesh]
    unfold X Y at hle
    linarith
  rw [scale_W ha (mem_fiber.mp hw).1] at hv
  have hm := mem_words.mpr (mem_W.mp (mem_fiber.mp hw).1).1
  apply hz
  exact Or.inl (mem_iUnion₂.mpr ⟨w,hm,hc,Icc_subset_Icc le_rfl (add_le_add_right hr _) hv⟩)

def rate (a : ℝ) (m k j : ℕ) := log (M a m k j) / X m
lemma Hit.bounds (h : Hit a z m k j) (hm : 0<m) :
    0 ≤ rate a m k j ∧ rate a m k j ≤ 1 := by
  have hp := M_pos h.row
  have hm' : (1:ℝ) ≤ M a m k j := by exact_mod_cast hp
  refine ⟨div_nonneg (Real.log_nonneg hm') (X_pos hm).le,(div_le_one (X_pos hm)).mpr ?_⟩
  have hh : (M a m k j:ℝ) ≤ 3^m := by exact_mod_cast M_bound a m k j
  simpa only [X,Real.log_pow] using Real.log_le_log (by positivity) hh

lemma Hit.descend {l i : ℕ} (h : Hit a z m k j)
    (ht : Hit a z (prior a m k) l i) (ha : 1/2<a) (ha1 : a<1) (hd : 0<δ)
    (hm : 0<m) (hn : 0<prior a m k) (hz : z ∉ stage a δ m)
    (hz' : z ∉ stage a δ (prior a m k)) :
    rate a m k j + δ ≤ rate a (prior a m k) l i := by
  classical
  let n := prior a m k
  have hy := h.active ha hz
  have hl := ht.active ha hz'
  have hn' := prior_lt hy hm
  have hr : height a m k ≤ height a n l := by
    apply (prior_scale ha ha1 h.le hm).1.trans
    rw [← Real.log_le_log_iff (mesh_pos _) (height_pos ha n l),log_mesh]
    unfold Y X at hl
    unfold n; linarith
  have hj : k ∈ eligible a m := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.le),hy⟩
  have hi : l ∈ Finset.range (m+1) := Finset.mem_range.mpr (by have := ht.le; omega)
  have hbad : threshold a δ m k j < (M a n l i:ℝ) := by
    by_contra! hb
    have hu : i ∈ neighbors a δ m k j l :=
      Finset.mem_filter.mpr ⟨ht.row,hr,⟨z.2,h.vert,ht.vert⟩,hb⟩
    obtain ⟨w,hw,hc,_⟩ := ht.col
    exact hz (Or.inr (mem_iUnion₂.mpr ⟨k,hj,mem_iUnion₂.mpr ⟨j,h.row,
      mem_iUnion₂.mpr ⟨l,hi,mem_iUnion₂.mpr ⟨i,hu,mem_iUnion₂.mpr ⟨w,hw,hc,h.vert⟩⟩⟩⟩⟩))
  have h1 := M_pos h.row
  have h2 := M_pos ht.row
  unfold threshold at hbad
  have hh := Real.log_lt_log (by positivity) hbad
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_rpow (by positivity)] at hh
  have hx : X n ≤ Y a m k := by
    rw [X]
    have hp := Real.log_pos (by norm_num : (1:ℝ)<3)
    exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (Y_pos ha ha1 hm h.le).le hp.le))
  have he : δ*Y a m k + theta a m k * log (M a m k j) =
      (rate a m k j+δ) * Y a m k := by
    unfold theta rate
    ring
  change _ ≤ log (M a n l i) / X n
  rw [le_div_iff₀ (X_pos hn)]
  apply le_trans _ hh.le
  rw [he]
  exact mul_le_mul_of_nonneg_left hx (add_nonneg (h.bounds hm).1 hd.le)

lemma cover_band (ha : 1/2<a) (ha1 : a<1) (hd : 0<δ)
    {C L N : ℕ} (hC : 1≤C) (hα : log 3 ≤ C * (-log a)) (hL : 1 < L*δ)
    (hN : 0<N) : graph a ⊆ band a δ N (C^L*N) := by
  intro z hz
  choose k j hit using has_hit ha ha1 hz
  by_contra he
  have miss (m : ℕ) (hl : N≤m) (hu : m≤C^L*N) : z ∉ stage a δ m :=
    fun h => he (mem_iUnion₂.mpr ⟨m,Finset.mem_Icc.mpr ⟨hl,hu⟩,h⟩)
  have go (t : ℕ) (m : ℕ) (hl : C^t*N≤m) (hu : m≤C^L*N) :
      rate a m (k m) (j m) + t*δ ≤ 1 := by
    induction t generalizing m with
    | zero =>
      simp only [pow_zero,one_mul] at hl
      simpa using ((hit m).bounds (hN.trans_le hl)).2
    | succ t ih =>
      have hmn : N≤m := (Nat.le_mul_of_pos_left N (pow_pos hC _)).trans hl
      have hm := hN.trans_le hmn
      let n := prior a m (k m)
      have hn : n<m := prior_lt ((hit m).active ha (miss m hmn hu)) hm
      have hlow : C^t*N ≤ n := by
        apply prior_ge
        apply le_trans _ (Y_ge ha ha1 (hit m).le)
        have hc : C^t*N*C ≤ m := by
          rw [pow_succ] at hl
          rwa [mul_right_comm] at hl
        have hc' : ((C^t*N:ℕ):ℝ)*C ≤ m := by exact_mod_cast hc
        unfold X
        apply (mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg _)).trans
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc' (neg_pos.mpr (log_neg (by linarith) ha1)).le
      have hnm : N≤n := (Nat.le_mul_of_pos_left N (pow_pos hC _)).trans hlow
      have hnu := hn.le.trans hu
      have hh := (hit m).descend (hit n) ha ha1 hd hm (hN.trans_le hnm)
        (miss m hmn hu) (miss n hnm hnu)
      have hi := ih n hlow hnu
      rw [Nat.cast_succ]
      change rate a m (k m) (j m) + δ ≤ rate a n (k n) (j n) at hh
      linarith
  have hb := go L _ (le_refl _) (le_refl _)
  have hp := ((hit (C^L*N)).bounds (by positivity)).1
  linarith
end
end Okamoto
