import Okamoto.RowLaw
namespace Okamoto.Golden
noncomputable section
open Set
variable {F : ℝ → ℝ} {x y m R : ℝ}

def clip (F : ℝ → ℝ) (x y t : ℝ) := F (min (max t x) y)
lemma clip_mono (h : Monotone F) (x y : ℝ) : Monotone (clip F x y) :=
  fun _ _ he => h (min_le_min (max_le_max he le_rfl) le_rfl)
lemma clip_bounds (h : Monotone F) (hxy : x≤y) (t : ℝ) :
    F x ≤ clip F x y t ∧ clip F x y t ≤ F y :=
  ⟨h (le_min (le_max_right _ _) hxy),h (min_le_right _ _)⟩
lemma clip_split (F : ℝ → ℝ) (hl : x≤m) (hr : m≤y) (t : ℝ) :
    clip F x y t = clip F x m t + clip F m y t - F m := by
  unfold clip
  rcases le_total t m with h | h
  · rw [min_eq_left (max_le h hl),min_eq_left ((max_le h hl).trans hr),
      max_eq_right h,min_eq_left hr]
    ring
  · rw [max_eq_left (hl.trans h),max_eq_left h,min_eq_right h]
    ring

def inc (F : ℝ → ℝ) (R : ℝ) (j : ℕ) := F (((j:ℝ)+2)*R) - F (j*R)
def affinitySum (s : Finset ℕ) (R : ℝ) (F : ℝ → ℝ) :=
  ∑ j ∈ s, Real.sqrt (inc F R j) * Real.sqrt R
lemma inc_nn (h : Monotone F) (hr : 0≤R) (j : ℕ) : 0 ≤ inc F R j :=
  sub_nonneg.mpr (h (by linarith))

lemma inc_sum (h : Monotone F) (hr : 0≤R) (s : Finset ℕ) {l u : ℝ}
    (b : ∀ t, l ≤ F t ∧ F t ≤ u) : (∑ j ∈ s, inc F R j) ≤ 2*(u-l) := by
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range s
  apply (Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => inc_nn h hr i)).trans
  let f (i : ℕ) := F (i*R)
  have he (j : ℕ) : inc F R j = (f (j+1) - f j) + (f ((j+1)+1) - f (j+1)) := by
    simp only [inc,f,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    try ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub,
    Finset.sum_range_sub (fun j => f (j+1))]
  unfold f
  linarith [(b ((n:ℝ)*R)).2,(b (((n+1:ℕ):ℝ)*R)).2,(b ((0:ℕ)*R)).1,
    (b (((0+1:ℕ):ℝ)*R)).1]

lemma support_size (s : Finset ℕ) (hr : 0<R) (hl : R ≤ y-x)
    (hs : ∀ j ∈ s, j*R ≤ y ∧ x ≤ ((j:ℝ)+2)*R) :
    (s.card:ℝ)*R ≤ 4*(y-x) := by
  let k := ⌊(y-x)/R + 2⌋₊
  have hb : s.card ≤ k+1 := by
    apply small_spread s id k (injOn_id _)
    intro i hi j hj
    have hh : (i:ℝ)-(j:ℝ) ≤ (y-x)/R + 2 := by
      rw [← sub_le_iff_le_add,le_div_iff₀ hr]
      linarith [(hs i hi).1,(hs j hj).2]
    have hk : (i:ℝ) < (j:ℝ) + k + 1 := by
      unfold k
      linarith [Nat.lt_floor_add_one ((y-x)/R + 2)]
    have hk' : i < j+k+1 := by exact_mod_cast hk
    exact Nat.le_of_lt_succ hk'
  have hc : (s.card:ℝ) ≤ k+1 := by exact_mod_cast hb
  have hd : (k:ℝ) ≤ (y-x)/R+2 := Nat.floor_le (by
    have hh : 0≤y-x := hr.le.trans hl
    positivity)
  have he : (s.card:ℝ)-3 ≤ (y-x)/R := by linarith
  linarith [(le_div_iff₀ hr).mp he]

lemma affinity_local (h : Monotone F) (hr : 0<R) (hl : R ≤ y-x) (s : Finset ℕ) :
    affinitySum s R (clip F x y) ≤ 3 * (Real.sqrt (F y - F x) * Real.sqrt (y-x)) := by
  have hxy := sub_nonneg.mp (hr.le.trans hl)
  have hn := sub_nonneg.mpr (h hxy)
  have ht := clip_mono h x y
  let S := s.filter (fun j : ℕ => j*R ≤ y ∧ x ≤ ((j:ℝ)+2)*R)
  have hb := support_size S hr hl (by intro j hj; exact (Finset.mem_filter.mp hj).2)
  have he : affinitySum s R (clip F x y) = affinitySum S R (clip F x y) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hi'
    have h0 : inc (clip F x y) R i = 0 := by
      by_cases h1 : i*R ≤ y
      · have h2 : ((i:ℝ)+2)*R ≤ x := le_of_not_ge
          (fun h2 => hi' (Finset.mem_filter.mpr ⟨hi,h1,h2⟩))
        simp [inc,clip,max_eq_right h2,max_eq_right (by linarith : (i:ℝ)*R ≤ x)]
      · have h2 := le_of_not_ge h1
        have h3 : y≤((i:ℝ)+2)*R := by linarith
        simp [inc,clip,min_eq_right (h2.trans (le_max_left (i*R) x)),
          min_eq_right (h3.trans (le_max_left _ x))]
    simp [h0]
  rw [he]
  let f := clip F x y
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => Real.sqrt (inc f R j)) (fun _ => Real.sqrt R)
  have hsq (i : ℕ) : Real.sqrt (inc f R i)^2 = inc f R i := Real.sq_sqrt (inc_nn ht hr.le i)
  simp only [hsq,Real.sq_sqrt hr.le,Finset.sum_const,nsmul_eq_mul] at hc
  have hi := inc_sum ht hr.le S (clip_bounds h hxy)
  have hq : (affinitySum S R f)^2 ≤ (2*(F y-F x)) * (4*(y-x)) :=
    hc.trans (mul_le_mul hi hb (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (hr.le.trans hl)]
  nlinarith [mul_nonneg hn (hr.le.trans hl)]

lemma affinity_split (h : Monotone F) (hr : 0<R) (hl : x≤m) (hu : m≤y) (s : Finset ℕ) :
    affinitySum s R (clip F x y) ≤
      affinitySum s R (clip F x m) + affinitySum s R (clip F m y) := by
  unfold affinitySum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h1 := inc_nn (clip_mono h x m) hr.le i
  have h2 := inc_nn (clip_mono h m y) hr.le i
  have e : inc (clip F x y) R i = inc (clip F x m) R i + inc (clip F m y) R i := by
    unfold inc
    rw [clip_split F hl hu,clip_split F hl hu (i*R)]
    ring
  rw [e,Real.sqrt_le_iff,add_sq,Real.sq_sqrt h1,Real.sq_sqrt h2]
  exact ⟨by positivity,by linarith [mul_nonneg (Real.sqrt_nonneg (inc (clip F x m) R i)) (Real.sqrt_nonneg (inc (clip F m y) R i))]⟩
end
end Okamoto.Golden
