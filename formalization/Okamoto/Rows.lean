import Okamoto.Box
namespace Okamoto
noncomputable section
open Set Filter Metric
open scoped ENNReal NNReal Topology

def W (n k : ℕ) := (words n).filter (fun w => mid w=k)
def row (a : ℝ) (n k : ℕ) (w : Block) := ⌊low a w / height a n k⌋₊
def rows (a : ℝ) (n k : ℕ) := (W n k).image (row a n k)
def fiber (a : ℝ) (n k j : ℕ) := (W n k).filter (fun w => row a n k w = j)
def M (a : ℝ) (n k j : ℕ) := (fiber a n k j).card
def X (n : ℕ) := (n:ℝ) * Real.log 3
def Y (a : ℝ) (n k : ℕ) := -Real.log (height a n k)
def theta (a : ℝ) (n k : ℕ) := Y a n k / X n
def pressure (a : ℝ) (n k : ℕ) :=
  ∑ j ∈ rows a n k, (M a n k j:ℝ) ^ theta a n k
def contribution (a : ℝ) (n k : ℕ) :=
  if Y a n k < X n then Real.log (pressure a n k) / Y a n k else 1
def D (a : ℝ) (n : ℕ) :=
  max 1 ((Finset.range (n+1)).sup' (by simp) (contribution a n))

variable {a : ℝ} {n k j : ℕ} {w : Block}

theorem one_le_D (a : ℝ) (n : ℕ) : 1 ≤ D a n := le_max_left _ _
theorem D_le_iff (d : ℝ) : D a n ≤ d ↔
    1 ≤ d ∧ ∀ k ≤ n, Y a n k < X n → Real.log (pressure a n k) / Y a n k ≤ d := by
  simp only [D,max_le_iff,Finset.sup'_le_iff,Finset.mem_range,Nat.lt_succ_iff,contribution]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun k hk hy => by simpa [hy] using h' k hk⟩
  · rintro ⟨h,h'⟩
    refine ⟨h,fun k hk => ?_⟩
    split_ifs with hy
    · exact h' k hk hy
    · exact h

lemma mem_W : w ∈ W n k ↔ w.length=n ∧ mid w=k := by simp [W]
lemma mem_fiber : w ∈ fiber a n k j ↔ w ∈ W n k ∧ row a n k w=j := Finset.mem_filter
lemma M_pos (hj : j ∈ rows a n k) : 0 < M a n k j := by
  obtain ⟨u,hu,h⟩ := Finset.mem_image.mp hj
  exact Finset.card_pos.mpr ⟨u,mem_fiber.mpr ⟨hu,h⟩⟩
lemma W_bound (n k : ℕ) : (W n k).card ≤ 3^n :=
  (Finset.card_filter_le _ _).trans_eq (card_words n)
lemma M_bound (a : ℝ) (n k j : ℕ) : M a n k j ≤ 3^n :=
  (Finset.card_filter_le _ _).trans (W_bound _ _)
lemma M_sum (a : ℝ) (n k : ℕ) : ∑ j ∈ rows a n k, M a n k j = (W n k).card := by
  simpa only [M,fiber,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
    Finset.sum_fiberwise_of_maps_to (s:=W n k) (t:=rows a n k) (g:=row a n k)
      (fun _ hw => Finset.mem_image_of_mem _ hw) (fun _ => (1:ℕ))

lemma height_pos (ha : 1/2<a) (n k : ℕ) : 0 < height a n k := by
  have : 0<a := by linarith
  have : 0<2*a-1 := by linarith
  unfold height
  positivity
lemma scale_W (ha : 1/2<a) (hw : w ∈ W n k) : scale a w = height a n k := by
  rw [scale_eq ha,(mem_W.mp hw).1,(mem_W.mp hw).2]

theorem height_le (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) : height a n k ≤ a^n := by
  have ha0 : 0<a := by linarith
  calc
    _ ≤ a^(n-k) * a^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0≤2*a-1) (by linarith) _) (by positivity)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hk]
theorem X_pos (hn : 0<n) : 0<X n :=
  mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))
theorem Y_ge (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) :
    n * (-Real.log a) ≤ Y a n k := by
  simpa only [Y,mul_neg,Real.log_pow] using
    neg_le_neg (Real.log_le_log (height_pos ha n k) (height_le ha ha1 hk))
theorem Y_pos (ha : 1/2<a) (ha1 : a<1) (hn : 0<n) (hk : k≤n) : 0<Y a n k :=
  lt_of_lt_of_le (mul_pos (by exact_mod_cast hn : (0:ℝ)<n)
    (neg_pos.mpr (Real.log_neg (by linarith) ha1))) (Y_ge ha ha1 hk)
theorem theta_bounds (ha : 1/2<a) (ha1 : a<1) (hn : 0<n) (hk : k≤n) (hy : Y a n k<X n) :
    0 < theta a n k ∧ theta a n k < 1 :=
  ⟨div_pos (Y_pos ha ha1 hn hk) (X_pos hn), (div_lt_one (X_pos hn)).mpr hy⟩

theorem fiber_bounds (ha : 1/2<a) (ha1 : a<1) (hw : w ∈ fiber a n k j) :
    j * height a n k ≤ low a w ∧ low a w + scale a w ≤ ((j:ℝ)+2) * height a n k := by
  obtain ⟨hu,rfl⟩ := mem_fiber.mp hw
  have hr := height_pos ha n k
  have hl := low_nonneg (by linarith : 0<a) ha1 w
  rw [scale_W ha hu]
  unfold row
  exact ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hl hr.le)),by
    linarith [(div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (low a w / height a n k))]⟩

theorem V_row (ha : 1/2<a) (ha1 : a<1) (hw : w ∈ fiber a n k j) {t : ℝ} (ht : t ∈ I) :
    V a w t ∈ Icc (j * height a n k) (((j:ℝ)+2) * height a n k) := by
  obtain ⟨h1,h2⟩ := fiber_bounds ha ha1 hw
  exact Icc_subset_Icc h1 h2 (V_bounds _ _ ht)

theorem rows_card (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) :
    ((rows a n k).card:ℝ) * height a n k ≤ 2 := by
  have hr := height_pos ha n k
  have h : rows a n k ⊆ Finset.range (⌊1/height a n k⌋₊ + 1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    have hl : low a u ≤ 1 := (min_le_left _ _).trans
      (V_mem (by linarith : 0<a) ha1 u (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩)).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right hl hr.le)))
  have hb := Finset.card_le_card h
  rw [Finset.card_range] at hb
  have hd : ((rows a n k).card:ℝ) ≤ 1/height a n k + 1 := by
    have hc := Nat.cast_le (α:=ℝ) |>.mpr hb
    push_cast at hc
    exact hc.trans (add_le_add_right (Nat.floor_le (by positivity)) _)
  have he := mul_le_mul_of_nonneg_right hd hr.le
  rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at he
  have hle := (height_le ha ha1 hk).trans
    (pow_le_one₀ (by linarith : 0≤a) ha1.le)
  linarith
end
end Okamoto
