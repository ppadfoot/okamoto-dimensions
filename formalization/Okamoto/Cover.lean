import Okamoto.Words

namespace Okamoto
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
abbrev Plane := ℝ × ℝ
def square (u v r : ℝ) : Set Plane := Icc u (u+r) ×ˢ Icc v (v+r)
lemma square_diam (u v r : ℝ) : EMetric.diam (square u v r) ≤ ENNReal.ofReal r := by
  apply EMetric.diam_le
  rintro x ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ y ⟨⟨h5,h6⟩,⟨h7,h8⟩⟩
  rw [edist_dist,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [max_le_iff,abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma grid_cell {x u R r : ℝ} (hr : 0 < r) (hx : x ∈ Icc u (u+R)) :
    ∃ i : Fin (⌊R/r⌋₊+1), x ∈ Icc (u + (i:ℕ)*r) (u + (i:ℕ)*r + r) := by
  have h := div_nonneg (sub_nonneg.mpr hx.1) hr.le
  have l : (x-u)/r ≤ R/r := div_le_div_of_nonneg_right (by linarith [hx.2]) hr.le
  let i : Fin (⌊R/r⌋₊+1) := ⟨⌊(x-u)/r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono l)⟩
  have p := (le_div_iff₀ hr).mp (Nat.floor_le h)
  have q := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((x-u)/r))
  refine ⟨i,?_,?_⟩ <;> dsimp [i] <;> linarith

lemma col_H {n : ℕ} {w : Block} (hw : w ∈ words n) {t : ℝ} (ht : t ∈ I) :
    H w t ∈ Icc (idx w * mesh n) (idx w * mesh n + mesh n) := by
  rw [H_eq,mem_words.mp hw,add_mul]
  have h := mesh_pos n
  exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 h.le),
    add_le_add_right (by simpa using mul_le_mul_of_nonneg_right ht.2 h.le) _⟩

abbrev Cells (a : ℝ) (n : ℕ) :=
  Σ w : ↥(words n), Fin (⌊scale a w.val / mesh n⌋₊ + 1)

def origin (a : ℝ) (n : ℕ) (i : Cells a n) : Plane :=
  (idx i.1.val * mesh n,low a i.1.val + i.2.val * mesh n)

def cell (a : ℝ) (n : ℕ) (i : Cells a n) : Set Plane :=
  square (origin a n i).1 (origin a n i).2 (mesh n)

variable {a : ℝ}
theorem graph_cover (ha : 0 < a) (ha1 : a < 1) (n : ℕ) :
    graph a ⊆ ⋃ i, cell a n i := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨w,hw,t,ht,rfl⟩ := H_surj n hx
  have h := V_bounds a w (fn_mem ha ha1 ht)
  rw [← fn_word ha ha1 w ht] at h
  obtain ⟨j,hj⟩ := grid_cell (mesh_pos n) h
  exact mem_iUnion.mpr ⟨⟨⟨w,hw⟩,j⟩,col_H hw ht,hj⟩

theorem cells_bound (ha : 1/2 < a) (n : ℕ) :
    (Fintype.card (Cells a n) : ℝ) ≤ 2*(3*(4*a-1))^n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Nat.cast_sum,Nat.cast_add,Nat.cast_one]
  rw [Finset.sum_coe_sort (words n) (fun w => (⌊scale a w / mesh n⌋₊:ℝ) + 1)]
  calc
    _ ≤ ∑ w ∈ words n, (scale a w / mesh n + 1) := by
      exact Finset.sum_le_sum fun w _ => add_le_add_left
        (Nat.floor_le (div_nonneg (scale_nonneg a w) (mesh_pos n).le)) _
    _ = (3*(4*a-1))^n + 3^n := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,total_scale ha]
      simp [mesh,mul_pow,mul_comm]
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by linarith : 3 ≤ 3*(4*a-1)) n
      linarith

def boxD (a : ℝ) := 1 + Real.log (4*a-1) / Real.log 3
theorem boxD_pos (ha : 1/2 < a) : 0 < boxD a := by
  have hp := Real.log_pos (by linarith : 1 < 4*a-1)
  have hq := Real.log_pos (by norm_num : (1:ℝ) < 3)
  unfold boxD
  positivity
theorem boxD_power (ha : 1/2 < a) : (3:ℝ) ^ boxD a = 3*(4*a-1) := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 3)
  rw [boxD,Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3),mul_div_cancel₀ _ h.ne',
    Real.exp_log (by linarith : 0<4*a-1)]

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := by
  unfold mesh
  simpa only [one_div,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (3:ℝ)⁻¹) (by norm_num))

theorem mesh_boxD (ha : 1/2 < a) (n : ℕ) : mesh n ^ boxD a = ((3*(4*a-1))^n)⁻¹ := by
  rw [mesh,one_div, Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),boxD_power ha]

theorem finite_boxD_measure (ha : 1/2 < a) (ha1 : a < 1) : μH[boxD a] (graph a) ≤ 2 := by
  have hd (n : ℕ) (i : Cells a n) : EMetric.diam (cell a n i) ≤ ENNReal.ofReal (mesh n) :=
    square_diam _ _ _
  have hz : Tendsto (fun n => ENNReal.ofReal (mesh n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal mesh_tendsto
  apply (Measure.hausdorffMeasure_le_liminf_sum _ _ _ hz (cell a)
    (.of_forall hd) (.of_forall (graph_cover (by linarith : 0<a) ha1))).trans
  apply liminf_le_of_frequently_le' (Frequently.of_forall ?_)
  intro n
  have hp := (boxD_pos ha).le
  have hr := mesh_pos n
  calc
    _ ≤ Fintype.card (Cells a n) • ENNReal.ofReal (mesh n) ^ boxD a := by
      apply (Finset.sum_le_card_nsmul _ _ _ fun i _ => ENNReal.rpow_le_rpow (hd n i) hp).trans_eq
      rw [Finset.card_univ]
    _ = ENNReal.ofReal ((Fintype.card (Cells a n) : ℝ) * mesh n ^ boxD a) := by
      rw [nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast,ENNReal.ofReal_rpow_of_nonneg hr.le hp]
    _ ≤ ENNReal.ofReal 2 := by
      apply ENNReal.ofReal_le_ofReal
      rw [mesh_boxD ha,← div_eq_mul_inv]
      have h : 0 < 4*a-1 := by linarith
      exact (div_le_iff₀ (by positivity)).mpr (cells_bound ha n)
    _ = 2 := by norm_num

theorem graph_dim_upper (ha : 1/2 < a) (ha1 : a < 1) :
    dimH (graph a) ≤ ENNReal.ofReal (boxD a) := by
  let d : ℝ≥0 := ⟨boxD a,(boxD_pos ha).le⟩
  have h : μH[(d:ℝ)] (graph a) ≠ ∞ :=
    (lt_of_le_of_lt (finite_boxD_measure ha ha1) (by norm_num : (2:ℝ≥0∞) < ∞)).ne
  rw [show ENNReal.ofReal (boxD a) = ↑d by rw [show boxD a = (d:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]]
  exact dimH_le_of_hausdorffMeasure_ne_top (d:=d) h
end
end Okamoto
