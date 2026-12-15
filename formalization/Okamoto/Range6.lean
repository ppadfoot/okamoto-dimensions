import Okamoto.Range5
/-!
# Theorem 18: persistence under adding a Lipschitz function of `x`

The shear `(x, y) ↦ (x, y + b(x))` with `b` Lipschitz is bi-Lipschitz for the maximum norm.
Hence it preserves the Hausdorff dimension of every set and the exact dimension of every
finite measure; the graph of `f_a + b` over `E` is the shear of `G(E)`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)

/-- The shear by `b`. -/
def shear (b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + b p.1)

include hb in
lemma shear_lip (c : ℝ) : LipschitzWith (1 + K) (shear (fun x => c * 0 + b x)) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  simp only [shear, mul_zero, zero_add, Prod.dist_eq, Real.dist_eq]
  have h1 : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have h2 : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  have hbq : |b p.1 - b q.1| ≤ K * |p.1 - q.1| := by
    have := hb.dist_le_mul p.1 q.1; rwa [Real.dist_eq, Real.dist_eq] at this
  have hK : (0:ℝ) ≤ K := K.2
  push_cast
  refine max_le (by nlinarith [abs_nonneg (p.1 - q.1)]) ?_
  calc |p.2 + b p.1 - (q.2 + b q.1)| ≤ |p.2 - q.2| + |b p.1 - b q.1| := by
        rw [show p.2 + b p.1 - (q.2 + b q.1) = (p.2 - q.2) + (b p.1 - b q.1) by ring]
        exact abs_add_le _ _
    _ ≤ (1 + K) * max |p.1 - q.1| |p.2 - q.2| := by nlinarith

include hb in
lemma shear_lip' : LipschitzWith (1 + K) (shear b) := by
  simpa using shear_lip hb 0

lemma shear_neg_shear (p : ℝ × ℝ) : shear (fun x => -b x) (shear b p) = p := by
  simp [shear]

lemma shear_shear_neg (p : ℝ × ℝ) : shear b (shear (fun x => -b x) p) = p := by
  simp [shear]

include hb in
/-- **The shear preserves Hausdorff dimension.** -/
theorem dimH_shear (A : Set (ℝ × ℝ)) : dimH (shear b '' A) = dimH A := by
  have hb' : LipschitzWith K (fun x => -b x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, show -b x - -b y = -(b x - b y) by ring, abs_neg, ← Real.dist_eq]
    exact hb.dist_le_mul x y
  refine le_antisymm ((shear_lip' hb).dimH_image_le A) ?_
  calc dimH A = dimH (shear (fun x => -b x) '' (shear b '' A)) := by
        rw [image_image]; simp [shear_neg_shear]
    _ ≤ dimH (shear b '' A) := (shear_lip' hb').dimH_image_le _

/-- The graph of `f_a + b` over `E`. -/
def Gb (a : ℝ) (b : ℝ → ℝ) (E : Set ℝ) : Set (ℝ × ℝ) := (fun x => (x, fn a x + b x)) '' E

lemma Gb_eq (a : ℝ) (E : Set ℝ) : Gb a b E = shear b '' Gs a E := by
  unfold Gb Gs; rw [image_image]; rfl

include hb in
/-- **Graph dimensions persist after adding a Lipschitz function.** -/
theorem dimH_Gb (a : ℝ) (E : Set ℝ) : dimH (Gb a b E) = dimH (Gs a E) := by
  rw [Gb_eq]; exact dimH_shear hb _

/-- The shear as a homeomorphism. -/
def shearHomeo (hb : LipschitzWith K b) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := shear b
  invFun := shear fun x => -b x
  left_inv := shear_neg_shear
  right_inv := shear_shear_neg
  continuous_toFun := (shear_lip' hb).continuous
  continuous_invFun := by
    have hb' : LipschitzWith K (fun x => -b x) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, show -b x - -b y = -(b x - b y) by ring, abs_neg, ← Real.dist_eq]
      exact hb.dist_le_mul x y
    exact (shear_lip' hb').continuous

include hb in
/-- **Exact dimensions of measures persist under the shear.** -/
theorem exactDim_shear {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {d : ℝ} (h : ExactDim μ d) :
    ExactDim (μ.map (shear b)) d := by
  unfold ExactDim at h ⊢
  have hemb : MeasurableEmbedding (shear b) := (shearHomeo hb).measurableEmbedding
  rw [hemb.ae_map_iff]
  have hb' : LipschitzWith K (fun x => -b x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, show -b x - -b y = -(b x - b y) by ring, abs_neg, ← Real.dist_eq]
    exact hb.dist_le_mul x y
  set c : ℝ := 1 + K
  have hc : 1 ≤ c := by have := K.coe_nonneg; simp only [c]; linarith
  have hc0 : 0 < c := by linarith
  filter_upwards [h, ae_ball_pos μ] with z hz hpos
  -- balls are comparable
  have hsub1 : ∀ r, 0 ≤ r → closedBall z (r / c) ⊆ shear b ⁻¹' closedBall (shear b z) r := by
    intro r hr w hw
    rw [mem_preimage, mem_closedBall]
    calc dist (shear b w) (shear b z) ≤ c * dist w z := (shear_lip' hb).dist_le_mul w z
      _ ≤ c * (r / c) := mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) hc0.le
      _ = r := by field_simp
  have hsub2 : ∀ r, shear b ⁻¹' closedBall (shear b z) r ⊆ closedBall z (c * r) := by
    intro r w hw
    rw [mem_preimage, mem_closedBall] at hw
    rw [mem_closedBall]
    calc dist w z = dist (shear (fun x => -b x) (shear b w)) (shear (fun x => -b x) (shear b z)) := by
          rw [shear_neg_shear, shear_neg_shear]
      _ ≤ c * dist (shear b w) (shear b z) := (shear_lip' hb').dist_le_mul _ _
      _ ≤ c * r := mul_le_mul_of_nonneg_left hw hc0.le
  have hmap : ∀ r, (μ.map (shear b)) (closedBall (shear b z) r) =
      μ (shear b ⁻¹' closedBall (shear b z) r) := fun r =>
    Measure.map_apply (shearHomeo hb).continuous.measurable measurableSet_closedBall
  -- rescaled limits
  have hlog : Tendsto (fun r : ℝ => log r) (𝓝[>] 0) atBot := tendsto_log_nhdsGT_zero
  have hscale : ∀ k : ℝ, 0 < k → Tendsto (fun r => log (μ.real (closedBall z (k * r))) / log r)
      (𝓝[>] 0) (𝓝 d) := by
    intro k hk
    have hkr : Tendsto (fun r : ℝ => k * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const_mul k).continuousAt.tendsto
          : Tendsto (fun r : ℝ => k * r) (𝓝[>] 0) (𝓝 (k * 0)))
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hk hr
    have h1 := hz.comp hkr
    have h2 : Tendsto (fun r : ℝ => log (k * r) / log r) (𝓝[>] 0) (𝓝 1) := by
      have hinv : Tendsto (fun r : ℝ => (log r)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atBot_zero.comp hlog
      have := (hinv.const_mul (log k)).const_add 1
      rw [mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr hr1
      have hlr : log r ≠ 0 := (log_neg hr hr1.2).ne
      rw [log_mul hk.ne' (ne_of_gt hr), add_div, div_self hlr, div_eq_mul_inv]; ring
    have := h1.mul h2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1 / k by positivity)]
      with r hr hr1
    have hkr0 : 0 < k * r := mul_pos hk hr
    have hkr1 : k * r < 1 := by have := (lt_div_iff₀ hk).mp hr1.2; linarith [mul_comm k r]
    have hl : log (k * r) ≠ 0 := (log_neg hkr0 hkr1).ne
    simp only [Function.comp]
    field_simp
  have hbound : ∀ᶠ r in 𝓝[>] (0:ℝ),
      log (μ.real (closedBall z (c * r))) / log r ≤
        log ((μ.map (shear b)).real (closedBall (shear b z) r)) / log r ∧
      log ((μ.map (shear b)).real (closedBall (shear b z) r)) / log r ≤
        log (μ.real (closedBall z (c⁻¹ * r))) / log r := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr hr1
    have hr0 : (0:ℝ) < r := hr
    have hlr : log r ≤ 0 := (log_neg hr0 hr1.2).le
    have hpos1 : 0 < μ.real (closedBall z (c⁻¹ * r)) :=
      ENNReal.toReal_pos (hpos _ (by positivity)).ne' (measure_ne_top _ _)
    have hle1 : μ (closedBall z (c⁻¹ * r)) ≤ (μ.map (shear b)) (closedBall (shear b z) r) := by
      rw [hmap]; exact measure_mono (by rw [inv_mul_eq_div]; exact hsub1 r hr0.le)
    have hle2 : (μ.map (shear b)) (closedBall (shear b z) r) ≤ μ (closedBall z (c * r)) := by
      rw [hmap]; exact measure_mono (hsub2 r)
    have hνpos : 0 < (μ.map (shear b)).real (closedBall (shear b z) r) :=
      lt_of_lt_of_le hpos1 (ENNReal.toReal_mono (measure_ne_top _ _) hle1)
    exact ⟨div_le_div_of_nonpos_of_le hlr
        (log_le_log hνpos (ENNReal.toReal_mono (measure_ne_top _ _) hle2)),
      div_le_div_of_nonpos_of_le hlr (log_le_log hpos1 (ENNReal.toReal_mono (measure_ne_top _ _) hle1))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hscale c hc0) (hscale c⁻¹ (inv_pos.mpr hc0))
    (hbound.mono fun r h => h.1) (hbound.mono fun r h => h.2)

end
end Okamoto
