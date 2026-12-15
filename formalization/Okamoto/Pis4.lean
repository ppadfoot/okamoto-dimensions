import Okamoto.Pis3
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
/-!
# Theorem 11, strict drop: a resolvent bound and the density claim

For a nonnegative matrix `B` with `det(1 − B) ≠ 0` and `(B^N 𝟙)_y = O(N)`, the series
`Σ_N (B^N 𝟙)_y` converges: the partial sums at `t < 1` are bounded by
`adj(1 − tB)𝟙 / det(1 − tB)`, which stays bounded as `t → 1`.  An eigenvalue of a nonnegative
matrix has modulus at most the largest row sum.  For a system with a Pisot structure the count
matrix of inverse branches on the finite reachable set cannot have eigenvalue `Z`, since its
characteristic polynomial is integral and the other conjugates of `Z` are too large.  Hence a
bounded density ratio at an algebraic point tends to zero.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology Set Matrix
open scoped ENNReal

section linalg

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- **Resolvent bound.** -/
theorem summable_powers (B : Matrix R R ℝ) (hB : ∀ i j, 0 ≤ B i j) (hdet : (1 - B).det ≠ 0)
    {C : ℝ} (hgrow : ∀ (N : ℕ) y, (B ^ N *ᵥ fun _ => 1) y ≤ C * (N + 1)) (y : R) :
    Summable fun N : ℕ => (B ^ N *ᵥ fun _ => 1) y := by
  set one : R → ℝ := fun _ => 1
  have hpos : ∀ (N : ℕ) z, 0 ≤ (B ^ N *ᵥ one) z := by
    intro N z
    have hBN : ∀ i j, 0 ≤ (B ^ N) i j := by
      induction N with
      | zero => intro i j; simp only [pow_zero, one_apply]; split_ifs <;> norm_num
      | succ N ih =>
        intro i j; rw [pow_succ, mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hB k j)
    simp only [mulVec, dotProduct, one, mul_one]
    exact Finset.sum_nonneg fun k _ => hBN z k
  -- the matrix functions of `t`
  set M : ℝ → Matrix R R ℝ := fun t => 1 - t • B
  set D : ℝ → ℝ := fun t => (M t).det
  set V : ℝ → R → ℝ := fun t => (M t).adjugate *ᵥ one
  have hMc : Continuous M := continuous_const.sub (continuous_id.smul continuous_const)
  have hDc : Continuous D := hMc.matrix_det
  have hVc : Continuous fun t => V t y := by
    have : Continuous fun t => (M t).adjugate := hMc.matrix_adjugate
    exact (continuous_apply y).comp (this.matrix_mulVec continuous_const)
  have hD1 : D 1 ≠ 0 := by simpa [D, M] using hdet
  -- a neighbourhood of `1`
  obtain ⟨η, hη, hηD, hηV⟩ : ∃ η > 0, (∀ t, |t - 1| < η → |D 1| / 2 ≤ |D t|) ∧
      (∀ t, |t - 1| < η → |V t y| ≤ |V 1 y| + 1) := by
    have h1 := (hDc.abs.continuousAt (x := 1)).eventually (lt_mem_nhds (show |D 1| / 2 < |D 1| by
      have := abs_pos.mpr hD1; linarith))
    have h2 := ((continuous_abs.comp hVc).continuousAt (x := 1)).eventually
      (gt_mem_nhds (show |V 1 y| < |V 1 y| + 1 by linarith))
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    refine ⟨ε, hε, fun t ht => (hεs (by rwa [Real.dist_eq])).1.le,
      fun t ht => (hεs (by rwa [Real.dist_eq])).2.le⟩
  set Bd := 2 * (|V 1 y| + 1) / |D 1|
  -- partial sums at `t < 1`
  have hpartial : ∀ t, 0 ≤ t → t < 1 → |t - 1| < η → ∀ N,
      ∑ k ∈ Finset.range N, t ^ k * (B ^ k *ᵥ one) y ≤ Bd := by
    intro t ht0 ht1 htη N
    have hDt : D t ≠ 0 := by
      intro h; have := hηD t htη; rw [h, abs_zero] at this
      have := abs_pos.mpr hD1; linarith
    -- the geometric identity
    have hgeom : ∀ L, D t • ((∑ k ∈ Finset.range L, (t • B) ^ k) *ᵥ one) =
        V t - (M t).adjugate *ᵥ ((t • B) ^ L *ᵥ one) := by
      intro L
      have h1 : (M t) * ∑ k ∈ Finset.range L, (t • B) ^ k = 1 - (t • B) ^ L :=
        mul_neg_geom_sum (t • B) L
      have h2 : (M t).adjugate * (M t) = D t • (1 : Matrix R R ℝ) := adjugate_mul _
      have h3 : D t • ∑ k ∈ Finset.range L, (t • B) ^ k =
          (M t).adjugate * (1 - (t • B) ^ L) := by
        rw [← h1, ← mul_assoc, h2, smul_mul_assoc, one_mul]
      rw [← smul_mulVec, h3, mul_sub, mul_one, sub_mulVec, ← mulVec_mulVec]
    have hsum : ∀ L, ∑ k ∈ Finset.range L, t ^ k * (B ^ k *ᵥ one) y =
        ((∑ k ∈ Finset.range L, (t • B) ^ k) *ᵥ one) y := by
      intro L
      rw [sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    -- the tail tends to zero
    have htail : Tendsto (fun L : ℕ => ((t • B) ^ L *ᵥ one)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro z
      have hb : Tendsto (fun L : ℕ => C * ((L:ℝ) + 1) * t ^ L) atTop (𝓝 0) := by
        have h1 := tendsto_self_mul_const_pow_of_lt_one ht0 ht1
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1
        have := (h1.add h2).const_mul C
        simp only [zero_add, mul_zero] at this
        refine this.congr fun L => by ring
      refine squeeze_zero (fun L => ?_) (fun L => ?_) hb
      · rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (pow_nonneg ht0 L) (hpos L z)
      · rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hgrow L z) (pow_nonneg ht0 L)
    have hlim : Tendsto (fun L : ℕ => ∑ k ∈ Finset.range L, t ^ k * (B ^ k *ᵥ one) y) atTop
        (𝓝 (V t y / D t)) := by
      have hc : Continuous fun v : R → ℝ => ((M t).adjugate *ᵥ v) y :=
        (continuous_apply y).comp (continuous_const.matrix_mulVec continuous_id)
      have h1 := (hc.tendsto 0).comp htail
      simp only [mulVec_zero, Pi.zero_apply] at h1
      have h2 : Tendsto (fun L : ℕ => (V t y - ((M t).adjugate *ᵥ ((t • B) ^ L *ᵥ one)) y) / D t)
          atTop (𝓝 ((V t y - 0) / D t)) := (tendsto_const_nhds.sub h1).div_const _
      rw [sub_zero] at h2
      refine h2.congr fun L => ?_
      rw [hsum, div_eq_iff hDt]
      have := congrFun (hgeom L) y
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this
      linarith
    have hmono : Monotone fun L : ℕ => ∑ k ∈ Finset.range L, t ^ k * (B ^ k *ᵥ one) y :=
      monotone_nat_of_le_succ fun L => by
        rw [Finset.sum_range_succ]
        have := mul_nonneg (pow_nonneg ht0 L) (hpos L y)
        linarith
    have hle : ∑ k ∈ Finset.range N, t ^ k * (B ^ k *ᵥ one) y ≤ V t y / D t :=
      hmono.ge_of_tendsto hlim N
    refine hle.trans ?_
    have hDt' := hηD t htη
    have hVt := hηV t htη
    have hD1p := abs_pos.mpr hD1
    calc V t y / D t ≤ |V t y / D t| := le_abs_self _
      _ = |V t y| / |D t| := abs_div _ _
      _ ≤ (|V 1 y| + 1) / (|D 1| / 2) :=
          div_le_div₀ (by positivity) hVt (by positivity) hDt'
      _ = Bd := by simp only [Bd]; field_simp
  -- let `t → 1`
  refine summable_of_sum_range_le (c := Bd) (hpos · y) fun N => ?_
  have hcont : Continuous fun t : ℝ => ∑ k ∈ Finset.range N, t ^ k * (B ^ k *ᵥ one) y := by
    fun_prop
  set η' := min η 1
  have hη' : 0 < η' := lt_min hη one_pos
  have hlim := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo (1 - η') 1))
  have hlt : 1 - η' < 1 := by linarith
  haveI hne : (𝓝[Ioo (1 - η') 1] (1:ℝ)).NeBot := right_nhdsWithin_Ioo_neBot hlt
  have := le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 : η' ≤ η := min_le_left _ _
    have h2 : η' ≤ 1 := min_le_right _ _
    refine hpartial t (by linarith [ht.1]) ht.2 ?_ N
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
  simpa using this

/-- **Eigenvalues of a nonnegative matrix** are bounded by its row sums. -/
theorem norm_eig_le (A : Matrix R R ℝ) (hA : ∀ i j, 0 ≤ A i j) {m : ℝ}
    (hrow : ∀ i, ∑ j, A i j ≤ m) {μ : ℂ}
    (h : (scalar R μ - A.map (algebraMap ℝ ℂ)).det = 0) : ‖μ‖ ≤ m := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext i; simp [scalar_apply, mulVec_smul, mulVec_one]
  have hne : Nonempty R := by
    by_contra hR; rw [not_nonempty_iff] at hR
    exact hv0 (funext fun i => (IsEmpty.false i).elim)
  obtain ⟨y0, hy0⟩ := Finite.exists_max fun y => ‖v y‖
  have hpos : 0 < ‖v y0‖ := by
    by_contra h0; push Not at h0
    exact hv0 (funext fun y => norm_le_zero_iff.mp ((hy0 y).trans h0))
  have key : ‖μ‖ * ‖v y0‖ ≤ m * ‖v y0‖ := by
    have e := congrFun hAv y0
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [← norm_mul, ← e]
    simp only [mulVec, dotProduct, map_apply]
    calc ‖∑ j, (algebraMap ℝ ℂ) (A y0 j) * v j‖ ≤ ∑ j, ‖(algebraMap ℝ ℂ) (A y0 j) * v j‖ :=
          norm_sum_le _ _
      _ = ∑ j, A y0 j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hA y0 j)]
      _ ≤ ∑ j, A y0 j * ‖v y0‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy0 j) (hA y0 j)
      _ = (∑ j, A y0 j) * ‖v y0‖ := by rw [Finset.sum_mul]
      _ ≤ m * ‖v y0‖ := mul_le_mul_of_nonneg_right (hrow y0) hpos.le
  exact le_of_mul_le_mul_right key hpos

end linalg

namespace Info
namespace AffSys
open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

open scoped Classical

lemma preimage_ball_word (w : List ι) (y r : ℝ) :
    S.wm w ⁻¹' Metric.closedBall (S.wm w y) (r * |S.slp w|) = Metric.closedBall y r := by
  have hs := abs_pos.mpr (S.slp_ne w)
  ext t
  simp only [mem_preimage, Metric.mem_closedBall, Real.dist_eq, wm]
  rw [show S.trn w + S.slp w * t - (S.trn w + S.slp w * y) = S.slp w * (t - y) by ring, abs_mul,
    mul_comm, mul_le_mul_iff_left₀ hs]

/-- Pulling a ball back along a word. -/
lemma nu_ball_word (w : List ι) (y r : ℝ) :
    ENNReal.ofReal (S.wp w) * S.nu (Metric.closedBall y r) ≤
      S.nu (Metric.closedBall (S.wm w y) (r * |S.slp w|)) := by
  have hE := S.nu_words w.length
    (E := Metric.closedBall (S.wm w y) (r * |S.slp w|)) measurableSet_closedBall
  rw [hE]
  have hw : List.ofFn w.get = w := List.ofFn_get w
  calc ENNReal.ofReal (S.wp w) * S.nu (Metric.closedBall y r)
      = ENNReal.ofReal (S.wp (List.ofFn w.get)) *
          S.nu (S.wm (List.ofFn w.get) ⁻¹' Metric.closedBall (S.wm w y) (r * |S.slp w|)) := by
        rw [hw, S.preimage_ball_word]
    _ ≤ _ := Finset.single_le_sum (f := fun v : Fin w.length → ι =>
          ENNReal.ofReal (S.wp (List.ofFn v)) *
            S.nu (S.wm (List.ofFn v) ⁻¹' Metric.closedBall (S.wm w y) (r * |S.slp w|)))
          (fun _ _ => zero_le) (Finset.mem_univ _)

/-- Separation of finitely many points from the letter images missing them. -/
lemma exists_sep (R : Finset ℝ) : ∃ δ > 0, ∀ y ∈ R, ∀ i, ¬ S.adm i y →
    ∀ t ∈ Icc (0:ℝ) 1, δ < |S.u i + S.l i * t - y| := by
  have hone : ∀ y : ℝ, ∀ i, ¬ S.adm i y → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ t ∈ Icc (0:ℝ) 1, δ < |S.u i + S.l i * t - y| := by
    intro y i hy
    obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (f := fun t => |S.u i + S.l i * t - y|) (by fun_prop)
    have hpos : 0 < |S.u i + S.l i * t0 - y| := by
      refine abs_pos.mpr fun h => hy ⟨t0, ht0, by linarith⟩
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ t ht
    exact hδ.2.trans_le (hmin ht)
  have hall : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ y ∈ R, ∀ i, ¬ S.adm i y →
      ∀ t ∈ Icc (0:ℝ) 1, δ < |S.u i + S.l i * t - y| := by
    rw [Filter.eventually_all_finset]
    intro y _
    rw [Filter.eventually_all]
    intro i
    by_cases h : S.adm i y
    · exact Filter.Eventually.of_forall fun δ h' => absurd h h'
    · filter_upwards [hone y i h] with δ hδ _ using hδ
  obtain ⟨δ, h1, h2⟩ := (hall.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, h1⟩

lemma reach_closed {x y : ℝ} (hy : y ∈ S.Reach x) {i : ι} (hi : S.adm i y) :
    S.inv i y ∈ S.Reach x := by
  obtain ⟨hy01, w, hw⟩ := hy
  obtain ⟨h1, h2⟩ := S.inv_spec hi
  refine ⟨h1, w ++ [i], ?_⟩
  rw [wm_append, wm_single, h2, hw]

lemma self_reach {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : x ∈ S.Reach x := ⟨hx, [], S.wm_nil x⟩

/-- The count matrix of admissible inverse branches. -/
def cmat (R : Finset ℝ) : Matrix R R ℤ :=
  fun y y' => ∑ i, if S.adm i y ∧ S.inv i y = y' then 1 else 0

lemma cmat_pow (R : Finset ℝ) (hR : ∀ y ∈ R, ∀ i, S.adm i y → S.inv i y ∈ R) (n : ℕ) (y : R) :
    (((S.cmat R).map (Int.cast : ℤ → ℝ)) ^ n *ᵥ fun _ => 1) y = S.cnt n y := by
  induction n generalizing y with
  | zero => simp [cnt]
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, cnt_succ]
    simp only [mulVec, dotProduct, map_apply, cmat]
    have hih : ∀ y' : R, ((((S.cmat R).map (Int.cast : ℤ → ℝ)) ^ n *ᵥ fun _ => 1) y') =
        S.cnt n y' := ih
    simp only [mulVec, dotProduct, map_apply, cmat] at hih
    simp_rw [hih]
    push_cast
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : S.adm i y
    · have hmem : S.inv i y ∈ R := hR y y.2 i h
      rw [if_pos h, Finset.sum_eq_single ⟨S.inv i y, hmem⟩]
      · simp [h]
      · intro y' _ hy'
        rw [if_neg]
        rintro ⟨-, e⟩
        exact hy' (Subtype.ext e.symm)
      · simp
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun y' _ => by rw [if_neg]; rintro ⟨h', -⟩; exact h h'

lemma cmat_row (R : Finset ℝ) (y : R) :
    ∑ y', (((S.cmat R).map (Int.cast : ℤ → ℝ)) y y') ≤ Fintype.card ι := by
  simp only [map_apply, cmat]
  push_cast
  rw [Finset.sum_comm]
  calc ∑ i, ∑ y' : R, (if S.adm i y ∧ S.inv i y = y' then (1:ℝ) else 0)
      ≤ ∑ _i : ι, (1:ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : ∃ y' : R, S.adm i y ∧ S.inv i y = y'
        · obtain ⟨y0, hy0⟩ := h
          rw [Finset.sum_eq_single y0]
          · rw [if_pos hy0]
          · intro y' _ hne; rw [if_neg]; rintro ⟨-, e⟩
            exact hne (Subtype.ext (e.symm.trans hy0.2))
          · simp
        · push Not at h
          rw [Finset.sum_eq_zero fun y' _ => if_neg fun h' => h y' h'.1 h'.2]
          norm_num
    _ = Fintype.card ι := by simp

lemma cmat_nonneg (R : Finset ℝ) (y y' : R) :
    0 ≤ (((S.cmat R).map (Int.cast : ℤ → ℝ)) y y') := by
  simp only [map_apply, cmat]; push_cast
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

namespace PData

variable {S} {K : Type*} [Field K] [NumberField K] (D : PData S K)

/-- **`Z` is not an eigenvalue of the count matrix.** -/
theorem det_ne (R : Finset ℝ) :
    (scalar R D.Z - (S.cmat R).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  intro h
  set A := S.cmat R
  set p := A.charpoly
  have hR : (p.map (Int.castRingHom ℝ)).eval (D.ι0 D.ζ) = 0 := by
    rw [← charpoly_map, eval_charpoly]
    exact h
  have hK : (p.map (Int.castRingHom K)).eval D.ζ = 0 := by
    apply D.ι0.injective
    rw [map_zero, ← hR, ← Polynomial.eval_map_apply, Polynomial.map_map]
    congr 2
    exact RingHom.ext_int _ _
  obtain ⟨σ, hσ⟩ := D.exists_σ
  have hC : (p.map (Int.castRingHom ℂ)).eval (σ D.ζ) = 0 := by
    have : σ ((p.map (Int.castRingHom K)).eval D.ζ) = 0 := by rw [hK, map_zero]
    rw [← this, ← Polynomial.eval_map_apply, Polynomial.map_map]
    congr 2
    exact RingHom.ext_int _ _
  have hdet : (scalar R (σ D.ζ) - (A.map (Int.cast : ℤ → ℝ)).map (algebraMap ℝ ℂ)).det = 0 := by
    have e : (A.map (Int.cast : ℤ → ℝ)).map (algebraMap ℝ ℂ) = A.map (Int.castRingHom ℂ) := by
      ext i j; simp
    rw [e, ← eval_charpoly, charpoly_map]
    exact hC
  have hle := norm_eig_le (A.map (Int.cast : ℤ → ℝ)) (S.cmat_nonneg R) (S.cmat_row R) hdet
  exact absurd hle (not_le.mpr (D.hζ σ hσ))

/-- **The density claim.** At an algebraic point a bounded density ratio tends to zero. -/
theorem density_zero {ξ : K} {d : ℕ} (hd : 0 < d) (hint : IsIntegral ℤ ((d:K) * ξ)) {C r0 : ℝ}
    (hr0 : 0 < r0)
    (hbd : ∀ r, 0 < r → r < r0 → S.nu (Metric.closedBall (D.ι0 ξ) r) ≤ ENNReal.ofReal (C * r))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), S.nu (Metric.closedBall (D.ι0 ξ) r) ≤ ENNReal.ofReal (ε * r) := by
  set x := D.ι0 ξ
  by_cases hx : x ∈ Icc (0:ℝ) 1
  swap
  · -- outside the unit interval
    set ρ := if x < 0 then -x else x - 1
    have hpos : 0 < ρ := by
      simp only [ρ]; split_ifs with h
      · linarith
      · simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h' | h' <;> linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    have : S.nu (Metric.closedBall x r) = 0 := by
      refine measure_mono_null (t := (Icc (0:ℝ) 1)ᶜ) (fun t ht => ?_) S.nu_compl_Icc
      intro ht01
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      have hr2 := hr.2
      simp only [ρ] at hr2
      split_ifs at hr2 with h
      · linarith [ht01.1, ht.2]
      · simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h' | h'
        · exact h h'
        · linarith [ht01.2, ht.1]
    rw [this]; exact zero_le
  -- the bound at all radii
  set C' := max C (1 / r0)
  have hC' : 0 ≤ C' := le_max_of_le_right (by positivity)
  have hbd' : ∀ r, 0 < r → S.nu (Metric.closedBall x r) ≤ ENNReal.ofReal (C' * r) := by
    intro r hr
    by_cases h : r < r0
    · exact (hbd r hr h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
    · push Not at h
      refine (prob_le_one (μ := S.nu)).trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1:ℝ) = 1 / r0 * r0 := by field_simp
        _ ≤ C' * r := mul_le_mul (le_max_right _ _) h hr0.le hC'
  -- the reachable set
  have hfin := D.reach_finite hd hint
  set R := hfin.toFinset
  have hmemR : ∀ y, y ∈ R ↔ y ∈ S.Reach x := fun y => hfin.mem_toFinset
  have hRc : ∀ y ∈ R, ∀ i, S.adm i y → S.inv i y ∈ R := fun y hy i hi =>
    (hmemR _).mpr (S.reach_closed ((hmemR y).mp hy) hi)
  have hxR : x ∈ R := (hmemR x).mpr (S.self_reach hx)
  -- words back to `x`
  have hw : ∀ y ∈ R, ∃ w : List ι, y ∈ Icc (0:ℝ) 1 ∧ S.wm w y = x := fun y hy => by
    obtain ⟨h1, w, h2⟩ := (hmemR y).mp hy
    exact ⟨w, h1, h2⟩
  choose! wy hwy using hw
  have hZ := D.Z_pos
  -- bounds at reachable points
  have hy_bd : ∀ y ∈ R, ∀ r, 0 < r →
      S.nu (Metric.closedBall y r) ≤ ENNReal.ofReal (C' * D.Z ^ (wy y).length * r) := by
    intro y hy r hr
    obtain ⟨hy01, hyx⟩ := hwy y hy
    have hs := abs_pos.mpr (S.slp_ne (wy y))
    have h1 := S.nu_ball_word (wy y) y r
    rw [hyx] at h1
    have h2 := (h1.trans (hbd' _ (mul_pos hr hs)))
    rw [D.wp_eq] at h2
    have hq : 0 < |S.slp (wy y)| / D.Z ^ (wy y).length := by positivity
    calc S.nu (Metric.closedBall y r)
        = (ENNReal.ofReal (|S.slp (wy y)| / D.Z ^ (wy y).length))⁻¹ *
            (ENNReal.ofReal (|S.slp (wy y)| / D.Z ^ (wy y).length) *
              S.nu (Metric.closedBall y r)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hq) ENNReal.ofReal_ne_top,
            one_mul]
      _ ≤ (ENNReal.ofReal (|S.slp (wy y)| / D.Z ^ (wy y).length))⁻¹ *
            ENNReal.ofReal (C' * (r * |S.slp (wy y)|)) := by gcongr
      _ = ENNReal.ofReal (C' * D.Z ^ (wy y).length * r) := by
          rw [← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  set M := ∑ y ∈ R, C' * D.Z ^ (wy y).length
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun y _ => by positivity
  have hM : ∀ y ∈ R, ∀ r, 0 < r → S.nu (Metric.closedBall y r) ≤ ENNReal.ofReal (M * r) := by
    intro y hy r hr
    refine (hy_bd y hy r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    exact Finset.single_le_sum (f := fun y => C' * D.Z ^ (wy y).length)
      (fun y _ => by positivity) hy
  -- separation
  obtain ⟨δ, hδ, hsep⟩ := S.exists_sep R
  -- growth of the counts
  set Cg := ∑ y ∈ R, C' * ((wy y).length + 1) * (D.emax + 1) * D.Z ^ (wy y).length
  have hgrow : ∀ (n : ℕ) (y : R), (S.cnt n y : ℝ) ≤ Cg * (n + 1) * D.Z ^ n := by
    intro n y
    obtain ⟨hy01, hyx⟩ := hwy y y.2
    have h1 := S.cnt_le_reach n hy01 (wy y)
    rw [hyx] at h1
    have h2 := S.cnt_le_G (n + (wy y).length) hx
    have h3 := D.G_card_le hC' hbd' (n + (wy y).length)
    have h4 : (S.cnt n y : ℝ) ≤ C' * ((n + (wy y).length : ℕ) * D.emax + 1) *
        D.Z ^ (n + (wy y).length) := by
      exact_mod_cast (Nat.cast_le.mpr (h1.trans h2)).trans h3
    have hk : C' * ((wy y).length + 1) * (D.emax + 1) * D.Z ^ (wy y).length ≤ Cg :=
      Finset.single_le_sum (f := fun y => C' * ((wy y).length + 1) * (D.emax + 1) *
        D.Z ^ (wy y).length) (fun y _ => by positivity) y.2
    refine h4.trans ?_
    push_cast
    rw [pow_add]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hl : (0:ℝ) ≤ (wy y).length := Nat.cast_nonneg _
    have he : (0:ℝ) ≤ D.emax := Nat.cast_nonneg _
    have hZn := pow_pos hZ n
    have hZk := pow_pos hZ (wy y).length
    have hineq : ((n:ℝ) + (wy y).length) * D.emax + 1 ≤
        ((wy y).length + 1) * (D.emax + 1) * (n + 1) := by
      nlinarith [mul_nonneg (mul_nonneg hl he) hn, mul_nonneg hl hn]
    calc C' * (((n:ℝ) + (wy y).length) * D.emax + 1) * (D.Z ^ n * D.Z ^ (wy y).length)
        ≤ C' * (((wy y).length + 1) * (D.emax + 1) * (n + 1)) *
            (D.Z ^ n * D.Z ^ (wy y).length) := by gcongr
      _ = (C' * ((wy y).length + 1) * (D.emax + 1) * D.Z ^ (wy y).length) * (n + 1) *
            D.Z ^ n := by ring
      _ ≤ Cg * (n + 1) * D.Z ^ n := by gcongr
  -- the resolvent bound
  set A := (S.cmat R).map (Int.cast : ℤ → ℝ)
  set B := D.Z⁻¹ • A
  have hBpow : ∀ (n : ℕ) (y : R), (B ^ n *ᵥ fun _ => 1) y = S.cnt n y / D.Z ^ n := by
    intro n y
    rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul, S.cmat_pow R hRc n y, inv_pow]
    field_simp
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => by
    simp only [B, Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg (by positivity) (S.cmat_nonneg R i j)
  have hdetB : (1 - B).det ≠ 0 := by
    have e : 1 - B = D.Z⁻¹ • (scalar R D.Z - A) := by
      ext i j
      simp only [B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, scalar_apply, one_apply,
        diagonal_apply]
      by_cases h : i = j
      · subst h; simp; field_simp
      · simp [h]
    rw [e, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hZ.ne')) (D.det_ne R)
  have hsum := summable_powers B hBnn hdetB (C := Cg) (fun N y => by
    rw [hBpow]; rw [div_le_iff₀ (pow_pos hZ N)]; exact hgrow N y) ⟨x, hxR⟩
  have hlim := hsum.tendsto_atTop_zero
  simp only [hBpow] at hlim
  -- choose the depth
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show 0 < ε / (M + 1) by positivity))).exists
  have hpow : 0 < δ * S.lmin' ^ n := mul_pos hδ (pow_pos S.lmin_pos n)
  filter_upwards [Ioo_mem_nhdsGT hpow] with r hr
  have hrec := D.ball_rec hRc hsep hM0 hM n x hxR r hr.1 hr.2
  refine hrec.trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : 0 ≤ (S.cnt n x : ℝ) / D.Z ^ n := by positivity
  have hr0' : 0 ≤ r := hr.1.le
  calc M * r * ((S.cnt n x : ℝ) / D.Z ^ n) ≤ (M + 1) * r * ((S.cnt n x : ℝ) / D.Z ^ n) := by
        have := mul_le_mul_of_nonneg_right (show M ≤ M + 1 by linarith) hr0'
        exact mul_le_mul_of_nonneg_right this h0
    _ ≤ (M + 1) * r * (ε / (M + 1)) :=
        mul_le_mul_of_nonneg_left hn.le (by positivity)
    _ = ε * r := by field_simp

end PData
end AffSys
end Info

end
end Okamoto
