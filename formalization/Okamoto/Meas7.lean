import Okamoto.Meas6
/-!
# Theorem 13, part (tail): the local exponent of the stationary measure

For `b ≥ 0`, `u > 0` and `j_n ≤ bn`, almost surely
`-log ν(B(T_{j_n+1}, e^{-nu})) / n → u I_* / Y`, where `T_{j+1}` is the output
read from position `j` and `Y = χ` is the mean contraction exponent.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The conditional probability of the next word given the cell is rarely much smaller
than its prediction. -/
theorem pred_event {ε : ℝ} (hε : 0 < ε) (q : ℤ → ι → ℝ) (hq : ∀ z i, 0 < q z i)
    (hq1 : ∀ z, ∑ i, q z i = 1) (s b0 : ℝ) (j k : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∀ᵐ ω ∂S.seqM, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (exp (-(n * ε))) * S.nu (cz (δ n) ⌊S.Tout (sh (j n) ω) / δ n⌋₊) *
        ENNReal.ofReal (S.Qx q s b0 (⌊S.Tout (sh (j n) ω) / δ n⌋₊ * δ n) (pre (sh (j n) ω) (k n))) ≤
      ENNReal.ofReal (iidP S.p (k n) (win (k n) (j n) ω)) := by
  classical
  set Zr : ℕ → Finset ℕ := fun n => Finset.range (⌊1 / δ n⌋₊ + 1)
  set A : (n : ℕ) → (Fin (k n) → ι) → ℕ → Set (ℕ → ι) := fun n w z =>
    {ω | win (k n) (j n) ω = w ∧ ⌊S.Tout (sh (j n) ω) / δ n⌋₊ = z}
  set bad : (n : ℕ) → (Fin (k n) → ι) × ℕ → Prop := fun n wz =>
    S.seqM (A n wz.1 wz.2) < ENNReal.ofReal (exp (-(n * ε))) * S.nu (cz (δ n) wz.2) *
      ENNReal.ofReal (S.Qx q s b0 (wz.2 * δ n) (List.ofFn wz.1))
  set E : ℕ → Set (ℕ → ι) := fun n =>
    ⋃ wz ∈ (Finset.univ ×ˢ Zr n).filter (bad n), A n wz.1 wz.2
  have hQ : ∀ n z, ∑ w : Fin (k n) → ι, ENNReal.ofReal (S.Qx q s b0 (z * δ n) (List.ofFn w)) = 1 := by
    intro n z
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => (S.Qx_pos hq s b0 _ _).le, S.Qx_sum hq1,
      ENNReal.ofReal_one]
  have hE : ∀ n, S.seqM (E n) ≤ ENNReal.ofReal (1 * exp (-(n * ε))) := by
    intro n
    calc S.seqM (E n) ≤ ∑ wz ∈ (Finset.univ ×ˢ Zr n).filter (bad n), S.seqM (A n wz.1 wz.2) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ wz ∈ (Finset.univ ×ˢ Zr n).filter (bad n), ENNReal.ofReal (exp (-(n * ε))) *
            S.nu (cz (δ n) wz.2) * ENNReal.ofReal (S.Qx q s b0 (wz.2 * δ n) (List.ofFn wz.1)) :=
          Finset.sum_le_sum fun wz hwz => (Finset.mem_filter.mp hwz).2.le
      _ ≤ ∑ wz ∈ Finset.univ ×ˢ Zr n, ENNReal.ofReal (exp (-(n * ε))) *
            S.nu (cz (δ n) wz.2) * ENNReal.ofReal (S.Qx q s b0 (wz.2 * δ n) (List.ofFn wz.1)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ENNReal.ofReal (exp (-(n * ε))) * ∑ z ∈ Zr n, S.nu (cz (δ n) z) *
            ∑ w : Fin (k n) → ι, ENNReal.ofReal (S.Qx q s b0 (z * δ n) (List.ofFn w)) := by
          rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          ring
      _ = ENNReal.ofReal (exp (-(n * ε))) * ∑ z ∈ Zr n, S.nu (cz (δ n) z) := by
          simp_rw [hQ, mul_one]
      _ ≤ ENNReal.ofReal (exp (-(n * ε))) * 1 := by gcongr; exact S.sum_nu_cz (hδ n) _
      _ = ENNReal.ofReal (1 * exp (-(n * ε))) := by rw [mul_one, one_mul]
  have hsum : ∑' n, S.seqM (E n) ≠ ⊤ :=
    ne_top_of_le_ne_top (summable_exp_neg hε 1) (ENNReal.tsum_le_tsum hE)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  set z := ⌊S.Tout (sh (j n) ω) / δ n⌋₊
  set w := win (k n) (j n) ω
  have hz : z ∈ Zr n := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    exact div_le_div_of_nonneg_right (S.Tout_mem _).2 (hδ n).le
  have hA : ω ∈ A n w z := ⟨rfl, rfl⟩
  have hnb : ¬ bad n (w, z) := fun h =>
    hn (mem_iUnion₂.mpr ⟨(w, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hz⟩, h⟩, hA⟩)
  have hle : S.seqM (A n w z) ≤ ENNReal.ofReal (iidP S.p (k n) w) := by
    rw [← S.seqM_win (k n) (j n) w]
    exact measure_mono fun ω' h => h.1
  rw [pre_win]
  exact (not_lt.mp hnb).trans hle

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma iidP_win (p : ι → ℝ) (k q : ℕ) (ω : ℕ → ι) :
    iidP p k (win k q ω) = ∏ i ∈ Finset.range k, p (ω (q + i)) := by
  rw [iidP, ← Fin.prod_univ_eq_prod_range (fun i => p (ω (q + i)))]
  rfl

lemma mean_neglog_p : ∑ v : Fin 1 → ι, iidP S.p 1 v * -log (S.p (v 0)) = S.Hp := by
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  simp [iidP, Hp, negMulLog]

/-- **Lower bound for the local exponent.** -/
theorem tail_lower {u : ℝ} (hu : 0 < u) {j : ℕ → ℕ} {b : ℝ}
    (hj : ∀ n, 0 < n → (j n : ℝ) ≤ b * n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂S.seqM, ∀ᶠ n : ℕ in atTop,
      S.nu (closedBall (S.Tout (sh (j n) ω)) (exp (-(n * u)))) ≤
        ENNReal.ofReal (exp (-(n * (u * S.Istar / S.chi - δ)))) := by
  classical
  have hχ := S.chi_pos
  set I := S.Istar
  have hI0 : 0 ≤ I := S.Istar_nonneg
  set η : ℝ := min (u / 2) (δ * S.chi / (8 * (I + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηu : η ≤ u / 2 := min_le_left _ _
  set ε : ℝ := δ * S.chi / (8 * u)
  have hε : 0 < ε := by positivity
  set ε2 : ℝ := δ / 16
  have hε2 : 0 < ε2 := by positivity
  set ε3 : ℝ := δ / 8
  have hε3 : 0 < ε3 := by positivity
  set c : ℝ := (u - η) / S.chi
  have hc : 0 < c := div_pos (by linarith) hχ
  obtain ⟨m, s, b0, θ, hs, hθ, hθ1, hpred⟩ := S.exists_pred hε
  set L := m + 1
  set F := S.Fpred m s b0 θ
  set qv := S.qvec m s b0 θ
  set EF := ∑ v, iidP S.p L v * F v
  set kk : ℕ → ℕ := fun n => ⌊c * n⌋₊
  have hk := tendsto_floor_div hc.le
  set δn : ℕ → ℝ := fun n => exp (-(n * u))
  have hδn : ∀ n, 0 < δn n := fun n => exp_pos _
  set fp : (Fin 1 → ι) → ℝ := fun v => -log (S.p (v 0))
  set f2 : (Fin 1 → ι) → ℝ := fun v => log (1 / |S.slp (List.ofFn v)|)
  have hA := S.slln_slide L (Nat.succ_pos m) F hj hk
  have hC := S.slln_move 1 one_pos fp hj hk
  have hD := S.slln_move 1 one_pos f2 hj hk
  rw [S.mean_neglog_p] at hC
  rw [show ∑ v, iidP S.p 1 v * f2 v = 1 * S.chi by
    have := S.mean_log_slp 1; simpa [f2] using this] at hD
  have hB := S.pred_event hε2 qv (fun z i => S.qvec_pos hθ hθ1 z i) (fun z => S.qvec_sum z) s b0 j kk δn hδn
  have hN := S.neighbours hε2 j δn hδn
  have hr : 0 < S.rmax ^ L := pow_pos (lt_of_lt_of_le (abs_pos.mpr (S.l_ne (Classical.arbitrary ι)))
    (S.abs_l_le_rmax _)) L
  filter_upwards [hA, hC, hD, hB, hN] with ω hωA hωC hωD hωB hωN
  have evA := hωA.eventually (gt_mem_nhds (show c * EF < c * EF + ε3 / 2 by linarith))
  have evC := hωC.eventually (lt_mem_nhds (show c * S.Hp - ε3 / 2 < c * S.Hp by linarith))
  have hcχ : c * (1 * S.chi) = u - η := by simp only [c]; field_simp
  rw [hcχ] at hωD
  have evD := hωD.eventually (gt_mem_nhds (show u - η < u - η / 2 by linarith))
  have evR : ∀ᶠ n : ℕ in atTop, exp (-(n * (η / 2))) ≤ S.rmax ^ L := by
    have : Tendsto (fun n : ℕ => exp (-(n * (η / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < η / 2 by positivity))
    exact (this.eventually (gt_mem_nhds hr)).mono fun n h => h.le
  have evL : ∀ᶠ n : ℕ in atTop, log 2 / n ≤ δ / 2 := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (log 2)).eventually
      (ge_mem_nhds (show (0:ℝ) < δ / 2 by positivity))
    exact this
  filter_upwards [evA, evC, evD, evR, evL, hωB, hωN, eventually_gt_atTop 0] with
    n hnA hnC hnD hnR hnL hnB hnN hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hT0 : 0 ≤ S.Tout (sh (j n) ω) := (S.Tout_mem _).1
  set Z := ⌊S.Tout (sh (j n) ω) / δn n⌋₊
  have hZ := mem_cz (hδn n) hT0
  -- smallness of the cell relative to the contraction
  have hslp : δn n ≤ S.rmax ^ L * |S.slp (pre (sh (j n) ω) (kk n))| := by
    have hlog := S.log_slp_pre 1 (kk n) (sh (j n) ω)
    simp only [mul_one, win_sh] at hlog
    have hpos : 0 < |S.slp (pre (sh (j n) ω) (kk n))| := abs_pos.mpr (S.slp_ne _)
    rw [div_lt_iff₀ hn'] at hnD
    have hsum : ∑ i ∈ Finset.range (kk n), f2 (win 1 (j n + i * 1) ω) =
        ∑ i ∈ Finset.range (kk n), log (1 / |S.slp (List.ofFn (win 1 (j n + i) ω))|) := by
      simp only [mul_one, f2]
    have h1 : log (1 / |S.slp (pre (sh (j n) ω) (kk n))|) < (u - η / 2) * n := by
      rw [hlog, ← hsum]; exact hnD
    rw [one_div, log_inv] at h1
    have h2 : exp (-((u - η / 2) * n)) ≤ |S.slp (pre (sh (j n) ω) (kk n))| := by
      rw [← exp_log hpos]; exact exp_le_exp.mpr (by linarith)
    have h3 : δn n = exp (-(n * (η / 2))) * exp (-((u - η / 2) * n)) := by
      simp only [δn]; rw [← exp_add]; ring_nf
    rw [h3]
    exact mul_le_mul hnR h2 (exp_pos _).le hr.le
  -- the prediction cost is bounded by the window costs
  have hcost : -log (S.Qx qv s b0 (Z * δn n) (pre (sh (j n) ω) (kk n))) ≤
      ∑ i ∈ Finset.range (kk n), F (win L (j n + i) ω) := by
    rw [S.log_Qx (fun z i => S.qvec_pos hθ hθ1 z i)]
    refine Finset.sum_le_sum fun i hi => ?_
    exact S.cost_compare (m := m) (b := b0) hs hθ hθ1 ω (j n) (kk n) (hδn n)
      (z := Z) hZ.1 hZ.2 hslp (Finset.mem_range.mp hi)
  -- bound for the mass of the cell
  have hQpos : 0 < S.Qx qv s b0 (Z * δn n) (pre (sh (j n) ω) (kk n)) :=
    S.Qx_pos (q := qv) (fun z i => S.qvec_pos hθ hθ1 z i) _ _ _ _
  have hiid : 0 < iidP S.p (kk n) (win (kk n) (j n) ω) := Finset.prod_pos fun i _ => S.p_pos _
  have hcell : S.nu (cz (δn n) Z) ≤ ENNReal.ofReal (iidP S.p (kk n) (win (kk n) (j n) ω) *
      exp (n * ε2) / S.Qx qv s b0 (Z * δn n) (pre (sh (j n) ω) (kk n))) := by
    have hx : ENNReal.ofReal (exp (-(n * ε2))) * ENNReal.ofReal (S.Qx qv s b0 (Z * δn n)
        (pre (sh (j n) ω) (kk n))) ≠ 0 := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      exact (ENNReal.ofReal_pos.mpr (mul_pos (exp_pos _) hQpos)).ne'
    have hx' : ENNReal.ofReal (exp (-(n * ε2))) * ENNReal.ofReal (S.Qx qv s b0 (Z * δn n)
        (pre (sh (j n) ω) (kk n))) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h1 : S.nu (cz (δn n) Z) * (ENNReal.ofReal (exp (-(n * ε2))) * ENNReal.ofReal
        (S.Qx qv s b0 (Z * δn n) (pre (sh (j n) ω) (kk n)))) ≤
          ENNReal.ofReal (iidP S.p (kk n) (win (kk n) (j n) ω)) := by
      calc _ = ENNReal.ofReal (exp (-(n * ε2))) * S.nu (cz (δn n) Z) *
            ENNReal.ofReal (S.Qx qv s b0 (Z * δn n) (pre (sh (j n) ω) (kk n))) := by ring
        _ ≤ _ := hnB
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hx) (Or.inl hx')] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_div_of_pos (mul_pos (exp_pos _) hQpos)]
    congr 1
    rw [show exp (n * ε2) = (exp (-(n * ε2)))⁻¹ by rw [exp_neg, inv_inv]]
    field_simp
  -- logarithmic form of the cell bound
  have hlogiid : log (iidP S.p (kk n) (win (kk n) (j n) ω)) =
      -∑ i ∈ Finset.range (kk n), fp (win 1 (j n + i * 1) ω) := by
    rw [iidP_win, Real.log_prod (fun i _ => (S.p_pos _).ne'), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [fp, win]
  have hexp : iidP S.p (kk n) (win (kk n) (j n) ω) * exp (n * ε2) /
      S.Qx qv s b0 (Z * δn n) (pre (sh (j n) ω) (kk n)) ≤
      exp (n * (ε2 + ε3 - c * (I - ε))) := by
    rw [div_le_iff₀ hQpos]
    have e1 : iidP S.p (kk n) (win (kk n) (j n) ω) =
        exp (log (iidP S.p (kk n) (win (kk n) (j n) ω))) := (exp_log hiid).symm
    have e2 : S.Qx qv s b0 (Z * δn n) (pre (sh (j n) ω) (kk n)) =
        exp (log (S.Qx qv s b0 (Z * δn n) (pre (sh (j n) ω) (kk n)))) := (exp_log hQpos).symm
    rw [e1, e2, ← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    rw [hlogiid]
    rw [div_lt_iff₀ hn'] at hnA
    rw [lt_div_iff₀ hn'] at hnC
    have hEF : EF ≤ S.Hp - I + ε := hpred
    have hcE : c * EF ≤ c * (S.Hp - I + ε) := mul_le_mul_of_nonneg_left hEF hc.le
    have hcE' : c * EF * n ≤ c * (S.Hp - I + ε) * n := mul_le_mul_of_nonneg_right hcE hn'.le
    nlinarith [hcost]
  -- the ball
  have hball := S.nu_ball_le (hδn n) hT0
  have hsum3 : S.nu (closedBall (S.Tout (sh (j n) ω)) (δn n)) ≤
      ENNReal.ofReal (2 * exp (n * ε2)) * S.nu (cz (δn n) Z) := by
    refine hball.trans ?_
    have hn2 : S.nu (cz (δn n) (Z - 1)) + S.nu (cz (δn n) Z) + S.nu (cz (δn n) (Z + 1)) =
        S.nu (cz (δn n) Z) + (S.nu (cz (δn n) (Z + 1)) + S.nu (cz (δn n) (Z - 1))) := by ring
    rw [hn2]
    calc S.nu (cz (δn n) Z) + (S.nu (cz (δn n) (Z + 1)) + S.nu (cz (δn n) (Z - 1)))
        ≤ S.nu (cz (δn n) Z) + ENNReal.ofReal (exp (n * ε2)) * S.nu (cz (δn n) Z) := by gcongr
      _ = (1 + ENNReal.ofReal (exp (n * ε2))) * S.nu (cz (δn n) Z) := by ring
      _ ≤ ENNReal.ofReal (2 * exp (n * ε2)) * S.nu (cz (δn n) Z) := by
          gcongr
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 1 ≤ exp (n * ε2) := one_le_exp (by positivity)
          linarith
  calc S.nu (closedBall (S.Tout (sh (j n) ω)) (exp (-(n * u))))
      = S.nu (closedBall (S.Tout (sh (j n) ω)) (δn n)) := rfl
    _ ≤ ENNReal.ofReal (2 * exp (n * ε2)) * S.nu (cz (δn n) Z) := hsum3
    _ ≤ ENNReal.ofReal (2 * exp (n * ε2)) * ENNReal.ofReal (exp (n * (ε2 + ε3 - c * (I - ε)))) := by
        gcongr; exact hcell.trans (ENNReal.ofReal_le_ofReal hexp)
    _ = ENNReal.ofReal (exp (log 2 + n * (2 * ε2 + ε3 - c * (I - ε)))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_assoc, ← exp_add, show (2:ℝ) = exp (log 2) by rw [exp_log two_pos], ← exp_add,
          exp_log two_pos]
        congr 1; ring
    _ ≤ ENNReal.ofReal (exp (-(n * (u * I / S.chi - δ)))) := by
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
        have h1 : c * (I - ε) ≥ u * I / S.chi - δ / 4 := by
          have hηI : η * I / S.chi ≤ δ / 8 := by
            have : η ≤ δ * S.chi / (8 * (I + 1)) := min_le_right _ _
            rw [div_le_iff₀ hχ]
            rw [le_div_iff₀ (by positivity)] at this
            nlinarith
          have huε : u * ε / S.chi = δ / 8 := by simp only [ε]; field_simp
          have : c * (I - ε) = u * I / S.chi - η * I / S.chi - u * ε / S.chi + η * ε / S.chi := by
            simp only [c]; ring
          have hηε : 0 ≤ η * ε / S.chi := by positivity
          linarith
        have h2 : 2 * ε2 + ε3 = δ / 4 := by simp only [ε2, ε3]; ring
        have hlog2 : log 2 ≤ δ / 2 * n := by rw [div_le_iff₀ hn'] at hnL; linarith
        nlinarith

end AffSys
end
end Okamoto.Info
