import Okamoto.MeasG2
/-!
# Theorem 13: lower bound for the mass of squares

At a sampled point, the square of radius `e^{-nX}` contains every point whose first `n`
blocks agree, as long as the tail output lies within `e^{-nX+S_n}` of the actual tail
output. With the cylinder product formula, the strong laws for `-log P(W_i)` and for the
contraction sum `S_n`, and the upper tail bound, almost surely
`-log μ(B(z, e^{-nX}))/n ≤ H + (X-Y)_+ I_*/Y + o(1)`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal

variable {a : ℝ} {N : ℕ}

lemma mesh_exp (n N : ℕ) : mesh (n * N) = exp (-(n * X N)) := by
  rw [mesh, X, exp_neg, show (n:ℝ) * (N * log 3) = ((n * N : ℕ) : ℝ) * log 3 by push_cast; ring,
    exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 3), one_div]

variable (ha12 : 1/2 < a) (ha1 : a < 1) (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ}
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)

lemma gmeas_apply [Nonempty (BAlph P)] {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    gmeas ha12 ha1 hN hP h1 A = (blockSys ha12 ha1 hN P hP h1).seqM (gpt (a := a) ⁻¹' A) := by
  unfold gmeas
  exact Measure.map_apply (measurable_gpt ha12 ha1 hN hP h1) hA

lemma isProb_gmeas : IsProbabilityMeasure (gmeas ha12 ha1 hN hP h1) := by
  haveI := nonempty_BAlph h1
  unfold gmeas
  exact Measure.isProbabilityMeasure_map (measurable_gpt ha12 ha1 hN hP h1).aemeasurable

/-- Strong law for the negative log probabilities of the blocks. -/
lemma slln_neglog [Nonempty (BAlph P)] :
    ∀ᵐ ω ∂(blockSys ha12 ha1 hN P hP h1).seqM, Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range n, -log ((blockSys ha12 ha1 hN P hP h1).p (ω k))) / n)
      atTop (𝓝 (blockSys ha12 ha1 hN P hP h1).Hp) := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  have hj0 : ∀ n : ℕ, 0 < n → (((fun _ : ℕ => (0:ℕ)) n : ℕ) : ℝ) ≤ 0 * n := fun n _ => by simp
  have hK : Tendsto (fun n : ℕ => (((fun n : ℕ => n) n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by positivity
    simp [this]
  have hA := Bs.slln_move 1 one_pos (fun v => -log (Bs.p (v 0))) hj0 hK
  rw [one_mul, Bs.mean_neglog_p] at hA
  filter_upwards [hA] with ω hω
  refine hω.congr fun n => ?_
  simp [win]

/-- Strong law for the contraction sums. -/
lemma slln_slp [Nonempty (BAlph P)] {j K : ℕ → ℕ} {b c : ℝ}
    (hj : ∀ n, 0 < n → (j n : ℝ) ≤ b * n) (hK : Tendsto (fun n : ℕ => (K n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᵐ ω ∂(blockSys ha12 ha1 hN P hP h1).seqM, Tendsto
      (fun n : ℕ => log (1 / |(blockSys ha12 ha1 hN P hP h1).slp (pre (sh (j n) ω) (K n))|) / n)
      atTop (𝓝 (c * (blockSys ha12 ha1 hN P hP h1).chi)) := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  have hD := Bs.slln_move 1 one_pos (fun v => log (1 / |Bs.slp (List.ofFn v)|)) hj hK
  rw [show ∑ v, iidP Bs.p 1 v * log (1 / |Bs.slp (List.ofFn v)|) = Bs.chi by
    have := Bs.mean_log_slp 1; rw [Nat.cast_one, one_mul] at this; exact this] at hD
  filter_upwards [hD] with ω hω
  refine hω.congr fun n => ?_
  congr 1
  have := Bs.log_slp_pre 1 (K n) (sh (j n) ω)
  simp only [mul_one, win_sh] at this
  rw [this]; simp only [mul_one]

/-- Strong law for the negative log probabilities of moving segments of blocks. -/
lemma slln_neglog_move [Nonempty (BAlph P)] {K : ℕ → ℕ} {c : ℝ}
    (hK : Tendsto (fun n : ℕ => (K n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᵐ ω ∂(blockSys ha12 ha1 hN P hP h1).seqM, Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range (K n), -log ((blockSys ha12 ha1 hN P hP h1).p (ω k))) / n)
      atTop (𝓝 (c * (blockSys ha12 ha1 hN P hP h1).Hp)) := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  have hj0 : ∀ n : ℕ, 0 < n → (((fun _ : ℕ => (0:ℕ)) n : ℕ) : ℝ) ≤ 0 * n := fun n _ => by simp
  have hA := Bs.slln_move 1 one_pos (fun v => -log (Bs.p (v 0))) hj0 hK
  rw [Bs.mean_neglog_p] at hA
  filter_upwards [hA] with ω hω
  refine hω.congr fun n => ?_
  simp [win]

/-- Product of the block probabilities of a prefix. -/
lemma prod_p_pre [Nonempty (BAlph P)] (ω : ℕ → BAlph P) (n : ℕ) :
    ∏ k : Fin n, (blockSys ha12 ha1 hN P hP h1).p (ω k) =
      exp (-∑ k ∈ Finset.range n, -log ((blockSys ha12 ha1 hN P hP h1).p (ω k))) := by
  rw [Fin.prod_univ_eq_prod_range (fun k => (blockSys ha12 ha1 hN P hP h1).p (ω k)), neg_neg_sum',
    exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [exp_log ((blockSys ha12 ha1 hN P hP h1).p_pos _)]
where
  neg_neg_sum' : -∑ k ∈ Finset.range n, -log ((blockSys ha12 ha1 hN P hP h1).p (ω k)) =
      ∑ k ∈ Finset.range n, log ((blockSys ha12 ha1 hN P hP h1).p (ω k)) := by
    rw [Finset.sum_neg_distrib, neg_neg]

/-- The cylinder of the first `n` blocks, with the tail within `ρ`, lies in the square. -/
lemma cyl_sub_square [Nonempty (BAlph P)] (ω : ℕ → BAlph P) (n : ℕ) :
    {ω' | (∀ k : Fin n, ω' k = ω k) ∧ sh n ω' ∈ (blockSys ha12 ha1 hN P hP h1).Tout ⁻¹'
      closedBall ((blockSys ha12 ha1 hN P hP h1).Tout (sh n ω))
        (exp (-(n * X N)) / |(blockSys ha12 ha1 hN P hP h1).slp (pre ω n)|)} ⊆
      gpt (a := a) ⁻¹' closedBall (gpt (a := a) ω) (exp (-(n * X N))) := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  set Hs := horSys hN P hP h1
  rintro ω' ⟨hc, hA⟩
  have hpre : pre ω' n = pre ω n := by
    unfold pre; congr 1; funext k; exact hc k
  rw [mem_preimage, gpt_eq ha12 ha1 hN hP h1, mem_closedBall, Prod.dist_eq, max_le_iff]
  constructor
  · simp only
    rw [Hs.Tout_eq ω' n, Hs.Tout_eq ω n, hpre, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub,
      abs_mul, horSys_slp, length_pre, abs_of_pos (mesh_pos _), mesh_exp]
    have e1 := Hs.Tout_mem (sh n ω')
    have e2 := Hs.Tout_mem (sh n ω)
    have : |Hs.Tout (sh n ω') - Hs.Tout (sh n ω)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    calc exp (-(n * X N)) * |Hs.Tout (sh n ω') - Hs.Tout (sh n ω)| ≤ exp (-(n * X N)) * 1 :=
          mul_le_mul_of_nonneg_left this (exp_pos _).le
      _ = _ := mul_one _
  · simp only
    rw [Bs.Tout_eq ω' n, Bs.Tout_eq ω n, hpre, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub,
      abs_mul]
    rw [mem_preimage, mem_closedBall, Real.dist_eq] at hA
    have hs : 0 < |Bs.slp (pre ω n)| := abs_pos.mpr (Bs.slp_ne _)
    calc |Bs.slp (pre ω n)| * |Bs.Tout (sh n ω') - Bs.Tout (sh n ω)|
        ≤ |Bs.slp (pre ω n)| * (exp (-(n * X N)) / |Bs.slp (pre ω n)|) :=
          mul_le_mul_of_nonneg_left hA hs.le
      _ = _ := mul_div_cancel₀ _ hs.ne'

/-- **Lower bound for the mass of squares** (upper bound on the local exponent). -/
theorem gmeas_ball_lower [Nonempty (BAlph P)] :
    ∀ᵐ ω ∂(blockSys ha12 ha1 hN P hP h1).seqM, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (exp (-(n * ((blockSys ha12 ha1 hN P hP h1).Hp +
        max 0 (X N - (blockSys ha12 ha1 hN P hP h1).chi) * (blockSys ha12 ha1 hN P hP h1).Istar /
          (blockSys ha12 ha1 hN P hP h1).chi +
        (2 + (blockSys ha12 ha1 hN P hP h1).Istar / (blockSys ha12 ha1 hN P hP h1).chi) /
          (m + 1))))) ≤
      gmeas ha12 ha1 hN hP h1 (closedBall (gpt (a := a) ω) (exp (-(n * X N)))) := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  have hχ := Bs.chi_pos
  have hI0 := Bs.Istar_nonneg
  have hK : Tendsto (fun n : ℕ => (((fun n : ℕ => n) n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by positivity
    simp [this]
  have hj0 : ∀ n : ℕ, 0 < n → (((fun _ : ℕ => (0:ℕ)) n : ℕ) : ℝ) ≤ 0 * n := fun n _ => by simp
  have hA := slln_neglog ha12 ha1 hN hP h1
  have hD := slln_slp ha12 ha1 hN hP h1 hj0 hK
  have hjn : ∀ n : ℕ, 0 < n → (((fun n : ℕ => n) n : ℕ) : ℝ) ≤ 1 * n := fun n _ => by simp
  have hT := ae_all_iff.mpr fun m : ℕ =>
    Bs.tail_upper (u := max 0 (X N - Bs.chi) + 1 / (m + 1))
      (add_pos_of_nonneg_of_pos (le_max_left _ _) (by positivity)) hjn
      (δ := 1 / (m + 1)) (by positivity)
  filter_upwards [hA, hD, hT] with ω hωA hωD hωT m
  set ε : ℝ := 1 / (m + 1)
  have hε : 0 < ε := by positivity
  set u := max 0 (X N - Bs.chi) + ε
  have evA := hωA.eventually (gt_mem_nhds (show Bs.Hp < Bs.Hp + ε by linarith))
  have evD := hωD.eventually (lt_mem_nhds (show 1 * Bs.chi - ε < 1 * Bs.chi by linarith))
  filter_upwards [evA, evD, hωT m, eventually_ge_atTop 1] with n hnA hnD hnT hn1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  simp only [sh_zero] at hnD hnT
  set S := log (1 / |Bs.slp (pre ω n)|)
  set E := ∑ k ∈ Finset.range n, -log (Bs.p (ω k))
  rw [div_lt_iff₀ hn'] at hnA
  rw [lt_div_iff₀ hn'] at hnD
  have hs : 0 < |Bs.slp (pre ω n)| := abs_pos.mpr (Bs.slp_ne _)
  set ρ := exp (-(n * X N)) / |Bs.slp (pre ω n)|
  have hρ : exp (-(n * u)) ≤ ρ := by
    have e : ρ = exp (-(n * X N) + S) := by
      simp only [ρ, S]; rw [exp_add, exp_log (by positivity), div_eq_mul_one_div]
    rw [e]; refine exp_le_exp.mpr ?_
    have : X N - Bs.chi ≤ max 0 (X N - Bs.chi) := le_max_right _ _
    nlinarith
  -- the measure of the cylinder event
  have hcyl := Bs.cyl_prod n (fun k => ω k)
    (A := Bs.Tout ⁻¹' closedBall (Bs.Tout (sh n ω)) ρ) (Bs.measurable_Tout measurableSet_closedBall)
  have hsub := cyl_sub_square ha12 ha1 hN hP h1 ω n
  rw [gmeas_apply ha12 ha1 hN hP h1 measurableSet_closedBall]
  refine le_trans ?_ (measure_mono hsub)
  rw [hcyl, ← Bs.nu_apply measurableSet_closedBall]
  have hprod : (∏ k : Fin n, ENNReal.ofReal (Bs.p (ω k))) = ENNReal.ofReal (exp (-E)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => Bs.p_nonneg _), prod_p_pre ha12 ha1 hN hP h1]
  rw [hprod]
  calc ENNReal.ofReal (exp (-(n * (Bs.Hp + max 0 (X N - Bs.chi) * Bs.Istar / Bs.chi +
        (2 + Bs.Istar / Bs.chi) / (m + 1)))))
      ≤ ENNReal.ofReal (exp (-E)) * ENNReal.ofReal (exp (-(n * (u * Bs.Istar / Bs.chi + ε)))) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
        have : (2 + Bs.Istar / Bs.chi) / (m + 1) = (2 + Bs.Istar / Bs.chi) * ε := by
          simp only [ε]; ring
        rw [this]
        simp only [u]
        have e : (n:ℝ) * (Bs.Hp + max 0 (X N - Bs.chi) * Bs.Istar / Bs.chi +
            (2 + Bs.Istar / Bs.chi) * ε) - n * ((max 0 (X N - Bs.chi) + ε) * Bs.Istar / Bs.chi + ε) =
            (Bs.Hp + ε) * n := by ring
        linarith [hnA.le]
    _ ≤ ENNReal.ofReal (exp (-E)) * Bs.nu (closedBall (Bs.Tout (sh n ω)) ρ) := by
        gcongr
        exact hnT.trans (measure_mono (closedBall_subset_closedBall hρ))

end
end Okamoto
