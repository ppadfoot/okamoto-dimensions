import Okamoto.Natural2
/-!
# Corollary 14 at `a = 1/2`: `(d_V, d_G) = (0, 1)`

The middle map is constant at `a = 1/2`. Almost every digit sequence has a middle digit,
and after the first one the function is constant on a ternary interval containing the
point. Hence the image measure has an atom at almost every sample, and the graph measure
has the mass of a horizontal segment, between `r` and `2r`, in small squares.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal

lemma bflat_append {N : ℕ} {P : (Fin N → Digit) → ℝ} (L L' : List (BAlph P)) :
    bflat (L ++ L') = bflat L ++ bflat L' := by
  simp [bflat]

/-- Almost every uniform digit sequence has a middle digit. -/
lemma ae_exists_one : ∀ᵐ ω ∂hunif.seqM, ∃ k, (ω k).1 0 = 1 := by
  set f1 : (Fin 1 → BAlph dunifP) → ℝ := fun v => if (v 0).1 0 = 1 then 1 else 0
  have hj0 : ∀ n : ℕ, 0 < n → (((fun _ : ℕ => (0:ℕ)) n : ℕ) : ℝ) ≤ 0 * n := fun n _ => by simp
  have hK : Tendsto (fun n : ℕ => (((fun n : ℕ => n) n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by positivity
    simp [this]
  have hA := hunif.slln_move 1 one_pos f1 hj0 hK
  have hmean : (1:ℝ) * ∑ v, iidP hunif.p 1 v * f1 v = 1 / 3 := by
    rw [one_mul, ← (Equiv.funUnique (Fin 1) (BAlph dunifP)).symm.sum_comp]
    have e : ∀ b : BAlph dunifP, iidP hunif.p 1 ((Equiv.funUnique (Fin 1) (BAlph dunifP)).symm b) *
        f1 ((Equiv.funUnique (Fin 1) (BAlph dunifP)).symm b) =
          (fun ω : Fin 1 → Digit => if ω 0 = 1 then dunifP ω else 0) b.1 := by
      intro b
      simp [iidP, f1, hunif, horSys, Equiv.funUnique] <;>
        by_cases h : (b : Fin 1 → Digit) 0 = 1 <;> simp [h]
    rw [Finset.sum_congr rfl fun b _ => e b,
      sum_BAlph_unif (fun ω : Fin 1 → Digit => if ω 0 = 1 then dunifP ω else 0)]
    have h0 : (0 : Digit) ≠ 1 := by decide
    have h2 : (2 : Digit) ≠ 1 := by decide
    simp only [dunifP, h0, h2, if_false, if_true]
    norm_num
  rw [hmean] at hA
  filter_upwards [hA] with ω hω
  by_contra hno
  push_neg at hno
  have h0 : ∀ n : ℕ, (∑ k ∈ Finset.range n, f1 (win 1 (0 + k * 1) ω)) / n = 0 := by
    intro n
    rw [Finset.sum_eq_zero, zero_div]
    intro k _
    simp [f1, win, hno k]
  have : Tendsto (fun n : ℕ => (0:ℝ)) atTop (𝓝 (1/3)) := hω.congr h0
  have := tendsto_nhds_unique this tendsto_const_nhds
  norm_num at this

/-- The coding lies in the prefix interval. -/
lemma tcode_mem_pre (ω ω' : ℕ → BAlph dunifP) (n : ℕ) (h : ∀ i : Fin n, ω' i = ω i) :
    tcode ω' ∈ Icc ((dIdx ω n : ℝ) * (1 / 3 ^ n)) ((dIdx ω n + 1) * (1 / 3 ^ n)) := by
  have hpre : pre ω' n = pre ω n := by unfold pre; congr 1; funext i; exact h i
  rw [tcode_split ω' n]
  have hy := hunif.Tout_mem (sh n ω')
  have hd : dIdx ω' n = dIdx ω n := by unfold dIdx; rw [hpre]
  rw [hd]
  have hm : (0:ℝ) < 1 / 3 ^ n := by positivity
  constructor <;> nlinarith [hy.1, hy.2]

/-- After a middle digit the function is constant on the prefix interval. -/
lemma fn_half_const (ω : ℕ → BAlph dunifP) (k : ℕ) (hk : (ω k).1 0 = 1) {x : ℝ}
    (hx : x ∈ Icc ((dIdx ω (k + 1) : ℝ) * (1 / 3 ^ (k + 1)))
      ((dIdx ω (k + 1) + 1) * (1 / 3 ^ (k + 1)))) :
    fn (1/2) x = V (1/2) (bflat (pre ω k)) (1/2) := by
  set w := bflat (pre ω (k + 1))
  have hw : w = bflat (pre ω k) ++ [1] := by
    simp only [w]
    rw [pre_add ω k 1, bflat_append]
    congr 1
    have : pre (sh k ω) 1 = [ω k] := by simp [pre, sh]
    rw [this]; simp [bflat, hk]
  have hlen : w.length = k + 1 := by simp only [w, length_bflat, length_pre, mul_one]
  set m : ℝ := 1 / 3 ^ (k + 1)
  have hm : 0 < m := by positivity
  set y := x / m - dIdx ω (k + 1)
  have hy : y ∈ I := by
    obtain ⟨h1, h2⟩ := hx
    constructor
    · simp only [y]; rw [sub_nonneg, le_div_iff₀ hm]; exact h1
    · simp only [y]; rw [sub_le_iff_le_add, div_le_iff₀ hm]; linarith
  have hxy : x = H w y := by
    rw [H_eq, hlen, show mesh (k + 1) = m from rfl,
      show (idx w : ℝ) = dIdx ω (k + 1) from rfl]
    simp only [y]
    rw [show ((dIdx ω (k + 1) : ℝ) + (x / m - dIdx ω (k + 1))) = x / m by ring,
      div_mul_cancel₀ x hm.ne']
  rw [hxy, fn_word (by norm_num) (by norm_num) _ hy, hw, V_append]
  simp [V, vert]

/-- The image of normalized length at `1/2` as the law of the coding. -/
lemma dVmeas_half : dVmeas (1/2) = hunif.seqM.map (fun ω => fn (1/2) (tcode ω)) := by
  unfold dVmeas
  rw [← lebesgue_eq]
  have hg : AEMeasurable (fn (1/2)) (hunif.seqM.map tcode) := by
    rw [lebesgue_eq]
    exact (fn_cont (by norm_num) (by norm_num)).aemeasurable measurableSet_Icc
  rw [AEMeasurable.map_map_of_aemeasurable hg measurable_tcode.aemeasurable]
  rfl

lemma dGmeas_half :
    dGmeas (1/2) = hunif.seqM.map (fun ω => (tcode ω, fn (1/2) (tcode ω))) := by
  unfold dGmeas
  rw [← lebesgue_eq]
  have hg : AEMeasurable (fun x => (x, fn (1/2) x)) (hunif.seqM.map tcode) := by
    rw [lebesgue_eq]
    exact (continuousOn_id.prodMk (fn_cont (by norm_num) (by norm_num))).aemeasurable
      measurableSet_Icc
  rw [AEMeasurable.map_map_of_aemeasurable hg measurable_tcode.aemeasurable]
  rfl

lemma measurable_fn_tcode {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Measurable fun ω : ℕ → BAlph dunifP => fn a (tcode ω) := by
  have hc : Continuous (I.restrict (fn a)) := (fn_cont ha0 ha1).restrict
  have : (fun ω : ℕ → BAlph dunifP => fn a (tcode ω)) =
      I.restrict (fn a) ∘ fun ω => (⟨tcode ω, tcode_mem ω⟩ : I) := rfl
  rw [this]
  exact hc.measurable.comp (measurable_tcode.subtype_mk)

/-- Mass of a cylinder of uniform digits. -/
lemma seqM_cyl_unif (ω : ℕ → BAlph dunifP) (n : ℕ) :
    hunif.seqM {ω' | ∀ i : Fin n, ω' i = ω i} = ENNReal.ofReal ((1 / 3) ^ n) := by
  have h := hunif.cyl_prod n (fun i => ω i) MeasurableSet.univ
  simp only [mem_univ, and_true, measure_univ, mul_one] at h
  rw [h, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hunif.p_nonneg _)]
  congr 1
  simp [hunif, horSys, dunifP, Finset.prod_const]

/-- The coding law of a set of times. -/
lemma seqM_tcode_mem {A : Set ℝ} (hA : MeasurableSet A) :
    hunif.seqM {ω | tcode ω ∈ A} = volume (A ∩ Icc (0:ℝ) 1) := by
  rw [← Measure.restrict_apply hA, ← lebesgue_eq, Measure.map_apply measurable_tcode hA]; rfl

/-- **Corollary 14 at `a = 1/2`**: `(d_V, d_G) = (0, 1)`. -/
theorem natural_half : ExactDim (dVmeas (1/2)) 0 ∧ ExactDim (dGmeas (1/2)) 1 := by
  have hmeasV := measurable_fn_tcode (a := 1/2) (by norm_num) (by norm_num)
  constructor
  · unfold ExactDim
    rw [dVmeas_half]
    set G := fun ω : ℕ → BAlph dunifP => fn (1/2) (tcode ω)
    have : IsProbabilityMeasure (hunif.seqM.map G) :=
      Measure.isProbabilityMeasure_map hmeasV.aemeasurable
    -- an atom of mass at least 3^{-(k+1)}
    have hatom : ∀ᵐ ω ∂hunif.seqM, ∃ k : ℕ, ∀ r, 0 ≤ r →
        ENNReal.ofReal ((1 / 3) ^ (k + 1)) ≤ (hunif.seqM.map G) (closedBall (G ω) r) := by
      filter_upwards [ae_exists_one] with ω ⟨k, hk⟩
      refine ⟨k, fun r hr => ?_⟩
      rw [Measure.map_apply hmeasV measurableSet_closedBall, ← seqM_cyl_unif ω (k + 1)]
      refine measure_mono fun ω' hω' => ?_
      have h1 := fn_half_const ω k hk (tcode_mem_pre ω ω' (k + 1) hω')
      have h2 := fn_half_const ω k hk (tcode_mem_pre ω ω (k + 1) fun _ => rfl)
      simp only [mem_preimage, mem_closedBall, G, h1, h2, dist_self]
      exact hr
    have hpos : ∀ᵐ ω ∂hunif.seqM, ∀ n : ℕ,
        0 < (hunif.seqM.map G) (closedBall (G ω) (exp (-(n * 1)))) := by
      filter_upwards [hatom] with ω ⟨k, hk⟩ n
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hk _ (exp_pos _).le)
    refine exact_of_seq hunif.seqM hmeasV one_pos hpos ?_
    rw [mul_zero]
    filter_upwards [hatom] with ω ⟨k, hk⟩
    have hub : ∀ n : ℕ, 1 ≤ n → -log ((hunif.seqM.map G).real (closedBall (G ω) (exp (-(n * 1))))) / n ≤
        (k + 1) * log 3 / n := by
      intro n hn
      have hn' : (n:ℝ) ≠ 0 := by positivity
      have hk' := hk (exp (-(n * 1))) (exp_pos _).le
      have e : ENNReal.ofReal (exp (-(n * ((k + 1) * log 3 / n)))) =
          ENNReal.ofReal ((1 / 3) ^ (k + 1)) := by
        congr 1
        rw [show (n:ℝ) * ((k + 1) * log 3 / n) = (k + 1) * log 3 by field_simp]
        rw [← exp_log (by positivity : (0:ℝ) < (1 / 3) ^ (k + 1))]
        congr 1
        rw [log_pow, one_div, log_inv]; push_cast; ring
      exact exponent_le (measure_ne_top _ _) hn ((le_of_eq e).trans hk')
    have hlb : ∀ n : ℕ, 0 ≤ -log ((hunif.seqM.map G).real (closedBall (G ω) (exp (-(n * 1))))) / n := by
      intro n
      refine div_nonneg ?_ (Nat.cast_nonneg _)
      rw [neg_nonneg]; exact log_nonpos measureReal_nonneg measureReal_le_one
    have hlim : Tendsto (fun n : ℕ => ((k:ℝ) + 1) * log 3 / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hlb) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using hub n hn
  · unfold ExactDim
    rw [dGmeas_half]
    set G := fun ω : ℕ → BAlph dunifP => (tcode ω, fn (1/2) (tcode ω))
    have hG : Measurable G := measurable_tcode.prodMk hmeasV
    have : IsProbabilityMeasure (hunif.seqM.map G) :=
      Measure.isProbabilityMeasure_map hG.aemeasurable
    -- two-sided bounds for small squares
    have hbounds : ∀ᵐ ω ∂hunif.seqM, ∃ m : ℝ, 0 < m ∧ ∀ r, 0 < r → r ≤ m →
        ENNReal.ofReal r ≤ (hunif.seqM.map G) (closedBall (G ω) r) ∧
          (hunif.seqM.map G) (closedBall (G ω) r) ≤ ENNReal.ofReal (2 * r) := by
      filter_upwards [ae_exists_one] with ω ⟨k, hk⟩
      set α : ℝ := dIdx ω (k + 1) * (1 / 3 ^ (k + 1))
      set m3 : ℝ := 1 / 3 ^ (k + 1)
      have hm3 : 0 < m3 := by positivity
      have hJ := tcode_mem_pre ω ω (k + 1) fun _ => rfl
      have hα : 0 ≤ α := by positivity
      have hαm : α + m3 ≤ 1 := by
        have hlt : dIdx ω (k + 1) + 1 ≤ 3 ^ (k + 1) := by
          have := idx_lt (bflat (pre ω (k + 1)))
          rw [length_bflat, length_pre, mul_one] at this
          exact this
        have : ((dIdx ω (k + 1) : ℝ) + 1) ≤ 3 ^ (k + 1) := by exact_mod_cast hlt
        simp only [α, m3]
        rw [← add_one_mul, mul_one_div, div_le_one (by positivity)]
        exact this
      refine ⟨m3 / 2, by positivity, fun r hr hrm => ⟨?_, ?_⟩⟩
      · -- a segment of length r inside the constant interval
        set x := tcode ω
        have hxJ : α ≤ x ∧ x ≤ α + m3 := by
          constructor
          · exact hJ.1
          · have := hJ.2; simp only [α, m3] at this ⊢; linarith
        set K : Set ℝ := if x + r ≤ α + m3 then Icc x (x + r) else Icc (x - r) x
        have hK : MeasurableSet K := by
          simp only [K]; split_ifs <;> exact measurableSet_Icc
        have hKJ : K ⊆ Icc α (α + m3) := by
          simp only [K]; split_ifs with h
          · exact Icc_subset_Icc hxJ.1 h
          · push_neg at h
            exact Icc_subset_Icc (by linarith) hxJ.2
        have hKx : ∀ y ∈ K, |y - x| ≤ r := by
          intro y hy
          simp only [K] at hy; split_ifs at hy
          · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
          · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
        have hvolK : volume (K ∩ Icc (0:ℝ) 1) = ENNReal.ofReal r := by
          rw [inter_eq_left.mpr (hKJ.trans (Icc_subset_Icc hα hαm))]
          simp only [K]; split_ifs
          · rw [Real.volume_Icc]; ring_nf
          · rw [Real.volume_Icc]; ring_nf
        rw [Measure.map_apply hG measurableSet_closedBall, ← hvolK, ← seqM_tcode_mem hK]
        refine measure_mono fun ω' hω' => ?_
        simp only [mem_setOf_eq] at hω'
        have hJeq : Icc α (α + m3) = Icc ((dIdx ω (k + 1) : ℝ) * (1 / 3 ^ (k + 1)))
            ((dIdx ω (k + 1) + 1) * (1 / 3 ^ (k + 1))) := by
          simp only [α, m3]; ring_nf
        have hc1 := fn_half_const ω k hk (hJeq ▸ hKJ hω')
        have hc2 := fn_half_const ω k hk hJ
        simp only [mem_preimage, mem_closedBall, G, Prod.dist_eq, Real.dist_eq, hc1, max_le_iff]
        refine ⟨hKx _ hω', ?_⟩
        rw [show fn (1/2) (tcode ω) = V (1/2) (bflat (pre ω k)) (1/2) from hc2, sub_self, abs_zero]
        exact hr.le
      · -- at most the length of the time window
        rw [Measure.map_apply hG measurableSet_closedBall]
        refine (measure_mono (t := {ω' | tcode ω' ∈ Icc (tcode ω - r) (tcode ω + r)}) ?_).trans ?_
        · intro ω' hω'
          simp only [mem_preimage, mem_closedBall, G, Prod.dist_eq, Real.dist_eq, max_le_iff] at hω'
          simp only [mem_setOf_eq, mem_Icc]
          constructor <;> linarith [(abs_le.mp hω'.1).1, (abs_le.mp hω'.1).2]
        · rw [seqM_tcode_mem measurableSet_Icc]
          refine (measure_mono inter_subset_left).trans ?_
          rw [Real.volume_Icc]; apply le_of_eq; ring_nf
    have hpos : ∀ᵐ ω ∂hunif.seqM, ∀ n : ℕ,
        0 < (hunif.seqM.map G) (closedBall (G ω) (exp (-(n * 1)))) := by
      filter_upwards [hbounds] with ω ⟨m, hm, hb⟩ n
      set r := min (exp (-(n * 1))) m
      have hr : 0 < r := lt_min (exp_pos _) hm
      refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) ((hb r hr (min_le_right _ _)).1.trans ?_)
      exact measure_mono (closedBall_subset_closedBall (min_le_left _ _))
    refine exact_of_seq hunif.seqM hG one_pos hpos ?_
    rw [mul_one]
    filter_upwards [hbounds, hpos] with ω ⟨m, hm, hb⟩ hp
    have hev : ∀ᶠ n : ℕ in atTop, exp (-(n * 1)) ≤ m := by
      have : Tendsto (fun n : ℕ => exp (-(n * 1 : ℝ))) atTop (𝓝 0) := by
        simp only [mul_one]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
      exact this.eventually (ge_mem_nhds hm)
    have hlo : Tendsto (fun n : ℕ => 1 - log 2 / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (log 2)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have h2 := (hb _ (exp_pos _) hn).2
      have := exponent_ge (A := 1 - log 2 / n) (hp n).ne' (measure_ne_top _ _) hn1
        (h2.trans (le_of_eq ?_))
      · exact this
      · congr 1
        have hn' : (n:ℝ) ≠ 0 := by positivity
        rw [show -((n:ℝ) * (1 - log 2 / n)) = log 2 + -(n * 1) by field_simp; ring, exp_add,
          exp_log two_pos]
    · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have h1 := (hb _ (exp_pos _) hn).1
      exact exponent_le (measure_ne_top _ _) hn1 h1

end
end Okamoto
