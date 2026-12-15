import Okamoto.Perm4
/-!
# Theorem 21, the uniform coding law: exact dimension `d_G`

Write `Ψ ω = (tv ω, f_a(tv ω))` (the natural graph measure is `unifC.map Ψ`) and
`Φ' ω = (tv (σ⁻¹ω), f_a(tv ω))` (the uniform coding law of `K_σ` is `unifC.map Φ'`, as digit
permutations preserve `unifC`).  Both images of a cylinder `{prefix of length m, height within r}`
lie in balls of radius `max(3^{-m}, r)`, and conversely a ball of radius `3^{-m-L(m)-1}` about a
point which is not within `3^{-m-L(m)}` of the boundary of its column lies in such a cylinder.
By Borel–Cantelli with `L(m) = 2 log_3(m+1) + 2`, almost every code is eventually interior for
both codings, which sandwiches the ball masses of the two measures at scales differing by
`o(m)` ternary levels.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory Info Info.AffSys
open scoped ENNReal NNReal Topology

/-! ### Margins inside columns -/

lemma tv_ge_of_ne_zero {ζ : Code} {j : ℕ} (h : ζ j ≠ 0) : 1 / 3 ^ (j+1) ≤ tv ζ := by
  have h1 : (1:ℝ) ≤ (ζ j).val := by
    have : (ζ j).val ≠ 0 := fun h' => h (Fin.ext h')
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  calc (1:ℝ) / 3 ^ (j+1) ≤ ((ζ j).val : ℝ) / 3 ^ (j+1) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ tv ζ := (summable_tv ζ).le_tsum j fun i _ => by positivity

lemma tv_rev (ζ : Code) : tv (fun j => Fin.rev (ζ j)) = 1 - tv ζ := by
  have hs2 : Summable fun j : ℕ => (2:ℝ) / 3 ^ (j+1) := by
    have := (summable_geometric_of_lt_one (r := (1/3:ℝ)) (by norm_num) (by norm_num)).mul_left
      (2/3)
    refine this.congr fun j => ?_
    rw [pow_succ, one_div_pow]; field_simp
  have h2 : ∑' j : ℕ, (2:ℝ) / 3 ^ (j+1) = 1 := by
    have : ∀ j : ℕ, (2:ℝ) / 3 ^ (j+1) = 2 / 3 * (1/3) ^ j := fun j => by
      rw [pow_succ, one_div_pow]; field_simp
    simp_rw [this]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  unfold tv
  have e : ∀ j, (((Fin.rev (ζ j)).val : ℕ) : ℝ) / 3 ^ (j+1) =
      2 / 3 ^ (j+1) - ((ζ j).val : ℝ) / 3 ^ (j+1) := by
    intro j
    rw [Fin.val_rev, ← sub_div]
    congr 1
    have : (ζ j).val ≤ 2 := by omega
    rw [show 3 - ((ζ j).val + 1) = 2 - (ζ j).val by omega, Nat.cast_sub this]
    norm_num
  simp_rw [e]
  rw [hs2.tsum_sub (summable_tv ζ), h2]

lemma one_sub_tv_ge {ζ : Code} {j : ℕ} (h : ζ j ≠ 2) : 1 / 3 ^ (j+1) ≤ 1 - tv ζ := by
  rw [← tv_rev]
  refine tv_ge_of_ne_zero (ζ := fun j => Fin.rev (ζ j)) ?_
  intro h'
  apply h
  have := congrArg Fin.rev h'
  simpa using this

/-- **Interior points.** If among the letters `m, …, m+L-1` there is one `≠ 0` and one `≠ 2`,
every code whose time is within `3^{-m-L}` has the same prefix of length `m`. -/
lemma cpre_eq_of_close {ζ ζ' : Code} {m L : ℕ} (h0 : ∃ j < L, ζ (m + j) ≠ 0)
    (h2 : ∃ j < L, ζ (m + j) ≠ 2) (hd : |tv ζ' - tv ζ| < mesh (m + L)) :
    cpre ζ' m = cpre ζ m := by
  have e : ∀ ξ : Code, tv ξ = (idx (cpre ξ m) + tv (cshift ξ m)) * mesh m := fun ξ => by
    rw [tv_pre ξ m, H_eq, cpre_length]
  have hmL : mesh (m + L) = mesh m * (1 / 3 ^ L) := by
    unfold mesh; rw [pow_add]; field_simp
  obtain ⟨j, hj, hj0⟩ := h0
  obtain ⟨j', hj', hj2⟩ := h2
  have hL : ∀ i < L, (1:ℝ) / 3 ^ L ≤ 1 / 3 ^ (i+1) := fun i hi =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have t1 : 1 / 3 ^ L ≤ tv (cshift ζ m) :=
    (hL j hj).trans (tv_ge_of_ne_zero (ζ := cshift ζ m) (j := j) (by simpa [cshift, add_comm] using hj0))
  have t2 : 1 / 3 ^ L ≤ 1 - tv (cshift ζ m) :=
    (hL j' hj').trans (one_sub_tv_ge (ζ := cshift ζ m) (j := j') (by simpa [cshift, add_comm] using hj2))
  have hm := mesh_pos m
  have hz := e ζ
  have hz' := e ζ'
  have hc' := tv_mem (cshift ζ' m)
  rw [abs_lt] at hd
  have a1 : (idx (cpre ζ' m) : ℝ) * mesh m ≤ tv ζ' := by
    rw [hz']; nlinarith [hc'.1]
  have a2 : tv ζ + mesh (m + L) ≤ (idx (cpre ζ m) + 1) * mesh m := by
    rw [hz, hmL]; nlinarith [t2]
  have b1 : tv ζ' ≤ (idx (cpre ζ' m) + 1) * mesh m := by
    rw [hz']; nlinarith [hc'.2]
  have b2 : idx (cpre ζ m) * mesh m + mesh (m + L) ≤ tv ζ := by
    rw [hz, hmL]; nlinarith [t1]
  have k1 : (idx (cpre ζ' m) : ℝ) < idx (cpre ζ m) + 1 := by
    by_contra hc; push Not at hc
    have : (idx (cpre ζ m) + 1 : ℝ) * mesh m ≤ idx (cpre ζ' m) * mesh m :=
      mul_le_mul_of_nonneg_right hc hm.le
    linarith [hd.2]
  have k2 : (idx (cpre ζ m) : ℝ) < idx (cpre ζ' m) + 1 := by
    by_contra hc; push Not at hc
    have : (idx (cpre ζ' m) + 1 : ℝ) * mesh m ≤ idx (cpre ζ m) * mesh m :=
      mul_le_mul_of_nonneg_right hc hm.le
    linarith [hd.1]
  have k1' : idx (cpre ζ' m) < idx (cpre ζ m) + 1 := by exact_mod_cast k1
  have k2' : idx (cpre ζ m) < idx (cpre ζ' m) + 1 := by exact_mod_cast k2
  exact cpre_eq_of_idx (by omega)

/-! ### Borel–Cantelli -/

/-- The margin length `L(m) = 2 log_3(m+1) + 2`. -/
def mlen (m : ℕ) : ℕ := 2 * Nat.log 3 (m+1) + 2

lemma sq_le_pow_mlen (m : ℕ) : ((m:ℝ)+1)^2 ≤ 3 ^ mlen m := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (m+1)
  have h' : ((m+1 : ℕ) : ℝ) ≤ 3 ^ (Nat.log 3 (m+1) + 1) := by exact_mod_cast h.le
  push_cast at h'
  calc ((m:ℝ)+1)^2 ≤ ((3:ℝ) ^ (Nat.log 3 (m+1) + 1))^2 := by gcongr
    _ = 3 ^ mlen m := by rw [← pow_mul]; unfold mlen; ring_nf

lemma mlen_mono : Monotone mlen := fun m n h => by
  unfold mlen
  have := Nat.log_mono_right (b := 3) (show m + 1 ≤ n + 1 by omega)
  omega

lemma tendsto_mlen_div : Tendsto (fun m : ℕ => ((mlen m + 1 : ℕ) : ℝ) / m) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 : Tendsto (fun m : ℕ => log ((m:ℝ)+1) / ((m:ℝ)+1)) atTop (𝓝 0) :=
    hlog.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun m : ℕ => (3:ℝ) / ((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hb : Tendsto (fun m : ℕ => (2 / log 3 * (log ((m:ℝ)+1) / ((m:ℝ)+1)) + 3 / ((m:ℝ)+1)) *
      (((m:ℝ)+1) / m)) atTop (𝓝 ((2 / log 3 * 0 + 0) * 1)) :=
    ((h1.const_mul _).add h2).mul (by
      have h3 : Tendsto (fun m : ℕ => ((m:ℝ)+1) / m) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (1:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have := h0.const_add (1:ℝ)
        rw [add_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with m hm
        have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
      exact h3)
  simp only [mul_zero, add_zero, zero_mul] at hb
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hb
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hlog3 : (Nat.log 3 (m+1) : ℝ) ≤ log ((m:ℝ)+1) / log 3 := by
    rw [le_div_iff₀ hl3]
    have hp := Nat.pow_log_le_self 3 (show m + 1 ≠ 0 by omega)
    have hp' : (3:ℝ) ^ Nat.log 3 (m+1) ≤ (m:ℝ) + 1 := by exact_mod_cast hp
    have := log_le_log (by positivity) hp'
    rwa [log_pow] at this
  rw [show (2 / log 3 * (log ((m:ℝ)+1) / ((m:ℝ)+1)) + 3 / ((m:ℝ)+1)) * (((m:ℝ)+1) / m) =
    (2 * (log ((m:ℝ)+1) / log 3) + 3) / m by field_simp]
  apply div_le_div_of_nonneg_right _ hm'.le
  unfold mlen; push_cast; linarith

/-- The bad event at level `m`: the next `L(m)` letters are all `0` or all `2`. -/
def badSet (m : ℕ) : Set Code :=
  {ζ | ∀ j < mlen m, ζ (m + j) = 0} ∪ {ζ | ∀ j < mlen m, ζ (m + j) = 2}

lemma unifC_const_block (m L : ℕ) (d : Digit) :
    unifC {ζ | ∀ j < L, ζ (m + j) = d} = ENNReal.ofReal (1/3) ^ L := by
  have e : {ζ : Code | ∀ j < L, ζ (m + j) = d} =
      Set.pi (↑(Finset.Ico m (m + L))) (fun _ => {d}) := by
    ext ζ; simp only [mem_setOf_eq, Set.mem_pi, Finset.coe_Ico, mem_Ico, mem_singleton_iff]
    constructor
    · intro h i hi; have := h (i - m) (by omega); rwa [Nat.add_sub_cancel' hi.1] at this
    · intro h j hj; exact h (m + j) ⟨by omega, by omega⟩
  rw [e, unifC_eq, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton d)]
  simp [uD_singleton]

lemma unifC_badSet (m : ℕ) : unifC (badSet m) ≤ ENNReal.ofReal (2 / ((m:ℝ)+1)^2) := by
  have hp : ENNReal.ofReal (1/3) ^ mlen m = ENNReal.ofReal ((1/3:ℝ) ^ mlen m) :=
    (ENNReal.ofReal_pow (by norm_num) _).symm
  have h3 : (1/3:ℝ) ^ mlen m ≤ 1 / ((m:ℝ)+1)^2 := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) (sq_le_pow_mlen m)
  calc unifC (badSet m) ≤ unifC {ζ | ∀ j < mlen m, ζ (m + j) = 0} +
        unifC {ζ | ∀ j < mlen m, ζ (m + j) = 2} := measure_union_le _ _
    _ = ENNReal.ofReal ((1/3:ℝ) ^ mlen m) + ENNReal.ofReal ((1/3:ℝ) ^ mlen m) := by
        rw [unifC_const_block, unifC_const_block, hp]
    _ ≤ ENNReal.ofReal (1 / ((m:ℝ)+1)^2) + ENNReal.ofReal (1 / ((m:ℝ)+1)^2) := by gcongr
    _ = ENNReal.ofReal (2 / ((m:ℝ)+1)^2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Almost every code is eventually interior.** -/
theorem ae_eventually_good : ∀ᵐ ζ ∂unifC, ∀ᶠ m in atTop, ζ ∉ badSet m := by
  refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum unifC_badSet))
  have hs : Summable fun m : ℕ => 2 / ((m:ℝ)+1)^2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine (this.mul_left 2).congr fun m => ?_
    push_cast; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
  exact ENNReal.ofReal_ne_top

lemma good_spec {ζ : Code} {m : ℕ} (h : ζ ∉ badSet m) :
    (∃ j < mlen m, ζ (m + j) ≠ 0) ∧ (∃ j < mlen m, ζ (m + j) ≠ 2) := by
  simp only [badSet, mem_union, mem_setOf_eq, not_or, not_forall] at h
  obtain ⟨⟨j, hj, h1⟩, ⟨j', hj', h2⟩⟩ := h
  exact ⟨⟨j, hj, h1⟩, ⟨j', hj', h2⟩⟩

end
end Okamoto
