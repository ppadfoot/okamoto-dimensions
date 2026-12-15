import Okamoto.MeasG4
import Okamoto.InfoLemma5
/-!
# Theorem 13: exact dimension of the graph measure

For `1/2 < a < 1` (and in fact for every `0 < a < 1` with `a ≠ 1/2`), the image of
independent `N`-blocks of law `P` under ternary coding followed by `x ↦ (x, f_a(x))` is
exact dimensional with dimension `F(P, I_*) = H/X + (1/Y - 1/X)_+ min(I_*, Y)`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal

variable {a : ℝ} {N : ℕ}

lemma X_mul_Ffun {H Y I : ℝ} (hN : 0 < N) (hY : 0 < Y) (hIY : I ≤ Y) :
    X N * Ffun N H Y I = H + max 0 (X N - Y) * I / Y := by
  have hX := X_pos hN
  unfold Ffun
  rw [min_eq_left hIY]
  rcases le_total Y (X N) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h),
      max_eq_right (sub_nonneg.mpr (one_div_le_one_div_of_le hY h))]
    field_simp
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr (one_div_le_one_div_of_le hX h))]
    field_simp; ring

variable (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ}
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)

lemma Hp_vsys [Nonempty (BAlph P)] : (vsys ha0 ha1 hh hN P hP h1).Hp = ent P id := by
  rw [← ent_vsys_id ha0 ha1 hh hN hP h1, ent_id_eq]; rfl

include hP h1 in
lemma ent_eq_zero_of_one {c : Fin N → Digit} (hc : P c = 1) : ent P id = 0 := by
  classical
  rw [ent_id_eq]
  have hrest : ∑ ω ∈ Finset.univ.erase c, P ω = 0 := by
    have := Finset.add_sum_erase Finset.univ P (Finset.mem_univ c)
    rw [h1, hc] at this; linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hP ω).mp hrest
  refine Finset.sum_eq_zero fun ω _ => ?_
  by_cases h : ω = c
  · rw [h, hc, negMulLog_one]
  · rw [hz ω (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩), negMulLog_zero]

/-- **Theorem 13**, for every `0 < a < 1` with `a ≠ 1/2`: the graph measure of a block law `P`
is exact dimensional, of dimension `F(P, I_*)`. -/
theorem graph_measure_exact :
    ∀ᵐ z ∂(gmeas ha0 ha1 hh hN hP h1),
      Tendsto (fun r => log ((gmeas ha0 ha1 hh hN hP h1).real (closedBall z r)) / log r) (𝓝[>] 0)
        (𝓝 (Ffun N (ent P id) (vsys ha0 ha1 hh hN P hP h1).chi
          (vsys ha0 ha1 hh hN P hP h1).Istar)) := by
  haveI := nonempty_BAlph h1
  set Bs := vsys ha0 ha1 hh hN P hP h1
  have hχ := Bs.chi_pos
  have hI0 := Bs.Istar_nonneg
  have hH0 := Hp_nonneg' Bs
  have hIc := Bs.Istar_le_chi
  have hXN := X_pos (show 0 < N by omega)
  set L := Bs.Hp + max 0 (X N - Bs.chi) * Bs.Istar / Bs.chi
  set C := Bs.Hp + Bs.Istar / Bs.chi + 2
  have hcd : X N * Ffun N (ent P id) Bs.chi Bs.Istar = L := by
    rw [X_mul_Ffun (show 0 < N by omega) hχ hIc, ← Hp_vsys ha0 ha1 hh hN hP h1]
  have hgm : gmeas ha0 ha1 hh hN hP h1 = Bs.seqM.map (gpt (a := a)) := rfl
  have : IsProbabilityMeasure (gmeas ha0 ha1 hh hN hP h1) := isProb_gmeas ha0 ha1 hh hN hP h1
  have : IsProbabilityMeasure (Bs.seqM.map (gpt (a := a))) := by
    rw [← hgm]; exact isProb_gmeas ha0 ha1 hh hN hP h1
  rw [hgm]
  have hlow := gmeas_ball_lower ha0 ha1 hh hN hP h1
  have hpos : ∀ᵐ ω ∂Bs.seqM, ∀ n : ℕ,
      0 < (Bs.seqM.map (gpt (a := a))) (closedBall (gpt (a := a) ω) (exp (-(n * X N)))) := by
    filter_upwards [hlow] with ω hω n
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hω 0)
    have h1' := hN0 (max n N0) (le_max_right _ _)
    rw [← hgm]
    refine lt_of_lt_of_le (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (exp_pos _)) h1') ?_
    refine measure_mono (closedBall_subset_closedBall (exp_le_exp.mpr ?_))
    have : (n:ℝ) ≤ (max n N0 : ℕ) := by exact_mod_cast le_max_left _ _
    nlinarith
  -- the lower bound of the exponent in all cases
  have hup : ∀ᵐ ω ∂Bs.seqM, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      L - C / (m + 1) ≤
        -log ((Bs.seqM.map (gpt (a := a))).real (closedBall (gpt (a := a) ω) (exp (-(n * X N))))) / n := by
    by_cases hq : P 0 < 1 ∧ P (fun _ => 2) < 1
    · filter_upwards [gmeas_ball_upper ha0 ha1 hh hN hP h1 hq.1 hq.2, hpos] with ω hω hp m
      filter_upwards [hω m, eventually_ge_atTop 1] with n hn hn1
      rw [← hgm] at hp ⊢
      exact exponent_ge (hp n).ne' (measure_ne_top _ _) hn1 hn
    · -- a certain block: the dimension is zero
      have hc : ∃ c : Fin N → Digit, P c = 1 := by
        have hle : ∀ c, P c ≤ 1 := fun c => by
          have := Finset.single_le_sum (f := P) (fun j _ => hP j) (Finset.mem_univ c)
          rwa [h1] at this
        rw [not_and_or, not_lt, not_lt] at hq
        rcases hq with h | h
        · exact ⟨0, le_antisymm (hle _) h⟩
        · exact ⟨_, le_antisymm (hle _) h⟩
      obtain ⟨c, hc⟩ := hc
      have hH : Bs.Hp = 0 := by
        rw [Hp_vsys ha0 ha1 hh hN hP h1]; exact ent_eq_zero_of_one hP h1 hc
      have hI : Bs.Istar = 0 := le_antisymm (Bs.Istar_le_Hp.trans hH.le) hI0
      have hL : L = 0 := by simp only [L, hH, hI]; ring
      refine Eventually.of_forall fun ω m => Eventually.of_forall fun n => ?_
      have hC : 0 ≤ C / (m + 1) := by positivity
      have hx : 0 ≤ -log ((Bs.seqM.map (gpt (a := a))).real
          (closedBall (gpt (a := a) ω) (exp (-(n * X N))))) / n := by
        refine div_nonneg ?_ (Nat.cast_nonneg _)
        rw [neg_nonneg]
        exact log_nonpos measureReal_nonneg measureReal_le_one
      rw [hL]; linarith
  refine exact_of_seq Bs.seqM (measurable_gpt ha0 ha1 hh hN hP h1) hXN hpos ?_
  rw [hcd]
  filter_upwards [hlow, hup] with ω hlo hhi
  refine tendsto_of_bounds (C := C) (fun m => ?_) hhi
  filter_upwards [hlo m, eventually_ge_atTop 1] with n hn hn1
  rw [← hgm]
  have := exponent_le (measure_ne_top _ _) hn1 hn
  have hle : (2 + Bs.Istar / Bs.chi) / (m + 1) ≤ C / (m + 1) := by
    gcongr; simp only [C]; linarith
  exact this.trans (by simp only [L] at *; linarith)

/-- **Theorem 13.** For `1/2 < a < 1`, the graph measure of a block law `P` is exact
dimensional, of dimension `F(P, I_*)`. -/
theorem theorem13 {a : ℝ} (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) :
    ∀ᵐ z ∂(gmeas (by linarith) ha1 (by intro h; linarith) hN hP h1),
      Tendsto (fun r => log ((gmeas (by linarith) ha1 (by intro h; linarith) hN hP h1).real
          (closedBall z r)) / log r) (𝓝[>] 0)
        (𝓝 (Ffun N (ent P id) (blockSys ha12 ha1 hN P hP h1).chi
          (blockSys ha12 ha1 hN P hP h1).Istar)) :=
  graph_measure_exact (by linarith) ha1 (by intro h; linarith) hN hP h1

end
end Okamoto
