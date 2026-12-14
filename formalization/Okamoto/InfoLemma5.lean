import Okamoto.InfoLower

/-! # Lemma 5, lower bound

`F(P, I_*) ≤ dim_H G_a`, where `F(P, e) = H/X + (1/Y - 1/X)_+ min(e, Y)`. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

/-- `F(P, e) = H/X + (1/Y - 1/X)_+ min(e, Y)`. -/
def Ffun (N : ℕ) (H Y e : ℝ) : ℝ := H / X N + max 0 (1 / Y - 1 / X N) * min e Y

lemma tendsto_sqrt_div (c : ℝ) :
    Tendsto (fun m : ℕ => sqrt (m * c) / m) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => sqrt c / sqrt (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  rw [sqrt_mul hm0.le, div_eq_div_iff (sqrt_pos.mpr hm0).ne' hm0.ne']
  rw [mul_comm (sqrt (m:ℝ)) (sqrt c), mul_assoc, mul_self_sqrt hm0.le]

lemma tendsto_mul_N (N : ℕ) (hN : 1 ≤ N) : Tendsto (fun m : ℕ => m * N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => le_trans hm (Nat.le_mul_of_pos_right m hN)⟩

lemma tendsto_log_mul_div (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun m : ℕ => log ((m:ℝ) * N + 1) / m) atTop (𝓝 0) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have h := (AffSys.tendsto_log_succ_div.comp (tendsto_mul_N N hN)).const_mul (N : ℝ)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  simp only [Function.comp]
  push_cast
  field_simp

variable {a : ℝ} {N : ℕ} (ha12 : 1/2 < a) (ha1 : a < 1) (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ}
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) [Nonempty (BAlph P)]

include ha12 ha1 hN hP h1

/-- **Lemma 5, lower bound**, for `Y < X`. -/
theorem info_lower (hY : (blockSys ha12 ha1 hN P hP h1).chi < X N) :
    ent P id / X N + (1 / (blockSys ha12 ha1 hN P hP h1).chi - 1 / X N) *
      (blockSys ha12 ha1 hN P hP h1).Istar ≤ hdim a := by
  set S := blockSys ha12 ha1 hN P hP h1
  set χ := S.chi
  have hχ := S.chi_pos
  have hXN : 0 < X N := X_pos (by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hDlim : Tendsto (fun m : ℕ => D a (m * N)) atTop (𝓝 (hdim a)) :=
    (dimension_limit ha12 ha1).comp (tendsto_mul_N N hN)
  -- the bound for each `δ`
  have hδb : ∀ δ, 0 < δ → χ + δ < X N →
      ent P id / X N + (1 / (χ + δ) - 1 / X N) * S.Istar ≤ hdim a := by
    intro δ hδ hδX
    set K0 := 1 / (χ + δ) - 1 / X N
    have hexp : Tendsto (fun m : ℕ => exp (-(m * χ))) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => exp_pos _⟩
      exact tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.atTop_mul_const hχ tendsto_natCast_atTop_atTop)
    have hHT : Tendsto (fun m : ℕ => S.HT (exp (-(m * χ))) / m) atTop (𝓝 S.Istar) := by
      have h := (S.tendsto_HT_div.comp hexp).const_mul χ
      have e : χ * S.dim = S.Istar := by rw [mul_comm]; exact S.dim_mul_chi
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (0:ℝ) < m := by exact_mod_cast hm
      simp only [Function.comp]
      rw [one_div, ← exp_neg, neg_neg, log_exp]
      have hχ' : χ ≠ 0 := hχ.ne'
      field_simp
    have herr : Tendsto (fun m : ℕ => log (m * N + 1) / (m * X N) +
        K0 * ((log 4 + sqrt (m * S.sig2) + log (m * N + 1)) / m) +
        X N / (χ + δ) * (S.sig2 / (m * δ ^ 2))) atTop (𝓝 0) := by
      have t1 : Tendsto (fun m : ℕ => log (m * N + 1) / (m * X N)) atTop (𝓝 0) := by
        have := (tendsto_log_mul_div N hN).div_const (X N)
        rw [zero_div] at this
        refine this.congr' ?_
        filter_upwards with m; rw [div_div]
      have t2 : Tendsto (fun m : ℕ => (log 4 + sqrt (m * S.sig2) + log (m * N + 1)) / m) atTop
          (𝓝 0) := by
        have a1 : Tendsto (fun m : ℕ => log 4 / (m:ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have := (a1.add (tendsto_sqrt_div S.sig2)).add (tendsto_log_mul_div N hN)
        simp only [add_zero] at this
        refine this.congr' ?_
        filter_upwards with m; rw [add_div, add_div]
      have t3 : Tendsto (fun m : ℕ => S.sig2 / (m * δ ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop)
      have := (t1.add (t2.const_mul K0)).add (t3.const_mul (X N / (χ + δ)))
      simpa using this
    have hR : Tendsto (fun m : ℕ => ent P id / X N + K0 * (S.HT (exp (-(m * χ))) / m) -
        (log (m * N + 1) / (m * X N) +
          K0 * ((log 4 + sqrt (m * S.sig2) + log (m * N + 1)) / m) +
          X N / (χ + δ) * (S.sig2 / (m * δ ^ 2)))) atTop
        (𝓝 (ent P id / X N + K0 * S.Istar - 0)) :=
      (tendsto_const_nhds.add (hHT.const_mul K0)).sub herr
    rw [sub_zero] at hR
    refine le_of_tendsto_of_tendsto hR hDlim ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact info_lower_finite ha12 ha1 hN hP h1 hm hδ hδX
  -- let `δ → 0`
  have hgap : 0 < X N - χ := by linarith
  have hseq : Tendsto (fun j : ℕ => ent P id / X N +
      (1 / (χ + (X N - χ) / (j + 2)) - 1 / X N) * S.Istar) atTop
      (𝓝 (ent P id / X N + (1 / (χ + 0) - 1 / X N) * S.Istar)) := by
    have hd : Tendsto (fun j : ℕ => (X N - χ) / ((j:ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h0 : χ + 0 ≠ 0 := by rw [add_zero]; exact hχ.ne'
    have := ((((tendsto_const_nhds (x := χ)).add hd).inv₀ h0).sub
      (tendsto_const_nhds (x := (X N)⁻¹))).mul_const S.Istar
    have := (tendsto_const_nhds (x := ent P id / X N)).add this
    simp only [one_div]
    exact this
  rw [add_zero] at hseq
  refine le_of_tendsto' hseq fun j => hδb _ (by positivity) ?_
  have : (X N - χ) / ((j:ℝ) + 2) < X N - χ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- **Lemma 5, lower bound**: `F(P, I_*) ≤ dim_H G_a`, and `I_* ≤ Y`. -/
theorem lemma5_lower :
    (blockSys ha12 ha1 hN P hP h1).Istar ≤ (blockSys ha12 ha1 hN P hP h1).chi ∧
      Ffun N (ent P id) (blockSys ha12 ha1 hN P hP h1).chi
        (blockSys ha12 ha1 hN P hP h1).Istar ≤ hdim a := by
  set S := blockSys ha12 ha1 hN P hP h1
  have hIc := S.Istar_le_chi
  refine ⟨hIc, ?_⟩
  unfold Ffun
  rw [min_eq_left hIc]
  have hXN : 0 < X N := X_pos (by omega)
  by_cases hY : S.chi < X N
  · rw [max_eq_right (by rw [sub_nonneg]; exact one_div_le_one_div_of_le S.chi_pos hY.le)]
    exact info_lower ha12 ha1 hN hP h1 hY
  · push Not at hY
    rw [max_eq_left (by rw [sub_nonpos]; exact one_div_le_one_div_of_le hXN hY), zero_mul,
      add_zero]
    have hH : ent P id ≤ X N := by
      have := ent_le_log_card hP h1 (univ : Finset (Fin N → Digit)) (X := id) fun _ _ => mem_univ _
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
        log_pow] at this
      unfold X; exact this
    have := hdim_ge ha12 ha1
    rw [div_le_iff₀ hXN]; nlinarith

end
end Okamoto
