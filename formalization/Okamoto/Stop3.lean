import Okamoto.Stop2
/-!
# Theorem 10, upper certificate: the dimension bound from a stopping certificate

Splitting the types at `θ₀`, the affinity bound handles `θ ≤ θ₀` and the counting bound
handles `θ > θ₀`.  With `λ = -log g`,
`U₁ = 1 - θ₀ + (log(5/2) + (θ₀ log 3/λ - 1) log 2 / 2) / log 3` and
`U₂ = D_B(g) + 2(1-θ₀) log η / ((s+1) λ)`, one gets `dim_H G_g ≤ max(U₁, U₂)`.
-/
namespace Okamoto.Golden
noncomputable section
open Real Filter

/-- The bound from counting words. -/
def U1 (g θ0 : ℝ) : ℝ :=
  1 - θ0 + (log (5 / 2) + (θ0 * log 3 / (-log g) - 1) / 2 * log 2) / log 3

/-- The bound from the affinity. -/
def U2 (g η θ0 : ℝ) (s : ℕ) : ℝ := boxD g + 2 * (1 - θ0) * log η / ((s + 1) * (-log g))

section cases
variable {g : ℝ} (hg : 0 < g) (he : g ^ 2 + g = 1) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
  (hy : Y g n k < X n)
include hg he hn hk hy

lemma Y_golden : Y g n k = (n + 2 * k : ℕ) * (-log g) := by
  have par : Parameters g (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) := ⟨hg, he, rfl, rfl⟩
  rw [Y, height_golden par n k hk, log_pow]; ring

lemma theta_ge : -log g / log 3 ≤ theta g n k := by
  have par : Parameters g (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) := ⟨hg, he, rfl, rfl⟩
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hYn : (n:ℝ) * -log g ≤ Y g n k := Y_ge par.half par.lt_one hk
  rw [theta, div_le_div_iff₀ hl3 (X_pos hn), X]
  nlinarith

/-- The affinity case `θ ≤ θ₀`. -/
lemma aff_case {s : ℕ} {u : Fin 7 → ℝ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (C : StopCert (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) g s u η)
    {θ0 : ℝ} (hθ01 : θ0 ≤ 1) (hm : 1 - θ0 ≤ -log g / log 3) (hθ : theta g n k ≤ θ0) :
    log (pressure g n k) ≤ U2 g η θ0 s * Y g n k + (log 6 - 2 * (1 - θ0) * log η) := by
  have par : Parameters g (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) := ⟨hg, he, rfl, rfl⟩
  have hl : 0 < -log g := neg_pos.mpr (log_neg hg par.lt_one)
  have hlη : log η ≤ 0 := log_nonpos hη0.le hη1
  have hP := pressure_affinity hg he hη0 hη1 C hn hk hy
  set θ := theta g n k with hθdef
  set L := (n + 2 * k) / (s + 1)
  have hmin : 2 * (1 - θ0) ≤ 2 * min θ (1 - θ) := by
    have h1 : 1 - θ0 ≤ θ := hm.trans (theta_ge hg he hn hk hy)
    have h2 : 1 - θ0 ≤ 1 - θ := by linarith
    have := le_min h1 h2
    linarith
  have hL : ((n + 2 * k : ℕ) : ℝ) / (s + 1) - 1 ≤ (L : ℝ) := by
    have h2 : n + 2 * k < (s + 1) * (L + 1) := by
      have := Nat.lt_mul_div_succ (n + 2 * k) (Nat.succ_pos s)
      simpa [L, Nat.succ_eq_add_one] using this
    have h3 : ((n + 2 * k : ℕ) : ℝ) < (s + 1) * (L + 1) := by exact_mod_cast h2
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have h1 : 2 * min θ (1 - θ) * L * log η ≤ 2 * (1 - θ0) * L * log η := by
    have := mul_le_mul_of_nonneg_right hmin hL0
    exact mul_le_mul_of_nonpos_right this hlη
  have h2 : 2 * (1 - θ0) * L * log η ≤ 2 * (1 - θ0) * (((n + 2 * k : ℕ) : ℝ) / (s + 1) - 1) * log η := by
    have := mul_le_mul_of_nonneg_left hL (by linarith : (0:ℝ) ≤ 2 * (1 - θ0))
    exact mul_le_mul_of_nonpos_right this hlη
  have hU2 : U2 g η θ0 s * Y g n k = boxD g * Y g n k + 2 * (1 - θ0) * (((n + 2 * k : ℕ) : ℝ) / (s + 1)) * log η := by
    have hlg : log g ≠ 0 := (log_neg hg par.lt_one).ne
    rw [U2, Y_golden hg he hn hk hy]
    field_simp
    ring
  linarith

/-- The counting case `θ > θ₀`. -/
lemma count_case {θ0 : ℝ} (hsl : log 2 ≤ 2 * -log g) (hθ : θ0 < theta g n k) :
    log (pressure g n k) ≤ U1 g θ0 * Y g n k + log 2 := by
  have par : Parameters g (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) := ⟨hg, he, rfl, rfl⟩
  set lam := -log g with hlam
  have hl : 0 < lam := neg_pos.mpr (log_neg hg par.lt_one)
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hP := pressure_count hg he hn hk hy
  have hY := Y_pos par.half par.lt_one hn hk
  set θ := theta g n k with hθdef
  obtain ⟨hθ0', hθ1'⟩ := theta_bounds par.half par.lt_one hn hk hy
  have hθY : θ * X n = Y g n k := div_mul_cancel₀ _ (X_pos hn).ne'
  have hYeq := Y_golden hg he hn hk hy
  have hk2 : (k : ℝ) = ((θ * log 3 / lam - 1) / 2) * n := by
    have h1 : θ * (n * log 3) = (n + 2 * k) * lam := by
      have := hθY; rw [X, hYeq] at this; push_cast at this; linarith
    field_simp
    linarith
  set f2 := (log (5 / 2) + (θ * log 3 / lam - 1) / 2 * log 2) / log 3
  have hmain : θ * (k * log 2 + n * log (5 / 2)) = f2 * Y g n k := by
    rw [← hθY, X, hk2]; simp only [f2]; field_simp; ring
  have hf : 1 - θ + f2 ≤ U1 g θ0 := by
    rw [U1, ← hlam]
    have hs : -1 + log 2 / (2 * lam) ≤ 0 := by
      have : log 2 / (2 * lam) ≤ 1 := by rw [div_le_one (by positivity)]; exact hsl
      linarith
    have hslope : (-1 + log 2 / (2 * lam)) * (θ - θ0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs (by linarith)
    have e : (1 - θ + f2) -
        (1 - θ0 + (log (5 / 2) + (θ0 * log 3 / lam - 1) / 2 * log 2) / log 3) =
        (-1 + log 2 / (2 * lam)) * (θ - θ0) := by simp only [f2]; field_simp; ring
    linarith
  have hfY := mul_le_mul_of_nonneg_right hf hY.le
  have hlog2 : (1 - θ) * log 2 ≤ log 2 := by nlinarith
  have hexp : (1 - θ) * (log 2 + Y g n k) = (1 - θ) * log 2 + (1 - θ) * Y g n k := by ring
  have hexp2 : (1 - θ + f2) * Y g n k = (1 - θ) * Y g n k + f2 * Y g n k := by ring
  linarith

end cases

/-- **Theorem 10**, upper bound from a stopping certificate. -/
theorem hdim_le_cert {g : ℝ} (hg : 0 < g) (he : g ^ 2 + g = 1) {s : ℕ} {u : Fin 7 → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (C : StopCert (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) g s u η)
    {θ0 : ℝ} (hθ01 : θ0 ≤ 1) (hm : 1 - θ0 ≤ -log g / log 3) (hsl : log 2 ≤ 2 * -log g)
    (hU : 1 ≤ U1 g θ0) :
    hdim g ≤ max (U1 g θ0) (U2 g η θ0 s) := by
  have par : Parameters g (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) := ⟨hg, he, rfl, rfl⟩
  have hl : 0 < -log g := neg_pos.mpr (log_neg hg par.lt_one)
  have hlη : log η ≤ 0 := log_nonpos hη0.le hη1
  set M := max (U1 g θ0) (U2 g η θ0 s)
  set c := |log 6 - 2 * (1 - θ0) * log η| + log 2 with hc
  have hc0 : 0 ≤ c := add_nonneg (abs_nonneg _) (log_nonneg (by norm_num))
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hev : ∀ᶠ n in atTop, D g n ≤ M + δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (c / (δ * -log g))
    filter_upwards [eventually_gt_atTop N, eventually_gt_atTop 0] with n hn hn0
    rw [D_le_iff]
    refine ⟨by linarith [le_max_left (U1 g θ0) (U2 g η θ0 s)], fun k hk hy => ?_⟩
    have hY := Y_pos par.half par.lt_one hn0 hk
    have hYn : (n:ℝ) * -log g ≤ Y g n k := Y_ge par.half par.lt_one hk
    have hcY : c ≤ δ * Y g n k := by
      have h1 : c ≤ δ * -log g * n := by
        have h2 : c / (δ * -log g) < n := hN.trans (Nat.cast_lt.mpr hn)
        rw [div_lt_iff₀ (by positivity)] at h2
        linarith
      have h3 : δ * (n * -log g) ≤ δ * Y g n k := mul_le_mul_of_nonneg_left hYn hδ.le
      linarith
    rw [div_le_iff₀ hY]
    have hMY1 := mul_le_mul_of_nonneg_right (le_max_left (U1 g θ0) (U2 g η θ0 s)) hY.le
    have hMY2 := mul_le_mul_of_nonneg_right (le_max_right (U1 g θ0) (U2 g η θ0 s)) hY.le
    have habs := le_abs_self (log 6 - 2 * (1 - θ0) * log η)
    have habs0 := abs_nonneg (log 6 - 2 * (1 - θ0) * log η)
    rcases le_or_gt (theta g n k) θ0 with hθ | hθ
    · have := aff_case hg he hn0 hk hy hη0 hη1 C hθ01 hm hθ
      have : 0 ≤ log 2 := log_nonneg (by norm_num)
      linarith
    · have := count_case hg he hn0 hk hy hsl hθ
      linarith
  have hd := dimension_upper par.half par.lt_one hev
  rw [hdim]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith [le_max_left (U1 g θ0) (U2 g η θ0 s)]) hd

end
end Okamoto.Golden
