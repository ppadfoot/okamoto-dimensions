import Okamoto.Stop1
import Okamoto.Exception
import Okamoto.Error
/-!
# Theorem 10, upper certificate: the two pressure bounds

With a stopping certificate `C_i ≤ η` of cost `s`, the row affinity at type `(n,k)` is at most
`3 η^⌊(n+2k)/(s+1)⌋`.  Hölder interpolation between the affinity and the masses or lengths gives
`log Σ_j M_j^θ ≤ D_B Y + log 6 + 2 min(θ,1-θ) ⌊(n+2k)/(s+1)⌋ log η`.  Counting words,
`#W(n,k) ≤ 2^k (5/2)^n` and at most `2/R` rows give
`log Σ_j M_j^θ ≤ (1-θ)(log 2 + Y) + θ (k log 2 + n log(5/2))`.  Splitting at `θ₀` yields
`dim_H G_g ≤ max(U₁, U₂)`.
-/
namespace Okamoto.Golden
noncomputable section
open Real Filter

/-! ### Hölder for two exponents -/

lemma holder2 {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑ i ∈ S, x i ^ a * y i ^ b ≤ (∑ i ∈ S, x i) ^ a * (∑ i ∈ S, y i) ^ b := by
  set A := ∑ i ∈ S, x i
  set B := ∑ i ∈ S, y i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => hx i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hy i
  rcases ha.eq_or_lt with ha0 | ha0
  · have hb1 : b = 1 := by linarith
    subst hb1; rw [← ha0]; simp; exact le_rfl
  rcases hb.eq_or_lt with hb0 | hb0
  · have ha1 : a = 1 := by linarith
    subst ha1; rw [← hb0]; simp; exact le_rfl
  rcases hA.eq_or_lt with hA0 | hApos
  · have hx0 : ∀ i ∈ S, x i = 0 := fun i hi =>
      le_antisymm ((Finset.single_le_sum (fun j _ => hx j) hi).trans hA0.symm.le) (hx i)
    rw [Finset.sum_eq_zero fun i hi => by rw [hx0 i hi, zero_rpow ha0.ne', zero_mul]]
    exact mul_nonneg (rpow_nonneg hA _) (rpow_nonneg hB _)
  rcases hB.eq_or_lt with hB0 | hBpos
  · have hy0 : ∀ i ∈ S, y i = 0 := fun i hi =>
      le_antisymm ((Finset.single_le_sum (fun j _ => hy j) hi).trans hB0.symm.le) (hy i)
    rw [Finset.sum_eq_zero fun i hi => by rw [hy0 i hi, zero_rpow hb0.ne', mul_zero]]
    exact mul_nonneg (rpow_nonneg hA _) (rpow_nonneg hB _)
  have key : ∀ i ∈ S, x i ^ a * y i ^ b ≤ A ^ a * B ^ b * (a * (x i / A) + b * (y i / B)) := by
    intro i _
    have h := geom_mean_le_arith_mean2_weighted ha hb (div_nonneg (hx i) hA) (div_nonneg (hy i) hB) hab
    rw [div_rpow (hx i) hA, div_rpow (hy i) hB] at h
    have hAa : 0 < A ^ a := rpow_pos_of_pos hApos a
    have hBb : 0 < B ^ b := rpow_pos_of_pos hBpos b
    calc x i ^ a * y i ^ b = A ^ a * B ^ b * (x i ^ a / A ^ a * (y i ^ b / B ^ b)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  calc ∑ i ∈ S, x i ^ a * y i ^ b ≤ ∑ i ∈ S, A ^ a * B ^ b * (a * (x i / A) + b * (y i / B)) :=
        Finset.sum_le_sum key
    _ = A ^ a * B ^ b * (a * (A / A) + b * (B / B)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div]
    _ = A ^ a * B ^ b := by rw [div_self hApos.ne', div_self hBpos.ne', mul_one, mul_one, hab,
          mul_one]

/-! ### The row affinity after stopping generations -/

section rows
variable {F : ℝ → ℝ} {g p q : ℝ} (h : Parameters g p q) (f : FixedLaw g p q F)
include h f

theorem row_affinity_stop {s : ℕ} {u : Fin 7 → ℝ} {η : ℝ} (hη : 0 ≤ η) (C : StopCert p q g s u η)
    (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ rows g n k, √((M g n k j : ℝ) * height g n k / (4 * g - 1) ^ n) *
      √(height g n k)) ≤ 3 * η ^ ((n + 2 * k) / (s + 1)) := by
  set L := (n + 2 * k) / (s + 1)
  have hr := height_pos h.half n k
  have hl : height g n k ≤ width g [] * g ^ ((s + 1) * L) := by
    rw [height_golden h n k hk]
    simp only [width, point, sub_zero, one_mul]
    exact pow_le_pow_of_le_one h.pos.le h.hi (Nat.mul_div_le (n + 2 * k) (s + 1))
  have hg := grid_nested h hr f.mono (rows g n k) s L [] hl
  have hclip : clipAt g F [] = F := by
    simp only [clipAt, point]; exact clip_unit f.toCumulative
  rw [hclip] at hg
  have htot : totN (affinity (heightMass g F) (width g)) s L [] ≤ η ^ L := by
    rw [height_eq h f, width_eq]
    have := totN_le hη (fun w => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (stop_step h.pp.le h.qp h.mid h.pos hη C) L []
    have h1 : √(mass p q []) * √(len g []) = 1 := by simp [mass, act, column, len]
    rw [h1, mul_one] at this; exact this
  calc (∑ j ∈ rows g n k, √((M g n k j : ℝ) * height g n k / (4 * g - 1) ^ n) * √(height g n k))
      ≤ affinitySum (rows g n k) (height g n k) F := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
        apply sqrt_le_sqrt
        rw [div_le_iff₀ (pow_pos h.Zpos _), mul_comm (inc F (height g n k) i)]
        exact row_mass h f n k i
    _ ≤ 3 * totN (affinity (heightMass g F) (width g)) s L [] := hg
    _ ≤ 3 * η ^ L := by linarith

end rows

theorem golden_row_affinity_stop {g : ℝ} (hg : 0 < g) (he : g ^ 2 + g = 1) {s : ℕ}
    {u : Fin 7 → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (C : StopCert (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) g s u η) (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ rows g n k, √((M g n k j : ℝ) * height g n k / (4 * g - 1) ^ n) *
      √(height g n k)) ≤ 3 * η ^ ((n + 2 * k) / (s + 1)) := by
  have par : Parameters g (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) := ⟨hg, he, rfl, rfl⟩
  obtain ⟨G, fG⟩ := exists_symmetric par
  exact row_affinity_stop par fG hη C n k hk

/-! ### The affinity pressure bound -/

section press
variable {g : ℝ} {n k : ℕ}

lemma rpow_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) (c : ℝ) : (√x) ^ (2 * c) = x ^ c := by
  rw [sqrt_eq_rpow, ← rpow_mul hx]; ring_nf

/-- **The affinity bound for the pressure.** -/
theorem pressure_affinity (hg : 0 < g) (he : g ^ 2 + g = 1) {s : ℕ} {u : Fin 7 → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (C : StopCert (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) g s u η)
    (hn : 0 < n) (hk : k ≤ n) (hy : Y g n k < X n) :
    log (pressure g n k) ≤ boxD g * Y g n k + log 6 +
      2 * min (theta g n k) (1 - theta g n k) * ((n + 2 * k) / (s + 1) : ℕ) * log η := by
  have par : Parameters g (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) := ⟨hg, he, rfl, rfl⟩
  set θ := theta g n k
  set R := height g n k
  set K := (4 * g - 1) ^ n
  set L := (n + 2 * k) / (s + 1)
  obtain ⟨hθ0, hθ1⟩ := theta_bounds par.half par.lt_one hn hk hy
  have hR := height_pos par.half n k
  have hK : 0 < K := pow_pos par.Zpos n
  have hP := pressure_pos g hk
  set uw : ℕ → ℝ := fun j => rowWeight g n k K j
  have hu : ∀ j ∈ rows g n k, 0 < uw j := fun j hj => by
    have := M_pos hj; simp only [uw, rowWeight]; positivity
  have hu0 : ∀ j, 0 ≤ uw j := fun j => by
    simp only [uw, rowWeight]; have := hR.le; have := hK.le; positivity
  have hmass : ∑ j ∈ rows g n k, uw j ≤ 1 := mass_bound par.half n k
  set A := ∑ j ∈ rows g n k, √(uw j) * √R
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => by positivity
  have hAle : A ≤ 3 * η ^ L := golden_row_affinity_stop hg he hη0.le C n k hk
  set e := 2 * min θ (1 - θ)
  have he0 : 0 < e := by simp only [e]; have := lt_min hθ0 (sub_pos.mpr hθ1); linarith
  have he1 : e ≤ 1 := by
    simp only [e]
    rcases le_total θ (1 - θ) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]; linarith
  have hnorm := normalized par.half hK n k
  -- the interpolation
  have hint : ∑ j ∈ rows g n k, mix θ (uw j) R ≤ 2 * A ^ e := by
    rcases le_total (1 / 2) θ with hθ | hθ
    · have he' : e = 2 * (1 - θ) := by
        simp only [e]; rw [min_eq_right (by linarith)]
      have hterm : ∀ j ∈ rows g n k, mix θ (uw j) R = (√(uw j) * √R) ^ (2 * (1 - θ)) *
          (uw j) ^ (2 * θ - 1) := by
        intro j hj
        have hj0 := hu j hj
        symm
        rw [mul_rpow (sqrt_nonneg _) (sqrt_nonneg _), rpow_two_mul_sqrt hj0.le,
          rpow_two_mul_sqrt hR.le, mul_right_comm, ← rpow_add hj0, mix]
        congr 2; ring
      rw [Finset.sum_congr rfl hterm]
      have hh := holder2 (rows g n k) (fun j => √(uw j) * √R) uw
        (fun j => by positivity) hu0 (show 0 ≤ 2 * (1 - θ) by linarith)
        (show 0 ≤ 2 * θ - 1 by linarith) (by ring)
      have hsum1 : (∑ j ∈ rows g n k, uw j) ^ (2 * θ - 1) ≤ 1 :=
        rpow_le_one (Finset.sum_nonneg fun j _ => hu0 j) hmass (by linarith)
      calc _ ≤ A ^ (2 * (1 - θ)) * (∑ j ∈ rows g n k, uw j) ^ (2 * θ - 1) := hh
        _ ≤ A ^ (2 * (1 - θ)) * 1 := mul_le_mul_of_nonneg_left hsum1 (rpow_nonneg hA0 _)
        _ ≤ 2 * A ^ e := by rw [he', mul_one]; linarith [rpow_nonneg hA0 (2 * (1 - θ))]
    · have he' : e = 2 * θ := by
        simp only [e]; rw [min_eq_left (by linarith)]
      have hterm : ∀ j ∈ rows g n k, mix θ (uw j) R = (√(uw j) * √R) ^ (2 * θ) *
          R ^ (1 - 2 * θ) := by
        intro j hj
        have hj0 := hu j hj
        symm
        rw [mul_rpow (sqrt_nonneg _) (sqrt_nonneg _), rpow_two_mul_sqrt hj0.le,
          rpow_two_mul_sqrt hR.le, mul_assoc, ← rpow_add hR, mix]
        congr 2; ring
      rw [Finset.sum_congr rfl hterm]
      have hh := holder2 (rows g n k) (fun j => √(uw j) * √R) (fun _ => R)
        (fun j => by positivity) (fun _ => hR.le) (show 0 ≤ 2 * θ by linarith)
        (show 0 ≤ 1 - 2 * θ by linarith) (by ring)
      have hsR : (∑ _j ∈ rows g n k, R) ^ (1 - 2 * θ) ≤ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc := rows_card par.half par.lt_one hk
        calc ((rows g n k).card * R) ^ (1 - 2 * θ) ≤ 2 ^ (1 - 2 * θ) :=
              rpow_le_rpow (by positivity) hc (by linarith)
          _ ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := rpow_one 2
      calc _ ≤ A ^ (2 * θ) * (∑ _j ∈ rows g n k, R) ^ (1 - 2 * θ) := hh
        _ ≤ A ^ (2 * θ) * 2 := mul_le_mul_of_nonneg_left hsR (rpow_nonneg hA0 _)
        _ = 2 * A ^ e := by rw [he']; ring
  have hAe : A ^ e ≤ 3 * η ^ ((L : ℝ) * e) := by
    calc A ^ e ≤ (3 * η ^ L) ^ e := rpow_le_rpow hA0 hAle he0.le
      _ = 3 ^ e * η ^ ((L : ℝ) * e) := by
          rw [mul_rpow (by norm_num) (pow_nonneg hη0.le _), ← rpow_natCast, ← rpow_mul hη0.le]
      _ ≤ 3 * η ^ ((L : ℝ) * e) := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hη0.le _)
          calc (3:ℝ) ^ e ≤ 3 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 3 := rpow_one 3
  have hfin : pressure g n k * R / K ^ θ ≤ 6 * η ^ ((L : ℝ) * e) := by
    rw [← hnorm]; linarith
  have hlog := log_le_log (by positivity) hfin
  rw [log_normalized par.half hK hk, log_mul (by norm_num) (rpow_pos_of_pos hη0 _).ne',
    log_rpow hη0] at hlog
  have hid := pressure_identity g hn k
  have : θ * log K = θ * log ((4 * g - 1) ^ n) := rfl
  simp only [e] at hlog
  nlinarith [hid]

/-- The number of words with `k` middle letters. -/
lemma card_W_le (n k : ℕ) : ((W n k).card : ℝ) ≤ 2 ^ k * (5 / 2) ^ n := by
  induction n generalizing k with
  | zero =>
    have : (W 0 k).card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp [words])
    calc ((W 0 k).card : ℝ) ≤ 1 := by exact_mod_cast this
      _ ≤ 2 ^ k * (5 / 2) ^ 0 := by rw [pow_zero, mul_one]; exact one_le_pow₀ (by norm_num)
  | succ n ih =>
    have hc : ∀ m j, ((W m j).card : ℝ) = ∑ w ∈ words m, if mid w = j then 1 else 0 := by
      intro m j; rw [W, Finset.card_filter]; push_cast; rfl
    rw [hc, sum_words]
    simp only [mid, show ((0:Digit) = 1) = False by decide, show ((2:Digit) = 1) = False by decide,
      if_false, if_true]
    rcases k with _ | k
    · have h1 : ∀ w ∈ words n, (if mid w + 1 = 0 then (1:ℝ) else 0) = 0 := fun w _ => by simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const_zero, ← hc]
      have := ih 0
      have e : (2:ℝ) ^ 0 * (5 / 2) ^ (n + 1) = 5 / 2 * (2 ^ 0 * (5 / 2) ^ n) := by ring
      rw [e]; nlinarith [pow_pos (show (0:ℝ) < 5/2 by norm_num) n]
    · have h1 : ∀ w ∈ words n, (if mid w + 1 = k + 1 then (1:ℝ) else 0) =
          if mid w = k then 1 else 0 := fun w _ => by simp
      rw [Finset.sum_congr rfl h1, ← hc, ← hc]
      have h2 := ih (k + 1)
      have h3 := ih k
      have e1 : (2:ℝ) ^ (k + 1) * (5 / 2) ^ n = 2 * (2 ^ k * (5 / 2) ^ n) := by ring
      have e2 : (2:ℝ) ^ (k + 1) * (5 / 2) ^ (n + 1) = 5 * (2 ^ k * (5 / 2) ^ n) := by ring
      rw [e2]; rw [e1] at h2; linarith

/-- **The counting bound for the pressure.** -/
theorem pressure_count (hg : 0 < g) (he : g ^ 2 + g = 1) (hn : 0 < n) (hk : k ≤ n)
    (hy : Y g n k < X n) :
    log (pressure g n k) ≤ (1 - theta g n k) * (log 2 + Y g n k) +
      theta g n k * (k * log 2 + n * log (5 / 2)) := by
  have par : Parameters g (g / (4 * g - 1)) (1 - 2 * (g / (4 * g - 1))) := ⟨hg, he, rfl, rfl⟩
  set θ := theta g n k
  obtain ⟨hθ0, hθ1⟩ := theta_bounds par.half par.lt_one hn hk hy
  have hR := height_pos par.half n k
  have hP := pressure_pos g hk
  have hh := holder2 (rows g n k) (fun j => (M g n k j : ℝ)) (fun _ => 1)
    (fun j => Nat.cast_nonneg _) (fun _ => zero_le_one) hθ0.le (sub_nonneg.mpr hθ1.le) (by ring)
  simp only [one_rpow, mul_one, Finset.sum_const, nsmul_eq_mul] at hh
  have hsum : (∑ j ∈ rows g n k, (M g n k j : ℝ)) = (W n k).card := by
    rw [← Nat.cast_sum, M_sum]
  rw [hsum] at hh
  have hW := card_W_le n k
  have hWpos : (0:ℝ) < (W n k).card := by
    exact_mod_cast Finset.card_pos.mpr (W_nonempty hk)
  have hrows : ((rows g n k).card : ℝ) ≤ 2 / height g n k := by
    rw [le_div_iff₀ hR]; exact rows_card par.half par.lt_one hk
  have hrpos : (0:ℝ) < (rows g n k).card := by
    exact_mod_cast Finset.card_pos.mpr ((W_nonempty hk).image _)
  have hpr : pressure g n k ≤ (2 ^ k * (5 / 2) ^ n) ^ θ * (2 / height g n k) ^ (1 - θ) := by
    calc pressure g n k = ∑ j ∈ rows g n k, (M g n k j : ℝ) ^ θ := rfl
      _ ≤ ((W n k).card : ℝ) ^ θ * ((rows g n k).card : ℝ) ^ (1 - θ) := hh
      _ ≤ _ := mul_le_mul (rpow_le_rpow hWpos.le hW hθ0.le)
          (rpow_le_rpow hrpos.le hrows (by linarith)) (rpow_nonneg hrpos.le _)
          (rpow_nonneg (by positivity) _)
  have hl := log_le_log hP hpr
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity), log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_div (by norm_num) hR.ne'] at hl
  have hY : Y g n k = -log (height g n k) := rfl
  rw [hY]; linarith

end press

end
end Okamoto.Golden
