import Okamoto.Deficit
import Mathlib.Logic.Equiv.Bool

/-! # A pair increases information in a fixed range of scales (Section 3, (3.6))

Coarse information of a bit is small (`D_t(U,v) ≤ (v/t) log 2`, by revealing `U`),
fine information is almost that at the natural scale, and so a bit of size
`v ∈ [s/16k, s]` raises `𝓖_{s/M, Ms}` by almost `D_v(U,v)`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter Topology

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {U : Ω → ℝ}

/-- Revealing `ω`: a bit carries at most `log 2` times the probability that it
changes the label. -/
theorem minfo_bit_le_cut (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (L : Ω × Bool → ℤ) :
    minfo (prodW P half) (fun q => q.2) L ≤
      log 2 * ∑ ω, P ω * (if L (ω, true) = L (ω, false) then 0 else 1) := by
  classical
  set P' := prodW P half
  have hP' := prodW_half_nonneg hP
  have h1' := prodW_half_sum h1
  have step1 := minfo_comp_le (X := fun q : Ω × Bool => q.2) (Y := pr L (fun q => q.1)) hP' h1'
    Prod.fst
  have eL : (Prod.fst ∘ pr L fun q : Ω × Bool => q.1) = L := rfl
  rw [eL] at step1
  refine step1.trans ?_
  unfold minfo
  have e1 : ent P' (pr (fun q : Ω × Bool => q.2) (pr L fun q => q.1)) = ent P' id :=
    ent_congr fun q q' => by
      simp only [pr, Prod.mk.injEq, id]
      constructor
      · rintro ⟨h2, -, h3⟩; exact Prod.ext h3 h2
      · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  have e2 : ent P' id = ent P id + ent half id := by
    rw [← ent_prodW_pair hP half_nonneg h1 half_sum]
    exact ent_congr fun q q' => by simp [Prod.ext_iff]
  have e3 : ent P' (fun q => q.2) = ent half id := ent_prodW_snd h1 id
  have e4 : ent P' (fun q => q.1) = ent P id := ent_prodW_fst half_sum id
  set K : Ω → ℕ := fun ω => if L (ω, true) = L (ω, false) then 1 else 2
  set Sx : Ω → Finset ℤ := fun ω => {L (ω, false), L (ω, true)}
  have h3 := ent_pr_le_add_sum_log (X := L) (Y := fun q : Ω × Bool => q.1) hP' h1' K
    (fun ω => by simp only [K]; split_ifs <;> norm_num) Sx
    (fun ω => by
      simp only [Sx, K]
      split_ifs with he
      · rw [he]; simp
      · exact Finset.card_le_two)
    (fun q _ => by
      rcases q with ⟨ω, c⟩
      cases c <;> simp [Sx])
  have hsum : ∑ q, P' q * log (K q.1) =
      log 2 * ∑ ω, P ω * (if L (ω, true) = L (ω, false) then 0 else 1) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [P', prodW, half, Fintype.sum_bool, K]
    split_ifs <;> simp <;> ring
  rw [e1, e2, e3]
  rw [e4] at h3
  linarith

lemma cutInd_eq (t v : ℝ) (ht : 0 < t) (hv : 0 ≤ v) (hvt : v ≤ t) (α b : ℝ) :
    (if ⌊(α + v + b) / t⌋ = ⌊(α + b) / t⌋ then (0:ℝ) else 1) =
      (⌊(α + v + b) / t⌋ : ℝ) - ⌊(α + b) / t⌋ := by
  rcases floor_diff_mem ht hv hvt (α + b) with h | h
  · rw [show α + v + b = α + b + v by ring, h]; simp
  · rw [show α + v + b = α + b + v by ring, h, if_neg (by omega)]; push_cast; ring

lemma intervalIntegrable_cutInd {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hvt : v ≤ t) (α c d : ℝ) :
    IntervalIntegrable (fun b => if ⌊(α + v + b) / t⌋ = ⌊(α + b) / t⌋ then (0:ℝ) else 1)
      volume c d := by
  rw [show (fun b => if ⌊(α + v + b) / t⌋ = ⌊(α + b) / t⌋ then (0:ℝ) else 1) =
    fun b => (⌊(α + v + b) / t⌋ : ℝ) - ⌊(α + b) / t⌋ from funext (cutInd_eq t v ht hv hvt α)]
  exact (floor_mono_add ht _).intervalIntegrable.sub (floor_mono_add ht _).intervalIntegrable

/-- Coarse information of a bit: `D_t(U,v) ≤ (v/t) log 2` for `0 ≤ v ≤ t`. -/
theorem bitD_coarse_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {t v : ℝ} (ht : 0 < t)
    (hv : 0 ≤ v) (hvt : v ≤ t) : bitD P U t v ≤ v / t * log 2 := by
  rw [bitD_eq_Jinfo hP h1 ht]
  unfold Jinfo
  have hpt : ∀ b, minfo (prodW P half) (fun q => q.2) (lab (addBit U v) t b) ≤
      log 2 * ∑ ω, P ω * (if ⌊(U ω + v + b) / t⌋ = ⌊(U ω + b) / t⌋ then 0 else 1) := by
    intro b
    refine (minfo_bit_le_cut hP h1 _).trans_eq ?_
    simp [lab, addBit]
  have hI : ∀ ω, IntervalIntegrable
      (fun b => P ω * (if ⌊(U ω + v + b) / t⌋ = ⌊(U ω + b) / t⌋ then (0:ℝ) else 1)) volume 0 t :=
    fun ω => (intervalIntegrable_cutInd ht hv hvt (U ω) 0 t).const_mul (P ω)
  have hint : IntervalIntegrable (fun b => log 2 * ∑ ω, P ω *
      (if ⌊(U ω + v + b) / t⌋ = ⌊(U ω + b) / t⌋ then (0:ℝ) else 1)) volume 0 t := by
    refine IntervalIntegrable.const_mul ?_ _
    have := IntervalIntegrable.sum (Finset.univ : Finset Ω) fun ω _ => hI ω
    have h2 : (fun b => ∑ ω, P ω *
        (if ⌊(U ω + v + b) / t⌋ = ⌊(U ω + b) / t⌋ then (0:ℝ) else 1)) =
        ∑ ω, (fun b => P ω * (if ⌊(U ω + v + b) / t⌋ = ⌊(U ω + b) / t⌋ then (0:ℝ) else 1)) := by
      funext b; simp only [Finset.sum_apply]
    rw [h2]; exact this
  have hmono := intervalIntegral.integral_mono_on ht.le
    ((intervalIntegrable_minfo_lab (C := fun q : Ω × Bool => q.2) (U := addBit U v)
      (prodW_half_nonneg hP) (prodW_half_sum h1) t 0 t)) hint fun b _ => hpt b
  have hval : ∫ b in (0:ℝ)..t, log 2 * ∑ ω, P ω *
      (if ⌊(U ω + v + b) / t⌋ = ⌊(U ω + b) / t⌋ then (0:ℝ) else 1) = log 2 * v := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun ω _ => hI ω]
    simp only [intervalIntegral.integral_const_mul]
    have : ∀ ω, ∫ b in (0:ℝ)..t,
        (if ⌊(U ω + v + b) / t⌋ = ⌊(U ω + b) / t⌋ then (0:ℝ) else 1) = v :=
      fun ω => integral_cut ht hv hvt (U ω)
    simp only [this, ← sum_mul, h1, one_mul]
  rw [hval] at hmono
  rw [div_le_iff₀ ht]
  calc (∫ b in (0:ℝ)..t, minfo (prodW P half) (fun q => q.2) (lab (addBit U v) t b))
      ≤ log 2 * v := hmono
    _ = v / t * log 2 * t := by field_simp

/-- Fine information of a bit, by nested meshes. -/
theorem bitD_fine_ge (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s v : ℝ} (hs : 0 < s)
    (hsv : s ≤ v) : bitD P U v v ≤ bitD P U s v + s / v * log 2 := by
  rw [bitD_eq_Jinfo hP h1 hs, bitD_eq_Jinfo hP h1 (hs.trans_le hsv)]
  exact Jinfo_le_of_le (prodW_half_nonneg hP) (prodW_half_sum h1) hs hsv

/-- Translation invariance of the bit information. -/
lemma bitD_add_const {s : ℝ} (hs : 0 < s) (c w : ℝ) :
    bitD P (fun ω => U ω + c) s w = bitD P U s w := by
  unfold bitD
  have : addBit (fun ω => U ω + c) w = fun q => addBit U w q + c := by
    funext q; simp only [addBit]; ring
  rw [this, avgEnt_add_const hs, avgEnt_add_const hs]

/-- A negative bit is a positive bit after flipping it and translating. -/
lemma bitD_neg {s : ℝ} (hs : 0 < s) (v : ℝ) : bitD P U s (-v) = bitD P U s v := by
  unfold bitD
  congr 1
  set e : Ω × Bool ≃ Ω × Bool := (Equiv.refl Ω).prodCongr Equiv.boolNot
  have hw : prodW P half ∘ e = prodW P half := by funext q; simp [e, prodW, half]
  have hx : addBit U (-v) ∘ e = fun q => addBit U v q + (-v) := by
    funext q; rcases q with ⟨ω, c⟩
    cases c <;> simp [e, addBit, Equiv.boolNot] <;> ring
  rw [← avgEnt_equiv e (prodW P half) (addBit U (-v)) s, hw, hx, avgEnt_add_const hs]

lemma bitD_abs {s : ℝ} (hs : 0 < s) (v : ℝ) : bitD P U s |v| = bitD P U s v := by
  rcases abs_choice v with h | h <;> rw [h]
  exact bitD_neg hs v

/-- `𝓖_{s/M,Ms}` of a finite variable. -/
def Gm (P : Ω → ℝ) (U : Ω → ℝ) (M : ℕ) (s : ℝ) : ℝ := avgEnt P U (s / M) - avgEnt P U (M * s)

lemma Gm_bit_sub (M : ℕ) (s v : ℝ) :
    Gm (prodW P half) (addBit U v) M s - Gm P U M s = bitD P U (s / M) v - bitD P U (M * s) v := by
  unfold Gm bitD; ring

/-- **(3.6)** at finite depth: a bit of size `|v| ∈ [s/16k, s]` raises `𝓖_{s/M,Ms}`
by at least `D_{|v|}(U,|v|) - (16k+1) log 2 / M`. -/
theorem gain_finite (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s v : ℝ} {k M : ℕ} (hs : 0 < s)
    (hk : 1 ≤ k) (hM : 16 * k < M) (hv1 : s / (16 * k) ≤ |v|) (hv2 : |v| ≤ s) :
    bitD P U |v| |v| - (16 * k + 1) * log 2 / M ≤
      Gm (prodW P half) (addBit U v) M s - Gm P U M s := by
  rw [Gm_bit_sub]
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hM' : (16 * k : ℝ) < M := by exact_mod_cast hM
  have hM0 : (0:ℝ) < M := by linarith
  have hva : 0 < |v| := lt_of_lt_of_le (by positivity) hv1
  have hsM : s / M ≤ |v| := by
    refine le_trans ?_ hv1
    exact div_le_div_of_nonneg_left hs.le (by positivity) hM'.le
  have f1 := bitD_fine_ge (U := U) hP h1 (by positivity : 0 < s / M) hsM
  rw [bitD_abs (by positivity : 0 < s / M)] at f1
  have f2 := bitD_coarse_le (U := U) hP h1 (by positivity : 0 < M * s) hva.le
    (hv2.trans (le_mul_of_one_le_left hs.le (by linarith)))
  rw [bitD_abs (by positivity : 0 < M * s)] at f2
  have l2 := log_pos one_lt_two
  have b1 : s / M / |v| ≤ 16 * k / M := by
    rw [div_div, div_le_div_iff₀ (by positivity) hM0]
    rw [div_le_iff₀ (by positivity)] at hv1
    nlinarith
  have b2 : |v| / (M * s) ≤ 1 / M := by
    rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith
  have : (16 * k + 1) * log 2 / M = 16 * k / M * log 2 + 1 / M * log 2 := by ring
  rw [this]
  nlinarith

end
end Okamoto.Info
