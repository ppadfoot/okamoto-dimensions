import Okamoto.PairChain

/-! # Tools for the telescoping sum (Section 3)

Scaling of bit information and of `G`, concavity of `𝓗_s` in the law, the fixed
grid against shifted grids, the deficit at finite depth, a Chebyshev bound for
sums of independent letters, and the cancellation in a sum of differences of a
bounded sequence. -/

namespace Okamoto.Info
noncomputable section
open Real Finset Filter Topology

section general
variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {U : Ω → ℝ}

lemma avgEnt_mul {s R : ℝ} (hs : 0 < s) (hR : R ≠ 0) :
    avgEnt P (fun ω => R * U ω) s = avgEnt P U (s / |R|) := by
  have := avgEnt_affine (P := P) (U := U) (c := 0) hs hR
  simpa using this

lemma bitD_mul {s R : ℝ} (hs : 0 < s) (hR : R ≠ 0) (v : ℝ) :
    bitD P (fun ω => R * U ω) s v = bitD P U (s / |R|) (v / R) := by
  unfold bitD
  have e : addBit (fun ω => R * U ω) v = fun q => R * addBit U (v / R) q := by
    funext q; simp only [addBit]; field_simp
  rw [e, avgEnt_mul hs hR, avgEnt_mul hs hR]

lemma Gm_mul {M : ℕ} (hM : 1 ≤ M) {s R : ℝ} (hs : 0 < s) (hR : R ≠ 0) :
    Gm P (fun ω => R * U ω) M s = Gm P U M (s / |R|) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  unfold Gm
  rw [avgEnt_mul (by positivity) hR, avgEnt_mul (by positivity) hR]
  congr 2 <;> ring

/-- Bit information of a rescaled variable at its natural scale. -/
lemma bitD_mul_self {R : ℝ} (hR : R ≠ 0) {v : ℝ} (hv : v ≠ 0) :
    bitD P (fun ω => R * U ω) |v| |v| = bitD P U (|v| / |R|) (|v| / |R|) := by
  have hR' : 0 < |R| := abs_pos.mpr hR
  rw [bitD_mul (abs_pos.mpr hv) hR, ← bitD_abs (by positivity), abs_div, abs_abs]

end general

section mix
variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- Concavity of `𝓗_s` in the law, for a mixture indexed by the second coordinate. -/
theorem avgEnt_mix_concave {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) (hQ1 : ∑ ω, Q ω = 1) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (Y : I → Ω → ℝ) {s : ℝ} (hs : 0 < s) :
    ∑ i, w i * avgEnt Q (Y i) s ≤ avgEnt (prodW Q w) (fun q => Y q.2 q.1) s := by
  classical
  have hP : ∀ q, 0 ≤ prodW Q w q := prodW_nonneg hQ hw
  have hP1 : ∑ q, prodW Q w q = 1 := by rw [sum_prodW, hQ1, hw1, one_mul]
  have h := avgEnt_eq_mix (C := fun q : Ω × I => q.2) hP hP1 (fun q => Y q.2 q.1) hs
  have hJ := Jinfo_nonneg (C := fun q : Ω × I => q.2) (U := fun q => Y q.2 q.1) hP hP1 hs
  have hne : Nonempty Ω := nonempty_of_sum hQ1
  have himg : univ.image (fun q : Ω × I => q.2) = univ := by
    ext i; simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨(Classical.arbitrary Ω, i), rfl⟩
  rw [himg] at h
  rw [h]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right hJ)
  refine sum_congr rfl fun i _ => ?_
  have hm : mass (prodW Q w) (fun q : Ω × I => q.2) i = w i := by
    have := mass_prodW_snd (P₁ := Q) (P₂ := w) hQ1 id i
    simp only [id] at this
    rw [this, mass, sum_filter]; simp
  rw [hm]
  rcases (hw i).lt_or_eq with hwi | hwi
  · congr 1
    refine avgEnt_eq_of_law (fun x => ?_) s
    rw [mass_eq_sum_ind, mass_eq_sum_ind, Fintype.sum_prod_type, sum_comm]
    rw [sum_eq_single i]
    · refine sum_congr rfl fun ω _ => ?_
      simp only [condP, hm, prodW, if_true]
      rw [mul_div_cancel_right₀ _ hwi.ne']
    · intro j _ hj; refine sum_eq_zero fun ω _ => ?_; simp [condP, hj]
    · simp
  · rw [← hwi]; simp

/-- Adding an independent variable never lowers `𝓗_s`. -/
theorem avgEnt_conv_ge {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) (hQ1 : ∑ ω, Q ω = 1) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (X : Ω → ℝ) (V : I → ℝ) {s : ℝ} (hs : 0 < s) :
    avgEnt Q X s ≤ avgEnt (prodW Q w) (fun q => X q.1 + V q.2) s := by
  have h := avgEnt_mix_concave hQ hQ1 hw hw1 (fun i ω => X ω + V i) hs
  simp only [avgEnt_add_const (P := Q) (U := X) hs, ← sum_mul, hw1, one_mul] at h
  exact h

end mix

section floor
variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {X : Ω → ℝ}

/-- The fixed grid against shifted grids: `H(⌊X/ρ⌋) ≤ 𝓗_ρ(X) + log 2`. -/
theorem ent_floor_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ent P (fun ω => ⌊X ω / ρ⌋) ≤ avgEnt P X ρ + log 2 := by
  classical
  have hpt : ∀ b, ent P (fun ω => ⌊X ω / ρ⌋) - log 2 ≤ gridEnt P X ρ b := by
    intro b
    set n := ⌊b / ρ⌋
    set b' := b - n * ρ
    have hb0 : 0 ≤ b' := by
      have := Int.floor_le (b / ρ); rw [le_div_iff₀ hρ] at this; simp only [b']; linarith
    have hb1 : b' ≤ ρ := by
      have := Int.lt_floor_add_one (b / ρ); rw [div_lt_iff₀ hρ] at this
      simp only [b']; linarith
    have hmem : ∀ ω, ⌊X ω / ρ⌋ = ⌊(X ω + b) / ρ⌋ - n ∨ ⌊X ω / ρ⌋ = ⌊(X ω + b) / ρ⌋ - n - 1 := by
      intro ω
      have e : (X ω + b) / ρ = (X ω + b') / ρ + n := by simp only [b']; field_simp; ring
      rw [e, Int.floor_add_intCast]
      rcases floor_diff_mem hρ hb0 hb1 (X ω) with h | h <;> rw [h] <;> omega
    have h := ent_pr_le_add_sum_log (X := fun ω => ⌊X ω / ρ⌋) (Y := fun ω => ⌊(X ω + b) / ρ⌋)
      hP h1 (fun _ => 2) (fun _ => by norm_num) (fun y => {y - n, y - n - 1})
      (fun y => Finset.card_le_two) (fun ω _ => by
        rcases hmem ω with h | h <;> simp [h])
    have hle := ent_le_pr (X := fun ω => ⌊X ω / ρ⌋) (Y := fun ω => ⌊(X ω + b) / ρ⌋) hP
    simp only [Nat.cast_ofNat, ← sum_mul, h1, one_mul] at h
    unfold gridEnt
    linarith
  have hint := intervalIntegrable_gridEnt (P := P) (U := X) hP h1 ρ 0 ρ
  have := le_intervalAvg hρ hint hpt
  unfold avgEnt; linarith

end floor

/-- Chebyshev's bound for a sum of independent letters. -/
theorem iid_chebyshev {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (lam : ι → ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ v : Fin j → ι, iidP p j v * (if x ≤ ∑ t, lam (v t) - j * ∑ i, p i * lam i then 1 else 0) ≤
      j * (∑ i, p i * (lam i - ∑ i', p i' * lam i') ^ 2) / x ^ 2 := by
  classical
  set μ := ∑ i, p i * lam i
  set g : ι → ℝ := fun i => lam i - μ
  have hg0 : ∑ i, p i * g i = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, μ, sub_self]
  have hsum : ∀ v : Fin j → ι, ∑ t, lam (v t) - j * μ = ∑ t, g (v t) := fun v => by
    simp only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hind : ∀ v : Fin j → ι, (if x ≤ ∑ t, lam (v t) - j * μ then (1:ℝ) else 0) ≤
      (∑ t, g (v t)) ^ 2 / x ^ 2 := by
    intro v; rw [hsum]
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hx.le h 2
    · positivity
  have hW : ∀ v : Fin j → ι, 0 ≤ iidP p j v := iidP_nonneg hp j
  have hsec : ∑ v : Fin j → ι, iidP p j v * (∑ t, g (v t)) ^ 2 = j * ∑ i, p i * g i ^ 2 := by
    have hQ1 : ∀ _ : Fin j, ∑ i, p i = 1 := fun _ => hp1
    simp_rw [sq, sum_mul_sum, mul_sum]
    rw [sum_comm]
    have hterm : ∀ t₁ : Fin j, ∑ v : Fin j → ι, ∑ t₂, iidP p j v * (g (v t₁) * g (v t₂)) =
        ∑ i, p i * (g i * g i) := by
      intro t₁
      rw [sum_comm]
      rw [← add_sum_erase univ _ (mem_univ t₁)]
      have hd : ∑ v : Fin j → ι, iidP p j v * (g (v t₁) * g (v t₁)) = ∑ i, p i * (g i * g i) :=
        sum_prod_one (fun _ => p) hQ1 t₁ (fun i => g i * g i)
      have ho : ∀ t₂ ∈ univ.erase t₁, ∑ v : Fin j → ι, iidP p j v * (g (v t₁) * g (v t₂)) = 0 := by
        intro t₂ ht₂
        have := sum_prod_two (fun _ => p) hQ1 (Ne.symm (ne_of_mem_erase ht₂)) g
        simp only [iidP] at this ⊢
        rw [this, hg0, zero_mul]
      rw [hd, sum_eq_zero ho, add_zero]
    simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sum]
  calc ∑ v : Fin j → ι, iidP p j v * (if x ≤ ∑ t, lam (v t) - j * μ then 1 else 0)
      ≤ ∑ v : Fin j → ι, iidP p j v * ((∑ t, g (v t)) ^ 2 / x ^ 2) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hind v) (hW v)
    _ = (∑ v : Fin j → ι, iidP p j v * (∑ t, g (v t)) ^ 2) / x ^ 2 := by
        rw [sum_div]; exact sum_congr rfl fun v _ => by ring
    _ = j * (∑ i, p i * (lam i - μ) ^ 2) / x ^ 2 := by rw [hsec]

/-- Cancellation: `Σ_{j<J} (a(j+l) - a(j-l))` is a sum of `2l` differences. -/
lemma telescope_shift (a : ℤ → ℝ) (l : ℕ) (J : ℕ) :
    ∑ j ∈ range J, (a (j + l) - a (j - l)) =
      ∑ t ∈ range (2 * l), (a (J - l + t) - a (-l + t)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih]
    have key : ∀ c : ℤ, ∑ t ∈ range (2 * l), a (c + 1 + t) =
        ∑ t ∈ range (2 * l), a (c + t) + a (c + 2 * l) - a c := by
      intro c
      have h1 := sum_range_succ (fun t : ℕ => a (c + t)) (2 * l)
      have h2 := sum_range_succ' (fun t : ℕ => a (c + t)) (2 * l)
      have e : ∀ t : ℕ, a (c + ((t + 1 : ℕ) : ℤ)) = a (c + 1 + t) := fun t => by
        congr 1; push_cast; ring
      simp only [e] at h2
      push_cast at h1 h2
      simp only [add_zero] at h2
      linarith
    have k := key (J - l)
    rw [show ((J + 1 : ℕ) : ℤ) - l = J - l + 1 by push_cast; ring, sum_sub_distrib,
      sum_sub_distrib, k, show (J : ℤ) - l + 2 * l = J + l by ring]
    ring

/-- A sum of differences of values in `[lo, hi]` over `2l` pairs is at most
`2l (hi - lo)`. -/
lemma telescope_bound (a : ℤ → ℝ) (l J : ℕ) {lo hi : ℝ}
    (ha : ∀ t : ℤ, -(l:ℤ) ≤ t → t < J + l → lo ≤ a t ∧ a t ≤ hi) :
    ∑ j ∈ range J, (a (j + l) - a (j - l)) ≤ 2 * l * (hi - lo) := by
  rw [telescope_shift]
  calc ∑ t ∈ range (2 * l), (a (J - l + t) - a (-l + t)) ≤ ∑ _t ∈ range (2 * l), (hi - lo) := by
        refine sum_le_sum fun t ht => ?_
        have ht' : (t:ℤ) < 2 * l := by exact_mod_cast mem_range.mp ht
        have h1 := ha (J - l + t) (by omega) (by omega)
        have h2 := ha (-l + t) (by omega) (by omega)
        linarith [h1.2, h2.1]
    _ = 2 * l * (hi - lo) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end
end Okamoto.Info
