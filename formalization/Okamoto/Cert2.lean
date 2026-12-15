import Okamoto.Stop3
import Okamoto.Cert1
/-!
# Theorem 10, upper certificate: soundness of the integer computation

Every operation of the integer computation rounds outward, so by induction along the stopping
tree each integer leaf encloses the seven unnormalized masses and the length of its cell.  The
per-leaf terms then bound `Y_i(I) √(|I|/R_I)` from above, and the accumulated sums bound the
`C_i`.  With the kernel evaluation of the sums this proves the stopping certificate
`C_i ≤ 0.9612` at the golden parameter.
-/
namespace Okamoto.Golden.Cert
noncomputable section
open Real

/-! ### Rounding -/

lemma floor_succ_mul (n b : ℕ) (hb : 0 < b) : n ≤ (n / b + 1) * b := by
  have h1 := Nat.div_add_mod n b
  have h2 := Nat.mod_lt n hb
  have : b * (n / b) = n / b * b := Nat.mul_comm _ _
  rw [Nat.add_mul, Nat.one_mul]
  omega

lemma S_pos : (0:ℝ) < S := by unfold S; positivity

lemma S_pos' : 0 < S := by unfold S; positivity

lemma mulU_ge {a x : ℝ} {A X : ℕ} (ha : 0 ≤ a) (hx : 0 ≤ x) (haA : a ≤ A / S) (hxX : x ≤ X / S) :
    a * x ≤ (mulU A X : ℝ) / S := by
  have hS := S_pos
  have h1 : a * x ≤ (A / S) * (X / S) := mul_le_mul haA hxX hx (by positivity)
  have h2 : ((A * X : ℕ) : ℝ) ≤ (mulU A X : ℝ) * S := by
    exact_mod_cast floor_succ_mul (A * X) S S_pos'
  have h3 : (A / S) * (X / S) ≤ (mulU A X : ℝ) / S := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]
    push_cast at h2; nlinarith
  linarith

lemma mulD_le {a x : ℝ} {A X : ℕ} (haA : (A:ℝ) / S ≤ a) (hxX : (X:ℝ) / S ≤ x) :
    (mulD A X : ℝ) / S ≤ a * x := by
  have hS := S_pos
  have hA : (0:ℝ) ≤ A / S := by positivity
  have hX : (0:ℝ) ≤ X / S := by positivity
  have h1 : (A / S) * (X / S) ≤ a * x := mul_le_mul haA hxX hX (hA.trans haA)
  have h2 : (mulD A X : ℝ) * S ≤ ((A * X : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (A * X) S
  have h3 : (mulD A X : ℝ) / S ≤ (A / S) * (X / S) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hS (by positivity)]
    push_cast at h2; nlinarith
  linarith

lemma divU_mul (a b : ℕ) (hb : 0 < b) : (a : ℝ) ≤ (divU a b : ℝ) * b := by
  exact_mod_cast floor_succ_mul a b hb

lemma csqrt_sq (N : ℕ) : N ≤ csqrt N * csqrt N := by
  unfold csqrt
  simp only
  split_ifs <;> first | assumption | exact Nat.le_mul_self N

lemma forall_fin7 {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

/-! ### The real model -/

/-- An integer leaf encloses a column and a length. -/
def Bd (L : Leaf) (x : Col) (ℓ : ℝ) : Prop :=
  (∀ i, (v7get L.lo i : ℝ) / S ≤ cd x i) ∧ (∀ i, cd x i ≤ (v7get L.hi i : ℝ) / S) ∧
    0 ≤ ℓ ∧ ℓ ≤ (L.len : ℝ) / S

section model
variable {p q g : ℝ} (hpl : (Pl : ℝ) / S ≤ p) (hph : p ≤ (Ph : ℝ) / S) (hql : (Ql : ℝ) / S ≤ q)
  (hqh : q ≤ (Qh : ℝ) / S) (hgh : g ≤ (Gh : ℝ) / S) (hg2 : g ^ 2 ≤ (G2h : ℝ) / S) (hg0 : 0 ≤ g)

lemma cd_lo_nonneg {L : Leaf} {x : Col} {ℓ : ℝ} (hB : Bd L x ℓ) (i : Fin 7) : 0 ≤ cd x i :=
  (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans (hB.1 i)

include hpl hph hql hqh hgh hg0 in
lemma fA_sound {L : Leaf} {x : Col} {ℓ : ℝ} (hB : Bd L x ℓ) :
    Bd (fA L) (stepA p q x) (g * ℓ) := by
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hql
  have hx : ∀ i, 0 ≤ cd x i := cd_lo_nonneg hB
  obtain ⟨hlo, hhi, hl0, hlen⟩ := hB
  refine ⟨forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_, forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_, mul_nonneg hg0 hl0, ?_⟩
  · show ((mulD Pl (v7get L.lo 0) + mulD Ql (v7get L.lo 1) + mulD Pl (v7get L.lo 2) : ℕ) : ℝ) / S
      ≤ p * cd x 0 + q * cd x 1 + p * cd x 2
    have h1 := mulD_le hpl (hlo 0); have h2 := mulD_le hql (hlo 1)
    have h3 := mulD_le hpl (hlo 2)
    push_cast; rw [add_div, add_div]; linarith
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show (mulD Pl (v7get L.lo 5) : ℝ) / S ≤ p * cd x 5
    exact mulD_le hpl (hlo 5)
  · show (v7get L.lo 6 : ℝ) / S ≤ cd x 6
    exact hlo 6
  · show ((mulD Pl (v7get L.lo 3) + mulD Ql (v7get L.lo 4) + mulD Pl (v7get L.lo 0) : ℕ) : ℝ) / S
      ≤ p * cd x 3 + q * cd x 4 + p * cd x 0
    have h1 := mulD_le hpl (hlo 3); have h2 := mulD_le hql (hlo 4)
    have h3 := mulD_le hpl (hlo 0)
    push_cast; rw [add_div, add_div]; linarith
  · show (v7get L.lo 0 : ℝ) / S ≤ cd x 0
    exact hlo 0
  · show p * cd x 0 + q * cd x 1 + p * cd x 2 ≤
      ((mulU Ph (v7get L.hi 0) + mulU Qh (v7get L.hi 1) + mulU Ph (v7get L.hi 2) : ℕ) : ℝ) / S
    have h1 := mulU_ge hp0 (hx 0) hph (hhi 0); have h2 := mulU_ge hq0 (hx 1) hqh (hhi 1)
    have h3 := mulU_ge hp0 (hx 2) hph (hhi 2)
    push_cast; rw [add_div, add_div]; linarith
  · show (0:ℝ) ≤ ((0 : ℕ) : ℝ) / S; simp
  · show (0:ℝ) ≤ ((0 : ℕ) : ℝ) / S; simp
  · show p * cd x 5 ≤ ((mulU Ph (v7get L.hi 5) : ℕ) : ℝ) / S
    have h := mulU_ge hp0 (hx 5) hph (hhi 5)
    linarith
  · show cd x 6 ≤ (v7get L.hi 6 : ℝ) / S
    exact hhi 6
  · show p * cd x 3 + q * cd x 4 + p * cd x 0 ≤
      ((mulU Ph (v7get L.hi 3) + mulU Qh (v7get L.hi 4) + mulU Ph (v7get L.hi 0) : ℕ) : ℝ) / S
    have h1 := mulU_ge hp0 (hx 3) hph (hhi 3); have h2 := mulU_ge hq0 (hx 4) hqh (hhi 4)
    have h3 := mulU_ge hp0 (hx 0) hph (hhi 0)
    push_cast; rw [add_div, add_div]; linarith
  · show cd x 0 ≤ (v7get L.hi 0 : ℝ) / S
    exact hhi 0
  · show g * ℓ ≤ (mulU Gh L.len : ℝ) / S
    exact mulU_ge hg0 hl0 hgh hlen

include hpl hph hql hqh hg2 hg0 in
lemma fB_sound {L : Leaf} {x : Col} {ℓ : ℝ} (hB : Bd L x ℓ) :
    Bd (fB L) (stepB p q x) (g ^ 2 * ℓ) := by
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hql
  have hx : ∀ i, 0 ≤ cd x i := cd_lo_nonneg hB
  obtain ⟨hlo, hhi, hl0, hlen⟩ := hB
  refine ⟨forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_, forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_, mul_nonneg (sq_nonneg g) hl0, ?_⟩
  · show ((mulD Pl (mulD Pl (v7get L.lo 3 + v7get L.lo 0)) + mulD Pl (mulD Ql (v7get L.lo 4)) :
        ℕ) : ℝ) / S ≤ p ^ 2 * (cd x 3 + cd x 0) + p * q * cd x 4
    have hdu : ((v7get L.lo 3 + v7get L.lo 0 : ℕ) : ℝ) / S ≤ cd x 3 + cd x 0 := by
      have := hlo 3; have := hlo 0; push_cast; rw [add_div]; linarith
    have h1 := mulD_le hpl (mulD_le hpl hdu)
    have h2 := mulD_le hpl (mulD_le hql (hlo 4))
    push_cast; rw [add_div]
    have e : p ^ 2 * (cd x 3 + cd x 0) + p * q * cd x 4 =
        p * (p * (cd x 3 + cd x 0)) + p * (q * cd x 4) := by ring
    rw [e]; linarith
  · show (v7get L.lo 0 : ℝ) / S ≤ cd x 0
    exact hlo 0
  · show (mulD Pl (mulD Pl (v7get L.lo 0) + mulD Ql (v7get L.lo 1) + mulD Pl (v7get L.lo 2)) :
        ℝ) / S ≤ p * (p * cd x 0 + q * cd x 1 + p * cd x 2)
    have h3 : ((mulD Pl (v7get L.lo 0) + mulD Ql (v7get L.lo 1) + mulD Pl (v7get L.lo 2) : ℕ) :
        ℝ) / S ≤ p * cd x 0 + q * cd x 1 + p * cd x 2 := by
      have := mulD_le hpl (hlo 0); have := mulD_le hql (hlo 1); have := mulD_le hpl (hlo 2)
      push_cast; rw [add_div, add_div]; linarith
    exact mulD_le hpl h3
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show p ^ 2 * (cd x 3 + cd x 0) + p * q * cd x 4 ≤
      ((mulU Ph (mulU Ph (v7get L.hi 3 + v7get L.hi 0)) + mulU Ph (mulU Qh (v7get L.hi 4)) :
        ℕ) : ℝ) / S
    have hdu : cd x 3 + cd x 0 ≤ ((v7get L.hi 3 + v7get L.hi 0 : ℕ) : ℝ) / S := by
      have := hhi 3; have := hhi 0; push_cast; rw [add_div]; linarith
    have hdu0 : 0 ≤ cd x 3 + cd x 0 := add_nonneg (hx 3) (hx 0)
    have h1 := mulU_ge hp0 (mul_nonneg hp0 hdu0) hph (mulU_ge hp0 hdu0 hph hdu)
    have h2 := mulU_ge hp0 (mul_nonneg hq0 (hx 4)) hph (mulU_ge hq0 (hx 4) hqh (hhi 4))
    push_cast; rw [add_div]
    have e : p ^ 2 * (cd x 3 + cd x 0) + p * q * cd x 4 =
        p * (p * (cd x 3 + cd x 0)) + p * (q * cd x 4) := by ring
    rw [e]; linarith
  · show cd x 0 ≤ (v7get L.hi 0 : ℝ) / S
    exact hhi 0
  · show p * (p * cd x 0 + q * cd x 1 + p * cd x 2) ≤
      (mulU Ph (mulU Ph (v7get L.hi 0) + mulU Qh (v7get L.hi 1) + mulU Ph (v7get L.hi 2)) : ℝ) / S
    have h3 : p * cd x 0 + q * cd x 1 + p * cd x 2 ≤
        ((mulU Ph (v7get L.hi 0) + mulU Qh (v7get L.hi 1) + mulU Ph (v7get L.hi 2) : ℕ) : ℝ) / S := by
      have := mulU_ge hp0 (hx 0) hph (hhi 0); have := mulU_ge hq0 (hx 1) hqh (hhi 1)
      have := mulU_ge hp0 (hx 2) hph (hhi 2)
      push_cast; rw [add_div, add_div]; linarith
    have h0 : 0 ≤ p * cd x 0 + q * cd x 1 + p * cd x 2 := by
      have := hx 0; have := hx 1; have := hx 2; positivity
    exact mulU_ge hp0 h0 hph h3
  · show (0:ℝ) ≤ ((0 : ℕ) : ℝ) / S; simp
  · show (0:ℝ) ≤ ((0 : ℕ) : ℝ) / S; simp
  · show (0:ℝ) ≤ ((0 : ℕ) : ℝ) / S; simp
  · show (0:ℝ) ≤ ((0 : ℕ) : ℝ) / S; simp
  · show g ^ 2 * ℓ ≤ (mulU G2h L.len : ℝ) / S
    exact mulU_ge (sq_nonneg g) hl0 hg2 hlen

end model


/-! ### Leaf terms -/

/-- Components of an accumulator. -/
def Acc.get (a : Acc) (i : Fin 7) : ℕ :=
  match i with
  | 0 => a.c0 | 1 => a.c1 | 2 => a.c2 | 3 => a.c3 | 4 => a.c4 | 5 => a.c5 | 6 => a.c6

lemma Acc.get_add (a b : Acc) (i : Fin 7) : (a.add b).get i = a.get i + b.get i := by
  fin_cases i <;> rfl

lemma Acc.ok_add (a b : Acc) : (a.add b).ok = (a.ok && b.ok) := rfl

/-- The real weights `u`. -/
def uR (j : Fin 7) : ℝ := (U j : ℝ) / 100000

lemma uR_nonneg (j : Fin 7) : 0 ≤ uR j := div_nonneg (Nat.cast_nonneg _) (by norm_num)

lemma uR_sum : ∑ j, uR j = 1 := by
  simp [uR, Fin.sum_univ_seven, U]; norm_num

/-- The weighted conditional mass `R`. -/
def Racc (x col : Col) : ℝ := ∑ j, uR j * (cd x j / cd col j)

lemma colLo_pos (i : Fin 7) : 0 < v7get colLo i := by
  fin_cases i <;> simp [v7get, colLo, S, C2l, C5l]

lemma colHi_pos (i : Fin 7) : 0 < v7get colHi i := by
  fin_cases i <;> simp [v7get, colHi, S, C2h, C5h]

section leaf
variable {col : Col} (hcl : ∀ i, (v7get colLo i : ℝ) / S ≤ cd col i)
  (hch : ∀ i, cd col i ≤ (v7get colHi i : ℝ) / S)
include hcl

lemma col_pos (i : Fin 7) : 0 < cd col i :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast colLo_pos i) S_pos) (hcl i)

lemma Y_le {L : Leaf} {x : Col} {ℓ : ℝ} (hB : Bd L x ℓ) (i : Fin 7) :
    cd x i / cd col i ≤ (Yh L i : ℝ) / S := by
  have hS := S_pos
  have hc := col_pos hcl i
  have hlo : (0:ℝ) < v7get colLo i := by exact_mod_cast colLo_pos i
  have h1 : cd x i / cd col i ≤ ((v7get L.hi i : ℝ) / S) / ((v7get colLo i : ℝ) / S) :=
    div_le_div₀ (by have := cd_lo_nonneg hB i; linarith [hB.2.1 i]) (hB.2.1 i)
      (div_pos hlo hS) (hcl i)
  have h2 : ((v7get L.hi i * S : ℕ) : ℝ) ≤ (Yh L i : ℝ) * v7get colLo i :=
    divU_mul _ _ (colLo_pos i)
  have h3 : ((v7get L.hi i : ℝ) / S) / ((v7get colLo i : ℝ) / S) ≤ (Yh L i : ℝ) / S := by
    rw [div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hlo hS]
    push_cast at h2; linarith
  linarith

include hch in
lemma Y_ge {L : Leaf} {x : Col} {ℓ : ℝ} (hB : Bd L x ℓ) (i : Fin 7) :
    (Yl L i : ℝ) / S ≤ cd x i / cd col i := by
  have hS := S_pos
  have hc := col_pos hcl i
  have hhi : (0:ℝ) < v7get colHi i := by exact_mod_cast colHi_pos i
  have h1 : ((v7get L.lo i : ℝ) / S) / ((v7get colHi i : ℝ) / S) ≤ cd x i / cd col i :=
    div_le_div₀ (cd_lo_nonneg hB i) (hB.1 i) hc (hch i)
  have h2 : (Yl L i : ℝ) * v7get colHi i ≤ ((v7get L.lo i * S : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have h3 : (Yl L i : ℝ) / S ≤ ((v7get L.lo i : ℝ) / S) / ((v7get colHi i : ℝ) / S) := by
    rw [div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hS hhi]
    push_cast at h2; linarith
  linarith

include hch in
lemma R_ge {L : Leaf} {x : Col} {ℓ : ℝ} (hB : Bd L x ℓ) : (Rl L : ℝ) / S ≤ Racc x col := by
  have hS := S_pos
  have hY : ∀ j, uR j * ((Yl L j : ℝ) / S) ≤ uR j * (cd x j / cd col j) := fun j =>
    mul_le_mul_of_nonneg_left (Y_ge hcl hch hB j) (uR_nonneg j)
  have h1 : (Rl L : ℝ) * 100000 ≤ ((U 0 * Yl L 0 + U 1 * Yl L 1 + U 2 * Yl L 2 + U 3 * Yl L 3 +
      U 4 * Yl L 4 + U 5 * Yl L 5 + U 6 * Yl L 6 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have h2 : (Rl L : ℝ) / S ≤ ∑ j, uR j * ((Yl L j : ℝ) / S) := by
    simp only [Fin.sum_univ_seven, uR]
    push_cast at h1
    rw [div_le_iff₀ hS]
    have e : ((U 0 : ℝ) / 100000 * ((Yl L 0 : ℝ) / S) + (U 1 : ℝ) / 100000 * ((Yl L 1 : ℝ) / S) +
        (U 2 : ℝ) / 100000 * ((Yl L 2 : ℝ) / S) + (U 3 : ℝ) / 100000 * ((Yl L 3 : ℝ) / S) +
        (U 4 : ℝ) / 100000 * ((Yl L 4 : ℝ) / S) + (U 5 : ℝ) / 100000 * ((Yl L 5 : ℝ) / S) +
        (U 6 : ℝ) / 100000 * ((Yl L 6 : ℝ) / S)) * S =
        ((U 0 : ℝ) * Yl L 0 + U 1 * Yl L 1 + U 2 * Yl L 2 + U 3 * Yl L 3 + U 4 * Yl L 4 +
          U 5 * Yl L 5 + U 6 * Yl L 6) / 100000 := by field_simp
    rw [e]; linarith
  exact h2.trans (Finset.sum_le_sum fun j _ => hY j)

include hch in
lemma term_le {L : Leaf} {x : Col} {ℓ : ℝ} (hB : Bd L x ℓ) (hR : 0 < Rl L) (i : Fin 7) :
    cd x i / cd col i * √(ℓ / Racc x col) ≤ ((leafAcc L).get i : ℝ) / S := by
  have hS := S_pos
  set T := csqrt (divU (L.len * S * S) (Rl L)) with hT
  have hget : ((leafAcc L).get i : ℝ) = (divU (Yh L i * T) S : ℝ) := by
    fin_cases i <;> rfl
  rw [hget]
  have hRr : (0:ℝ) < Rl L := by exact_mod_cast hR
  have hRacc : (Rl L : ℝ) / S ≤ Racc x col := R_ge hcl hch hB
  have hRpos : 0 < Racc x col := lt_of_lt_of_le (div_pos hRr hS) hRacc
  -- the square root
  have hN : ((L.len * S * S : ℕ) : ℝ) ≤ (divU (L.len * S * S) (Rl L) : ℝ) * Rl L :=
    divU_mul _ _ hR
  have hTT : (divU (L.len * S * S) (Rl L) : ℝ) ≤ (T : ℝ) * T := by
    exact_mod_cast csqrt_sq _
  have hq : ℓ / Racc x col ≤ ((T : ℝ) / S) ^ 2 := by
    have h1 : ℓ / Racc x col ≤ ((L.len : ℝ) / S) / ((Rl L : ℝ) / S) :=
      div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hS.le) hB.2.2.2 (div_pos hRr hS) hRacc
    rw [div_div_div_cancel_right₀ hS.ne'] at h1
    refine h1.trans ?_
    rw [div_pow, div_le_div_iff₀ hRr (by positivity)]
    push_cast at hN
    nlinarith
  have hsq : √(ℓ / Racc x col) ≤ (T : ℝ) / S := by
    calc √(ℓ / Racc x col) ≤ √(((T : ℝ) / S) ^ 2) := sqrt_le_sqrt hq
      _ = (T : ℝ) / S := sqrt_sq (by positivity)
  have hY := Y_le hcl hB i
  have hY0 : 0 ≤ cd x i / cd col i := div_nonneg (cd_lo_nonneg hB i) (col_pos hcl i).le
  have h1 : cd x i / cd col i * √(ℓ / Racc x col) ≤ ((Yh L i : ℝ) / S) * ((T : ℝ) / S) :=
    mul_le_mul hY hsq (sqrt_nonneg _) (hY0.trans hY)
  have h2 : ((Yh L i * T : ℕ) : ℝ) ≤ (divU (Yh L i * T) S : ℝ) * S := divU_mul _ _ S_pos'
  have h3 : ((Yh L i : ℝ) / S) * ((T : ℝ) / S) ≤ (divU (Yh L i * T) S : ℝ) / S := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]
    push_cast at h2; nlinarith
  linarith

end leaf

/-! ### Induction along the stopping tree -/

section tree
variable {p q g : ℝ} (hpl : (Pl : ℝ) / S ≤ p) (hph : p ≤ (Ph : ℝ) / S) (hql : (Ql : ℝ) / S ≤ q)
  (hqh : q ≤ (Qh : ℝ) / S) (hgh : g ≤ (Gh : ℝ) / S) (hg2 : g ^ 2 ≤ (G2h : ℝ) / S) (hg0 : 0 ≤ g)
  (hcl : ∀ i, (v7get colLo i : ℝ) / S ≤ cd (column p) i)
  (hch : ∀ i, cd (column p) i ≤ (v7get colHi i : ℝ) / S)

/-- The real certificate term of a word. -/
def Φ (p q g : ℝ) (i : Fin 7) (w : Word) : ℝ :=
  cd (act p q w (column p)) i / cd (column p) i *
    √(len g w / Racc (act p q w (column p)) (column p))

lemma act_cons_false (p q : ℝ) (v : Word) (x : Col) :
    act p q (false :: v) x = stepA p q (act p q v x) := by simp [act, applyDigit]

lemma act_cons_true (p q : ℝ) (v : Word) (x : Col) :
    act p q (true :: v) x = stepB p q (act p q v x) := by simp [act, applyDigit]

include hpl hph hql hqh hgh hg2 hg0 hcl hch in
theorem sumT_sound (m : ℕ) : ∀ (c : Word) (H : Leaf → Leaf),
    (∀ v L, Bd L (act p q v (column p)) (len g v) →
      Bd (H L) (act p q (c ++ v) (column p)) (len g (c ++ v))) →
    (sumT m H).ok = true →
    (∀ v ∈ leavesL m, 0 < Racc (act p q (c ++ v) (column p)) (column p)) ∧
      ∀ i, ((leavesL m).map fun v => Φ p q g i (c ++ v)).sum ≤ ((sumT m H).get i : ℝ) / S := by
  -- one leaf
  have hleaf : ∀ (w : Word) (L : Leaf), Bd L (act p q w (column p)) (len g w) →
      (leafAcc L).ok = true → 0 < Racc (act p q w (column p)) (column p) ∧
        ∀ i, Φ p q g i w ≤ ((leafAcc L).get i : ℝ) / S := by
    intro w L hB hok
    have hR : 0 < Rl L := by simpa [leafAcc] using hok
    exact ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast hR) S_pos) (R_ge hcl hch hB),
      fun i => term_le hcl hch hB hR i⟩
  have hbase : Bd base (act p q [] (column p)) (len g []) := by
    refine ⟨fun i => ?_, fun i => ?_, by simp [len], ?_⟩
    · simpa [act, base] using hcl i
    · simpa [act, base] using hch i
    · simp [len, base, div_self S_pos.ne']
  have hrepA : ∀ v L, Bd L (act p q v (column p)) (len g v) →
      Bd (fA L) (act p q (false :: v) (column p)) (len g (false :: v)) := by
    intro v L hB
    rw [act_cons_false]; simp only [len]
    exact fA_sound hpl hph hql hqh hgh hg0 hB
  have hrepB : ∀ v L, Bd L (act p q v (column p)) (len g v) →
      Bd (fB L) (act p q (true :: v) (column p)) (len g (true :: v)) := by
    intro v L hB
    rw [act_cons_true]; simp only [len]
    exact fB_sound hpl hph hql hqh hg2 hg0 hB
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c H hH hok
    rcases m with _ | _ | m
    · have h := hleaf (c ++ []) (H base) (hH [] base hbase) hok
      refine ⟨fun v hv => ?_, fun i => ?_⟩
      · simp [leavesL] at hv; subst hv; exact h.1
      · simpa [leavesL, sumT] using h.2 i
    · have hokA : (leafAcc (H (fA base))).ok = true := by
        simp only [sumT, Acc.ok_add, Bool.and_eq_true] at hok; exact hok.1
      have hokB : (leafAcc (H (fB base))).ok = true := by
        simp only [sumT, Acc.ok_add, Bool.and_eq_true] at hok; exact hok.2
      have h1 := hleaf (c ++ [false]) (H (fA base)) (hH [false] _ (hrepA [] base hbase)) hokA
      have h2 := hleaf (c ++ [true]) (H (fB base)) (hH [true] _ (hrepB [] base hbase)) hokB
      refine ⟨fun v hv => ?_, fun i => ?_⟩
      · simp [leavesL] at hv
        rcases hv with rfl | rfl
        · exact h1.1
        · exact h2.1
      · simp only [leavesL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          sumT, Acc.get_add]
        push_cast; rw [add_div]
        exact add_le_add (h1.2 i) (h2.2 i)
    · have hok' := hok
      simp only [sumT, Acc.ok_add, Bool.and_eq_true] at hok'
      have hA := ih (m + 1) (by omega) (c ++ [false]) (fun l => H (fA l))
        (fun v L hB => by
          have := hH (false :: v) _ (hrepA v L hB)
          simpa using this) hok'.1
      have hB := ih m (by omega) (c ++ [true]) (fun l => H (fB l))
        (fun v L hB => by
          have := hH (true :: v) _ (hrepB v L hB)
          simpa using this) hok'.2
      refine ⟨fun v hv => ?_, fun i => ?_⟩
      · simp only [leavesL, List.mem_append, List.mem_map] at hv
        rcases hv with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩
        · simpa using hA.1 v' hv'
        · simpa using hB.1 v' hv'
      · simp only [leavesL, List.map_append, List.map_map, List.sum_append, sumT, Acc.get_add]
        push_cast; rw [add_div]
        refine add_le_add (le_of_eq_of_le ?_ (hA.2 i)) (le_of_eq_of_le ?_ (hB.2 i))
        · congr 1; apply List.map_congr_left; intro v _; simp
        · congr 1; apply List.map_congr_left; intro v _; simp

end tree

end
end Okamoto.Golden.Cert
