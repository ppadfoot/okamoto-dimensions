import Okamoto.LCert2
import Okamoto.LCert4
import Okamoto.LowU4
/-!
# Corollary 15: soundness of the lower bound for the conditional entropy

The partial sums of the `2 artanh` series bound the logarithm from below.  The first three rows
of the word matrices satisfy the transposed recursion, so the integer rows enclose them, and
each integer cell term bounds `Σ_ℓ E(p m_ℓ (A_v e_ℓ)_0, q m_ℓ (A_v e_ℓ)_1, p m_ℓ (A_v e_ℓ)_2)`
from below.
-/
namespace Okamoto.Golden.LCert
noncomputable section
open Real Okamoto.Golden.Cert

/-! ### The logarithm from below -/

/-- Partial sums of the series of `log((1+z)/(1-z))`. -/
def serP (ζ : ℝ) (n j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, 2 * ζ ^ (2 * (j + i) + 1) / ((2 * (j + i) + 1 : ℕ) : ℝ)

lemma serP_le_log {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    serP z N 0 ≤ log ((1 + z) / (1 - z)) := by
  have hz : |z| < 1 := by rw [abs_of_nonneg hz0]; exact hz1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hz
  rw [log_div (by linarith) (by linarith)]
  have h := sum_le_hasSum (Finset.range N) (fun i _ => by positivity) hs
  refine le_trans (le_of_eq ?_) h
  unfold serP
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zero_add]; push_cast; ring

lemma serL_le {ζ : ℝ} (hζ0 : 0 ≤ ζ) {w : ℕ} (hw : (w:ℝ) ≤ S * ζ ^ 2) :
    ∀ n j (t : ℕ), (t:ℝ) ≤ S * ζ ^ (2 * j + 1) → (serL n j t w : ℝ) ≤ S * serP ζ n j := by
  have hS := S_pos
  intro n
  induction n with
  | zero => intro j t _; simp [serL, serP]
  | succ n ih =>
    intro j t ht
    have hm : (mulD t w : ℝ) ≤ S * ζ ^ (2 * (j + 1) + 1) := by
      have h1 : (mulD t w : ℝ) * S ≤ ((t * w : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (t * w) S
      push_cast at h1
      have h2 : (t:ℝ) * w ≤ (S * ζ ^ (2 * j + 1)) * (S * ζ ^ 2) :=
        mul_le_mul ht hw (Nat.cast_nonneg _) (by positivity)
      have e : ζ ^ (2 * (j + 1) + 1) = ζ ^ (2 * j + 1) * ζ ^ 2 := by rw [← pow_add]; ring_nf
      rw [e]
      nlinarith
    have hrec := ih (j + 1) (mulD t w) hm
    have hterm : ((2 * t / (2 * j + 1) : ℕ) : ℝ) ≤ S * (2 * ζ ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := 2 * t) (n := 2 * j + 1)
      have hpos : (0:ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
      refine h1.trans ?_
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]
      push_cast; linarith
    have hsplit : serP ζ (n + 1) j = 2 * ζ ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) + serP ζ n (j + 1) := by
      unfold serP
      rw [Finset.sum_range_succ', add_comm]
      have e1 : ∀ i, 2 * (j + (i + 1)) + 1 = 2 * (j + 1 + i) + 1 := fun i => by ring
      simp only [e1, add_zero]
    rw [hsplit, mul_add]
    simp only [serL]
    push_cast at hterm ⊢
    linarith

/-- `L2L/S` bounds `log 2` from below. -/
lemma L2L_le_log2 : (L2L : ℝ) / S ≤ log 2 := by
  have h := (Okamoto.LogNum.log2_bounds).1
  have : (L2L : ℝ) / S ≤ 0.69314718055 := by
    rw [div_le_iff₀ S_pos]; unfold L2L S; norm_num
  linarith

/-- **Soundness of the lower logarithm bound.** -/
theorem logL_sound {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) : (logL a b : ℝ) / S ≤ log ((a:ℝ) / b) := by
  have hS := S_pos
  unfold logL
  set k := Nat.log2 (a / b) with hk
  set d := b * 2 ^ k with hd
  set z := (a - d) * S / (a + d) with hz
  have hab1 : a / b ≠ 0 := (Nat.div_pos hba hb).ne'
  have hk2 : 2 ^ k ≤ a / b := Nat.log2_self_le hab1
  have hda : d ≤ a := (Nat.mul_le_mul_left b hk2).trans (Nat.mul_div_le a b)
  have hd0 : 0 < d := Nat.mul_pos hb (by positivity)
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hdaR : (d:ℝ) ≤ a := by exact_mod_cast hda
  have haR : (0:ℝ) < a := lt_of_lt_of_le hdR hdaR
  have hdk : (d:ℝ) = b * 2 ^ k := by rw [hd]; push_cast; ring
  have hsplit : (a:ℝ) / b = 2 ^ k * ((a:ℝ) / d) := by rw [hdk]; field_simp
  rw [hsplit, log_mul (by positivity) (by positivity), log_pow]
  set ζr : ℝ := ((a:ℝ) - d) / (a + d) with hζr
  have hζr0 : 0 ≤ ζr := div_nonneg (by linarith) (by linarith)
  have hζr1 : ζr < 1 := by rw [hζr, div_lt_one (by linarith)]; linarith
  have hratio : (1 + ζr) / (1 - ζr) = (a:ℝ) / d := by
    have had : (0:ℝ) < a + d := by linarith
    have h1 : 1 + ζr = 2 * a / (a + d) := by rw [hζr]; field_simp; ring
    have h2 : 1 - ζr = 2 * d / (a + d) := by rw [hζr]; field_simp; ring
    rw [h1, h2]; field_simp
  have hzR : (z:ℝ) ≤ S * ζr := by
    have h1 : ((z * (a + d) : ℕ) : ℝ) ≤ (((a - d) * S : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ((a - d) * S) (a + d)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hda] at h1
    rw [hζr, mul_div_assoc', le_div_iff₀ (by linarith)]
    push_cast at h1; linarith
  set ζ : ℝ := (z:ℝ) / S with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hζζr : ζ ≤ ζr := by rw [hζ, div_le_iff₀ hS]; linarith
  have hζ1 : ζ < 1 := lt_of_le_of_lt hζζr hζr1
  have hw : ((z * z / S : ℕ) : ℝ) ≤ S * ζ ^ 2 := by
    have h1 := Nat.cast_div_le (α := ℝ) (m := z * z) (n := S)
    refine h1.trans (le_of_eq ?_)
    rw [hζ]; push_cast; field_simp
  have hser := serL_le hζ0 hw NL 0 z (le_of_eq (by rw [hζ]; simp only [mul_zero, zero_add, pow_one]; field_simp))
  have hlog : serP ζ NL 0 ≤ log ((a:ℝ) / d) := by
    rw [← hratio]
    refine (serP_le_log hζ0 hζ1 NL).trans (log_le_log (div_pos (by linarith) (by linarith)) ?_)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 := L2L_le_log2
  rw [div_le_iff₀ hS]
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  have e1 : (k:ℝ) * L2L ≤ k * log 2 * S := by
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).mp h2) hk0
    linarith
  nlinarith

/-- **Soundness of a lower cell term.** -/
lemma termL_sound {t T : ℝ} {tl th Tl : ℕ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hth : t ≤ th / S)
    (htl : (tl : ℝ) / S ≤ t) (hTl : (Tl : ℝ) / S ≤ T) :
    (termL tl th Tl : ℝ) / S ≤ t * (log T - log t) := by
  have hS := S_pos
  have hnn : 0 ≤ t * (log T - log t) := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_nonneg ht0 (by linarith [log_le_log h htT])
  unfold termL
  split_ifs with h
  · simpa using hnn
  · push Not at h
    obtain ⟨htl0, hth0, hle⟩ := h
    have htlR : (0:ℝ) < tl := by exact_mod_cast Nat.pos_of_ne_zero htl0
    have hthR : (0:ℝ) < th := by exact_mod_cast Nat.pos_of_ne_zero hth0
    have htpos : 0 < t := lt_of_lt_of_le (div_pos htlR hS) htl
    have hTpos : 0 < T := lt_of_lt_of_le htpos htT
    have hl := logL_sound (Nat.pos_of_ne_zero hth0) hle
    have hTl0 : (0:ℝ) < Tl := by exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero hth0) hle
    have hlog : ((logL Tl th : ℕ) : ℝ) / S ≤ log T - log t := by
      rw [← log_div hTpos.ne' htpos.ne']
      refine hl.trans (log_le_log (div_pos hTl0 hthR) ?_)
      calc (Tl : ℝ) / th = ((Tl : ℝ) / S) / ((th : ℝ) / S) := by field_simp
        _ ≤ T / t := div_le_div₀ hTpos.le hTl htpos hth
    exact mulD_le htl hlog

/-! ### Rows -/

/-- The real row update for `A`. -/
def rowAR (p q : ℝ) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![p * x 0 + p * x 5 + x 6, q * x 0, p * x 0, p * x 5, q * x 5, p * x 3, x 4]

/-- The real row update for `B`. -/
def rowBR (p q : ℝ) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![p * (p * x 0) + x 1 + p * (p * x 2), p * (q * x 2), p * (p * x 2), p * (p * x 0),
    p * (q * x 0), 0, 0]

/-- A row of a word matrix. -/
def rowv (p q : ℝ) (c : Word) (d : Fin 7) : Fin 7 → ℝ := fun ℓ => cd (act p q c (unitC ℓ)) d

lemma rowv_append (p q : ℝ) (c : Word) (b : Bool) (d ℓ : Fin 7) :
    rowv p q (c ++ [b]) d ℓ = ∑ i, cd (applyDigit p q b (unitC ℓ)) i * rowv p q c d i := by
  simp only [rowv, act_append']
  rw [act_cd_linear]
  rfl

lemma rowv_A (p q : ℝ) (c : Word) (d : Fin 7) :
    rowv p q (c ++ [false]) d = rowAR p q (rowv p q c d) := by
  funext ℓ
  rw [rowv_append]
  fin_cases ℓ <;> simp [applyDigit, stepA, unitC, cd, rowAR, Fin.sum_univ_seven] <;> ring

lemma rowv_B (p q : ℝ) (c : Word) (d : Fin 7) :
    rowv p q (c ++ [true]) d = rowBR p q (rowv p q c d) := by
  funext ℓ
  rw [rowv_append]
  fin_cases ℓ <;> simp [applyDigit, stepB, unitC, cd, rowBR, Fin.sum_univ_seven] <;> ring

/-- Enclosure of a real row by integer rows. -/
def RowBd (lo hi : V7) (x : Fin 7 → ℝ) : Prop :=
  ∀ ℓ, (v7get lo ℓ : ℝ) / S ≤ x ℓ ∧ x ℓ ≤ (v7get hi ℓ : ℝ) / S

section rows
variable (r : Prm) {p q : ℝ} (hpl : (r.Pl : ℝ) / S ≤ p) (hph : p ≤ (r.Ph : ℝ) / S)
  (hql : (r.Ql : ℝ) / S ≤ q) (hqh : q ≤ (r.Qh : ℝ) / S)

lemma RowBd_nonneg {lo hi : V7} {x : Fin 7 → ℝ} (h : RowBd lo hi x) (ℓ : Fin 7) : 0 ≤ x ℓ :=
  (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans (h ℓ).1

include hpl hph hql hqh in
lemma rowA_sound {lo hi : V7} {x : Fin 7 → ℝ} (h : RowBd lo hi x) :
    RowBd (rowA r.Pl r.Ql mulD lo) (rowA r.Ph r.Qh mulU hi) (rowAR p q x) := by
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hql
  have hx := RowBd_nonneg h
  have hlo := fun ℓ => (h ℓ).1
  have hhi := fun ℓ => (h ℓ).2
  intro ℓ
  fin_cases ℓ
  · constructor
    · show ((mulD r.Pl (v7get lo 0) + mulD r.Pl (v7get lo 5) + v7get lo 6 : ℕ) : ℝ) / S ≤
        p * x 0 + p * x 5 + x 6
      have := mulD_le hpl (hlo 0); have := mulD_le hpl (hlo 5); have := hlo 6
      push_cast; rw [add_div, add_div]; linarith
    · show p * x 0 + p * x 5 + x 6 ≤
        ((mulU r.Ph (v7get hi 0) + mulU r.Ph (v7get hi 5) + v7get hi 6 : ℕ) : ℝ) / S
      have := mulU_ge hp0 (hx 0) hph (hhi 0); have := mulU_ge hp0 (hx 5) hph (hhi 5)
      have := hhi 6
      push_cast; rw [add_div, add_div]; linarith
  · exact ⟨mulD_le hql (hlo 0), mulU_ge hq0 (hx 0) hqh (hhi 0)⟩
  · exact ⟨mulD_le hpl (hlo 0), mulU_ge hp0 (hx 0) hph (hhi 0)⟩
  · exact ⟨mulD_le hpl (hlo 5), mulU_ge hp0 (hx 5) hph (hhi 5)⟩
  · exact ⟨mulD_le hql (hlo 5), mulU_ge hq0 (hx 5) hqh (hhi 5)⟩
  · exact ⟨mulD_le hpl (hlo 3), mulU_ge hp0 (hx 3) hph (hhi 3)⟩
  · exact ⟨hlo 4, hhi 4⟩

include hpl hph hql hqh in
lemma rowB_sound {lo hi : V7} {x : Fin 7 → ℝ} (h : RowBd lo hi x) :
    RowBd (rowB r.Pl r.Ql mulD lo) (rowB r.Ph r.Qh mulU hi) (rowBR p q x) := by
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hql
  have hx := RowBd_nonneg h
  have hlo := fun ℓ => (h ℓ).1
  have hhi := fun ℓ => (h ℓ).2
  intro ℓ
  fin_cases ℓ
  · constructor
    · show ((mulD r.Pl (mulD r.Pl (v7get lo 0)) + v7get lo 1 + mulD r.Pl (mulD r.Pl (v7get lo 2)) :
        ℕ) : ℝ) / S ≤ p * (p * x 0) + x 1 + p * (p * x 2)
      have := mulD_le hpl (mulD_le hpl (hlo 0)); have := hlo 1
      have := mulD_le hpl (mulD_le hpl (hlo 2))
      push_cast; rw [add_div, add_div]; linarith
    · show p * (p * x 0) + x 1 + p * (p * x 2) ≤
        ((mulU r.Ph (mulU r.Ph (v7get hi 0)) + v7get hi 1 + mulU r.Ph (mulU r.Ph (v7get hi 2)) :
          ℕ) : ℝ) / S
      have := mulU_ge hp0 (mul_nonneg hp0 (hx 0)) hph (mulU_ge hp0 (hx 0) hph (hhi 0))
      have := hhi 1
      have := mulU_ge hp0 (mul_nonneg hp0 (hx 2)) hph (mulU_ge hp0 (hx 2) hph (hhi 2))
      push_cast; rw [add_div, add_div]; linarith
  · exact ⟨mulD_le hpl (mulD_le hql (hlo 2)),
      mulU_ge hp0 (mul_nonneg hq0 (hx 2)) hph (mulU_ge hq0 (hx 2) hqh (hhi 2))⟩
  · exact ⟨mulD_le hpl (mulD_le hpl (hlo 2)),
      mulU_ge hp0 (mul_nonneg hp0 (hx 2)) hph (mulU_ge hp0 (hx 2) hph (hhi 2))⟩
  · exact ⟨mulD_le hpl (mulD_le hpl (hlo 0)),
      mulU_ge hp0 (mul_nonneg hp0 (hx 0)) hph (mulU_ge hp0 (hx 0) hph (hhi 0))⟩
  · exact ⟨mulD_le hpl (mulD_le hql (hlo 0)),
      mulU_ge hp0 (mul_nonneg hq0 (hx 0)) hph (mulU_ge hq0 (hx 0) hqh (hhi 0))⟩
  · exact ⟨by show ((0:ℕ):ℝ) / S ≤ 0; simp, by show (0:ℝ) ≤ ((0:ℕ):ℝ) / S; simp⟩
  · exact ⟨by show ((0:ℕ):ℝ) / S ≤ 0; simp, by show (0:ℝ) ≤ ((0:ℕ):ℝ) / S; simp⟩

end rows

/-- Enclosure of the three rows of a word. -/
def RBd (p q : ℝ) (R : Rw) (c : Word) : Prop :=
  RowBd R.lo.1 R.hi.1 (rowv p q c 0) ∧ RowBd R.lo.2.1 R.hi.2.1 (rowv p q c 1) ∧
    RowBd R.lo.2.2 R.hi.2.2 (rowv p q c 2)

lemma RBd_base (p q : ℝ) : RBd p q R0 [] := by
  have hS := S_pos
  refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_⟩ <;>
    fin_cases ℓ <;> simp [rowv, act, unitC, cd, R0, v7get, div_self hS.ne']

section tree
variable (r : Prm) {p q : ℝ} (hpl : (r.Pl : ℝ) / S ≤ p) (hph : p ≤ (r.Ph : ℝ) / S)
  (hql : (r.Ql : ℝ) / S ≤ q) (hqh : q ≤ (r.Qh : ℝ) / S)

include hpl hph hql hqh in
lemma RBd_A {R : Rw} {c : Word} (h : RBd p q R c) : RBd p q (hA r R) (c ++ [false]) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [rowv_A] <;> apply rowA_sound r hpl hph hql hqh <;> assumption

include hpl hph hql hqh in
lemma RBd_B {R : Rw} {c : Word} (h : RBd p q R c) : RBd p q (hB r R) (c ++ [true]) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [rowv_B] <;> apply rowB_sound r hpl hph hql hqh <;> assumption

/-- The real cell term: the conditional entropy given the cell and the state. -/
def Ψv (p q : ℝ) (w : Word) : ℝ :=
  ∑ ℓ : Fin 7, Φ3 (p * cd (column p) ℓ * (act p q w (unitC ℓ)).1)
    (q * cd (column p) ℓ * (act p q w (unitC ℓ)).2.1) (p * cd (column p) ℓ * (act p q w (unitC ℓ)).2.2.1)

lemma Φ3_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ Φ3 a b c := by
  rw [Φ3_eq]
  have key : ∀ t, 0 ≤ t → t ≤ a + b + c → 0 ≤ t * (log (a + b + c) - log t) := fun t ht htT => by
    rcases ht.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_nonneg ht (by linarith [log_le_log h htT])
  have := key a ha (by linarith); have := key b hb (by linarith); have := key c hc (by linarith)
  linarith

variable (hcl : ∀ ℓ, (v7get (Ml r) ℓ : ℝ) / S ≤ cd (column p) ℓ)
  (hch : ∀ ℓ, cd (column p) ℓ ≤ (v7get (Mh r) ℓ : ℝ) / S)

include hpl hph hql hqh hcl hch in
lemma leafL_sound {R : Rw} {c : Word} (h : RBd p q R c) : (leafL r R : ℝ) / S ≤ Ψv p q c := by
  have hS := S_pos
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) hS.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) hS.le).trans hql
  have hm0 : ∀ ℓ, 0 ≤ cd (column p) ℓ := fun ℓ => (div_nonneg (Nat.cast_nonneg _) hS.le).trans (hcl ℓ)
  obtain ⟨h0, h1, h2⟩ := h
  have hstate : ∀ ℓ, (stateL r R ℓ : ℝ) / S ≤ Φ3 (p * cd (column p) ℓ * (act p q c (unitC ℓ)).1)
      (q * cd (column p) ℓ * (act p q c (unitC ℓ)).2.1)
      (p * cd (column p) ℓ * (act p q c (unitC ℓ)).2.2.1) := by
    intro ℓ
    have x0 : 0 ≤ rowv p q c 0 ℓ := RowBd_nonneg h0 ℓ
    have x1 : 0 ≤ rowv p q c 1 ℓ := RowBd_nonneg h1 ℓ
    have x2 : 0 ≤ rowv p q c 2 ℓ := RowBd_nonneg h2 ℓ
    have e0 : (act p q c (unitC ℓ)).1 = rowv p q c 0 ℓ := rfl
    have e1 : (act p q c (unitC ℓ)).2.1 = rowv p q c 1 ℓ := rfl
    have e2 : (act p q c (unitC ℓ)).2.2.1 = rowv p q c 2 ℓ := rfl
    rw [e0, e1, e2, Φ3_eq]
    set t0 := p * cd (column p) ℓ * rowv p q c 0 ℓ
    set t1 := q * cd (column p) ℓ * rowv p q c 1 ℓ
    set t2 := p * cd (column p) ℓ * rowv p q c 2 ℓ
    have n0 : 0 ≤ t0 := mul_nonneg (mul_nonneg hp0 (hm0 ℓ)) x0
    have n1 : 0 ≤ t1 := mul_nonneg (mul_nonneg hq0 (hm0 ℓ)) x1
    have n2 : 0 ≤ t2 := mul_nonneg (mul_nonneg hp0 (hm0 ℓ)) x2
    have lo : ∀ (P : ℕ) (pp : ℝ) (x : ℝ) (L : ℕ), (P:ℝ) / S ≤ pp → (L:ℝ) / S ≤ x →
        (mulD P (mulD (v7get (Ml r) ℓ) L) : ℝ) / S ≤ pp * cd (column p) ℓ * x := by
      intro P pp x L hP hL
      rw [mul_assoc]; exact mulD_le hP (mulD_le (hcl ℓ) hL)
    have hi : ∀ (P : ℕ) (pp : ℝ) (x : ℝ) (L : ℕ), 0 ≤ pp → 0 ≤ x → pp ≤ (P:ℝ) / S → x ≤ (L:ℝ) / S →
        pp * cd (column p) ℓ * x ≤ (tU P (tU (v7get (Mh r) ℓ) L) : ℝ) / S := by
      intro P pp x L hpp hx hP hL
      rw [mul_assoc]; exact tU_ge hpp (mul_nonneg (hm0 ℓ) hx) hP (tU_ge (hm0 ℓ) hx (hch ℓ) hL)
    have l0 := lo r.Pl p _ _ hpl (h0 ℓ).1
    have l1 := lo r.Ql q _ _ hql (h1 ℓ).1
    have l2 := lo r.Pl p _ _ hpl (h2 ℓ).1
    have u0 := hi r.Ph p _ _ hp0 x0 hph (h0 ℓ).2
    have u1 := hi r.Qh q _ _ hq0 x1 hqh (h1 ℓ).2
    have u2 := hi r.Ph p _ _ hp0 x2 hph (h2 ℓ).2
    have hT : ((mulD r.Pl (mulD (v7get (Ml r) ℓ) (v7get R.lo.1 ℓ)) +
        mulD r.Ql (mulD (v7get (Ml r) ℓ) (v7get R.lo.2.1 ℓ)) +
        mulD r.Pl (mulD (v7get (Ml r) ℓ) (v7get R.lo.2.2 ℓ)) : ℕ) : ℝ) / S ≤ t0 + t1 + t2 := by
      push_cast; rw [add_div, add_div]; linarith
    have k0 := termL_sound n0 (by linarith) u0 l0 hT
    have k1 := termL_sound n1 (by linarith) u1 l1 hT
    have k2 := termL_sound n2 (by linarith) u2 l2 hT
    unfold stateL
    simp only
    push_cast
    rw [add_div, add_div]
    linarith
  unfold leafL Ψv
  rw [Fin.sum_univ_seven]
  push_cast
  simp only [add_div]
  have := hstate 0; have := hstate 1; have := hstate 2; have := hstate 3; have := hstate 4
  have := hstate 5; have := hstate 6
  linarith

include hpl hph hql hqh hcl hch in
/-- **Soundness along the stopping tree.** -/
theorem sumL_sound (m : ℕ) : ∀ (c : Word) (H : Rw → Rw), RBd p q (H R0) c →
    (sumL r m H : ℝ) / S ≤ ((leavesL m).map fun v => Ψv p q (c ++ v)).sum := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c H hH
    rcases m with _ | _ | m
    · simpa [leavesL, sumL] using leafL_sound r hpl hph hql hqh hcl hch hH
    · have h1 := leafL_sound r hpl hph hql hqh hcl hch (RBd_A r hpl hph hql hqh hH)
      have h2 := leafL_sound r hpl hph hql hqh hcl hch (RBd_B r hpl hph hql hqh hH)
      simp only [leavesL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sumL]
      push_cast; rw [add_div]
      exact add_le_add h1 h2
    · have hA' := ih (m + 1) (by omega) (c ++ [false]) (hA r ∘ H) (RBd_A r hpl hph hql hqh hH)
      have hB' := ih m (by omega) (c ++ [true]) (hB r ∘ H) (RBd_B r hpl hph hql hqh hH)
      simp only [leavesL, List.map_append, List.map_map, List.sum_append, sumL]
      push_cast; rw [add_div]
      refine add_le_add (le_of_le_of_eq hA' ?_) (le_of_le_of_eq hB' ?_)
      · congr 1; apply List.map_congr_left; intro v _; simp
      · congr 1; apply List.map_congr_left; intro v _; simp

include hpl hph hql hqh hcl hch in
/-- The bound on the subtree below `B` bounds the whole sum. -/
theorem lower_total : (sumL r 16 (hB r) : ℝ) / S ≤ ((leavesL 18).map fun v => Ψv p q v).sum := by
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hql
  have hm0 : ∀ ℓ, 0 ≤ cd (column p) ℓ := fun ℓ => (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans (hcl ℓ)
  have hΨ : ∀ w, 0 ≤ Ψv p q w := fun w => Finset.sum_nonneg fun ℓ _ => by
    have h := act_nonneg hp0 hq0 w (unitC_nonneg ℓ)
    have a0 := cd_nonneg h 0; have a1 := cd_nonneg h 1; have a2 := cd_nonneg h 2
    exact Φ3_nonneg (mul_nonneg (mul_nonneg hp0 (hm0 ℓ)) a0) (mul_nonneg (mul_nonneg hq0 (hm0 ℓ)) a1)
      (mul_nonneg (mul_nonneg hp0 (hm0 ℓ)) a2)
  have h := sumL_sound r hpl hph hql hqh hcl hch 16 [true] (hB r)
    (by simpa using RBd_B r hpl hph hql hqh (RBd_base p q))
  have hsplit : leavesL 18 = (leavesL 17).map (List.cons false) ++ (leavesL 16).map (List.cons true) := rfl
  rw [hsplit, List.map_append, List.sum_append]
  have hA0 : 0 ≤ (((leavesL 17).map (List.cons false)).map fun v => Ψv p q v).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx; exact hΨ _
  have e : (((leavesL 16).map (List.cons true)).map fun v => Ψv p q v).sum =
      ((leavesL 16).map fun v => Ψv p q ([true] ++ v)).sum := by
    rw [List.map_map]; rfl
  rw [e]
  linarith

end tree
end
end Okamoto.Golden.LCert
