import Okamoto.Cert2
import Okamoto.LCert1
import Okamoto.LogNum
import Okamoto.Low7
/-!
# Theorem 10, lower certificate: soundness of the integer computation

The logarithm bound uses `log((1+z)/(1-z)) = 2 Σ z^{2k+1}/(2k+1)` with a geometric bound for the
tail, after a reduction by a power of two.  Every operation rounds outward, so each cell term
bounds `E(p a_0, q a_1, p a_2)` from above, and the sums over the stopping tree bound the sums
over the stopping words.
-/
namespace Okamoto.Golden.LCert
noncomputable section
open Real Okamoto.Golden.Cert

/-! ### The series of `2 artanh` -/

/-- The series bound from index `j` with `n` terms and the geometric remainder. -/
def serR (ζ : ℝ) (n j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, 2 * ζ ^ (2 * (j + i) + 1) / ((2 * (j + i) + 1 : ℕ) : ℝ) +
    2 * ζ ^ (2 * (j + n) + 1) / (1 - ζ ^ 2)

lemma log_le_serR {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    log ((1 + z) / (1 - z)) ≤ serR z N 0 := by
  have hz : |z| < 1 := by rw [abs_of_nonneg hz0]; exact hz1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hz
  rw [log_div (by linarith) (by linarith)]
  set f := fun k : ℕ => (2:ℝ) * (1 / (2 * k + 1)) * z ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' N).mpr hs
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * z ^ (2 * N + 1) * (z ^ 2) ^ k)
      (2 * z ^ (2 * N + 1) / (1 - z ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (sq_nonneg z) hz2).mul_left (2 * z ^ (2 * N + 1))
    simpa [div_eq_mul_inv] using this
  have hle := hasSum_le (fun k => ?_) htail hg
  · have hsumeq : ∑ i ∈ Finset.range N, f i =
        ∑ i ∈ Finset.range N, 2 * z ^ (2 * (0 + i) + 1) / ((2 * (0 + i) + 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by simp only [f, zero_add]; push_cast; ring
    unfold serR
    rw [zero_add, ← hsumeq]
    linarith
  · simp only [f]
    have hp : z ^ (2 * (k + N) + 1) = z ^ (2 * N + 1) * (z ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; ring_nf
    push_cast
    rw [hp]
    have h1 : (1:ℝ) / (2 * ((k:ℝ) + N) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ k + N := by positivity
      linarith
    have h2 : 0 ≤ z ^ (2 * N + 1) * (z ^ 2) ^ k := by positivity
    nlinarith

/-! ### The integer series -/

lemma serAux_ge {ζ : ℝ} (hζ0 : 0 ≤ ζ) {w : ℕ} (hw : (S:ℝ) * ζ ^ 2 ≤ w) (hwS : w < S) :
    ∀ n j (t : ℕ), (S:ℝ) * ζ ^ (2 * j + 1) ≤ t → (S:ℝ) * serR ζ n j ≤ serAux n j t w := by
  have hS := S_pos
  have hwS' : (w:ℝ) < S := by exact_mod_cast hwS
  have hden : (0:ℝ) < 1 - ζ ^ 2 := by
    have : (S:ℝ) * ζ ^ 2 < S * 1 := by linarith
    have := lt_of_mul_lt_mul_left this hS.le
    linarith
  intro n
  induction n with
  | zero =>
    intro j t ht
    simp only [serR, Finset.range_zero, Finset.sum_empty, zero_add, add_zero, serAux]
    have hSw : (0:ℝ) < ((S - w : ℕ) : ℝ) := by
      rw [Nat.cast_sub hwS.le]; linarith
    have hd := divU_mul (2 * t * S) (S - w) (by omega)
    rw [Nat.cast_sub hwS.le] at hd hSw
    push_cast at hd
    -- S * (2 ζ^(2j+1) / (1-ζ²)) ≤ 2 t S / (S - w)
    have h1 : (S:ℝ) * (2 * ζ ^ (2 * j + 1) / (1 - ζ ^ 2)) ≤ 2 * t / (1 - ζ ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hden]; linarith
    have h2 : 2 * (t:ℝ) / (1 - ζ ^ 2) ≤ 2 * t * S / (S - w) := by
      rw [div_le_div_iff₀ hden hSw]
      have : (S:ℝ) - w ≤ S * (1 - ζ ^ 2) := by linarith
      have ht0 : (0:ℝ) ≤ 2 * t := by positivity
      nlinarith
    have h3 : 2 * (t:ℝ) * S / (S - w) ≤ (divU (2 * t * S) (S - w) : ℝ) := by
      rw [div_le_iff₀ hSw]; linarith
    linarith
  | succ n ih =>
    intro j t ht
    have hm : (S:ℝ) * ζ ^ (2 * (j + 1) + 1) ≤ mulU t w := by
      have hmu := mulU_ge (a := ζ ^ (2 * j + 1)) (x := ζ ^ 2) (A := t) (X := w) (by positivity)
        (by positivity) (by rw [le_div_iff₀ hS]; linarith) (by rw [le_div_iff₀ hS]; linarith)
      have e : ζ ^ (2 * (j + 1) + 1) = ζ ^ (2 * j + 1) * ζ ^ 2 := by rw [← pow_add]; ring_nf
      rw [e]
      have := (le_div_iff₀ hS).mp hmu
      linarith
    have hrec := ih (j + 1) (mulU t w) hm
    have hterm : (S:ℝ) * (2 * ζ ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤ divU (2 * t) (2 * j + 1) := by
      have hd := divU_mul (2 * t) (2 * j + 1) (by omega)
      have hpos : (0:ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]
      push_cast at hd ⊢
      linarith
    have hsplit : serR ζ (n + 1) j = 2 * ζ ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) +
        serR ζ n (j + 1) := by
      unfold serR
      rw [Finset.sum_range_succ', add_zero]
      have e1 : ∀ i, 2 * (j + (i + 1)) + 1 = 2 * (j + 1 + i) + 1 := fun i => by ring
      have e2 : 2 * (j + (n + 1)) + 1 = 2 * (j + 1 + n) + 1 := by ring
      simp only [e1, e2]
      ring
    rw [hsplit, mul_add]
    simp only [serAux]
    push_cast at hterm ⊢
    linarith

/-- `L2U/S` bounds `log 2` from above. -/
lemma log2_le_L2U : log 2 ≤ (L2U : ℝ) / S := by
  have h := (Okamoto.LogNum.log2_bounds).2
  have : (0.69314718057 : ℝ) ≤ (L2U : ℝ) / S := by
    rw [le_div_iff₀ S_pos]; unfold L2U S; norm_num
  linarith

/-- **Soundness of the logarithm bound.** -/
theorem logU_sound {a b : ℕ} (h : (logU a b).1 = true) : log ((a:ℝ) / b) ≤ ((logU a b).2 : ℝ) / S := by
  have hS := S_pos
  unfold logU at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hba⟩, hw⟩ := h
  set k := Nat.log2 (a / b) with hk
  set d := b * 2 ^ k with hd
  set z := (a - d) * S / (a + d) + 1 with hz
  set w := z * z / S + 1 with hwd
  have hab1 : a / b ≠ 0 := (Nat.div_pos hba hb).ne'
  have hk2 : 2 ^ k ≤ a / b := Nat.log2_self_le hab1
  have hda : d ≤ a := (Nat.mul_le_mul_left b hk2).trans (Nat.mul_div_le a b)
  have hd0 : 0 < d := Nat.mul_pos hb (by positivity)
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hdaR : (d:ℝ) ≤ a := by exact_mod_cast hda
  have haR : (0:ℝ) < a := lt_of_lt_of_le hdR hdaR
  -- reduction
  have hdk : (d:ℝ) = b * 2 ^ k := by rw [hd]; push_cast; ring
  have hsplit : (a:ℝ) / b = 2 ^ k * ((a:ℝ) / d) := by
    rw [hdk]; field_simp
  rw [hsplit, log_mul (by positivity) (by positivity), log_pow]
  -- the series variable
  set ζr : ℝ := ((a:ℝ) - d) / (a + d) with hζr
  have hζr0 : 0 ≤ ζr := div_nonneg (by linarith) (by linarith)
  have hratio : (1 + ζr) / (1 - ζr) = (a:ℝ) / d := by
    have had : (0:ℝ) < a + d := by linarith
    have h1 : 1 + ζr = 2 * a / (a + d) := by rw [hζr]; field_simp; ring
    have h2 : 1 - ζr = 2 * d / (a + d) := by rw [hζr]; field_simp; ring
    rw [h1, h2]; field_simp
  have hz1 : ((a - d) * S : ℕ) ≤ z * (a + d) := floor_succ_mul _ _ (by omega)
  have hzR : (S:ℝ) * ζr ≤ z := by
    have hz1'' : ((a - d : ℕ) : ℝ) * S ≤ (z:ℝ) * (a + d) := by exact_mod_cast hz1
    have hz1' : ((a:ℝ) - d) * S ≤ (z:ℝ) * (a + d) := by rwa [Nat.cast_sub hda] at hz1''
    rw [hζr, mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
  set ζ : ℝ := (z:ℝ) / S with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hζrζ : ζr ≤ ζ := by rw [hζ, le_div_iff₀ hS]; linarith
  have hwz : (S:ℝ) * ζ ^ 2 ≤ w := by
    have h1 : ((z * z : ℕ) : ℝ) ≤ (w:ℝ) * S := by
      have := floor_succ_mul (z * z) S S_pos'
      exact_mod_cast this
    push_cast at h1
    rw [hζ, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hwR : (w:ℝ) < S := by exact_mod_cast hw
  have hζ1 : ζ < 1 := by
    have : (S:ℝ) * ζ ^ 2 < S * 1 := by linarith
    have h2 : ζ ^ 2 < 1 := lt_of_mul_lt_mul_left this hS.le
    nlinarith
  have hζr1 : ζr < 1 := lt_of_le_of_lt hζrζ hζ1
  have hlogd : log ((a:ℝ) / d) ≤ serR ζ NS 0 := by
    rw [← hratio]
    refine le_trans (log_le_log (div_pos (by linarith) (by linarith)) ?_) (log_le_serR hζ0 hζ1 NS)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hser := serAux_ge hζ0 hwz hw NS 0 z (le_of_eq (by rw [hζ]; simp only [mul_zero, zero_add, pow_one]; field_simp))
  have h2 := log2_le_L2U
  rw [le_div_iff₀ hS]
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  have : (k:ℝ) * log 2 ≤ k * ((L2U : ℝ) / S) := mul_le_mul_of_nonneg_left h2 hk0
  have e : (k:ℝ) * ((L2U : ℝ) / S) * S = k * L2U := by field_simp
  nlinarith

/-! ### One cell -/

lemma Φ3_eq (a b c : ℝ) : Φ3 a b c = a * (log (a + b + c) - log a) +
    b * (log (a + b + c) - log b) + c * (log (a + b + c) - log c) := by
  unfold Φ3 negMulLog; ring

lemma tU_ge {a x : ℝ} {A X : ℕ} (ha : 0 ≤ a) (hx : 0 ≤ x) (haA : a ≤ A / S) (hxX : x ≤ X / S) :
    a * x ≤ (tU A X : ℝ) / S := by
  unfold tU
  split_ifs with h
  · subst h
    have : x = 0 := le_antisymm (by simpa using hxX) hx
    simp [this]
  · exact mulU_ge ha hx haA hxX

lemma term_sound {t T : ℝ} {th tl Th : ℕ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hth : t ≤ th / S)
    (htl : (tl : ℝ) / S ≤ t) (hTh : T ≤ Th / S) (hok : (termU th tl Th).1 = true) :
    t * (log T - log t) ≤ ((termU th tl Th).2 : ℝ) / S := by
  have hS := S_pos
  unfold termU at hok ⊢
  split_ifs with h0
  · subst h0
    have : t = 0 := le_antisymm (by simpa using hth) ht0
    simp [this]
  · simp only [h0, if_false] at hok
    have hl := logU_sound hok
    unfold logU at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨htl0, htlT⟩, -⟩ := hok
    have htlR : (0:ℝ) < tl := by exact_mod_cast htl0
    have htpos : 0 < t := lt_of_lt_of_le (div_pos htlR hS) htl
    have hTpos : 0 < T := lt_of_lt_of_le htpos htT
    have hlog0 : 0 ≤ log T - log t := by linarith [log_le_log htpos htT]
    have hlog : log T - log t ≤ ((logU Th tl).2 : ℝ) / S := by
      rw [← log_div hTpos.ne' htpos.ne']
      refine le_trans (log_le_log (div_pos hTpos htpos) ?_) hl
      calc T / t ≤ ((Th : ℝ) / S) / ((tl : ℝ) / S) :=
            div_le_div₀ (by positivity) hTh (div_pos htlR hS) htl
        _ = (Th : ℝ) / tl := by field_simp
    exact mulU_ge ht0 hlog0 hth hlog

/-- Enclosure of a column by an integer cell. -/
def Bd (L : Lf) (x : Col) : Prop :=
  (∀ i, (v7get L.lo i : ℝ) / S ≤ cd x i) ∧ (∀ i, cd x i ≤ (v7get L.hi i : ℝ) / S)

/-- The cell term of a word. -/
def Φv (p q : ℝ) (w : Word) : ℝ :=
  Φ3 (p * (act p q w (column p)).1) (q * (act p q w (column p)).2.1)
    (p * (act p q w (column p)).2.2.1)

section model
variable (r : Prm) {p q : ℝ} (hpl : (r.Pl : ℝ) / S ≤ p) (hph : p ≤ (r.Ph : ℝ) / S)
  (hql : (r.Ql : ℝ) / S ≤ q) (hqh : q ≤ (r.Qh : ℝ) / S)

lemma Bd_nonneg {L : Lf} {x : Col} (hB : Bd L x) (i : Fin 7) : 0 ≤ cd x i :=
  (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans (hB.1 i)

include hpl hph hql hqh in
lemma leaf_sound {L : Lf} {x : Col} (hB : Bd L x) (hok : (leafE r L).1 = true) :
    Φ3 (p * x.1) (q * x.2.1) (p * x.2.2.1) ≤ ((leafE r L).2 : ℝ) / S := by
  have hS := S_pos
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) hS.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) hS.le).trans hql
  have hx0 : 0 ≤ x.1 := Bd_nonneg hB 0
  have hx1 : 0 ≤ x.2.1 := Bd_nonneg hB 1
  have hx2 : 0 ≤ x.2.2.1 := Bd_nonneg hB 2
  have ha : p * x.1 ≤ (tU r.Ph L.hi.1 : ℝ) / S := tU_ge hp0 hx0 hph (hB.2 0)
  have hb : q * x.2.1 ≤ (tU r.Qh L.hi.2.1 : ℝ) / S := tU_ge hq0 hx1 hqh (hB.2 1)
  have hc : p * x.2.2.1 ≤ (tU r.Ph L.hi.2.2.1 : ℝ) / S := tU_ge hp0 hx2 hph (hB.2 2)
  have hal : (mulD r.Pl L.lo.1 : ℝ) / S ≤ p * x.1 := mulD_le hpl (hB.1 0)
  have hbl : (mulD r.Ql L.lo.2.1 : ℝ) / S ≤ q * x.2.1 := mulD_le hql (hB.1 1)
  have hcl : (mulD r.Pl L.lo.2.2.1 : ℝ) / S ≤ p * x.2.2.1 := mulD_le hpl (hB.1 2)
  unfold leafE at hok ⊢
  simp only at hok ⊢
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    rw [h1] at hb; rw [h2] at hc
    have e1 : q * x.2.1 = 0 := le_antisymm (by simpa using hb) (mul_nonneg hq0 hx1)
    have e2 : p * x.2.2.1 = 0 := le_antisymm (by simpa using hc) (mul_nonneg hp0 hx2)
    rw [e1, e2]; simp [Φ3]
  · rw [if_neg h] at hok
    simp only [addE, Bool.and_eq_true] at hok ⊢
    obtain ⟨⟨k1, k2⟩, k3⟩ := hok
    set T := p * x.1 + q * x.2.1 + p * x.2.2.1
    have hT : T ≤ ((tU r.Ph L.hi.1 + tU r.Qh L.hi.2.1 + tU r.Ph L.hi.2.2.1 :
        ℕ) : ℝ) / S := by
      push_cast; rw [add_div, add_div]; linarith
    have n0 := mul_nonneg hp0 hx0
    have n1 := mul_nonneg hq0 hx1
    have n2 := mul_nonneg hp0 hx2
    have t1 := term_sound n0 (by linarith) ha hal hT k1
    have t2 := term_sound n1 (by linarith) hb hbl hT k2
    have t3 := term_sound n2 (by linarith) hc hcl hT k3
    rw [Φ3_eq]
    push_cast
    rw [add_div, add_div]
    exact add_le_add (add_le_add t1 t2) t3

include hpl hph hql hqh in
lemma gA_sound {L : Lf} {x : Col} (hB : Bd L x) : Bd (gA r L) (stepA p q x) := by
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hql
  have hx : ∀ i, 0 ≤ cd x i := Bd_nonneg hB
  obtain ⟨hlo, hhi⟩ := hB
  refine ⟨forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_, forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · show ((mulD r.Pl (v7get L.lo 0) + mulD r.Ql (v7get L.lo 1) + mulD r.Pl (v7get L.lo 2) : ℕ) :
      ℝ) / S ≤ p * cd x 0 + q * cd x 1 + p * cd x 2
    have h1 := mulD_le hpl (hlo 0); have h2 := mulD_le hql (hlo 1)
    have h3 := mulD_le hpl (hlo 2)
    push_cast; rw [add_div, add_div]; linarith
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show (mulD r.Pl (v7get L.lo 5) : ℝ) / S ≤ p * cd x 5
    exact mulD_le hpl (hlo 5)
  · show (v7get L.lo 6 : ℝ) / S ≤ cd x 6
    exact hlo 6
  · show ((mulD r.Pl (v7get L.lo 3) + mulD r.Ql (v7get L.lo 4) + mulD r.Pl (v7get L.lo 0) : ℕ) :
      ℝ) / S ≤ p * cd x 3 + q * cd x 4 + p * cd x 0
    have h1 := mulD_le hpl (hlo 3); have h2 := mulD_le hql (hlo 4)
    have h3 := mulD_le hpl (hlo 0)
    push_cast; rw [add_div, add_div]; linarith
  · show (v7get L.lo 0 : ℝ) / S ≤ cd x 0
    exact hlo 0
  · show p * cd x 0 + q * cd x 1 + p * cd x 2 ≤
      ((mulU r.Ph (v7get L.hi 0) + mulU r.Qh (v7get L.hi 1) + mulU r.Ph (v7get L.hi 2) : ℕ) :
        ℝ) / S
    have h1 := mulU_ge hp0 (hx 0) hph (hhi 0); have h2 := mulU_ge hq0 (hx 1) hqh (hhi 1)
    have h3 := mulU_ge hp0 (hx 2) hph (hhi 2)
    push_cast; rw [add_div, add_div]; linarith
  · show (0:ℝ) ≤ ((0 : ℕ) : ℝ) / S; simp
  · show (0:ℝ) ≤ ((0 : ℕ) : ℝ) / S; simp
  · show p * cd x 5 ≤ ((mulU r.Ph (v7get L.hi 5) : ℕ) : ℝ) / S
    exact mulU_ge hp0 (hx 5) hph (hhi 5)
  · show cd x 6 ≤ (v7get L.hi 6 : ℝ) / S
    exact hhi 6
  · show p * cd x 3 + q * cd x 4 + p * cd x 0 ≤
      ((mulU r.Ph (v7get L.hi 3) + mulU r.Qh (v7get L.hi 4) + mulU r.Ph (v7get L.hi 0) : ℕ) :
        ℝ) / S
    have h1 := mulU_ge hp0 (hx 3) hph (hhi 3); have h2 := mulU_ge hq0 (hx 4) hqh (hhi 4)
    have h3 := mulU_ge hp0 (hx 0) hph (hhi 0)
    push_cast; rw [add_div, add_div]; linarith
  · show cd x 0 ≤ (v7get L.hi 0 : ℝ) / S
    exact hhi 0

include hpl hph hql hqh in
lemma gB_sound {L : Lf} {x : Col} (hB : Bd L x) : Bd (gB r L) (stepB p q x) := by
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hpl
  have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) S_pos.le).trans hql
  have hx : ∀ i, 0 ≤ cd x i := Bd_nonneg hB
  obtain ⟨hlo, hhi⟩ := hB
  refine ⟨forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_, forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · show ((mulD r.Pl (mulD r.Pl (v7get L.lo 3 + v7get L.lo 0)) +
        mulD r.Pl (mulD r.Ql (v7get L.lo 4)) : ℕ) : ℝ) / S ≤
        p ^ 2 * (cd x 3 + cd x 0) + p * q * cd x 4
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
  · show (mulD r.Pl (mulD r.Pl (v7get L.lo 0) + mulD r.Ql (v7get L.lo 1) +
        mulD r.Pl (v7get L.lo 2)) : ℝ) / S ≤ p * (p * cd x 0 + q * cd x 1 + p * cd x 2)
    have h3 : ((mulD r.Pl (v7get L.lo 0) + mulD r.Ql (v7get L.lo 1) + mulD r.Pl (v7get L.lo 2) :
        ℕ) : ℝ) / S ≤ p * cd x 0 + q * cd x 1 + p * cd x 2 := by
      have := mulD_le hpl (hlo 0); have := mulD_le hql (hlo 1); have := mulD_le hpl (hlo 2)
      push_cast; rw [add_div, add_div]; linarith
    exact mulD_le hpl h3
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show ((0 : ℕ) : ℝ) / S ≤ 0; simp
  · show p ^ 2 * (cd x 3 + cd x 0) + p * q * cd x 4 ≤
      ((mulU r.Ph (mulU r.Ph (v7get L.hi 3 + v7get L.hi 0)) +
        mulU r.Ph (mulU r.Qh (v7get L.hi 4)) : ℕ) : ℝ) / S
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
      (mulU r.Ph (mulU r.Ph (v7get L.hi 0) + mulU r.Qh (v7get L.hi 1) +
        mulU r.Ph (v7get L.hi 2)) : ℝ) / S
    have h3 : p * cd x 0 + q * cd x 1 + p * cd x 2 ≤
        ((mulU r.Ph (v7get L.hi 0) + mulU r.Qh (v7get L.hi 1) + mulU r.Ph (v7get L.hi 2) : ℕ) :
          ℝ) / S := by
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

end model

/-! ### Induction along the stopping tree -/

lemma addE_ok (x y : Bool × Nat) : (addE x y).1 = true ↔ x.1 = true ∧ y.1 = true := by
  simp [addE]

theorem sumE_sound (r : Prm) {p q : ℝ} (hpl : (r.Pl : ℝ) / S ≤ p) (hph : p ≤ (r.Ph : ℝ) / S)
    (hql : (r.Ql : ℝ) / S ≤ q) (hqh : q ≤ (r.Qh : ℝ) / S)
    (hbase : Bd (base r) (column p)) (m : ℕ) : ∀ (c : Word) (H : Lf → Lf),
    (∀ v L, Bd L (act p q v (column p)) → Bd (H L) (act p q (c ++ v) (column p))) →
    (sumE r m H).1 = true →
    ((leavesL m).map fun v => Φv p q (c ++ v)).sum ≤ ((sumE r m H).2 : ℝ) / S := by
  have hleaf : ∀ (w : Word) (L : Lf), Bd L (act p q w (column p)) → (leafE r L).1 = true →
      Φv p q w ≤ ((leafE r L).2 : ℝ) / S := fun w L hB hok =>
    leaf_sound r hpl hph hql hqh hB hok
  have hbase' : Bd (base r) (act p q [] (column p)) := hbase
  have hrepA : ∀ v L, Bd L (act p q v (column p)) →
      Bd (gA r L) (act p q (false :: v) (column p)) := by
    intro v L hB
    rw [Cert.act_cons_false]
    exact gA_sound r hpl hph hql hqh hB
  have hrepB : ∀ v L, Bd L (act p q v (column p)) →
      Bd (gB r L) (act p q (true :: v) (column p)) := by
    intro v L hB
    rw [Cert.act_cons_true]
    exact gB_sound r hpl hph hql hqh hB
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c H hH hok
    rcases m with _ | _ | m
    · have h := hleaf (c ++ []) (H (base r)) (hH [] (base r) hbase') hok
      simpa [leavesL, sumE] using h
    · simp only [sumE, addE_ok] at hok
      have h1 := hleaf (c ++ [false]) (H (gA r (base r))) (hH [false] _ (hrepA [] _ hbase')) hok.1
      have h2 := hleaf (c ++ [true]) (H (gB r (base r))) (hH [true] _ (hrepB [] _ hbase')) hok.2
      simp only [leavesL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        sumE, addE]
      push_cast; rw [add_div]
      exact add_le_add h1 h2
    · simp only [sumE, addE_ok] at hok
      have hA := ih (m + 1) (by omega) (c ++ [false]) (fun l => H (gA r l))
        (fun v L hB => by
          have := hH (false :: v) _ (hrepA v L hB)
          simpa using this) hok.1
      have hB := ih m (by omega) (c ++ [true]) (fun l => H (gB r l))
        (fun v L hB => by
          have := hH (true :: v) _ (hrepB v L hB)
          simpa using this) hok.2
      simp only [leavesL, List.map_append, List.map_map, List.sum_append, sumE, addE]
      push_cast; rw [add_div]
      refine add_le_add (le_of_eq_of_le ?_ hA) (le_of_eq_of_le ?_ hB)
      · congr 1; apply List.map_congr_left; intro v _; simp
      · congr 1; apply List.map_congr_left; intro v _; simp

end
end Okamoto.Golden.LCert
