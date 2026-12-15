import Okamoto.Supremum
import Okamoto.UpperMain
import Mathlib.NumberTheory.Real.Irrational

/-! # Theorem 10, two-sided error at the golden parameter

`U_N = max(1, max_P F(P, H_e))` is the finite maximum of Lemma 5.  If
`H_e - I_* ≤ E` for every law on `N`-blocks, then
`0 ≤ U_N - dim_H G_a ≤ E / (N log(1/a))`.

At `g² + g = 1` translations of words lie in `ℤ[g]`; under the conjugation
`g ↦ -1-g` a word of cost `ℓ = N + 2k` has translation of modulus at most
`β^{ℓ+3}`, `β = 1 + g = 1/g`.  The norm `x² - xy - y²` of a nonzero element is
a nonzero integer, so distinct translations of cost `ℓ` are `g^{ℓ+3}/2` apart.
A grid cell of width `s ≤ g^{3N}/20` therefore meets at most `9` exact maps of
each cost, `9(N+1)` in all, and `I_* ≥ H_e - log(9(N+1))`. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

variable {a : ℝ}

/-! ## The error reduction -/

/-- `U_N = max(1, max_P F(P, H_e(P)))`. -/
def UN (a : ℝ) (N : ℕ) : ℝ := max 1 (sSup (FP a N '' stdSimplex ℝ (Fin N → Digit)))

lemma ent_blockSys_comp (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    {β : Type*} [DecidableEq β] (f : (Fin N → Digit) → β) :
    ent (blockSys ha12 ha1 hN P hP h1).p (fun ω => f ω.1) = ent P f := by
  have hm : ∀ x, mass (blockSys ha12 ha1 hN P hP h1).p (fun ω : BAlph P => ω.1) x =
      mass P id x := by
    intro x
    rw [mass_eq_sum_ind, mass_eq_sum_ind]
    exact sum_BAlph hP (fun ω => if ω = x then 1 else 0)
  exact ent_comp_eq hm f

lemma chi_eq_Yb (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) :
    (blockSys ha12 ha1 hN P hP h1).chi = Yb a P := by
  rw [chi_blockSys]; rfl

/-- **Error reduction**: a uniform bound `min(H_e, Y) - I_* ≤ E` gives
`0 ≤ U_N - dim_H G_a ≤ E / (N log (1/a))`. -/
theorem UN_error (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ (P : (Fin N → Digit) → ℝ) (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1),
      min (ent P (emap a)) (blockSys ha12 ha1 hN P hP h1).chi - E ≤
        (blockSys ha12 ha1 hN P hP h1).Istar) :
    0 ≤ UN a N - hdim a ∧ UN a N - hdim a ≤ E / (N * log (1/a)) := by
  obtain ⟨P, hPs, hmax, hup⟩ := lemma5_upper ha12 ha1 hN
  have hUN : UN a N = max 1 (FP a N P) := by
    unfold UN; congr 1
    exact IsGreatest.csSup_eq ⟨⟨P, hPs, rfl⟩, by rintro _ ⟨P', hP', rfl⟩; exact hmax P' hP'⟩
  have hl : 0 < log (1/a) := log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨by linarith, ha1⟩)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hNl : 0 < N * log (1/a) := mul_pos hN0 hl
  refine ⟨by rw [hUN]; linarith, ?_⟩
  rw [hUN]
  rcases le_total (FP a N P) 1 with hle | hgt
  · rw [max_eq_left hle]
    have := hdim_ge ha12 ha1
    have : 0 ≤ E / (N * log (1/a)) := div_nonneg hE hNl.le
    linarith
  rw [max_eq_right hgt]
  haveI : Nonempty (BAlph P) := nonempty_BAlph hPs.2
  have hlow := (lemma5_lower ha12 ha1 hN hPs.1 hPs.2).2
  rw [chi_eq_Yb] at hlow
  have hI := h P hPs.1 hPs.2
  rw [chi_eq_Yb] at hI
  set I := (blockSys ha12 ha1 hN P hPs.1 hPs.2).Istar
  have hY := (Yb_bounds ha12 ha1 hPs).1
  have hY0 : 0 < Yb a P := hNl.trans_le hY
  have hX0 : 0 < X N := X_pos (by omega)
  unfold FP
  unfold Ffun at hlow ⊢
  set Y := Yb a P
  set c := max 0 (1 / Y - 1 / X N)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hcY : c ≤ 1 / Y := max_le (by positivity) (by have := one_div_pos.mpr hX0; linarith)
  have hmin : min (ent P (emap a)) Y - min I Y ≤ E := by
    have h2 : min (ent P (emap a)) Y ≤ min (I + E) Y :=
      le_min (by linarith) (min_le_right _ _)
    have h3 : min (I + E) Y ≤ min I Y + E := by
      rcases le_total I Y with h | h
      · rw [min_eq_left h]; exact min_le_left _ _
      · rw [min_eq_right h]; linarith [min_le_right (I + E) Y]
    linarith
  have hk1 : c * (min (ent P (emap a)) Y - min I Y) ≤ c * E := mul_le_mul_of_nonneg_left hmin hc0
  have hk2 : c * E ≤ 1 / Y * E := mul_le_mul_of_nonneg_right hcY hE
  have hk3 : 1 / Y * E ≤ E / (N * log (1/a)) := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left hE hNl hY
  nlinarith

open Classical in
/-- First-block information dominates the exact-map entropy, up to the log of
the number of exact maps that a grid cell can see. -/
theorem frate_ge_emap (ha12 : 1/2 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) [Nonempty (BAlph P)]
    {s : ℝ} (hs : 0 < s) {K : ℕ} (hK : 0 < K)
    (hcount : ∀ (b : ℝ) (c : ℤ), ((univ.filter (fun ω : Fin N → Digit =>
      ∃ y ∈ Set.Icc (0:ℝ) 1, ⌊(V a (List.ofFn ω) y + b) / s⌋ = c)).image (emap a)).card ≤ K) :
    ent P (emap a) - log K ≤ (blockSys ha12 ha1 hN P hP h1).frate s := by
  classical
  set Sy := blockSys ha12 ha1 hN P hP h1
  refine ge_of_tendsto (Sy.tendsto_J1 hs) (Eventually.of_forall fun m => ?_)
  unfold AffSys.J1 Jinfo
  refine le_intervalAvg hs (intervalIntegrable_minfo_lab (Sy.prodW_cons_nonneg m)
    (Sy.prodW_cons_sum m) s 0 s) fun b => ?_
  have hfst : ent (prodW Sy.p (iidP Sy.p m)) (fun q => emap a q.1.1) = ent P (emap a) := by
    have e := ent_prodW_fst (P₁ := Sy.p) (iidP_sum Sy.p_sum m)
      (fun ω : BAlph P => emap a ω.1)
    rw [e, ent_blockSys_comp]
  set P' := prodW Sy.p (iidP Sy.p m)
  set U : BAlph P × (Fin m → BAlph P) → ℝ := fun q => Sy.u q.1 + Sy.l q.1 * Sy.Tvar m q.2
  set Ef : BAlph P × (Fin m → BAlph P) → ℝ × ℝ := fun q => emap a q.1.1
  set Sb : ℤ → Finset (ℝ × ℝ) := fun c => (univ.filter (fun ω : Fin N → Digit =>
      ∃ y ∈ Set.Icc (0:ℝ) 1, ⌊(V a (List.ofFn ω) y + b) / s⌋ = c)).image (emap a)
  have hXY : ∀ q, 0 < P' q → Ef q ∈ Sb (lab U s b q) := by
    intro q _
    refine mem_image.mpr ⟨q.1.1, mem_filter.mpr ⟨mem_univ _, Sy.Tvar m q.2, Sy.Tvar_mem m q.2,
      ?_⟩, rfl⟩
    simp only [lab, U, Sy, blockSys]; rw [← V_affine]
  have hpr := ent_pr_le_add_sum_log (Sy.prodW_cons_nonneg m) (Sy.prodW_cons_sum m)
    (fun _ => K) (fun _ => hK) Sb (fun c => hcount b c) hXY
  rw [← Finset.sum_mul, Sy.prodW_cons_sum m, one_mul] at hpr
  have hmi : minfo P' Ef (lab U s b) ≤ minfo P' (fun q => q.1) (lab U s b) := by
    rw [minfo_comm, minfo_comm P' (fun q => q.1)]
    exact minfo_comp_le (Sy.prodW_cons_nonneg m) (Sy.prodW_cons_sum m)
      (fun ω : BAlph P => emap a ω.1)
  have hpr' : ent P' (pr Ef (lab U s b)) ≤ ent P' (lab U s b) + log K := hpr
  unfold minfo at hmi ⊢
  linarith

/-! ## Arithmetic of `ℤ[g]` -/

/-- Integer coordinates of the translation of a word in the basis `1, g`. -/
def tx : Block → ℤ × ℤ
  | [] => (0, 0)
  | i :: w => if i = 0 then ((tx w).2, (tx w).1 - (tx w).2)
      else if i = 1 then ((tx w).1 - 2*(tx w).2, 1 - 2*(tx w).1 + 3*(tx w).2)
      else (1 + (tx w).2, (tx w).1 - 1 - (tx w).2)

lemma V_tx {c : ℝ} (hc : c^2 + c = 1) (w : Block) :
    V c w 0 = (tx w).1 + (tx w).2 * c := by
  induction w with
  | nil => simp [V, tx]
  | cons i w ih =>
    simp only [V, tx]
    rw [ih]
    fin_cases i <;> simp [vert] <;> grind

/-- The cost `ℓ = n + 2k` of a word with `k` middle letters. -/
def cst (w : Block) : ℕ := w.length + 2 * mid w

lemma mid_cons (i : Digit) (w : Block) : mid (i :: w) = if i = 1 then mid w + 1 else mid w := rfl

lemma V_cons0 (c : ℝ) (w : Block) : V c ((0:Digit) :: w) 0 = c * V c w 0 := by simp [V, vert]
lemma V_cons1 (c : ℝ) (w : Block) :
    V c ((1:Digit) :: w) 0 = c + (1 - 2*c) * V c w 0 := by simp [V, vert]
lemma V_cons2 (c : ℝ) (w : Block) :
    V c ((2:Digit) :: w) 0 = 1 - c + c * V c w 0 := by simp [V, vert]
lemma cst_cons0 (w : Block) : cst ((0:Digit) :: w) = cst w + 1 := by
  simp [cst, mid_cons]; ring
lemma cst_cons1 (w : Block) : cst ((1:Digit) :: w) = cst w + 3 := by
  simp [cst, mid_cons]; ring
lemma cst_cons2 (w : Block) : cst ((2:Digit) :: w) = cst w + 1 := by
  simp [cst, mid_cons]; ring
lemma digit_cases (i : Digit) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

section Golden

variable {g : ℝ} (hg : 0 < g) (he : g^2 + g = 1)
include hg he

lemma gb' : 0.618 < g ∧ g < 0.6181 := by constructor <;> nlinarith

lemma g_irr : Irrational g := by
  obtain ⟨g1, g2⟩ := gb' hg he
  have h5 : √5 = 2*g + 1 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]; linarith
  have hi : Irrational ((√((5:ℕ):ℝ) - ((1:ℕ):ℝ)) / ((2:ℕ):ℝ)) :=
    ((Nat.Prime.irrational_sqrt Nat.prime_five).sub_natCast 1).div_natCast (by norm_num)
  have e : (√((5:ℕ):ℝ) - ((1:ℕ):ℝ)) / ((2:ℕ):ℝ) = g := by
    push_cast; rw [h5]; ring
  rwa [e] at hi

lemma gc_irr : Irrational (-1 - g) := by
  have := (g_irr hg he).neg.sub_intCast 1
  have e : -g - ((1:ℤ):ℝ) = -1 - g := by push_cast; ring
  rwa [e] at this

omit hg he in
lemma lin_ne_zero {c : ℝ} (hc : Irrational c) {x y : ℤ} (h : (x, y) ≠ (0, 0)) :
    (x:ℝ) + y * c ≠ 0 := by
  intro h0
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by simpa using h0
    exact h (by simp [hx])
  · have hy' : (y:ℝ) ≠ 0 := by exact_mod_cast hy
    exact hc.ne_rational (-x) y (by push_cast; field_simp; linarith)

/-- The norm of a nonzero element of `ℤ[g]` is a nonzero integer. -/
lemma norm_ge_one {x y : ℤ} (h : (x, y) ≠ (0, 0)) :
    1 ≤ |((x:ℝ) + y * g) * (x + y * (-1 - g))| := by
  have e : ((x:ℝ) + y * g) * (x + y * (-1 - g)) = ((x^2 - x*y - y^2 : ℤ) : ℝ) := by
    push_cast; linear_combination (-(y:ℝ)^2) * he
  have hne : x^2 - x*y - y^2 ≠ 0 := by
    intro h0
    have : ((x:ℝ) + y * g) * (x + y * (-1 - g)) = 0 := by rw [e]; exact_mod_cast h0
    rcases mul_eq_zero.mp this with h1 | h1
    · exact lin_ne_zero (g_irr hg he) h h1
    · exact lin_ne_zero (gc_irr hg he) h h1
  rw [e, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne

/-- The conjugate translation has modulus at most `β^{ℓ+3} - β^3`. -/
lemma conj_bound (w : Block) :
    |V (-1 - g) w 0| ≤ (1 + g)^(cst w + 3) - (1 + g)^3 := by
  obtain ⟨g1, g2⟩ := gb' hg he
  set B := 1 + g with hB
  have hB1 : 1 < B := by linarith
  have hB2 : B^2 = B + 1 := by rw [hB]; nlinarith
  induction w with
  | nil => simp [V, cst, mid]
  | cons i w ih =>
    have hP : (1:ℝ) ≤ B^(cst w + 3) := one_le_pow₀ hB1.le
    have hB3 : B^3 = 2*B + 1 := by nlinarith
    have hB4 : B^4 = 3*B + 2 := by nlinarith
    have hB6 : B^6 = 8*B + 5 := by nlinarith
    have hgB : |(-1 - g)| = B := by rw [abs_of_neg (by linarith)]; ring
    rcases digit_cases i with rfl | rfl | rfl
    · rw [V_cons0, cst_cons0, show cst w + 1 + 3 = (cst w + 3) + 1 by ring, pow_succ, abs_mul, hgB]
      nlinarith [abs_nonneg (V (-1 - g) w 0)]
    · rw [V_cons1, cst_cons1, show cst w + 3 + 3 = (cst w + 3) + 3 by ring, pow_add]
      have ht := abs_add_le (-1 - g) ((1 - 2 * (-1 - g)) * V (-1 - g) w 0)
      rw [abs_mul, show |(1 - 2 * (-1 - g))| = 2*B + 1 by rw [abs_of_pos (by linarith)]; ring,
        hgB] at ht
      nlinarith [abs_nonneg (V (-1 - g) w 0)]
    · rw [V_cons2, cst_cons2, show cst w + 1 + 3 = (cst w + 3) + 1 by ring, pow_succ]
      have ht := abs_add_le (1 - (-1 - g)) ((-1 - g) * V (-1 - g) w 0)
      rw [abs_mul, show |(1 - (-1 - g))| = B + 1 by rw [abs_of_pos (by linarith)]; ring,
        hgB] at ht
      nlinarith [abs_nonneg (V (-1 - g) w 0)]

/-- Distinct translations of the same cost are at least `g^{ℓ+3}/2` apart. -/
lemma spacing {w v : Block} (hc : cst w = cst v) (hne : V g w 0 ≠ V g v 0) :
    g^(cst w + 3) / 2 ≤ |V g w 0 - V g v 0| := by
  obtain ⟨g1, g2⟩ := gb' hg he
  have hc' : (-1 - g)^2 + (-1 - g) = 1 := by linear_combination he
  set x := (tx w).1 - (tx v).1
  set y := (tx w).2 - (tx v).2
  have ed : V g w 0 - V g v 0 = x + y * g := by
    rw [V_tx he, V_tx he]; simp only [x, y]; push_cast; ring
  have ed' : V (-1 - g) w 0 - V (-1 - g) v 0 = x + y * (-1 - g) := by
    rw [V_tx hc', V_tx hc']; simp only [x, y]; push_cast; ring
  have hxy : (x, y) ≠ (0, 0) := by
    intro h0
    simp only [Prod.mk.injEq] at h0
    apply hne
    have : V g w 0 - V g v 0 = 0 := by rw [ed, h0.1, h0.2]; simp
    linarith
  have hn := norm_ge_one hg he hxy
  rw [← ed, ← ed', abs_mul] at hn
  have hw := conj_bound hg he w
  have hv := conj_bound hg he v
  rw [← hc] at hv
  set B := 1 + g
  have hB1 : 0 < B := by linarith
  have hd : |V (-1 - g) w 0 - V (-1 - g) v 0| ≤ 2 * B^(cst w + 3) := by
    have := abs_sub (V (-1 - g) w 0) (V (-1 - g) v 0)
    have : 0 ≤ B^3 := by positivity
    linarith
  have hgB : g * B = 1 := by simp only [B]; linarith [he]
  have hgk : g^(cst w + 3) * B^(cst w + 3) = 1 := by rw [← mul_pow, hgB, one_pow]
  have hpos : 0 < B^(cst w + 3) := pow_pos hB1 _
  set D := |V g w 0 - V g v 0|
  have hD : 0 ≤ D := abs_nonneg _
  -- 1 ≤ D * |δ'| ≤ D * 2 B^{ℓ+3}
  have h1 : 1 ≤ D * (2 * B^(cst w + 3)) :=
    hn.trans (mul_le_mul_of_nonneg_left hd hD)
  nlinarith

/-- The golden slope: `sl g w = (-1)^k g^{n+2k}`. -/
lemma sl_gold (w : Block) : sl g w = (-1)^(mid w) * g^(cst w) := by
  induction w with
  | nil => simp [sl, cst, mid]
  | cons i w ih =>
    simp only [sl, ih, cst, mid_cons, List.length_cons]
    have h3 : 1 - 2*g = -g^3 := by nlinarith
    fin_cases i <;> simp [coeff, h3] <;> ring

omit hg he in
/-- Points of an interval with pairwise gaps `≥ δ` number at most `9` when `L < 9δ`. -/
lemma card_spaced {T : Finset ℝ} {A L δ : ℝ} (hδ : 0 < δ) (hL : L < 9 * δ)
    (hT : ∀ t ∈ T, A ≤ t ∧ t ≤ A + L) (hsp : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → δ ≤ |t - t'|) :
    T.card ≤ 9 := by
  have := Finset.card_le_card_of_injOn (fun t => ⌊(t - A) / δ⌋₊) (s := T) (t := Finset.range 9) ?_ ?_
  · simpa using this
  · intro t ht
    have h := hT t ht
    simp only [coe_range, Set.mem_Iio]
    have : (t - A) / δ < 9 := by rw [div_lt_iff₀ hδ]; linarith
    exact (Nat.floor_lt (div_nonneg (by linarith) hδ.le)).mpr (by exact_mod_cast this)
  · intro t ht t' ht' heq
    by_contra hne
    have hd := hsp t ht t' ht' hne
    have h1 := hT t ht
    have h2 := hT t' ht'
    simp only at heq
    have a1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr h1.1) hδ.le)
    have a2 := Nat.lt_floor_add_one ((t - A) / δ)
    have b1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr h2.1) hδ.le)
    have b2 := Nat.lt_floor_add_one ((t' - A) / δ)
    rw [heq] at a1 a2
    rw [le_div_iff₀ hδ] at a1 b1
    rw [div_lt_iff₀ hδ] at a2 b2
    rcases abs_cases (t - t') with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith

open Classical in
/-- A grid cell of width `s ≤ g^{3N}/20` sees at most `9(N+1)` exact maps of
length `N`. -/
theorem gold_count {N : ℕ} {s : ℝ} (hs : 0 < s) (hsN : s ≤ g^(3*N) / 20) (b : ℝ) (c : ℤ) :
    ((univ.filter (fun ω : Fin N → Digit =>
      ∃ y ∈ Set.Icc (0:ℝ) 1, ⌊(V g (List.ofFn ω) y + b) / s⌋ = c)).image (emap g)).card ≤
        9 * (N + 1) := by
  classical
  obtain ⟨g1, g2⟩ := gb' hg he
  set F := univ.filter (fun ω : Fin N → Digit =>
      ∃ y ∈ Set.Icc (0:ℝ) 1, ⌊(V g (List.ofFn ω) y + b) / s⌋ = c)
  have hmid : ∀ ω : Fin N → Digit, mid (List.ofFn ω) ∈ range (N+1) := fun ω =>
    mem_range.mpr (Nat.lt_succ_of_le ((mid_le _).trans (by simp)))
  set Sl : ℕ → ℝ := fun k => (-1)^k * g^(N + 2*k)
  have hmaps : ∀ e ∈ F.image (emap g), ∃ k ∈ range (N+1), e.1 = Sl k := by
    intro e he'
    obtain ⟨ω, _, rfl⟩ := mem_image.mp he'
    refine ⟨mid (List.ofFn ω), hmid ω, ?_⟩
    simp only [emap, Sl, sl_gold hg he, cst, List.length_ofFn]
  have hcover : F.image (emap g) ⊆ (range (N+1)).biUnion
      (fun k => (F.image (emap g)).filter (fun e => e.1 = Sl k)) := by
    intro e he'
    obtain ⟨k, hk, hek⟩ := hmaps e he'
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨he', hek⟩⟩
  refine (card_le_card hcover).trans ((card_biUnion_le).trans ?_)
  calc ∑ k ∈ range (N+1), ((F.image (emap g)).filter (fun e => e.1 = Sl k)).card
      ≤ ∑ _k ∈ range (N+1), 9 := sum_le_sum fun k hk => ?_
    _ = 9 * (N + 1) := by rw [sum_const, card_range, smul_eq_mul]; ring
  -- the maps of a fixed cost
  set G := (F.image (emap g)).filter (fun e => e.1 = Sl k)
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  set ℓ := N + 2 * k
  have hℓ : ℓ ≤ 3 * N := by omega
  set lam := Sl k
  have hlam : |lam| = g^ℓ := by
    simp only [lam, Sl, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hg]; rfl
  have hgl : 0 < g^ℓ := pow_pos hg ℓ
  have hsl : s ≤ g^ℓ / 20 := hsN.trans (div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one hg.le (by linarith) hℓ) (by norm_num))
  -- every element of `G` comes from a word of cost `ℓ`
  have hG : ∀ e ∈ G, ∃ ω ∈ F, emap g ω = e ∧ cst (List.ofFn ω) = ℓ := by
    intro e he'
    obtain ⟨he1, he2⟩ := mem_filter.mp he'
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp he1
    refine ⟨ω, hω, rfl, ?_⟩
    have h1 := congrArg abs he2
    simp only [emap, sl_gold hg he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hg] at h1
    rw [hlam] at h1
    exact (pow_right_injective₀ hg (by linarith)) h1
  -- injectivity of the translation on `G`
  have hinj : Set.InjOn (fun e : ℝ × ℝ => e.2) G := by
    intro e he' e' he'' h
    exact Prod.ext ((mem_filter.mp he').2.trans (mem_filter.mp he'').2.symm) h
  rw [← card_image_of_injOn hinj]
  set A := (c:ℝ) * s - b - max lam 0
  refine card_spaced (A := A) (L := g^ℓ + s) (δ := g^(ℓ+3)/2) (by positivity) ?_ ?_ ?_
  · have hg3 : g^(ℓ+3) = g^ℓ * (2*g - 1) := by rw [pow_add]; congr 1; nlinarith
    rw [hg3]; nlinarith
  · intro t ht
    obtain ⟨e, he', rfl⟩ := mem_image.mp ht
    obtain ⟨ω, hω, rfl, hcost⟩ := hG e he'
    obtain ⟨y, hy, hfl⟩ := (mem_filter.mp hω).2
    have hsl' : (emap g ω).1 = lam := (mem_filter.mp he').2
    have hVy : V g (List.ofFn ω) y = (emap g ω).2 + lam * y := by
      rw [V_affine, ← hsl']; rfl
    rw [hVy] at hfl
    have hfl' := Int.floor_eq_iff.mp hfl
    rw [le_div_iff₀ hs, div_lt_iff₀ hs] at hfl'
    have hm1 : lam * y ≤ max lam 0 := by
      rcases le_total lam 0 with h | h
      · rw [max_eq_right h]; exact mul_nonpos_of_nonpos_of_nonneg h hy.1
      · rw [max_eq_left h]; nlinarith [hy.2]
    have hm2 : min lam 0 ≤ lam * y := by
      rcases le_total lam 0 with h | h
      · rw [min_eq_left h]; nlinarith [hy.2]
      · rw [min_eq_right h]; exact mul_nonneg h hy.1
    have habs : max lam 0 - min lam 0 = g^ℓ := by
      rw [← hlam]; rcases le_total lam 0 with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]; ring
    simp only [A]
    constructor <;> push_cast at hfl' ⊢ <;> linarith
  · intro t ht t' ht' hne
    obtain ⟨e, he', rfl⟩ := mem_image.mp ht
    obtain ⟨e', he'', rfl⟩ := mem_image.mp ht'
    obtain ⟨ω, -, rfl, hcost⟩ := hG e he'
    obtain ⟨ω', -, rfl, hcost'⟩ := hG e' he''
    have := spacing hg he (hcost.trans hcost'.symm) hne
    rwa [hcost] at this

/-- **Theorem 10**, error bound: at `g² + g = 1`, for every `N ≥ 1`,
`0 ≤ U_N - dim_H G_g ≤ log(9(N+1)) / (N lam)` with `lam = log(1/g)`. -/
theorem gold_error {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ UN g N - hdim g ∧ UN g N - hdim g ≤ log (9 * (N + 1)) / (N * log (1/g)) := by
  obtain ⟨g1, g2⟩ := gb' hg he
  have ha12 : 1/2 < g := by linarith
  have ha1 : g < 1 := by linarith
  have hK : 0 < 9 * (N + 1) := by positivity
  have hE : (0:ℝ) ≤ log (9 * (N + 1)) := log_nonneg (by have : (0:ℝ) ≤ N := N.cast_nonneg; linarith)
  have key := UN_error ha12 ha1 hN hE ?_
  · exact key
  intro P hP h1
  haveI : Nonempty (BAlph P) := nonempty_BAlph h1
  set s := g^(3*N) / 20
  have hs : 0 < s := by positivity
  have hfr := frate_ge_emap ha12 ha1 hN hP h1 hs hK
    (fun b c => gold_count hg he hs le_rfl b c)
  have := (blockSys ha12 ha1 hN P hP h1).frate_le_Istar hs
  have hm := min_le_left (ent P (emap g)) (blockSys ha12 ha1 hN P hP h1).chi
  push_cast at hfr
  linarith

end Golden

end
end Okamoto
