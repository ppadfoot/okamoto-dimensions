import Okamoto.InfoLemma5
import Okamoto.RateMain
import Okamoto.Error

/-! # The supremum formula `dim_H G_a = sup_{N,P} F(P, I_*)`

For a selected family `S` of words of one type with at most `2L` words in
each row, the uniform law on `S` has `H = log |S|`, `Y = -log R`, and a grid
of width `R` sees at most three rows, hence at most `6L` first blocks:
`I_* ≥ f(R) ≥ log |S| - log (6L)`.  So `F(P, I_*)` dominates the exponent of
the separated selections, which approaches `dim_H G_a`.  By Theorem 4 the
first-block information may be replaced by the exact-map entropy rate. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

variable {a : ℝ}

/-- The uniform law on the words of a finite set, as a law on `Fin n → Digit`. -/
def unifP (n : ℕ) (S : Finset Block) : (Fin n → Digit) → ℝ :=
  fun ω => if List.ofFn ω ∈ S then (S.card : ℝ)⁻¹ else 0

section Unif

variable {n : ℕ} {S : Finset Block} (hS : ∀ w ∈ S, w.length = n)
include hS

lemma card_ofFn_mem :
    (univ.filter (fun ω : Fin n → Digit => List.ofFn ω ∈ S)).card = S.card := by
  refine Finset.card_bij (fun ω _ => List.ofFn ω) (fun ω hω => (mem_filter.mp hω).2)
    (fun ω _ ω' _ h => List.ofFn_injective h) ?_
  intro w hw
  have hlen := hS w hw
  have e : List.ofFn (fun i : Fin n => w.get (Fin.cast hlen.symm i)) = w :=
    List.ext_get (by simp [hlen]) (fun i h1 h2 => by simp)
  exact ⟨fun i => w.get (Fin.cast hlen.symm i), mem_filter.mpr ⟨mem_univ _, by rw [e]; exact hw⟩, e⟩

omit hS in
lemma unifP_nonneg (ω : Fin n → Digit) : 0 ≤ unifP n S ω := by
  unfold unifP; split_ifs <;> positivity

lemma unifP_sum (hne : 0 < S.card) : ∑ ω, unifP n S ω = 1 := by
  unfold unifP
  rw [← Finset.sum_filter, Finset.sum_const, card_ofFn_mem hS, nsmul_eq_mul]
  field_simp

lemma ent_unifP (hne : 0 < S.card) : ent (unifP n S) id = log S.card := by
  classical
  rw [ent_id_eq]
  have e : ∀ ω, negMulLog (unifP n S ω) =
      if List.ofFn ω ∈ S then (S.card : ℝ)⁻¹ * log S.card else 0 := by
    intro ω; unfold unifP
    split_ifs
    · rw [negMulLog, log_inv]; ring
    · simp
  simp only [e]
  rw [← Finset.sum_filter, Finset.sum_const, card_ofFn_mem hS, nsmul_eq_mul]
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hne.ne'
  field_simp

end Unif

/-- Counting the words of a selection in three consecutive rows. -/
lemma card_three_rows {n k L : ℕ} {S : Finset Block} (hF : Family a n k S L) (j0 : ℤ) :
    (S.filter (fun w => ∃ t ∈ Finset.range 3, row a n k w = (j0 + t).toNat)).card ≤ 6 * L := by
  classical
  set R3 := (Finset.range 3).image (fun t : ℕ => (j0 + t).toNat)
  have hmaps : ∀ w ∈ S.filter (fun w => ∃ t ∈ Finset.range 3, row a n k w = (j0 + t).toNat),
      row a n k w ∈ R3 := by
    intro w hw
    obtain ⟨t, ht, he⟩ := (mem_filter.mp hw).2
    exact mem_image.mpr ⟨t, ht, he.symm⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc _ ≤ ∑ _j ∈ R3, 2 * L := Finset.sum_le_sum fun j _ => by
          refine (Finset.card_le_card ?_).trans (hF.bound j)
          intro w hw
          obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨(mem_filter.mp hw1).1, hw2⟩
    _ = R3.card * (2 * L) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * (2 * L) := Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))
    _ = 6 * L := by ring

/-- At most `2L` words in each of at most `2/R` rows. -/
lemma log_card_le (ha12 : 1/2 < a) (ha1 : a < 1) {n k L : ℕ} {S : Finset Block}
    (hF : Family a n k S L) (hk : k ≤ n) :
    log S.card ≤ log (4 * L) + Y a n k := by
  classical
  have hR := height_pos ha12 n k
  have hmaps : ∀ w ∈ S, row a n k w ∈ rows a n k := fun w hw =>
    mem_image_of_mem _ (hF.sub hw)
  have hc : (S.card : ℝ) ≤ 2 * L * (rows a n k).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have : ∑ j ∈ rows a n k, (S.filter (fun w => row a n k w = j)).card ≤
        ∑ _j ∈ rows a n k, 2 * L := Finset.sum_le_sum fun j _ => hF.bound j
    rw [Finset.sum_const, smul_eq_mul] at this
    have := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at this ⊢; linarith
  have hrc := rows_card ha12 ha1 hk
  have hL : (0:ℝ) < L := by exact_mod_cast hF.pos
  have hS0 : (0:ℝ) < S.card := by exact_mod_cast hF.size
  have hb : (S.card : ℝ) ≤ 4 * L * (1 / height a n k) := by
    have : ((rows a n k).card : ℝ) ≤ 2 / height a n k := by rw [le_div_iff₀ hR]; exact hrc
    calc (S.card : ℝ) ≤ 2 * L * (rows a n k).card := hc
      _ ≤ 2 * L * (2 / height a n k) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 * L * (1 / height a n k) := by ring
  have := log_le_log hS0 hb
  rw [log_mul (by positivity) (by positivity), one_div, log_inv] at this
  simpa [Y] using this

section Selection

variable (ha12 : 1/2 < a) (ha1 : a < 1) {n k L : ℕ} {S : Finset Block}
  (hF : Family a n k S L) (hn : 1 ≤ n)
include ha12 ha1 hF hn

lemma fam_len : ∀ w ∈ S, w.length = n := fun w hw => (mem_W.mp (hF.sub hw)).1

/-- The selected words all have contraction `R = height a n k`, so `χ = Y`. -/
lemma chi_unif :
    (blockSys ha12 ha1 hn (unifP n S) unifP_nonneg
      (unifP_sum (fam_len ha12 ha1 hF hn) hF.size)).chi = Y a n k := by
  rw [chi_blockSys]
  have e : ∀ ω, unifP n S ω * log (1 / scale a (List.ofFn ω)) = unifP n S ω * Y a n k := by
    intro ω
    unfold unifP
    split_ifs with h
    · rw [scale_W ha12 (hF.sub h), Y, one_div, log_inv]
    · simp
  simp only [e]
  rw [← Finset.sum_mul, unifP_sum (fam_len ha12 ha1 hF hn) hF.size, one_mul]

/-- A grid of width `R` sees at most three rows: `f(R) ≥ log |S| - log (6L)`. -/
theorem frate_unif (hk : k ≤ n) :
    log S.card - log (6 * L) ≤
      (blockSys ha12 ha1 hn (unifP n S) unifP_nonneg
        (unifP_sum (fam_len ha12 ha1 hF hn) hF.size)).frate (height a n k) := by
  classical
  have hlen := fam_len ha12 ha1 hF hn
  have h1 := unifP_sum hlen hF.size
  set Sy := blockSys ha12 ha1 hn (unifP n S) unifP_nonneg h1
  haveI : Nonempty (BAlph (unifP n S)) := nonempty_BAlph h1
  set s := height a n k
  have hs : 0 < s := height_pos ha12 n k
  have hL : 0 < 6 * L := by have := hF.pos; omega
  refine ge_of_tendsto (Sy.tendsto_J1 hs) (Eventually.of_forall fun m => ?_)
  unfold AffSys.J1 Jinfo
  refine le_intervalAvg hs (intervalIntegrable_minfo_lab (Sy.prodW_cons_nonneg m)
    (Sy.prodW_cons_sum m) s 0 s) fun b => ?_
  have hfst : ent (prodW Sy.p (iidP Sy.p m)) (fun q => q.1) = log S.card := by
    have e := ent_prodW_fst (P₁ := Sy.p) (iidP_sum Sy.p_sum m) (id : BAlph (unifP n S) → _)
    simp only [id] at e
    rw [e, ent_blockSys_id, ent_unifP hlen hF.size]
  set P' := prodW Sy.p (iidP Sy.p m)
  set U : BAlph (unifP n S) × (Fin m → BAlph (unifP n S)) → ℝ :=
    fun q => Sy.u q.1 + Sy.l q.1 * Sy.Tvar m q.2
  -- letters consistent with a label
  set Sb : ℤ → Finset (BAlph (unifP n S)) := fun c =>
    univ.filter (fun i => ∃ y ∈ Set.Icc (0:ℝ) 1, ⌊(Sy.u i + Sy.l i * y + b) / s⌋ = c)
  have hSb : ∀ c, (Sb c).card ≤ 6 * L := by
    intro c
    set A : ℝ := c - b / s - 1
    refine le_trans ?_ (card_three_rows hF ⌊A⌋)
    refine Finset.card_le_card_of_injOn (fun i => List.ofFn i.1) ?_ ?_
    · intro i hi
      obtain ⟨y, hy, hc⟩ := (mem_filter.mp hi).2
      have hpos := pos_BAlph i
      have hmem : List.ofFn i.1 ∈ S := by
        by_contra h; simp [unifP, h] at hpos
      have hw := hF.sub hmem
      refine mem_filter.mpr ⟨hmem, ?_⟩
      have hV : Sy.u i + Sy.l i * y = V a (List.ofFn i.1) y := by
        simp only [Sy, blockSys]; rw [← V_affine]
      rw [hV] at hc
      have hb1 := V_bounds a (List.ofFn i.1) hy
      rw [scale_W ha12 hw] at hb1
      have hfl := Int.floor_eq_iff.mp hc
      rw [le_div_iff₀ hs, div_lt_iff₀ hs] at hfl
      set lw := low a (List.ofFn i.1)
      have hl0 : 0 ≤ lw := low_nonneg (by linarith) ha1 _
      have hx1 : A ≤ lw / s := by
        rw [le_div_iff₀ hs]; simp only [A]; rw [sub_mul, sub_mul, div_mul_cancel₀ _ hs.ne']
        linarith [hb1.2]
      have hx2 : lw / s < A + 2 := by
        rw [div_lt_iff₀ hs]; simp only [A]
        rw [show ((c:ℝ) - b / s - 1 + 2) * s = c * s - b + s by field_simp; ring]
        linarith [hb1.1]
      have hf1 : ⌊A⌋ ≤ ⌊lw / s⌋ := Int.floor_le_floor hx1
      have hf2 : ⌊lw / s⌋ ≤ ⌊A⌋ + 2 := by
        have := Int.floor_le_floor (show lw / s ≤ A + 2 from hx2.le)
        rw [show A + 2 = A + ((2:ℤ):ℝ) by norm_num, Int.floor_add_intCast] at this
        exact this
      refine ⟨(⌊lw / s⌋ - ⌊A⌋).toNat, mem_range.mpr (by omega), ?_⟩
      have hrow : row a n k (List.ofFn i.1) = ⌊lw / s⌋.toNat := by
        unfold row; rw [Int.floor_toNat]
      rw [hrow]; congr 1; omega
    · intro i _ i' _ h
      exact Subtype.ext (List.ofFn_injective h)
  have hXY : ∀ q, 0 < P' q → q.1 ∈ Sb (lab U s b q) :=
    fun q _ => mem_filter.mpr ⟨mem_univ _, Sy.Tvar m q.2, Sy.Tvar_mem m q.2, rfl⟩
  have hpr := ent_pr_le_add_sum_log (Sy.prodW_cons_nonneg m) (Sy.prodW_cons_sum m)
    (fun _ => 6 * L) (fun _ => hL) Sb hSb hXY
  rw [← Finset.sum_mul, Sy.prodW_cons_sum m, one_mul] at hpr
  unfold minfo
  push_cast at hpr ⊢
  linarith

/-- The uniform law on a selection dominates its exponent. -/
theorem exponent_le_F [Nonempty (BAlph (unifP n S))] (hk : k ≤ n) (hy : Y a n k < X n) :
    exponent a n k S.card L ≤
      Ffun n (ent (unifP n S) id)
        (blockSys ha12 ha1 hn (unifP n S) unifP_nonneg
          (unifP_sum (fam_len ha12 ha1 hF hn) hF.size)).chi
        (blockSys ha12 ha1 hn (unifP n S) unifP_nonneg
          (unifP_sum (fam_len ha12 ha1 hF hn) hF.size)).Istar := by
  have hlen := fam_len ha12 ha1 hF hn
  have h1 := unifP_sum hlen hF.size
  set Sy := blockSys ha12 ha1 hn (unifP n S) unifP_nonneg h1
  have hs : 0 < height a n k := height_pos ha12 n k
  have hfr := frate_unif ha12 ha1 hF hn hk
  have hI : log S.card - log (6 * L) ≤ Sy.Istar := hfr.trans (Sy.frate_le_Istar hs)
  have hχ : Sy.chi = Y a n k := chi_unif ha12 ha1 hF hn
  have hY0 : 0 < Y a n k := Y_pos ha12 ha1 (by omega) hk
  have hX0 : 0 < X n := X_pos (by omega)
  have hL : (0:ℝ) < L := by exact_mod_cast hF.pos
  have hlc := log_card_le ha12 ha1 hF hk
  have hd : 0 < 1 / Y a n k - 1 / X n := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hY0 hy
  have l6 : log (6 * L) ≤ log (10 * L) := log_le_log (by positivity) (by linarith)
  have l4 : log (4 * L) ≤ log (10 * L) := log_le_log (by positivity) (by linarith)
  have l3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  unfold Ffun exponent
  rw [ent_unifP hlen hF.size, hχ, max_eq_right hd.le]
  have hmin : log S.card - log (10 * L) ≤ min Sy.Istar (Y a n k) :=
    le_min (by linarith) (by linarith)
  have key := mul_le_mul_of_nonneg_left hmin hd.le
  have e : (log S.card - log (10 * L)) / Y a n k + (log (10 * L) - log 3) / X n =
      log S.card / X n + (1 / Y a n k - 1 / X n) * (log S.card - log (10 * L)) -
        log 3 / X n := by
    field_simp; ring
  rw [e]
  have : 0 ≤ log 3 / X n := div_nonneg l3 hX0.le
  linarith

end Selection

/-- **The supremum formula** (Section 4): for `1/2 < a < 1`,
`dim_H G_a = sup_{N,P} F(P, I_*)`, the supremum over block lengths `N ≥ 1` and
laws `P` on words of length `N`. -/
theorem hdim_isLUB (ha12 : 1/2 < a) (ha1 : a < 1) :
    IsLUB {v | ∃ (N : ℕ) (hN : 1 ≤ N) (P : (Fin N → Digit) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (h1 : ∑ ω, P ω = 1), v = Ffun N (ent P id) (blockSys ha12 ha1 hN P hP h1).chi
        (blockSys ha12 ha1 hN P hP h1).Istar} (hdim a) := by
  refine ⟨?_, fun d hd => ?_⟩
  · rintro v ⟨N, hN, P, hP, h1, rfl⟩
    haveI : Nonempty (BAlph P) := nonempty_BAlph h1
    exact (lemma5_lower ha12 ha1 hN hP h1).2
  · by_contra hlt; push Not at hlt
    rcases lt_or_ge d 1 with h | h
    · set P0 : (Fin 1 → Digit) → ℝ := fun _ => 1/3
      have hP0 : ∀ ω, 0 ≤ P0 ω := fun _ => by positivity
      have hcard : (Finset.univ : Finset (Fin 1 → Digit)).card = 3 := by simp [Digit]
      have h10 : ∑ ω, P0 ω = 1 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num [P0]
      have hmem := hd ⟨1, le_rfl, P0, hP0, h10, rfl⟩
      haveI : Nonempty (BAlph P0) := nonempty_BAlph h10
      set Sy := blockSys ha12 ha1 le_rfl P0 hP0 h10
      have hent : ent P0 id = log 3 := by
        rw [ent_id_eq]
        simp only [P0, Finset.sum_const, hcard, nsmul_eq_mul, negMulLog, one_div, log_inv]; ring
      have hI := Sy.Istar_nonneg
      have hc := Sy.chi_pos
      have hge : 1 ≤ Ffun 1 (ent P0 id) Sy.chi Sy.Istar := by
        unfold Ffun; rw [hent]
        have e1 : log 3 / X 1 = 1 := by
          simp only [X, Nat.cast_one, one_mul]; exact div_self (log_pos (by norm_num)).ne'
        have : 0 ≤ max 0 (1 / Sy.chi - 1 / X 1) * min Sy.Istar Sy.chi :=
          mul_nonneg (le_max_left _ _) (le_min hI hc.le)
        linarith
      linarith
    · obtain ⟨n, k, S, L, hn, hk, hy, hF, hdx⟩ := exists_family ha12 ha1 h hlt
      have hn1 : 1 ≤ n := hn
      have h1 := unifP_sum (fam_len ha12 ha1 hF hn1) hF.size
      haveI : Nonempty (BAlph (unifP n S)) := nonempty_BAlph h1
      have hmem := hd ⟨n, hn1, unifP n S, unifP_nonneg, h1, rfl⟩
      have := exponent_le_F ha12 ha1 hF hn1 hk hy
      linarith

/-- By Theorem 4, `I_*` in the supremum formula may be replaced by the exact-map
entropy rate `h`: `F(P, I_*) = F(P, h)`, since `F` caps its input at `Y = χ`. -/
theorem Ffun_Istar_eq_hrate {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Sy : AffSys ι) (N : ℕ) (H : ℝ) :
    Ffun N H Sy.chi Sy.Istar = Ffun N H Sy.chi Sy.hrate := by
  unfold Ffun
  rw [Sy.Istar_eq_min]
  congr 2
  rw [min_comm Sy.chi Sy.hrate, min_assoc, min_self]

end
end Okamoto
