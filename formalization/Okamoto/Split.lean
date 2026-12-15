import Okamoto.SplitRate
import Okamoto.NumCount
import Okamoto.GoldError

/-! # Theorem 12: effective bounds without commensurable contraction ratios

Let `a ∈ (1/2, 1)` be the image of an algebraic integer `α` of a number field
`K` of degree `d` under a real embedding `ι`.  Suppose that at every complex
embedding `σ` the moduli `|σα|`, `|1 - 2σα|` are both at most one or both at
least one, and let `T ≥ 1` bound `|σα|, |σ(1-α)|`.  Then
`0 ≤ U_N - dim_H G_a ≤ (log (1+4T)^d + (d+1) log (2(N+1))) / (N log (1/a))`.

Given a product `P ∘ Q` of two maps of length `L` and the slope of `P`, the
translation of `Q` determines the pair, and the possible translations differ
by elements of `ℤ[α]` of conjugates at most `2LT` (from `Q` at contracting
embeddings, from `P` at expanding ones).  Counting by volume gives at most
`(L+1)(1+4LT)^d` pairs; doubling the exact entropy bounds `H_e - h`. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info NumberField
open scoped Topology

section Field

variable {K : Type*} [Field K] (α : K)

/-- Translation constants `V_i(0)` in `K`. -/
def cK (i : Digit) : K := if i = 0 then 0 else if i = 1 then α else 1 - α
/-- Slopes `V_i'` in `K`. -/
def lK (i : Digit) : K := if i = 1 then 1 - 2*α else α
/-- The translation of a word, in `K`. -/
def VK : Block → K
  | [] => 0
  | i :: w => cK α i + lK α i * VK w
/-- The slope of a word, in `K`. -/
def SK : Block → K
  | [] => 1
  | i :: w => lK α i * SK w

lemma ι_VK {a : ℝ} (ι : K →+* ℝ) (hια : ι α = a) (w : Block) : ι (VK α w) = V a w 0 := by
  induction w with
  | nil => simp [VK, V]
  | cons i w ih =>
    simp only [VK, V, map_add, map_mul, ih]
    rcases digit_cases i with rfl | rfl | rfl <;> simp [cK, lK, vert, hια, map_ofNat]

lemma ι_SK {a : ℝ} (ι : K →+* ℝ) (hια : ι α = a) (w : Block) : ι (SK α w) = sl a w := by
  induction w with
  | nil => simp [SK, sl]
  | cons i w ih =>
    simp only [SK, sl, map_mul, ih]
    rcases digit_cases i with rfl | rfl | rfl <;> simp [lK, coeff, hια, map_ofNat]

variable {α}

lemma int_cK (h : IsIntegral ℤ α) (i : Digit) : IsIntegral ℤ (cK α i) := by
  unfold cK; split_ifs
  · exact isIntegral_zero
  · exact h
  · exact isIntegral_one.sub h

lemma int_lK (h : IsIntegral ℤ α) (i : Digit) : IsIntegral ℤ (lK α i) := by
  unfold lK; split_ifs
  · exact isIntegral_one.sub (by rw [two_mul]; exact h.add h)
  · exact h

lemma int_VK (h : IsIntegral ℤ α) (w : Block) : IsIntegral ℤ (VK α w) := by
  induction w with
  | nil => exact isIntegral_zero
  | cons i w ih => exact (int_cK h i).add ((int_lK h i).mul ih)

section Bounds

variable (σ : K →+* ℂ) {T : ℝ} (hT0 : 0 ≤ T) (hTσ : ‖σ α‖ ≤ T ∧ ‖σ (1 - α)‖ ≤ T)
include hT0 hTσ

lemma norm_cK_le (i : Digit) : ‖σ (cK α i)‖ ≤ T := by
  unfold cK; split_ifs
  · simpa using hT0
  · exact hTσ.1
  · exact hTσ.2

/-- At a contracting embedding the translation grows at most linearly. -/
lemma contract_bound (hc : ‖σ α‖ ≤ 1 ∧ ‖σ (1 - 2*α)‖ ≤ 1) (w : Block) :
    ‖σ (VK α w)‖ ≤ w.length * T := by
  induction w with
  | nil => simp [VK]
  | cons i w ih =>
    have hl : ‖σ (lK α i)‖ ≤ 1 := by unfold lK; split_ifs; exacts [hc.2, hc.1]
    simp only [VK, map_add, map_mul, List.length_cons]
    have h1 := norm_add_le (σ (cK α i)) (σ (lK α i) * σ (VK α w))
    rw [norm_mul] at h1
    have h2 := norm_cK_le σ hT0 hTσ i
    have h3 : ‖σ (lK α i)‖ * ‖σ (VK α w)‖ ≤ ‖σ (VK α w)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hl
    push_cast; linarith

/-- At an expanding embedding the translation divided by the slope grows at most
linearly. -/
lemma expand_bound (he : 1 ≤ ‖σ α‖ ∧ 1 ≤ ‖σ (1 - 2*α)‖) (w : Block) :
    1 ≤ ‖σ (SK α w)‖ ∧ ‖σ (VK α w / SK α w)‖ ≤ w.length * T := by
  induction w with
  | nil => simp [VK, SK]
  | cons i w ih =>
    have hl : 1 ≤ ‖σ (lK α i)‖ := by unfold lK; split_ifs; exacts [he.2, he.1]
    obtain ⟨hS, hV⟩ := ih
    have hS' : 1 ≤ ‖σ (SK α (i :: w))‖ := by
      simp only [SK, map_mul, norm_mul]; nlinarith
    refine ⟨hS', ?_⟩
    have hl0 : lK α i ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at hl; linarith
    have hS0 : SK α w ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at hS; linarith
    have e : VK α (i :: w) / SK α (i :: w) =
        cK α i / (lK α i * SK α w) + VK α w / SK α w := by
      simp only [VK, SK]; field_simp
    rw [e, map_add]
    have h1 := norm_add_le (σ (cK α i / (lK α i * SK α w))) (σ (VK α w / SK α w))
    have h2 : ‖σ (cK α i / (lK α i * SK α w))‖ ≤ T := by
      rw [map_div₀, map_mul, norm_div, norm_mul, div_le_iff₀ (by positivity)]
      have := norm_cK_le σ hT0 hTσ i
      have : 1 ≤ ‖σ (lK α i)‖ * ‖σ (SK α w)‖ := by nlinarith
      nlinarith
    simp only [List.length_cons]; push_cast; linarith

end Bounds

end Field

/-- The slope of a word depends only on its length and middle count. -/
lemma sl_eq_pow (a : ℝ) (w : Block) : sl a w = a^(w.length - mid w) * (1 - 2*a)^(mid w) := by
  induction w with
  | nil => simp [sl, mid]
  | cons i w ih =>
    have hm := mid_le w
    rw [sl, ih, mid_cons, List.length_cons]
    rcases digit_cases i with rfl | rfl | rfl
    · simp only [coeff, show ((0:Digit) = 1) = False by decide, if_false]
      rw [show w.length + 1 - mid w = (w.length - mid w) + 1 by omega, pow_succ]; ring
    · simp only [coeff, if_true]
      rw [show w.length + 1 - (mid w + 1) = w.length - mid w by omega, pow_succ]; ring
    · simp only [coeff, show ((2:Digit) = 1) = False by decide, if_false]
      rw [show w.length + 1 - mid w = (w.length - mid w) + 1 by omega, pow_succ]; ring

section Count

variable {K : Type*} [Field K] [NumberField K] {α : K} {a : ℝ} (ι : K →+* ℝ) (hια : ι α = a)
  (hint : IsIntegral ℤ α) {T : ℝ} (hT0 : 0 ≤ T)
  (hT : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ T ∧ ‖σ (1 - α)‖ ≤ T)
  (hemb : ∀ σ : K →+* ℂ, (‖σ α‖ ≤ 1 ∧ ‖σ (1 - 2*α)‖ ≤ 1) ∨ (1 ≤ ‖σ α‖ ∧ 1 ≤ ‖σ (1 - 2*α)‖))
  (ha : 0 < a) (hh : a ≠ 1/2)
include hια hint hT0 hT hemb ha hh

open Classical in
/-- **Pair count**: at most `(L+1)(1+4LT)^d` pairs of exact maps of length `L`
compose to a given map. -/
theorem pair_count (L : ℕ) (F : ℝ × ℝ) :
    ((((words L) ×ˢ (words L)).filter (fun pq => emapL a (pq.1 ++ pq.2) = F)).image
      (fun pq => (emapL a pq.1, emapL a pq.2))).card ≤
        ((L:ℝ) + 1) * (1 + 4 * L * T)^(Module.finrank ℚ K) := by
  set d := Module.finrank ℚ K
  set G := ((words L) ×ˢ (words L)).filter (fun pq => emapL a (pq.1 ++ pq.2) = F)
  set pm : Block × Block → (ℝ × ℝ) × (ℝ × ℝ) := fun pq => (emapL a pq.1, emapL a pq.2)
  set slk : ℕ → ℝ := fun k => a^(L - k) * (1 - 2*a)^k
  set SL := (range (L+1)).image slk
  have hcover : G.image pm ⊆ SL.biUnion (fun lam => (G.filter (fun pq => sl a pq.1 = lam)).image pm) := by
    intro e he
    obtain ⟨pq, hpq, rfl⟩ := mem_image.mp he
    have hP := (mem_product.mp (mem_filter.mp hpq).1).1
    refine mem_biUnion.mpr ⟨sl a pq.1, mem_image.mpr ⟨mid pq.1, ?_, ?_⟩,
      mem_image.mpr ⟨pq, mem_filter.mpr ⟨hpq, rfl⟩, rfl⟩⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le ((mid_le _).trans (mem_words.mp hP).le))
    · simp only [slk]; rw [sl_eq_pow, mem_words.mp hP]
  have hgroup : ∀ lam ∈ SL, (((G.filter (fun pq => sl a pq.1 = lam)).image pm).card : ℝ) ≤
      (1 + 4 * L * T)^d := by
    intro lam _
    set Gl := G.filter (fun pq => sl a pq.1 = lam)
    rcases Gl.eq_empty_or_nonempty with hE | ⟨pq0, hpq0⟩
    · rw [hE]; simp only [image_empty, card_empty, Nat.cast_zero]; positivity
    -- data of a pair in the group
    have hdat : ∀ pq ∈ Gl, pq.1 ∈ words L ∧ pq.2 ∈ words L ∧ sl a pq.1 = lam ∧
        sl a pq.1 * sl a pq.2 = F.1 ∧ V a pq.1 0 + sl a pq.1 * V a pq.2 0 = F.2 := by
      intro pq hpq
      obtain ⟨h1, h2⟩ := mem_filter.mp hpq
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      obtain ⟨hP, hQ⟩ := mem_product.mp h3
      rw [emapL_append] at h4
      simp only [emapL, mcomp] at h4
      exact ⟨hP, hQ, h2, congrArg Prod.fst h4, congrArg Prod.snd h4⟩
    obtain ⟨hP0, hQ0, hl0, hF10, hF20⟩ := hdat pq0 hpq0
    have hlam : lam ≠ 0 := by rw [← hl0]; exact sl_ne ha hh _
    set φ : K → (ℝ × ℝ) × (ℝ × ℝ) := fun x => ((lam, F.2 - lam * ι x), (F.1 / lam, ι x))
    have hfac : Gl.image pm ⊆ (Gl.image (fun pq => VK α pq.2)).image φ := by
      intro e he
      obtain ⟨pq, hpq, rfl⟩ := mem_image.mp he
      obtain ⟨-, -, hl, hF1, hF2⟩ := hdat pq hpq
      refine mem_image.mpr ⟨VK α pq.2, mem_image_of_mem _ hpq, ?_⟩
      simp only [φ, pm, emapL, ι_VK α ι hια]
      rw [← hl]
      have hs0 : sl a pq.1 ≠ 0 := sl_ne ha hh _
      refine Prod.ext (Prod.ext rfl (by linarith)) (Prod.ext ?_ rfl)
      field_simp; linarith
    set D := Gl.image (fun pq => VK α pq.2)
    set B := D.image (fun x => x - VK α pq0.2)
    have hB : B.card = D.card := card_image_of_injective _ (sub_left_injective)
    have hcount := card_le_of_places_le B (R := 2 * L * T) (by positivity) ?_ ?_
    · calc (((Gl.image pm).card : ℕ) : ℝ) ≤ ((D.image φ).card : ℝ) := by
            exact_mod_cast card_le_card hfac
        _ ≤ D.card := by exact_mod_cast card_image_le
        _ = B.card := by rw [hB]
        _ ≤ (2 * (2 * L * T) + 1)^d := hcount
        _ = (1 + 4 * L * T)^d := by ring
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
      obtain ⟨pq, -, rfl⟩ := mem_image.mp hx'
      obtain ⟨pq', -, rfl⟩ := mem_image.mp hy'
      rw [show VK α pq.2 - VK α pq0.2 - (VK α pq'.2 - VK α pq0.2) = VK α pq.2 - VK α pq'.2 by ring]
      exact (int_VK hint _).sub (int_VK hint _)
    · intro x hx w
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hx'
      obtain ⟨hP, hQ, hl, hF1, hF2⟩ := hdat pq hpq
      rw [← InfinitePlace.norm_embedding_eq]
      set σ := w.embedding
      have hTσ := hT σ
      rcases hemb σ with hc | he
      · have b1 := contract_bound σ hT0 hTσ hc pq.2
        have b2 := contract_bound σ hT0 hTσ hc pq0.2
        rw [mem_words.mp hQ] at b1; rw [mem_words.mp hQ0] at b2
        rw [map_sub]
        have := norm_sub_le (σ (VK α pq.2)) (σ (VK α pq0.2))
        linarith
      · -- the outer factors determine the difference
        have hinj : Function.Injective ι := ι.injective
        have hSeq : SK α pq.1 = SK α pq0.1 := hinj (by rw [ι_SK α ι hια, ι_SK α ι hια, hl, hl0])
        have hS0 : SK α pq.1 ≠ 0 := by
          intro h0; have := congrArg ι h0
          rw [ι_SK α ι hια, map_zero] at this; exact sl_ne ha hh _ this
        have hrel : VK α pq.1 + SK α pq.1 * VK α pq.2 = VK α pq0.1 + SK α pq.1 * VK α pq0.2 := by
          apply hinj
          simp only [map_add, map_mul, ι_VK α ι hια, ι_SK α ι hια]
          rw [hl] at hF2 ⊢; rw [hl0] at hF20; linarith
        have e : VK α pq.2 - VK α pq0.2 = VK α pq0.1 / SK α pq0.1 - VK α pq.1 / SK α pq.1 := by
          have h1 : VK α pq.2 - VK α pq0.2 = (VK α pq0.1 - VK α pq.1) / SK α pq.1 := by
            rw [eq_div_iff hS0]; linear_combination hrel
          rw [h1, sub_div, hSeq]
        rw [e, map_sub]
        have b1 := (expand_bound σ hT0 hTσ he pq0.1).2
        have b2 := (expand_bound σ hT0 hTσ he pq.1).2
        rw [mem_words.mp hP0] at b1; rw [mem_words.mp hP] at b2
        have := norm_sub_le (σ (VK α pq0.1 / SK α pq0.1)) (σ (VK α pq.1 / SK α pq.1))
        linarith
  have hSL : (SL.card : ℝ) ≤ L + 1 := by
    have := card_image_le (s := range (L+1)) (f := slk)
    rw [card_range] at this; exact_mod_cast this
  calc ((G.image pm).card : ℝ)
      ≤ (SL.biUnion (fun lam => (G.filter (fun pq => sl a pq.1 = lam)).image pm)).card := by
        exact_mod_cast card_le_card hcover
    _ ≤ ∑ lam ∈ SL, (((G.filter (fun pq => sl a pq.1 = lam)).image pm).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _lam ∈ SL, (1 + 4 * L * T)^d := sum_le_sum hgroup
    _ = SL.card * (1 + 4 * L * T)^d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (L + 1) * (1 + 4 * L * T)^d := mul_le_mul_of_nonneg_right hSL (by positivity)

end Count

section Main2
variable {K : Type*} [Field K] [NumberField K] {α : K} {a : ℝ} (ι : K →+* ℝ) (hια : ι α = a)
  (hint : IsIntegral ℤ α) {T : ℝ} (hT0 : 0 ≤ T)
  (hT : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ T ∧ ‖σ (1 - α)‖ ≤ T)
  (hemb : ∀ σ : K →+* ℂ, (‖σ α‖ ≤ 1 ∧ ‖σ (1 - 2*α)‖ ≤ 1) ∨ (1 ≤ ‖σ α‖ ∧ 1 ≤ ‖σ (1 - 2*α)‖))

section Main

variable (ha12 : 1/2 < a) (ha1 : a < 1)

lemma emapS_blockSys {N : ℕ} (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (h1 : ∑ ω, P ω = 1) (m : ℕ) (u : Fin m → BAlph P) :
    (blockSys ha12 ha1 hN P hP h1).emapS m u = emapL a (bflat (List.ofFn u)) := by
  simp only [AffSys.emapS, slp_blockSys, trn_blockSys, emapL]

lemma hS_one_blockSys {N : ℕ} (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (h1 : ∑ ω, P ω = 1) [Nonempty (BAlph P)] :
    (blockSys ha12 ha1 hN P hP h1).hS 1 = ent P (emap a) := by
  set Sy := blockSys ha12 ha1 hN P hP h1 with hSy
  rw [AffSys.hS, ← ent_equiv (Equiv.funUnique (Fin 1) (BAlph P)).symm]
  have e1 : (iidP Sy.p 1 ∘ (Equiv.funUnique (Fin 1) (BAlph P)).symm) = Sy.p := by
    funext ω; simp [iidP]
  have e2 : (Sy.emapS 1 ∘ (Equiv.funUnique (Fin 1) (BAlph P)).symm) =
      fun ω : BAlph P => emap a ω.1 := by
    funext ω
    simp only [Function.comp, hSy, emapS_blockSys]
    simp [bflat, emapL, emap]
  rw [e1, e2, ent_blockSys_comp]

include hια hint hT0 hT hemb ha12 ha1

/-- `h ≥ H_e - log (1+4T)^d - (d+1) log (2(N+1))`. -/
theorem hrate_split {N : ℕ} (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (h1 : ∑ ω, P ω = 1) [Nonempty (BAlph P)] :
    ent P (emap a) - (log ((1 + 4*T)^(Module.finrank ℚ K)) +
      (Module.finrank ℚ K + 1) * log (2 * (N + 1))) ≤ (blockSys ha12 ha1 hN P hP h1).hrate := by
  classical
  have ha : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  set d := Module.finrank ℚ K
  set Sy := blockSys ha12 ha1 hN P hP h1 with hSy
  set bound : ℕ → ℝ := fun L => ((L:ℝ) + 1) * (1 + 4 * L * T)^d
  have hb1 : ∀ L, 1 ≤ bound L := fun L => by
    have h1' : (1:ℝ) ≤ L + 1 := by have := L.cast_nonneg (α := ℝ); linarith
    have h2 : (1:ℝ) ≤ (1 + 4 * L * T)^d := one_le_pow₀ (by have := L.cast_nonneg (α := ℝ); nlinarith)
    simp only [bound]; nlinarith
  set Kn : ℕ → ℕ := fun j => ⌊bound (2^j * N)⌋₊
  have hKn : ∀ j, 0 < Kn j := fun j => Nat.floor_pos.mpr (hb1 _)
  have hc : ∀ j, 2 * Sy.hS (2^j) ≤ Sy.hS (2^(j+1)) + log (Kn j) := by
    intro j
    have h := Sy.hS_double (2^j) (Kn j) (hKn j) ?_
    · rwa [show 2^j + 2^j = 2^(j+1) by ring] at h
    intro F
    refine Nat.le_floor ?_
    refine le_trans ?_ (pair_count ι hια hint hT0 hT hemb ha hh (2^j * N) F)
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    have hF := (mem_filter.mp hq).2
    rw [emapS_blockSys, emapS_blockSys, ← emapL_append] at hF
    have hl : ∀ v : Fin (2^j) → BAlph P, bflat (List.ofFn v) ∈ words (2^j * N) := fun v => by
      rw [mem_words, length_bflat, List.length_ofFn]
    refine mem_image.mpr ⟨(bflat (List.ofFn q.1), bflat (List.ofFn q.2)),
      mem_filter.mpr ⟨mem_product.mpr ⟨hl _, hl _⟩, hF⟩, ?_⟩
    simp only [hSy, emapS_blockSys]
  have hl2 : (0:ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have hN1 : (1:ℝ) ≤ N + 1 := by have := N.cast_nonneg (α := ℝ); linarith
  have hT4 : (1:ℝ) ≤ 1 + 4 * T := by linarith
  have hcb : ∀ j, log (Kn j) ≤ (d * log (1 + 4*T) + (d+1) * log (N + 1)) + (d+1) * log 2 * j := by
    intro j
    set L := 2^j * N
    have hfl : ((Kn j : ℕ) : ℝ) ≤ bound L := Nat.floor_le (by linarith [hb1 L])
    have hK1 : (0:ℝ) < Kn j := by exact_mod_cast hKn j
    have hL : (L:ℝ) + 1 ≤ 2^j * (N + 1) := by
      simp only [L]; push_cast
      have : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      nlinarith
    have hL0 : (0:ℝ) ≤ L := L.cast_nonneg
    have h4 : 1 + 4 * (L:ℝ) * T ≤ (1 + 4*T) * (L + 1) := by nlinarith
    have hbd : bound L ≤ (1 + 4*T)^d * (2^j * (N + 1))^(d+1) := by
      simp only [bound]
      calc ((L:ℝ) + 1) * (1 + 4 * L * T)^d ≤ (L + 1) * ((1 + 4*T) * (L + 1))^d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by nlinarith) h4 d) (by linarith)
        _ = (1 + 4*T)^d * (L + 1)^(d+1) := by rw [mul_pow, pow_succ]; ring
        _ ≤ (1 + 4*T)^d * (2^j * (N + 1))^(d+1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL _) (by positivity)
    calc log (Kn j) ≤ log ((1 + 4*T)^d * (2^j * (N + 1))^(d+1)) :=
          log_le_log hK1 (hfl.trans hbd)
      _ = d * log (1 + 4*T) + (d+1) * log (N + 1) + (d+1) * log 2 * j := by
          rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
            log_mul (by positivity) (by positivity), log_pow]
          push_cast; ring
  have hA : 0 ≤ d * log (1 + 4*T) + (d+1) * log (N + 1) := by
    have := log_nonneg hT4; have := log_nonneg hN1; positivity
  have hB : 0 ≤ ((d:ℝ)+1) * log 2 := by positivity
  have hE := sum_count_le hA hB (fun j => log (Kn j)) hcb
  have hr := Sy.hrate_ge_of_double (fun j => log (Kn j)) hc _ hE
  rw [hS_one_blockSys] at hr
  have e : log ((1 + 4*T)^d) + (d + 1) * log (2 * (N + 1)) =
      d * log (1 + 4*T) + (d+1) * log (N + 1) + (d+1) * log 2 := by
    rw [log_pow, log_mul (by norm_num) (by linarith)]; ring
  rw [e]; exact hr

/-- **Theorem 12**: for every `N ≥ 1`,
`0 ≤ U_N - dim_H G_a ≤ (log (1+4T)^d + (d+1) log (2(N+1))) / (N log (1/a))`. -/
theorem split_error {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ UN a N - hdim a ∧
      UN a N - hdim a ≤ (log ((1 + 4*T)^(Module.finrank ℚ K)) +
        (Module.finrank ℚ K + 1) * log (2 * (N + 1))) / (N * log (1/a)) := by
  set d := Module.finrank ℚ K
  have hE : 0 ≤ log ((1 + 4*T)^d) + (d + 1) * log (2 * (N + 1)) := by
    have := log_nonneg (one_le_pow₀ (n := d) (show (1:ℝ) ≤ 1 + 4*T by linarith))
    have : (0:ℝ) ≤ log (2 * (N + 1)) :=
      log_nonneg (by have := N.cast_nonneg (α := ℝ); linarith)
    positivity
  refine UN_error ha12 ha1 hN hE fun P hP h1 => ?_
  haveI : Nonempty (BAlph P) := nonempty_BAlph h1
  have hr := hrate_split ι hια hint hT0 hT hemb ha12 ha1 hN hP h1
  set Sy := blockSys ha12 ha1 hN P hP h1
  rw [Sy.Istar_eq_min]
  refine le_min ?_ ?_
  · linarith [min_le_right (ent P (emap a)) Sy.chi]
  · linarith [min_le_left (ent P (emap a)) Sy.chi]

end Main
end Main2

end
end Okamoto
