import Okamoto.Split

/-! # Theorem 11, the two-sided error for Pisot parameters

Let `β` be an algebraic integer of a number field `K`, real under `ι` with
`ι β = b > 1`, and of modulus `< 1` under every other complex embedding.
Suppose `a = b^{-u}` and `2a - 1 = b^{-v}` with `0 < u < v`.  Words have cost
`ℓ = u (#outer) + v (#middle)`, slope `± b^{-ℓ}`, and `β^ℓ t_w ∈ ℤ[β]` has
conjugate `σ` of modulus at most `B_σ = 1 + max|σ V_i(0)| / (1 - |σβ|)`.  The
norm of a nonzero difference is a nonzero integer, so translations of cost `ℓ`
are `Δ b^{-ℓ}` apart, `Δ = ∏_{σ ≠ ι} (2 B_σ)^{-1}`.  A grid cell of width
`≤ b^{-vN}` meets at most `C_β (N+1)` exact maps, `C_β = 1 + 2/Δ`, and
`0 ≤ U_N - dim_H G_a ≤ log (C_β (N+1)) / (N u log b)`. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info NumberField NumberField.InfinitePlace
open scoped Topology ComplexConjugate Classical

/-- Points with gaps `≥ δ` in an interval of length `L` number at most `L/δ + 1`. -/
lemma card_spaced_le {T : Finset ℝ} {A L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hT : ∀ t ∈ T, A ≤ t ∧ t ≤ A + L) (hsp : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → δ ≤ |t - t'|) :
    (T.card : ℝ) ≤ L / δ + 1 := by
  have h := Finset.card_le_card_of_injOn (fun t => ⌊(t - A) / δ⌋₊) (s := T)
    (t := Finset.range (⌊L/δ⌋₊ + 1)) ?_ ?_
  · rw [card_range] at h
    have := Nat.floor_le (div_nonneg hL hδ.le)
    have h' : (T.card : ℝ) ≤ ⌊L/δ⌋₊ + 1 := by exact_mod_cast h
    linarith
  · intro t ht
    simp only [coe_range, Set.mem_Iio]
    have h1 := hT t ht
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le))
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

/-- The cost of a word: `u` per outer letter, `v` per middle letter. -/
def lc (u v : ℕ) : Block → ℕ
  | [] => 0
  | i :: w => (if i = 1 then v else u) + lc u v w

lemma lc_eq (u v : ℕ) (w : Block) : lc u v w = u * (w.length - mid w) + v * mid w := by
  induction w with
  | nil => simp [lc, mid]
  | cons i w ih =>
    have hm := mid_le w
    rw [lc, ih, mid_cons, List.length_cons]
    rcases digit_cases i with rfl | rfl | rfl
    · simp only [show ((0:Digit) = 1) = False by decide, if_false]
      rw [show w.length + 1 - mid w = (w.length - mid w) + 1 by omega]; ring
    · simp only [if_true]
      rw [show w.length + 1 - (mid w + 1) = w.length - mid w by omega]; ring
    · simp only [show ((2:Digit) = 1) = False by decide, if_false]
      rw [show w.length + 1 - mid w = (w.length - mid w) + 1 by omega]; ring

section Pisot

variable {K : Type*} [Field K] [NumberField K] {β : K} (ι : K →+* ℝ) {b : ℝ} (hιβ : ι β = b)
  (hint : IsIntegral ℤ β) (hb : 1 < b)
  (hpisot : ∀ σ : K →+* ℂ, σ ≠ Complex.ofRealHom.comp ι → ‖σ β‖ < 1)
  {u v : ℕ} (hu : 0 < u) (huv : u < v) {a : ℝ} (hau : a * b^u = 1) (hav : (2*a - 1) * b^v = 1)

/-- The parameter `a = β^{-u}` inside `K`. -/
def αP (β : K) (u : ℕ) : K := (β⁻¹)^u

/-- `β^ℓ t_w`, an element of `ℤ[β]`. -/
def sP (β : K) (u v : ℕ) (w : Block) : K := β^(lc u v w) * VK (αP β u) w

/-- The real place. -/
def w0P (ι : K →+* ℝ) : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp ι)

/-- `B_σ = 1 + max(|σ a|, |σ (1-a)|) / (1 - |σ β|)` at a place. -/
def BP (β : K) (u : ℕ) (w : InfinitePlace K) : ℝ :=
  1 + max ‖w.embedding (αP β u)‖ ‖w.embedding (1 - αP β u)‖ / (1 - ‖w.embedding β‖)

/-- `Δ = ∏_{σ ≠ ι} (2 B_σ)^{-1}`, embeddings counted with multiplicity. -/
def ΔP (ι : K →+* ℝ) (β : K) (u : ℕ) : ℝ :=
  (∏ w ∈ univ.erase (w0P ι), (2 * BP β u w)^(mult w))⁻¹

/-- `C_β = 1 + 2/Δ`. -/
def CP (ι : K →+* ℝ) (β : K) (u : ℕ) : ℝ := 1 + 2 / ΔP ι β u

include hιβ hb in
lemma β_ne : β ≠ 0 := by
  intro h; rw [h, map_zero] at hιβ; linarith

include hιβ hb hau in
lemma ι_αP : ι (αP β u) = a := by
  have hb0 : b ≠ 0 := by linarith
  rw [αP, map_pow, map_inv₀, hιβ, inv_pow]
  field_simp; linarith

include hιβ hb hau in
lemma αP_mul : αP β u * β^u = 1 := by
  rw [αP, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (β_ne ι hιβ hb))]

include hιβ hb hau hav in
lemma lαP_mul : (1 - 2 * αP β u) * β^v = -1 := by
  apply ι.injective
  rw [map_mul, map_sub, map_mul, map_one, map_pow, hιβ, ι_αP ι hιβ hb hau, map_neg, map_one,
    map_ofNat]
  linarith

include hιβ hb hau hav hint huv in
lemma int_inv : IsIntegral ℤ β⁻¹ := by
  have h := lαP_mul ι hιβ hb hau hav
  have hβ := β_ne ι hιβ hb
  have hα := αP_mul ι hιβ hb hau
  have hvu : β^v = β^u * β^(v-u) := by rw [← pow_add]; congr 1; omega
  have hv1 : β^(v-u) = β * β^(v-u-1) := by rw [← pow_succ']; congr 1; omega
  have hv2 : β^v = β * β^(v-1) := by rw [← pow_succ']; congr 1; omega
  have e1 : αP β u * β^v = β^(v-u) := by rw [hvu, ← mul_assoc, hα, one_mul]
  have key : β * (2 * β^(v-u-1) - β^(v-1)) = 1 := by
    have : β * (2 * β^(v-u-1) - β^(v-1)) = 2 * β^(v-u) - β^v := by rw [hv1, hv2]; ring
    rw [this]; linear_combination -h - 2 * e1
  rw [inv_eq_of_mul_eq_one_right key, two_mul]
  have := hint.pow (v - u - 1)
  exact (this.add this).sub (hint.pow _)

include hιβ hb hau hav hint huv in
lemma int_sP (w : Block) : IsIntegral ℤ (sP β u v w) := by
  have hinv := int_inv ι hιβ hint hb huv hau hav
  have hα : IsIntegral ℤ (αP β u) := hinv.pow u
  exact (hint.pow _).mul (int_VK hα w)

include hιβ hb hau in
lemma ι_sP (w : Block) : ι (sP β u v w) = b^(lc u v w) * V a w 0 := by
  rw [sP, map_mul, map_pow, hιβ, ι_VK _ ι (ι_αP ι hιβ hb hau)]

include hιβ hb hau hav hu in
/-- The recursion `s(i w) = β^{ℓ(i w)} V_i(0) ± s(w)`. -/
lemma sP_cons (i : Digit) (w : Block) :
    sP β u v (i :: w) = β^(lc u v (i :: w)) * cK (αP β u) i +
      (if i = 1 then -1 else 1) * sP β u v w := by
  have hα := αP_mul ι hιβ hb hau
  have hl := lαP_mul ι hιβ hb hau hav
  simp only [sP, VK, lc]
  rcases digit_cases i with rfl | rfl | rfl
  · simp only [show ((0:Digit) = 1) = False by decide, if_false, lK, pow_add]
    linear_combination (β^(lc u v w) * VK (αP β u) w) * hα
  · simp only [if_true, lK, pow_add]
    linear_combination (β^(lc u v w) * VK (αP β u) w) * hl
  · simp only [show ((2:Digit) = 1) = False by decide, if_false, lK, pow_add]
    linear_combination (β^(lc u v w) * VK (αP β u) w) * hα

include hιβ hb hau hav hu huv in
/-- At a contracting conjugate, `|σ(β^ℓ t_w)| ≤ M q (1 - q^ℓ)/(1 - q)`. -/
lemma sP_bound (σ : K →+* ℂ) (hq : ‖σ β‖ < 1) (w : Block) :
    ‖σ (sP β u v w)‖ ≤ max ‖σ (αP β u)‖ ‖σ (1 - αP β u)‖ *
      ((‖σ β‖ - ‖σ β‖^(lc u v w + 1)) / (1 - ‖σ β‖)) := by
  set q := ‖σ β‖
  set M := max ‖σ (αP β u)‖ ‖σ (1 - αP β u)‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have h1q : 0 < 1 - q := by linarith
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  induction w with
  | nil => simp [sP, VK, lc]
  | cons i w ih =>
    rw [sP_cons ι hιβ hb hu hau hav i w, map_add, map_mul, map_mul, map_pow]
    have hc : ‖σ (cK (αP β u) i)‖ ≤ M := by
      unfold cK; split_ifs
      · simpa using hM
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hsgn : ‖σ (if i = 1 then -1 else 1)‖ = 1 := by split_ifs <;> simp
    have ht := norm_add_le (σ β ^ lc u v (i :: w) * σ (cK (αP β u) i))
      (σ (if i = 1 then -1 else 1) * σ (sP β u v w))
    rw [norm_mul, norm_mul, norm_pow, hsgn, one_mul] at ht
    have hl : lc u v w + 1 ≤ lc u v (i :: w) := by
      simp only [lc]; split_ifs <;> omega
    have hpow : q^(lc u v (i :: w)) ≤ q^(lc u v w + 1) := pow_le_pow_of_le_one hq0 hq.le hl
    have hmain : q^(lc u v (i :: w)) * M + M * ((q - q^(lc u v w + 1)) / (1 - q)) ≤
        M * ((q - q^(lc u v (i :: w) + 1)) / (1 - q)) := by
      have e : M * ((q - q^(lc u v (i :: w) + 1)) / (1 - q)) -
          (q^(lc u v (i :: w)) * M + M * ((q - q^(lc u v w + 1)) / (1 - q))) =
          M * (q^(lc u v w + 1) - q^(lc u v (i :: w))) / (1 - q) := by
        field_simp; ring
      have : 0 ≤ M * (q^(lc u v w + 1) - q^(lc u v (i :: w))) / (1 - q) :=
        div_nonneg (mul_nonneg hM (by linarith)) h1q.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hc (pow_nonneg hq0 (lc u v (i :: w)))
    linarith

include hιβ hb hau hav hu huv in
lemma sP_le_B (w : InfinitePlace K) (hq : ‖w.embedding β‖ < 1) (x : Block) :
    ‖w.embedding (sP β u v x)‖ ≤ BP β u w := by
  have h := sP_bound ι hιβ hb hu huv hau hav w.embedding hq x
  set q := ‖w.embedding β‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have h1q : 0 < 1 - q := by linarith
  have hM : 0 ≤ max ‖w.embedding (αP β u)‖ ‖w.embedding (1 - αP β u)‖ :=
    le_max_of_le_left (norm_nonneg _)
  have hfrac : (q - q^(lc u v x + 1)) / (1 - q) ≤ 1 / (1 - q) := by
    apply div_le_div_of_nonneg_right _ h1q.le
    have := pow_nonneg hq0 (lc u v x + 1); linarith
  unfold BP
  calc ‖w.embedding (sP β u v x)‖ ≤ _ := h
    _ ≤ max ‖w.embedding (αP β u)‖ ‖w.embedding (1 - αP β u)‖ * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hfrac hM
    _ ≤ _ := by rw [mul_one_div]; linarith

include hpisot in
lemma emb_ne {w : InfinitePlace K} (hw : w ≠ w0P ι) : ‖w.embedding β‖ < 1 := by
  apply hpisot
  intro h
  apply hw
  rw [w0P, ← h, mk_embedding]

lemma w0P_isReal : IsReal (w0P ι) := by
  rw [w0P, isReal_mk_iff, ComplexEmbedding.isReal_iff]
  ext x
  simp [ComplexEmbedding.conjugate_coe_eq, Complex.conj_ofReal]

include hιβ hb hau hav hu hpisot in
lemma BP_pos {w : InfinitePlace K} (hw : w ≠ w0P ι) : 1 ≤ BP β u w := by
  have hq := emb_ne ι hpisot hw
  unfold BP
  have : 0 ≤ max ‖w.embedding (αP β u)‖ ‖w.embedding (1 - αP β u)‖ / (1 - ‖w.embedding β‖) :=
    div_nonneg (le_max_of_le_left (norm_nonneg _)) (by linarith)
  linarith

include hιβ hb hau hav hu hpisot in
lemma ΔP_pos : 0 < ΔP ι β u := by
  unfold ΔP
  refine inv_pos.mpr (prod_pos fun w hw => pow_pos ?_ _)
  have := BP_pos ι hιβ hb hpisot hu hau hav (ne_of_mem_erase hw)
  linarith

include hιβ hint hb hpisot hu huv hau hav in
/-- **Spacing**: translations of the same cost `ℓ` are `Δ b^{-ℓ}` apart. -/
theorem pisot_spacing {x y : Block} (hc : lc u v x = lc u v y) (hne : V a x 0 ≠ V a y 0) :
    ΔP ι β u / b^(lc u v x) ≤ |V a x 0 - V a y 0| := by
  set z := sP β u v x - sP β u v y
  have hbl : 0 < b^(lc u v x) := pow_pos (by linarith) _
  have hιz : ι z = b^(lc u v x) * (V a x 0 - V a y 0) := by
    simp only [z, map_sub, ι_sP ι hιβ hb hau, hc]; ring
  have hz0 : z ≠ 0 := by
    intro h; rw [h, map_zero] at hιz
    have : V a x 0 - V a y 0 = 0 := by
      rcases mul_eq_zero.mp hιz.symm with h1 | h1
      · exact absurd h1 hbl.ne'
      · exact h1
    exact hne (by linarith)
  have hzint : IsIntegral ℤ z :=
    (int_sP ι hιβ hint hb huv hau hav x).sub (int_sP ι hιβ hint hb huv hau hav y)
  have hN := one_le_abs_norm hzint hz0
  have hprod := prod_eq_abs_norm z
  rw [← mul_prod_erase _ _ (mem_univ (w0P ι))] at hprod
  have hm0 : mult (w0P ι) = 1 := by rw [mult, if_pos (w0P_isReal ι)]
  have hw0z : (w0P ι) z = |ι z| := by
    rw [w0P, InfinitePlace.apply]; simp [Complex.norm_real]
  rw [hm0, pow_one, hw0z] at hprod
  have hrest : ∏ w ∈ univ.erase (w0P ι), w z ^ mult w ≤
      ∏ w ∈ univ.erase (w0P ι), (2 * BP β u w)^(mult w) := by
    refine prod_le_prod (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w hw => ?_
    refine pow_le_pow_left₀ (apply_nonneg _ _) ?_ _
    have hwne := ne_of_mem_erase hw
    have hq := emb_ne ι hpisot hwne
    rw [← norm_embedding_eq, map_sub]
    have h1 := sP_le_B ι hιβ hb hu huv hau hav w hq x
    have h2 := sP_le_B ι hιβ hb hu huv hau hav w hq y
    have := norm_sub_le (w.embedding (sP β u v x)) (w.embedding (sP β u v y))
    linarith
  have hPpos : 0 < ∏ w ∈ univ.erase (w0P ι), (2 * BP β u w)^(mult w) :=
    inv_pos.mp (by have := ΔP_pos ι hιβ hb hpisot hu hau hav; unfold ΔP at this; exact this)
  have hN' : (1:ℝ) ≤ ((|Algebra.norm ℚ z| : ℚ) : ℝ) := by exact_mod_cast hN
  have key : 1 ≤ |ι z| * ∏ w ∈ univ.erase (w0P ι), (2 * BP β u w)^(mult w) := by
    rw [← hprod] at hN'
    exact hN'.trans (mul_le_mul_of_nonneg_left hrest (abs_nonneg _))
  rw [hιz, abs_mul, abs_of_pos hbl] at key
  rw [div_le_iff₀ hbl, ΔP, inv_le_iff_one_le_mul₀ hPpos]
  linarith

end Pisot

section PisotCount

variable {K : Type*} [Field K] [NumberField K] {β : K} (ι : K →+* ℝ) {b : ℝ} (hιβ : ι β = b)
  (hint : IsIntegral ℤ β) (hb : 1 < b)
  (hpisot : ∀ σ : K →+* ℂ, σ ≠ Complex.ofRealHom.comp ι → ‖σ β‖ < 1)
  {u v : ℕ} (hu : 0 < u) (huv : u < v) {a : ℝ} (hau : a * b^u = 1) (hav : (2*a - 1) * b^v = 1)
include hιβ hint hb hpisot hu huv hau hav

lemma CP_ge_one : 1 ≤ CP ι β u := by
  have := ΔP_pos ι hιβ hb hpisot hu hau hav
  unfold CP; have : 0 ≤ 2 / ΔP ι β u := by positivity
  linarith

/-- A grid cell of width `≤ b^{-vN}` meets at most `C_β (N+1)` exact maps. -/
theorem pisot_count {N : ℕ} {s : ℝ} (hs : 0 < s) (hsN : s ≤ 1 / b^(v*N)) (b' : ℝ) (c : ℤ) :
    ((univ.filter (fun ω : Fin N → Digit =>
      ∃ y ∈ Set.Icc (0:ℝ) 1, ⌊(V a (List.ofFn ω) y + b') / s⌋ = c)).image (emap a)).card ≤
        (N + 1) * ⌊CP ι β u⌋₊ := by
  have hb0 : 0 < b := by linarith
  have hbu : 0 < b^u := pow_pos hb0 u
  have ha0 : a = 1 / b^u := by field_simp; linarith
  have hc0 : 2*a - 1 = 1 / b^v := by field_simp; linarith
  set F := univ.filter (fun ω : Fin N → Digit =>
      ∃ y ∈ Set.Icc (0:ℝ) 1, ⌊(V a (List.ofFn ω) y + b') / s⌋ = c)
  have hmid : ∀ ω : Fin N → Digit, mid (List.ofFn ω) ∈ range (N+1) := fun ω =>
    mem_range.mpr (Nat.lt_succ_of_le ((mid_le _).trans (by simp)))
  have hcover : F.image (emap a) ⊆ (range (N+1)).biUnion
      (fun k => (F.filter (fun ω => mid (List.ofFn ω) = k)).image (emap a)) := by
    intro e he'
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp he'
    exact mem_biUnion.mpr ⟨_, hmid ω, mem_image.mpr ⟨ω, mem_filter.mpr ⟨hω, rfl⟩, rfl⟩⟩
  refine (card_le_card hcover).trans ((card_biUnion_le).trans ?_)
  calc ∑ k ∈ range (N+1), ((F.filter (fun ω => mid (List.ofFn ω) = k)).image (emap a)).card
      ≤ ∑ _k ∈ range (N+1), ⌊CP ι β u⌋₊ := sum_le_sum fun k hk => ?_
    _ = (N + 1) * ⌊CP ι β u⌋₊ := by rw [sum_const, card_range, smul_eq_mul]
  set G := (F.filter (fun ω => mid (List.ofFn ω) = k)).image (emap a)
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  set l := u * (N - k) + v * k
  have hlv : l ≤ v * N := by
    simp only [l]
    have : u * (N - k) ≤ v * (N - k) := Nat.mul_le_mul_right _ huv.le
    have : v * (N - k) + v * k = v * N := by rw [← mul_add]; congr 1; omega
    omega
  have hbl : 0 < b^l := pow_pos hb0 l
  set lam := a^(N - k) * (1 - 2*a)^k
  have hlam : |lam| = 1 / b^l := by
    simp only [lam, abs_mul, abs_pow]
    rw [abs_of_pos (by rw [ha0]; positivity), show |1 - 2*a| = 2*a - 1 by
      rw [abs_of_neg (by rw [show 1 - 2*a = -(2*a-1) by ring, hc0]; simp; positivity)]; ring,
      hc0, ha0, div_pow, div_pow, one_pow, one_pow, ← pow_mul, ← pow_mul]
    simp only [l]; rw [pow_add]; field_simp
  have hG : ∀ e ∈ G, ∃ ω ∈ F, emap a ω = e ∧ lc u v (List.ofFn ω) = l ∧ e.1 = lam := by
    intro e he'
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp he'
    obtain ⟨hω1, hω2⟩ := mem_filter.mp hω
    refine ⟨ω, hω1, rfl, ?_, ?_⟩
    · rw [lc_eq, List.length_ofFn, hω2]
    · simp only [emap, lam]; rw [sl_eq_pow, List.length_ofFn, hω2]
  have hinj : Set.InjOn (fun e : ℝ × ℝ => e.2) G := by
    intro e he' e' he'' h
    obtain ⟨-, -, -, -, h1⟩ := hG e he'
    obtain ⟨-, -, -, -, h2⟩ := hG e' he''
    exact Prod.ext (h1.trans h2.symm) h
  refine Nat.le_floor ?_
  rw [← card_image_of_injOn hinj]
  have hΔ := ΔP_pos ι hιβ hb hpisot hu hau hav
  have hsl : s ≤ 1 / b^l := hsN.trans (one_div_le_one_div_of_le hbl
    (pow_le_pow_right₀ hb.le hlv))
  set A := (c:ℝ) * s - b' - max lam 0
  have hcard := card_spaced_le (T := G.image (fun e => e.2)) (A := A) (L := |lam| + s)
    (δ := ΔP ι β u / b^l) (by positivity) (by positivity) ?_ ?_
  · calc ((G.image (fun e => e.2)).card : ℝ) ≤ (|lam| + s) / (ΔP ι β u / b^l) + 1 := hcard
      _ ≤ (2 / b^l) / (ΔP ι β u / b^l) + 1 := by
          gcongr; rw [hlam]; have : (2:ℝ) / b^l = 1/b^l + 1/b^l := by ring
          linarith
      _ = CP ι β u := by unfold CP; field_simp; ring
  · intro t ht
    obtain ⟨e, he', rfl⟩ := mem_image.mp ht
    obtain ⟨ω, hω, rfl, -, hsl'⟩ := hG e he'
    obtain ⟨y, hy, hfl⟩ := (mem_filter.mp hω).2
    have hVy : V a (List.ofFn ω) y = (emap a ω).2 + lam * y := by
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
    have habs : max lam 0 - min lam 0 = |lam| := by
      rcases le_total lam 0 with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]; ring
    simp only [A]
    constructor <;> push_cast at hfl' ⊢ <;> linarith
  · intro t ht t' ht' hne
    obtain ⟨e, he', rfl⟩ := mem_image.mp ht
    obtain ⟨e', he'', rfl⟩ := mem_image.mp ht'
    obtain ⟨ω, -, rfl, hcost, -⟩ := hG e he'
    obtain ⟨ω', -, rfl, hcost', -⟩ := hG e' he''
    have := pisot_spacing ι hιβ hint hb hpisot hu huv hau hav (hcost.trans hcost'.symm) hne
    rwa [hcost] at this

/-- **Theorem 11**, error bound: `0 ≤ U_N - dim_H G_a ≤ log (C_β (N+1)) / (N u log b)`. -/
theorem pisot_error {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ UN a N - hdim a ∧
      UN a N - hdim a ≤ log (CP ι β u * (N + 1)) / (N * u * log b) := by
  have hb0 : 0 < b := by linarith
  have hbu : 1 < b^u := one_lt_pow₀ hb hu.ne'
  have hbv : 0 < b^v := pow_pos hb0 v
  have ha0 : a = 1 / b^u := by field_simp; linarith
  have ha12 : 1/2 < a := by
    have : 0 < 2*a - 1 := by
      have : 2*a - 1 = 1 / b^v := by field_simp; linarith
      rw [this]; positivity
    linarith
  have ha1 : a < 1 := by rw [ha0, div_lt_one (by linarith)]; exact hbu
  have hC := CP_ge_one ι hιβ hint hb hpisot hu huv hau hav
  have hN1 : (1:ℝ) ≤ N + 1 := by have := N.cast_nonneg (α := ℝ); linarith
  have hE : 0 ≤ log (CP ι β u * (N + 1)) := log_nonneg (by nlinarith)
  have hla : log (1/a) = u * log b := by rw [ha0, one_div_one_div, log_pow]
  have key := UN_error ha12 ha1 hN hE ?_
  · rw [hla, ← mul_assoc] at key; exact key
  intro P hP h1
  haveI : Nonempty (BAlph P) := nonempty_BAlph h1
  have hfl : 1 ≤ ⌊CP ι β u⌋₊ := Nat.le_floor (by exact_mod_cast hC)
  have hK : 0 < (N + 1) * ⌊CP ι β u⌋₊ := by positivity
  set s := 1 / b^(v*N)
  have hs : 0 < s := by positivity
  have hfr := frate_ge_emap ha12 ha1 hN hP h1 hs hK
    (fun b' c => pisot_count ι hιβ hint hb hpisot hu huv hau hav hs le_rfl b' c)
  have hI := (blockSys ha12 ha1 hN P hP h1).frate_le_Istar hs
  have hm := min_le_left (ent P (emap a)) (blockSys ha12 ha1 hN P hP h1).chi
  have hlogK : log (((N + 1) * ⌊CP ι β u⌋₊ : ℕ) : ℝ) ≤ log (CP ι β u * (N + 1)) := by
    apply log_le_log (by positivity)
    push_cast
    have := Nat.floor_le (show (0:ℝ) ≤ CP ι β u by linarith)
    nlinarith
  linarith

end PisotCount

end
end Okamoto
