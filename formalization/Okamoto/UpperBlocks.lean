import Okamoto.UpperGibbs

/-! # Lemma 5, the block comparison

Under the Gibbs law on a type of length `mN + r`, the word entropy is at most
`m H(P) + r log 3` and the row entropy is at most `m H_e(P) + r log 3` and
`log 2 + Y`, where `P` is the average of the block marginals; and `m Y(P)` is
within `N log(1/c)` of `Y`. Hence each row term of the finite formula is at most
`F(P, H_e(P)) + C/m`. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

variable {a : ℝ}

/-- Exact map of a word: signed slope and translation. -/
def emapL (a : ℝ) (w : Block) : ℝ × ℝ := (sl a w, V a w 0)

lemma emapL_append (u v : Block) : emapL a (u ++ v) = mcomp (emapL a u) (emapL a v) := by
  simp only [emapL, mcomp, sl_append, V_append]
  rw [V_affine a u]

/-- Composition of finitely many exact maps, the first outermost. -/
def composeAll : {m : ℕ} → (Fin m → ℝ × ℝ) → ℝ × ℝ
  | 0, _ => (1, 0)
  | _ + 1, es => mcomp (es 0) (composeAll fun i => es i.succ)

lemma emapL_flatten {N m : ℕ} (bs : Fin m → Fin N → Digit) :
    emapL a (List.ofFn fun i => List.ofFn (bs i)).flatten = composeAll fun i => emap a (bs i) := by
  induction m with
  | zero => simp [emapL, composeAll, sl, V]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, emapL_append, ih (fun i => bs i.succ), composeAll]
    rfl

lemma row_eq_emapL (l k : ℕ) (w : Block) :
    row a l k w = ⌊min (emapL a w).2 ((emapL a w).2 + (emapL a w).1) / height a l k⌋₊ := by
  simp only [row, low, emapL]
  rw [V_affine a w 1, mul_one]

/-- The log contraction of a block. -/
def lamB (a : ℝ) {n : ℕ} (u : Fin n → Digit) : ℝ := log (1 / scale a (List.ofFn u))

/-- The mean log contraction of a law on blocks. -/
def Yb (a : ℝ) {N : ℕ} (P : (Fin N → Digit) → ℝ) : ℝ := ∑ u, P u * lamB a u

lemma scale_pos (ha12 : 1/2 < a) (w : Block) : 0 < scale a w := by
  rw [scale_eq ha12]; exact height_pos ha12 _ _

lemma lamB_bounds (ha12 : 1/2 < a) (ha1 : a < 1) {n : ℕ} (u : Fin n → Digit) :
    n * log (1 / a) ≤ lamB a u ∧ lamB a u ≤ n * log (1 / (2*a-1)) := by
  have hs := scale_pos ha12 (List.ofFn u)
  have h1 := scale_le ha12 ha1 (List.ofFn u)
  have h2 := scale_ge ha12 ha1 (List.ofFn u)
  rw [List.length_ofFn] at h1 h2
  unfold lamB
  rw [one_div, log_inv, one_div, log_inv, one_div, log_inv]
  constructor
  · have := log_le_log hs h1; rw [log_pow] at this; linarith
  · have := log_le_log (by have : 0 < 2*a-1 := by linarith
                           positivity) h2
    rw [log_pow] at this; linarith

lemma scale_flatten {N m : ℕ} (bs : Fin m → Fin N → Digit) :
    scale a (List.ofFn fun i => List.ofFn (bs i)).flatten = ∏ i, scale a (List.ofFn (bs i)) := by
  induction m with
  | zero => simp [scale]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, scale_append, ih (fun i => bs i.succ), Fin.prod_univ_succ]

lemma log_scale_wordBR (ha12 : 1/2 < a) {N m r : ℕ} (q : (Fin m → Fin N → Digit) × (Fin r → Digit)) :
    log (1 / scale a (wordBR q)) = ∑ i, lamB a (q.1 i) + lamB a q.2 := by
  rw [wordBR, scale_append, scale_flatten, one_div, log_inv, log_mul
    (prod_ne_zero_iff.mpr fun i _ => (scale_pos ha12 _).ne') (scale_pos ha12 _).ne',
    log_prod (fun i _ => (scale_pos ha12 _).ne')]
  simp only [lamB, one_div, log_inv, neg_add, sum_neg_distrib]

/-- The average of the block marginals. -/
def avgMarg {N m r : ℕ} (Q : (Fin m → Fin N → Digit) × (Fin r → Digit) → ℝ) (u : Fin N → Digit) : ℝ :=
  (1 / m : ℝ) * ∑ i, mass Q (fun q => q.1 i) u

section bounds
variable {N m r : ℕ} {Q : (Fin m → Fin N → Digit) × (Fin r → Digit) → ℝ}
  (hQ : ∀ q, 0 ≤ Q q) (hQ1 : ∑ q, Q q = 1) (hm : 1 ≤ m)
include hQ hQ1 hm

lemma avgMarg_simplex : avgMarg Q ∈ stdSimplex ℝ (Fin N → Digit) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨fun u => mul_nonneg (by positivity) (sum_nonneg fun i _ => mass_nonneg hQ u), ?_⟩
  simp only [avgMarg, ← mul_sum]
  rw [sum_comm]
  have : ∀ i : Fin m, ∑ u, mass Q (fun q => q.1 i) u = 1 := fun i => by
    rw [sum_mass_of_subset univ (subset_univ _), hQ1]
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

omit hm in
lemma ent_rem_le : ent Q (fun q => q.2) ≤ r * log 3 := by
  have := ent_le_log_card hQ hQ1 (univ : Finset (Fin r → Digit)) (X := fun q => q.2)
    fun _ _ => mem_univ _
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow] at this
  exact this

lemma ent_word_le : ent Q wordBR ≤ m * ent (avgMarg Q) id + r * log 3 := by
  classical
  have e1 : ent Q wordBR = ent Q id := ent_comp_injective (X := id) (f := wordBR) wordBR_injective
  have e2 : ent Q id = ent Q (pr (fun q => q.1) (fun q => q.2)) := ent_congr fun q q' => by
    simp [pr, Prod.ext_iff]
  have h3 := ent_pr_le (X := fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => q.1)
    (Y := fun q => q.2) hQ hQ1
  have h4 : ent Q (fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => q.1) ≤
      ∑ i, ent Q (fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => q.1 i) :=
    ent_pi_le hQ hQ1 (fun i q => q.1 i)
  have h5 := ent_avg_le hQ hm (fun i (q : (Fin m → Fin N → Digit) × (Fin r → Digit)) => q.1 i)
    (id : (Fin N → Digit) → (Fin N → Digit))
  have h6 := ent_rem_le hQ hQ1
  rw [e1, e2]
  have : ∑ i, ent Q (id ∘ fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => q.1 i) =
      ∑ i, ent Q (fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => q.1 i) := rfl
  rw [this] at h5
  unfold avgMarg
  linarith

lemma ent_row_le (l k : ℕ) :
    ent Q (fun q => row a l k (wordBR q)) ≤ m * ent (avgMarg Q) (emap a) + r * log 3 := by
  classical
  set G : (Fin m → ℝ × ℝ) × (Fin r → Digit) → ℕ := fun x =>
    ⌊min (mcomp (composeAll x.1) (emapL a (List.ofFn x.2))).2
      ((mcomp (composeAll x.1) (emapL a (List.ofFn x.2))).2 +
        (mcomp (composeAll x.1) (emapL a (List.ofFn x.2))).1) / height a l k⌋₊
  have hG : (fun q => row a l k (wordBR q)) =
      G ∘ pr (fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => fun i => emap a (q.1 i))
        (fun q => q.2) := by
    funext q
    simp only [Function.comp, G, pr]
    rw [row_eq_emapL, wordBR, emapL_append, emapL_flatten]
  rw [hG]
  have h1 := ent_comp_le (X := pr (fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) =>
    fun i => emap a (q.1 i)) (fun q => q.2)) hQ G
  have h2 := ent_pr_le (X := fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) =>
    fun i => emap a (q.1 i)) (Y := fun q => q.2) hQ hQ1
  have h3 := ent_pi_le hQ hQ1 (fun i (q : (Fin m → Fin N → Digit) × (Fin r → Digit)) => emap a (q.1 i))
  have h4 := ent_avg_le hQ hm (fun i (q : (Fin m → Fin N → Digit) × (Fin r → Digit)) => q.1 i)
    (emap a)
  have h5 := ent_rem_le hQ hQ1
  have : ∑ i, ent Q (emap a ∘ fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => q.1 i) =
      ∑ i, ent Q (fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => emap a (q.1 i)) := rfl
  rw [this] at h4
  unfold avgMarg
  linarith

omit hm in
lemma ent_row_le_Y (ha12 : 1/2 < a) (ha1 : a < 1) {l k : ℕ} (hk : k ≤ l)
    (hsupp : ∀ q, Q q ≠ 0 → wordBR q ∈ W l k) :
    ent Q (fun q => row a l k (wordBR q)) ≤ log 2 + Y a l k := by
  obtain ⟨q₀, hq₀⟩ : ∃ q, Q q ≠ 0 := by
    by_contra h; push Not at h; simp [h] at hQ1
  have hcard := ent_le_log_card hQ hQ1 (rows a l k) (X := fun q => row a l k (wordBR q))
    fun q hq => mem_image_of_mem _ (hsupp q hq.ne')
  have hpos : 0 < (rows a l k).card := card_pos.mpr ⟨_, mem_image_of_mem _ (hsupp q₀ hq₀)⟩
  have hr := rows_card ha12 ha1 hk (a := a)
  have hh := height_pos ha12 l k
  have : log (rows a l k).card ≤ log (2 / height a l k) :=
    log_le_log (by exact_mod_cast hpos) (by rw [le_div_iff₀ hh]; exact hr)
  rw [log_div (by norm_num) hh.ne'] at this
  unfold Y; linarith

lemma Y_block_rel (ha12 : 1/2 < a) (ha1 : a < 1) {l k : ℕ}
    (hsupp : ∀ q, Q q ≠ 0 → wordBR q ∈ W l k) :
    m * Yb a (avgMarg Q) ≤ Y a l k ∧ Y a l k ≤ m * Yb a (avgMarg Q) + r * log (1 / (2*a-1)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have key : m * Yb a (avgMarg Q) = ∑ q, Q q * ∑ i, lamB a (q.1 i) := by
    unfold Yb avgMarg
    rw [mul_sum]
    have : ∀ u, (m:ℝ) * ((1 / m) * (∑ i, mass Q (fun q => q.1 i) u) * lamB a u) =
        ∑ i, mass Q (fun q => q.1 i) u * lamB a u := fun u => by
      rw [← sum_mul]; field_simp
    simp_rw [this]
    rw [sum_comm]
    simp_rw [sum_mass_mul_of_subset (P := Q) univ (subset_univ _), mul_sum]
    rw [sum_comm]
  have hrel : ∀ q, Q q ≠ 0 → ∑ i, lamB a (q.1 i) = Y a l k - lamB a q.2 := by
    intro q hq
    have hw := hsupp q hq
    have := log_scale_wordBR ha12 q
    rw [scale_eq ha12, (mem_W.mp hw).1, (mem_W.mp hw).2] at this
    unfold Y; rw [one_div, log_inv] at this; linarith
  have hb := fun q : (Fin m → Fin N → Digit) × (Fin r → Digit) => lamB_bounds ha12 ha1 q.2
  have hla : 0 ≤ log (1 / a) := by rw [one_div, log_inv]; linarith [log_neg (by linarith) ha1]
  have hsum : ∑ q, Q q * ∑ i, lamB a (q.1 i) = Y a l k - ∑ q, Q q * lamB a q.2 := by
    rw [← (by rw [hQ1, one_mul] : (∑ q, Q q) * Y a l k = Y a l k), sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : Q q = 0
    · rw [hq]; simp
    · rw [hrel q hq]; ring
  rw [key, hsum]
  constructor
  · have : 0 ≤ ∑ q, Q q * lamB a q.2 := sum_nonneg fun q _ => mul_nonneg (hQ q)
      (le_trans (mul_nonneg (Nat.cast_nonneg _) hla) (hb q).1)
    linarith
  · have : ∑ q, Q q * lamB a q.2 ≤ r * log (1 / (2*a-1)) := by
      calc ∑ q, Q q * lamB a q.2 ≤ ∑ q, Q q * (r * log (1 / (2*a-1))) :=
            sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hb q).2 (hQ q)
        _ = r * log (1 / (2*a-1)) := by rw [← sum_mul, hQ1, one_mul]
    linarith

end bounds

end
end Okamoto
