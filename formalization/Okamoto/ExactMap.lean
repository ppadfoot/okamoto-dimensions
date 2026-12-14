import Okamoto.Iid
import Okamoto.Assouad

/-! # Exact vertical maps of random words

Independent letters with the law `p = (a, 2a-1, a)/(4a-1)`. The exact affine
map of a word of length `N` (signed slope and translation) has entropy
`hN a N`. It is subadditive, and it bounds the Assouad dimension below
(Theorem 16). -/

namespace Okamoto
noncomputable section
open Real Set Filter Info
open scoped Topology

/-- The law `p = (a, 2a-1, a)/(4a-1)` on the three letters. -/
def pvec (a : ℝ) (i : Digit) : ℝ := if i = 1 then (2*a-1)/(4*a-1) else a/(4*a-1)

/-- The exact vertical map of a word: signed slope and translation. -/
def emap (a : ℝ) {n : ℕ} (ω : Fin n → Digit) : ℝ × ℝ :=
  (sl a (List.ofFn ω), V a (List.ofFn ω) 0)

/-- Entropy of the exact map of `N` independent letters of law `pvec a`. -/
def hN (a : ℝ) (N : ℕ) : ℝ := ent (iidP (pvec a) N) (emap a)

/-- The mean negative log contraction `χ`. -/
def chiA (a : ℝ) : ℝ := -(2*a*log a + (2*a-1)*log (2*a-1)) / (4*a-1)

/-- Entropy of the letter law. -/
def Hp (a : ℝ) : ℝ := ∑ i, negMulLog (pvec a i)

variable {a : ℝ}

lemma pvec_nonneg (ha12 : 1/2 < a) (i : Digit) : 0 ≤ pvec a i := by
  unfold pvec; split_ifs <;> apply div_nonneg <;> linarith

lemma pvec_sum (ha12 : 1/2 < a) : ∑ i, pvec a i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [pvec, show (0:Digit) ≠ 1 by decide, show (2:Digit) ≠ 1 by decide, if_true, if_false]
  have hZ : (4*a-1) ≠ 0 := by linarith
  have h1 : (2*a)/(4*a-1) + (2*a-1)/(4*a-1) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hZ]; ring
  linear_combination h1

lemma Hp_eq (ha12 : 1/2 < a) : Hp a = chiA a + log (4*a-1) := by
  have hZ : 0 < 4*a-1 := by linarith
  have ha : 0 < a := by linarith
  have hc : 0 < 2*a-1 := by linarith
  rw [Hp, Fin.sum_univ_three]
  simp only [pvec, show (0:Digit) ≠ 1 by decide, show (2:Digit) ≠ 1 by decide, if_true, if_false,
    negMulLog, chiA, log_div ha.ne' hZ.ne', log_div hc.ne' hZ.ne']
  have h1 : (2*a)/(4*a-1) + (2*a-1)/(4*a-1) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hZ.ne']; ring
  linear_combination (log (4*a-1)) * h1

lemma sl_append (a : ℝ) (u v : Block) : sl a (u ++ v) = sl a u * sl a v := by
  induction u with
  | nil => simp [sl]
  | cons i u ih => simp only [List.cons_append, sl, ih]; ring

/-- Composition of exact maps. -/
def mcomp (f g : ℝ × ℝ) : ℝ × ℝ := (f.1 * g.1, f.2 + f.1 * g.2)

lemma emap_append {n m : ℕ} (u : Fin n → Digit) (v : Fin m → Digit) :
    emap a (Fin.append u v) = mcomp (emap a u) (emap a v) := by
  simp only [emap, mcomp, List.ofFn_fin_append, sl_append, V_append]
  rw [V_affine a (List.ofFn u)]

variable (ha12 : 1/2 < a)
include ha12

/-- Subadditivity of exact map entropy. -/
theorem hN_add_le (n m : ℕ) : hN a (n+m) ≤ hN a n + hN a m := by
  have hp := pvec_nonneg ha12
  have hp1 := pvec_sum ha12
  rw [hN, ent_iid_append n m]
  have he : (fun q => emap a (appendEquiv n m Digit q)) =
      (fun x => mcomp x.1 x.2) ∘ (fun q : (Fin n → Digit) × (Fin m → Digit) =>
        (emap a q.1, emap a q.2)) := by
    funext q; exact emap_append q.1 q.2
  rw [he]
  refine (ent_comp_le (prodW_nonneg (iidP_nonneg hp n) (iidP_nonneg hp m)) _).trans ?_
  rw [ent_prodW_pair (iidP_nonneg hp n) (iidP_nonneg hp m) (iidP_sum hp1 n) (iidP_sum hp1 m)]
  rfl

theorem hN_mul_le (N q : ℕ) : hN a (q*N) ≤ q * hN a N := by
  induction q with
  | zero =>
    simp only [zero_mul, Nat.cast_zero]
    rw [hN, ent_eq_zero_of_const (iidP_sum (pvec_sum ha12) 0) (fun x y => by
      rw [Subsingleton.elim x y])]
  | succ q ih =>
    rw [Nat.succ_mul]
    refine (hN_add_le ha12 _ _).trans ?_
    push_cast; linarith

/-- Words with a given exact map number at most `Lmax a n`. -/
lemma card_fiber_emap_le (n : ℕ) (b : ℝ × ℝ) :
    ((Finset.univ : Finset (Fin n → Digit)).filter (fun ω => emap a ω = b)).card ≤ Lmax a n := by
  classical
  calc ((Finset.univ : Finset (Fin n → Digit)).filter (fun ω => emap a ω = b)).card
      = (((Finset.univ : Finset (Fin n → Digit)).filter (fun ω => emap a ω = b)).image
          List.ofFn).card := (Finset.card_image_of_injective _ List.ofFn_injective).symm
    _ ≤ ((words n).filter (fun w => b.2 ∈ J a w)).card := by
        apply Finset.card_le_card
        intro w hw
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hw
        have he := (Finset.mem_filter.mp hω).2
        refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
        rw [← he]
        exact V_bounds a _ (show (0:ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
    _ = mcount a n b.2 := by unfold mcount; congr
    _ ≤ Lmax a n := mcount_le_Lmax n b.2

/-- `log L_n ≥ H(W) - H(V_W) = n H(p) - h_n`. -/
theorem log_Lmax_ge (n : ℕ) : n * Hp a - hN a n ≤ log (Lmax a n) := by
  classical
  have hp := pvec_nonneg ha12
  have hp1 := pvec_sum ha12
  have hW := ent_iid_word hp hp1 n
  have hpr : ent (iidP (pvec a) n) (pr id (emap a)) = ent (iidP (pvec a) n) id :=
    ent_congr fun x y => by
      simp only [pr, id, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
  have hb := ent_pr_le_add_log (X := (id : (Fin n → Digit) → (Fin n → Digit))) (Y := emap a)
    (iidP_nonneg hp n) (iidP_sum hp1 n) (K := Lmax a n) (one_le_Lmax n)
    (fun b => (Finset.univ : Finset (Fin n → Digit)).filter (fun ω => emap a ω = b))
    (card_fiber_emap_le ha12 n) (fun ω _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  rw [hpr, hW] at hb
  rw [Hp]; unfold hN; linarith

variable (ha1 : a < 1)
include ha1

/-- The growth rate of `L_n` is at least `H(p) - h_N/N`. -/
theorem lrate_ge {N : ℕ} (hN0 : 0 < N) : Hp a - hN a N / N ≤ lrate a := by
  have ha : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hqN : Tendsto (fun q : ℕ => q * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun q hq => le_trans hq (Nat.le_mul_of_pos_right q hN0)⟩
  have ht := (lrate_tendsto ha ha1 hh).comp hqN
  refine ge_of_tendsto ht (eventually_atTop.mpr ⟨1, fun q hq => ?_⟩)
  simp only [Function.comp]
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h1 := log_Lmax_ge ha12 (q*N)
  have h2 := hN_mul_le ha12 N q
  rw [le_div_iff₀ (by positivity)]
  push_cast at h1 ⊢
  have : hN a N / N * (q * N) = q * hN a N := by field_simp
  nlinarith

/-- Theorem 16, the entropy bound: `dim_A G_a ≥ D_B(a) + (χ - h_N/N)/log 3`. -/
theorem assouad_ge_entropy {N : ℕ} (hN0 : 0 < N) :
    boxD a + (chiA a - hN a N / N) / log 3 ≤ assouadDim (graph a) := by
  have ha : 0 < a := by linarith
  have hh : a ≠ 1/2 := by intro h; linarith
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  rw [assouad_dim_eq ha ha1 hh ha12, boxD]
  have := lrate_ge ha12 ha1 hN0
  rw [Hp_eq ha12] at this
  have h2 : (log (4*a-1) + (chiA a - hN a N / N)) / log 3 ≤ lrate a / log 3 :=
    div_le_div_of_nonneg_right (by linarith) hl3.le
  rw [add_div] at h2
  linarith

end
end Okamoto
