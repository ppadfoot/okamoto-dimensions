import Okamoto.BlockSys

/-! # Rows of block words and the grid entropy (Section 4, lower bound of Lemma 5)

Given the middle-digit count `K` and the row `J` of the word made of `m` blocks,
the vertical output lies in an interval of length `2e^{-S}`; at grid width `s` its
label takes at most `2e^{-S}/s + 2` values. Hence
`𝓗_s(T) ≤ H(K, J) + E log(2 e^{-S}/s + 2)`. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

/-- Second moment of a centred sum of independent letters. -/
lemma iid_second_moment {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp1 : ∑ i, p i = 1)
    (g : ι → ℝ) (hg0 : ∑ i, p i * g i = 0) (j : ℕ) :
    ∑ v : Fin j → ι, iidP p j v * (∑ t, g (v t)) ^ 2 = j * ∑ i, p i * g i ^ 2 := by
  classical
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

/-- Mean absolute deviation of a centred sum: at most `√(j σ²)`. -/
lemma iid_abs_dev {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (g : ι → ℝ) (hg0 : ∑ i, p i * g i = 0) (j : ℕ) :
    ∑ v : Fin j → ι, iidP p j v * |∑ t, g (v t)| ≤ sqrt (j * ∑ i, p i * g i ^ 2) := by
  classical
  have hW : ∀ v : Fin j → ι, 0 ≤ iidP p j v := iidP_nonneg hp j
  rw [← iid_second_moment hp1 g hg0 j]
  refine le_sqrt_of_sq_le ?_
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun v : Fin j → ι => sqrt (iidP p j v))
    (fun v => sqrt (iidP p j v) * |∑ t, g (v t)|)
  have e1 : ∀ v : Fin j → ι, sqrt (iidP p j v) * (sqrt (iidP p j v) * |∑ t, g (v t)|) =
      iidP p j v * |∑ t, g (v t)| := fun v => by rw [← mul_assoc, mul_self_sqrt (hW v)]
  have e2 : ∀ v : Fin j → ι, sqrt (iidP p j v) ^ 2 = iidP p j v := fun v => sq_sqrt (hW v)
  have e3 : ∀ v : Fin j → ι, (sqrt (iidP p j v) * |∑ t, g (v t)|) ^ 2 =
      iidP p j v * (∑ t, g (v t)) ^ 2 := fun v => by rw [mul_pow, sq_abs, e2]
  simp only [e1, e2, e3, iidP_sum hp1, one_mul] at cs
  exact cs

variable {a : ℝ} {N : ℕ} (ha12 : 1/2 < a) (ha1 : a < 1) (hN : 1 ≤ N) {P : (Fin N → Digit) → ℝ}
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) [Nonempty (BAlph P)]

/-- The Okamoto word of `m` blocks. -/
def bword {m : ℕ} (v : Fin m → BAlph P) : Block := bflat (List.ofFn v)

/-- Middle-digit count of a block word. -/
def bK {m : ℕ} (v : Fin m → BAlph P) : ℕ := mid (bword v)

/-- Row of a block word. -/
def bJ (a : ℝ) {m : ℕ} (v : Fin m → BAlph P) : ℕ := row a (m * N) (bK v) (bword v)

lemma bword_mem {m : ℕ} (v : Fin m → BAlph P) : bword v ∈ W (m * N) (bK v) := by
  rw [mem_W]; exact ⟨by rw [bword, length_bflat, List.length_ofFn], rfl⟩

include ha12 ha1 hN hP h1

lemma abs_slp_bword {m : ℕ} (v : Fin m → BAlph P) :
    |(blockSys ha12 ha1 hN P hP h1).slp (List.ofFn v)| = height a (m * N) (bK v) := by
  rw [slp_blockSys, abs_sl ha12, scale_eq ha12, length_bflat, List.length_ofFn]
  rfl

lemma output_mem {m e : ℕ} (v : Fin m → BAlph P) (v' : Fin e → BAlph P) :
    (blockSys ha12 ha1 hN P hP h1).Tvar m v +
        (blockSys ha12 ha1 hN P hP h1).slp (List.ofFn v) *
          (blockSys ha12 ha1 hN P hP h1).Tvar e v' ∈
      Set.Icc ((bJ a v : ℝ) * height a (m * N) (bK v))
        (((bJ a v : ℝ) + 2) * height a (m * N) (bK v)) := by
  set S := blockSys ha12 ha1 hN P hP h1
  have ht : S.Tvar e v' ∈ I := S.Tvar_mem e v'
  have hw : bword v ∈ fiber a (m * N) (bK v) (bJ a v) := mem_fiber.mpr ⟨bword_mem v, rfl⟩
  have := V_row ha12 ha1 hw ht
  have e1 : S.Tvar m v + S.slp (List.ofFn v) * S.Tvar e v' = V a (bword v) (S.Tvar e v') := by
    rw [V_affine]
    simp only [AffSys.Tvar, S, trn_blockSys, slp_blockSys, bword]
  rw [e1]; exact this

/-- **Grid bound.** `𝓗_s(T) ≤ H(K, J) + E log(2 e^{-S}/s + 2)` for the block system. -/
theorem HT_le_rows {s : ℝ} (hs : 0 < s) (m : ℕ) :
    (blockSys ha12 ha1 hN P hP h1).HT s ≤
      ent (iidP (blockSys ha12 ha1 hN P hP h1).p m) (pr (fun v => bK v) (fun v => bJ a v)) +
        ∑ v : Fin m → BAlph P, iidP (blockSys ha12 ha1 hN P hP h1).p m v *
          log (2 * height a (m * N) (bK v) / s + 2) := by
  classical
  set S := blockSys ha12 ha1 hN P hP h1
  set B := ent (iidP S.p m) (pr (fun v => bK v) (fun v => bJ a v)) +
    ∑ v : Fin m → BAlph P, iidP S.p m v * log (2 * height a (m * N) (bK v) / s + 2)
  have hfin : ∀ e : ℕ, avgEnt (iidP S.p (m + e)) (S.Tvar (m + e)) s ≤ B := by
    intro e
    rw [← S.avgEnt_append m e s]
    set Pq := prodW (iidP S.p m) (iidP S.p e)
    have hPq : ∀ q, 0 ≤ Pq q := prodW_nonneg (iidP_nonneg S.p_nonneg m) (iidP_nonneg S.p_nonneg e)
    have hPq1 : ∑ q, Pq q = 1 := by
      rw [sum_prodW, iidP_sum S.p_sum m, iidP_sum S.p_sum e, one_mul]
    refine intervalAvg_le hs (intervalIntegrable_gridEnt hPq hPq1 s 0 s) fun b => ?_
    set T := fun q : (Fin m → BAlph P) × (Fin e → BAlph P) =>
      S.Tvar m q.1 + S.slp (List.ofFn q.1) * S.Tvar e q.2
    set Kc : ℕ × ℕ → ℕ := fun x => (⌊(((x.2 : ℝ) + 2) * height a (m * N) x.1 + b) / s⌋ -
      ⌊((x.2 : ℝ) * height a (m * N) x.1 + b) / s⌋ + 1).toNat
    set Sx : ℕ × ℕ → Finset ℤ := fun x => Finset.Icc ⌊((x.2 : ℝ) * height a (m * N) x.1 + b) / s⌋
      ⌊(((x.2 : ℝ) + 2) * height a (m * N) x.1 + b) / s⌋
    have hmono : ∀ x : ℕ × ℕ, ⌊((x.2 : ℝ) * height a (m * N) x.1 + b) / s⌋ ≤
        ⌊(((x.2 : ℝ) + 2) * height a (m * N) x.1 + b) / s⌋ := by
      intro x
      have := height_pos ha12 (m * N) x.1
      exact Int.floor_mono (div_le_div_of_nonneg_right (by nlinarith) hs.le)
    have h := ent_pr_le_add_sum_log (X := fun q => ⌊(T q + b) / s⌋)
      (Y := fun q : (Fin m → BAlph P) × (Fin e → BAlph P) => (bK q.1, bJ a q.1)) hPq hPq1 Kc
      (fun x => by have := hmono x; dsimp only [Kc]; omega) Sx
      (fun x => by simp only [Sx, Kc, Int.card_Icc]; omega)
      (fun q _ => by
        have hm := output_mem ha12 ha1 hN hP h1 q.1 q.2
        simp only [Sx, Finset.mem_Icc]
        exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hm.1]) hs.le),
          Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hm.2]) hs.le)⟩)
    have hfst : ent Pq (fun q : (Fin m → BAlph P) × (Fin e → BAlph P) => (bK q.1, bJ a q.1)) =
        ent (iidP S.p m) (pr (fun v => bK v) (fun v => bJ a v)) :=
      ent_prodW_fst (iidP_sum S.p_sum e) (pr (fun v => bK v) (fun v => bJ a v))
    have hsum : ∑ q, Pq q * log (Kc (bK q.1, bJ a q.1)) ≤
        ∑ v : Fin m → BAlph P, iidP S.p m v * log (2 * height a (m * N) (bK v) / s + 2) := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun v _ => ?_
      simp only [Pq, prodW, ← sum_mul, ← mul_sum, iidP_sum S.p_sum e, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (iidP_nonneg S.p_nonneg m v)
      have hh := height_pos ha12 (m * N) (bK v)
      have hk1 : 1 ≤ Kc (bK v, bJ a v) := by
        have := hmono (bK v, bJ a v); dsimp only [Kc] at this ⊢; omega
      refine log_le_log (by exact_mod_cast hk1) ?_
      simp only [Kc]
      have hx := hmono (bK v, bJ a v)
      simp only at hx
      rw [show (((⌊(((bJ a v : ℝ) + 2) * height a (m * N) (bK v) + b) / s⌋ -
        ⌊((bJ a v : ℝ) * height a (m * N) (bK v) + b) / s⌋ + 1).toNat : ℕ) : ℝ) =
        ((⌊(((bJ a v : ℝ) + 2) * height a (m * N) (bK v) + b) / s⌋ -
        ⌊((bJ a v : ℝ) * height a (m * N) (bK v) + b) / s⌋ + 1 : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
      push_cast
      have f1 := Int.floor_le ((((bJ a v : ℝ) + 2) * height a (m * N) (bK v) + b) / s)
      have f2 := Int.lt_floor_add_one (((bJ a v : ℝ) * height a (m * N) (bK v) + b) / s)
      have : (((bJ a v : ℝ) + 2) * height a (m * N) (bK v) + b) / s -
          ((bJ a v : ℝ) * height a (m * N) (bK v) + b) / s = 2 * height a (m * N) (bK v) / s := by
        field_simp; ring
      linarith
    have h0 := ent_le_pr (X := fun q => ⌊(T q + b) / s⌋)
      (Y := fun q : (Fin m → BAlph P) × (Fin e → BAlph P) => (bK q.1, bJ a q.1)) hPq
    unfold gridEnt
    rw [hfst] at h
    linarith
  have ht := (S.tendsto_HT hs).comp (AffSys.tendsto_shift m)
  exact le_of_tendsto' ht fun e => hfin e

end
end Okamoto
