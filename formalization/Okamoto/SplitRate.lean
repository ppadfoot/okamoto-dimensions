import Okamoto.TeleBlocks
import Okamoto.RateMain
import Okamoto.ExactMap

/-! # Doubling the exact-map entropy (Theorem 12, entropy part)

For an affine system, `H(G_{n+m}) ≤ H(G_n) + H(G_m)` (subadditivity), so
`h = lim H(G_n)/n` by Fekete's lemma.  If at most `K` pairs of exact maps of
length `m` compose to any given map, then `2 H(G_m) ≤ H(G_{2m}) + log K`.
Iterating over the lengths `2^j` bounds `H(G_1) - h` by the weighted sum of
the logarithmic pair counts. -/

namespace Okamoto.Info
noncomputable section
open Real Finset Filter
open scoped Topology

namespace AffSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

lemma emapS_append (n m : ℕ) (q : (Fin n → ι) × (Fin m → ι)) :
    S.emapS (n+m) (appendEquiv n m ι q) = mcomp (S.emapS n q.1) (S.emapS m q.2) := by
  simp only [emapS, appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append, S.slp_append,
    S.trn_append, mcomp]

theorem hS_add_le (n m : ℕ) : S.hS (n+m) ≤ S.hS n + S.hS m := by
  have hp := S.p_nonneg
  have hp1 := S.p_sum
  rw [hS, ent_iid_append n m]
  have he : (fun q => S.emapS (n+m) (appendEquiv n m ι q)) =
      (fun x => mcomp x.1 x.2) ∘ (fun q : (Fin n → ι) × (Fin m → ι) =>
        (S.emapS n q.1, S.emapS m q.2)) := funext fun q => S.emapS_append n m q
  rw [he]
  refine (ent_comp_le (prodW_nonneg (iidP_nonneg hp n) (iidP_nonneg hp m)) _).trans ?_
  rw [ent_prodW_pair (iidP_nonneg hp n) (iidP_nonneg hp m) (iidP_sum hp1 n) (iidP_sum hp1 m)]
  rfl

/-- Fekete: `H(G_n)/n → h`. -/
theorem tendsto_hS : Tendsto (fun n : ℕ => S.hS n / n) atTop (𝓝 S.hrate) := by
  have hsub : Subadditive S.hS := fun m n => S.hS_add_le m n
  have hb : BddBelow (Set.range fun n : ℕ => S.hS n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (S.hS_nonneg n) n.cast_nonneg⟩
  have e : S.hrate = hsub.lim := by rw [Subadditive.lim]; rfl
  rw [e]; exact hsub.tendsto_lim hb

/-- One doubling step. -/
theorem hS_double (m K : ℕ) (hK : 0 < K)
    (hcount : ∀ F : ℝ × ℝ, ((univ.filter (fun q : (Fin m → ι) × (Fin m → ι) =>
      mcomp (S.emapS m q.1) (S.emapS m q.2) = F)).image
        (fun q => (S.emapS m q.1, S.emapS m q.2))).card ≤ K) :
    2 * S.hS m ≤ S.hS (m + m) + log K := by
  classical
  have hp := S.p_nonneg
  have hp1 := S.p_sum
  set Pq := prodW (iidP S.p m) (iidP S.p m)
  have hPq : ∀ q, 0 ≤ Pq q := prodW_nonneg (iidP_nonneg hp m) (iidP_nonneg hp m)
  have hPq1 : ∑ q, Pq q = 1 := by rw [sum_prodW, iidP_sum hp1, one_mul]
  set X : (Fin m → ι) × (Fin m → ι) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun q => (S.emapS m q.1, S.emapS m q.2)
  set Y : (Fin m → ι) × (Fin m → ι) → ℝ × ℝ := fun q => mcomp (X q).1 (X q).2
  have hX : ent Pq X = S.hS m + S.hS m :=
    ent_prodW_pair (iidP_nonneg hp m) (iidP_nonneg hp m) (iidP_sum hp1 m) (iidP_sum hp1 m) _ _
  have hY : S.hS (m+m) = ent Pq Y := by
    rw [hS, ent_iid_append m m]; congr 1; funext q; exact S.emapS_append m m q
  have hpr := ent_pr_le_add_sum_log hPq hPq1 (fun _ => K) (fun _ => hK)
    (fun F => (univ.filter (fun q : (Fin m → ι) × (Fin m → ι) =>
      mcomp (S.emapS m q.1) (S.emapS m q.2) = F)).image X) (fun F => hcount F)
    (fun q _ => mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
  rw [← Finset.sum_mul, hPq1, one_mul] at hpr
  have hle := ent_le_pr (X := X) (Y := Y) hPq
  linarith

/-- Iterating the doubling step. -/
theorem hrate_ge_of_double (c : ℕ → ℝ) (hc : ∀ j, 2 * S.hS (2^j) ≤ S.hS (2^(j+1)) + c j)
    (E : ℝ) (hE : ∀ j, ∑ i ∈ range j, c i / 2^(i+1) ≤ E) : S.hS 1 - E ≤ S.hrate := by
  have key : ∀ j, S.hS 1 - ∑ i ∈ range j, c i / 2^(i+1) ≤ S.hS (2^j) / 2^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have h := hc j
      have h2 : (0:ℝ) < 2^(j+1) := by positivity
      have e : S.hS (2^j) / 2^j = 2 * S.hS (2^j) / 2^(j+1) := by
        rw [pow_succ]; field_simp
      have e2 : S.hS (2^j) / 2^j - c j / 2^(j+1) ≤ S.hS (2^(j+1)) / 2^(j+1) := by
        rw [e, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) h2.le
      linarith
  have ht := S.tendsto_hS.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
  simp only [Function.comp, Nat.cast_pow, Nat.cast_ofNat]
  linarith [key j, hE j]

end AffSys

/-- `∑_{i<j} 1/2^{i+1} ≤ 1`. -/
lemma sum_geom_half (j : ℕ) : ∑ i ∈ range j, (1:ℝ) / 2^(i+1) = 1 - 1 / 2^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring

/-- `∑_{i<j} i/2^{i+1} = 1 - (j+1)/2^j ≤ 1`. -/
lemma sum_arith_half (j : ℕ) : ∑ i ∈ range j, (i:ℝ) / 2^(i+1) = 1 - (j + 1) / 2^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; field_simp; ring

/-- The weighted sum of the pair-count logarithms. -/
lemma sum_count_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (c : ℕ → ℝ)
    (hc : ∀ i, c i ≤ A + B * i) (j : ℕ) :
    ∑ i ∈ range j, c i / 2^(i+1) ≤ A + B := by
  have h1 : ∑ i ∈ range j, c i / 2^(i+1) ≤ ∑ i ∈ range j, (A * (1 / 2^(i+1)) + B * (i / 2^(i+1))) :=
    sum_le_sum fun i _ => by
      have h2 : (0:ℝ) < 2^(i+1) := by positivity
      rw [div_le_iff₀ h2]
      have := hc i
      field_simp
      nlinarith
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_geom_half, sum_arith_half] at h1
  have h3 : (0:ℝ) ≤ 1 / 2^j := by positivity
  have h4 : (0:ℝ) ≤ (j + 1) / 2^j := by positivity
  nlinarith

end
end Okamoto.Info
