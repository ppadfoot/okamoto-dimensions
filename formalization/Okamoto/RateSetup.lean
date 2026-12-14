import Okamoto.GridError

/-! # Affine systems with probabilities and the coded height (Section 3)

`AffSys ι` is a finite list of affine maps `φ_i(x) = u_i + l_i x` of `[0,1]`
with `0 < |l_i| < 1` and positive probabilities. For words of independent
letters, `Tvar S m` is the height `G_m(0)` and `HT S s = lim_m 𝓗_s(T_m)` is the
averaged grid entropy of the coded height. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter
open scoped Topology

/-- A finite affine system on `[0,1]` with probabilities. -/
structure AffSys (ι : Type*) [Fintype ι] where
  u : ι → ℝ
  l : ι → ℝ
  p : ι → ℝ
  l_ne : ∀ i, l i ≠ 0
  l_lt : ∀ i, |l i| < 1
  maps : ∀ i, ∀ x ∈ Set.Icc (0:ℝ) 1, u i + l i * x ∈ Set.Icc (0:ℝ) 1
  p_pos : ∀ i, 0 < p i
  p_sum : ∑ i, p i = 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

namespace AffSys

/-- Translation `G_w(0)` of a word (first letter outermost). -/
def trn : List ι → ℝ
  | [] => 0
  | i :: w => S.u i + S.l i * trn w

/-- Signed slope of a word. -/
def slp : List ι → ℝ
  | [] => 1
  | i :: w => S.l i * slp w

/-- The largest contraction ratio. -/
def rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => |S.l i|

/-- The height after `m` letters. -/
def Tvar (m : ℕ) (ω : Fin m → ι) : ℝ := S.trn (List.ofFn ω)

lemma p_nonneg (i : ι) : 0 ≤ S.p i := (S.p_pos i).le

lemma trn_mem (w : List ι) : S.trn w ∈ Set.Icc (0:ℝ) 1 := by
  induction w with
  | nil => simp [trn]
  | cons i w ih => exact S.maps i _ ih

lemma trn_append (v w : List ι) : S.trn (v ++ w) = S.trn v + S.slp v * S.trn w := by
  induction v with
  | nil => simp [trn, slp]
  | cons i v ih => simp only [List.cons_append, trn, slp, ih]; ring

lemma abs_l_le_rmax (i : ι) : |S.l i| ≤ S.rmax := Finset.le_sup' (fun i => |S.l i|) (mem_univ i)

lemma rmax_lt_one : S.rmax < 1 := by
  unfold rmax
  exact (Finset.sup'_lt_iff _).mpr fun i _ => S.l_lt i

lemma rmax_nonneg : 0 ≤ S.rmax :=
  (abs_nonneg _).trans (S.abs_l_le_rmax (Classical.arbitrary ι))

lemma abs_slp_le (w : List ι) : |S.slp w| ≤ S.rmax ^ w.length := by
  induction w with
  | nil => simp [slp]
  | cons i w ih =>
    rw [slp, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (S.abs_l_le_rmax i) ih (abs_nonneg _) S.rmax_nonneg

lemma Tvar_mem (m : ℕ) (ω : Fin m → ι) : S.Tvar m ω ∈ Set.Icc (0:ℝ) 1 := S.trn_mem _

end AffSys

section general
variable {Ω Ω₁ Ω₂ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

lemma avgEnt_equiv (e : Ω₁ ≃ Ω) (P : Ω → ℝ) (U : Ω → ℝ) (s : ℝ) :
    avgEnt (P ∘ e) (U ∘ e) s = avgEnt P U s := by
  unfold avgEnt gridEnt
  congr 1
  refine intervalIntegral.integral_congr fun b _ => ?_
  exact ent_equiv e P (fun ω => ⌊(U ω + b) / s⌋)

lemma avgEnt_prodW_fst {P₁ : Ω₁ → ℝ} {P₂ : Ω₂ → ℝ} (h2 : ∑ ω, P₂ ω = 1) (U : Ω₁ → ℝ) (s : ℝ) :
    avgEnt (prodW P₁ P₂) (fun q => U q.1) s = avgEnt P₁ U s := by
  unfold avgEnt gridEnt
  congr 1
  refine intervalIntegral.integral_congr fun b _ => ?_
  exact ent_prodW_fst h2 (fun ω => ⌊(U ω + b) / s⌋)

end general

namespace AffSys

lemma iidP_comp_append (m k : ℕ) :
    iidP S.p (m+k) ∘ appendEquiv m k ι = prodW (iidP S.p m) (iidP S.p k) :=
  funext fun q => iidP_append m k q

lemma Tvar_append (m k : ℕ) (u : Fin m → ι) (v : Fin k → ι) :
    S.Tvar (m+k) (appendEquiv m k ι (u, v)) =
      S.Tvar m u + S.slp (List.ofFn u) * S.Tvar k v := by
  simp only [Tvar, appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append, trn_append]

/-- Prefix approximation: `𝓗_s(T_{m+k})` is within `h3 (rmax^m / s)` of `𝓗_s(T_m)`. -/
theorem avgEnt_Tvar_close {s : ℝ} (hs : 0 < s) (m k : ℕ) (hm : S.rmax ^ m ≤ 2/3 * s) :
    |avgEnt (iidP S.p (m+k)) (S.Tvar (m+k)) s - avgEnt (iidP S.p m) (S.Tvar m) s| ≤
      h3 (S.rmax ^ m / s) := by
  have hp := S.p_nonneg
  have hp1 := S.p_sum
  rw [← avgEnt_equiv (appendEquiv m k ι), S.iidP_comp_append m k,
    ← avgEnt_prodW_fst (P₂ := iidP S.p k) (iidP_sum hp1 k) (S.Tvar m)]
  refine avgEnt_error (prodW_nonneg (iidP_nonneg hp m) (iidP_nonneg hp k))
    (by rw [sum_prodW, iidP_sum hp1, iidP_sum hp1, one_mul]) hs
    (pow_nonneg S.rmax_nonneg m) hm fun q => ?_
  simp only [Function.comp]
  rw [show q = (q.1, q.2) from rfl, S.Tvar_append m k q.1 q.2, add_sub_cancel_left, abs_mul]
  have h1 := S.abs_slp_le (List.ofFn q.1)
  rw [List.length_ofFn] at h1
  have h2 := S.Tvar_mem k q.2
  calc |S.slp (List.ofFn q.1)| * |S.Tvar k q.2| ≤ S.rmax ^ m * 1 :=
        mul_le_mul h1 (by rw [abs_of_nonneg h2.1]; exact h2.2) (abs_nonneg _)
          (pow_nonneg S.rmax_nonneg m)
    _ = S.rmax ^ m := mul_one _

lemma tendsto_rmax_pow_div {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m : ℕ => h3 (S.rmax ^ m / s)) atTop (𝓝 0) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one).div_const s)
  rw [zero_div] at this
  have := (continuous_h3.tendsto 0).comp this
  rwa [h3_zero] at this

lemma eventually_rmax_small {s : ℝ} (hs : 0 < s) : ∀ᶠ m : ℕ in atTop, S.rmax ^ m ≤ 2/3 * s :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one).eventually
    (ge_mem_nhds (by positivity))

/-- The averaged grid entropy of the coded height, `𝓗_s(T) = lim_m 𝓗_s(T_m)`. -/
def HT (s : ℝ) : ℝ := limUnder atTop fun m => avgEnt (iidP S.p m) (S.Tvar m) s

theorem cauchy_avgEnt_Tvar {s : ℝ} (hs : 0 < s) :
    CauchySeq fun m => avgEnt (iidP S.p m) (S.Tvar m) s := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((S.eventually_rmax_small hs).and
    ((S.tendsto_rmax_pow_div hs).eventually (gt_mem_nhds hε)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq]
  exact (S.avgEnt_Tvar_close hs N k (hN N le_rfl).1).trans_lt (hN N le_rfl).2

theorem tendsto_HT {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m => avgEnt (iidP S.p m) (S.Tvar m) s) atTop (𝓝 (S.HT s)) :=
  (S.cauchy_avgEnt_Tvar hs).tendsto_limUnder

theorem HT_close {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : S.rmax ^ m ≤ 2/3 * s) :
    |S.HT s - avgEnt (iidP S.p m) (S.Tvar m) s| ≤ h3 (S.rmax ^ m / s) := by
  have ht := ((S.tendsto_HT hs).sub_const (avgEnt (iidP S.p m) (S.Tvar m) s)).abs
  refine le_of_tendsto ht ?_
  rw [eventually_atTop]
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact S.avgEnt_Tvar_close hs m k hm

end AffSys

end
end Okamoto.Info
