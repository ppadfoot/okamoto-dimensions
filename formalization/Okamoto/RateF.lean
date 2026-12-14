import Okamoto.RateSetup

/-! # The first-letter information `f(s)` (Section 3)

`frate S s = 𝓗_s(T) - Σ_i p_i 𝓗_{s/r_i}(T)` is the limit of the averaged
information between the first letter and the grid label. It inherits the mesh
inequalities, and it converges to `Istar S = sup f` as `s ↓ 0`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

namespace AffSys

/-- Prepending a letter. -/
def consEquiv (m : ℕ) : ι × (Fin m → ι) ≃ (Fin (m+1) → ι) where
  toFun q := Fin.cons q.1 q.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv q := by simp
  right_inv ω := Fin.cons_self_tail ω

lemma iidP_comp_cons (m : ℕ) : iidP S.p (m+1) ∘ consEquiv m = prodW S.p (iidP S.p m) := by
  funext q
  simp only [Function.comp, consEquiv, Equiv.coe_fn_mk, iidP, prodW, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]

lemma Tvar_cons (m : ℕ) (q : ι × (Fin m → ι)) :
    S.Tvar (m+1) (consEquiv m q) = S.u q.1 + S.l q.1 * S.Tvar m q.2 := by
  simp only [Tvar, consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, trn]

/-- Averaged information between the first letter and the grid label of `T_{m+1}`. -/
def J1 (m : ℕ) (s : ℝ) : ℝ :=
  Jinfo (prodW S.p (iidP S.p m)) (fun q => q.1) (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s

lemma prodW_cons_nonneg (m : ℕ) (q : ι × (Fin m → ι)) : 0 ≤ prodW S.p (iidP S.p m) q :=
  prodW_nonneg S.p_nonneg (iidP_nonneg S.p_nonneg m) q

lemma prodW_cons_sum (m : ℕ) : ∑ q, prodW S.p (iidP S.p m) q = 1 := by
  rw [sum_prodW, S.p_sum, iidP_sum S.p_sum, one_mul]

/-- The first-letter identity at finite depth. -/
theorem avgEnt_succ {s : ℝ} (hs : 0 < s) (m : ℕ) :
    avgEnt (iidP S.p (m+1)) (S.Tvar (m+1)) s =
      S.J1 m s + ∑ i, S.p i * avgEnt (iidP S.p m) (S.Tvar m) (s / |S.l i|) := by
  have hp := S.p_nonneg
  have hp1 := S.p_sum
  rw [← avgEnt_equiv (consEquiv m), S.iidP_comp_cons m]
  have hfun : S.Tvar (m+1) ∘ consEquiv m = fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2 :=
    funext fun q => S.Tvar_cons m q
  rw [hfun]
  have hpt : ∀ b, gridEnt (prodW S.p (iidP S.p m)) (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b =
      minfo (prodW S.p (iidP S.p m)) (fun q => q.1)
        (lab (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b) +
      ∑ i, S.p i * gridEnt (iidP S.p m) (fun v => S.l i * S.Tvar m v + S.u i) s b := by
    intro b
    have h := minfo_prodW_first hp hp1 (iidP_nonneg hp m) (iidP_sum hp1 m)
      (fun i v => ⌊(S.u i + S.l i * S.Tvar m v + b) / s⌋)
    have e : ∀ i, gridEnt (iidP S.p m) (fun v => S.l i * S.Tvar m v + S.u i) s b =
        ent (iidP S.p m) (fun v => ⌊(S.u i + S.l i * S.Tvar m v + b) / s⌋) := by
      intro i; unfold gridEnt; congr 1; funext v; congr 2; ring
    simp only [e]
    rw [gridEnt_eq_lab]
    unfold lab
    linarith
  have hint_i : ∀ i, IntervalIntegrable (fun b => S.p i *
      gridEnt (iidP S.p m) (fun v => S.l i * S.Tvar m v + S.u i) s b) volume 0 s := fun i =>
    (intervalIntegrable_gridEnt (iidP_nonneg hp m) (iidP_sum hp1 m) s 0 s).const_mul _
  have hsumfun : (fun b => ∑ i, S.p i * gridEnt (iidP S.p m) (fun v => S.l i * S.Tvar m v + S.u i) s b)
      = ∑ i, (fun b => S.p i * gridEnt (iidP S.p m) (fun v => S.l i * S.Tvar m v + S.u i) s b) := by
    funext b; simp only [Finset.sum_apply]
  have hsumint : IntervalIntegrable (fun b => ∑ i, S.p i *
      gridEnt (iidP S.p m) (fun v => S.l i * S.Tvar m v + S.u i) s b) volume 0 s := by
    rw [hsumfun]; exact IntervalIntegrable.sum _ fun i _ => hint_i i
  rw [avgEnt, intervalIntegral.integral_congr (fun b _ => hpt b),
    integral_add (intervalIntegrable_minfo_lab (S.prodW_cons_nonneg m) (S.prodW_cons_sum m) s 0 s)
      hsumint, add_div, intervalIntegral.integral_finsetSum fun i _ => hint_i i, sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_div_assoc, ← avgEnt,
    avgEnt_affine hs (S.l_ne i)]

/-- The first-letter information `f(s)`. -/
def frate (s : ℝ) : ℝ := S.HT s - ∑ i, S.p i * S.HT (s / |S.l i|)

lemma abs_l_pos (i : ι) : 0 < |S.l i| := abs_pos.mpr (S.l_ne i)

theorem tendsto_J1 {s : ℝ} (hs : 0 < s) : Tendsto (fun m => S.J1 m s) atTop (𝓝 (S.frate s)) := by
  have h1 := (S.tendsto_HT hs).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m => ∑ i, S.p i * avgEnt (iidP S.p m) (S.Tvar m) (s / |S.l i|)) atTop
      (𝓝 (∑ i, S.p i * S.HT (s / |S.l i|))) :=
    tendsto_finset_sum _ fun i _ => (S.tendsto_HT (div_pos hs (S.abs_l_pos i))).const_mul _
  have := h1.sub h2
  refine this.congr fun m => ?_
  simp only [Function.comp]
  rw [S.avgEnt_succ hs m]; ring

/-- Mesh comparison for `f`. -/
theorem frate_le_of_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    S.frate t ≤ S.frate s + s / t * log 2 :=
  le_of_tendsto_of_tendsto (S.tendsto_J1 (hs.trans_le hst))
    ((S.tendsto_J1 hs).add_const _) (Eventually.of_forall fun m =>
      Jinfo_le_of_le (S.prodW_cons_nonneg m) (S.prodW_cons_sum m) hs hst)

theorem frate_mul_le {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) : S.frate (M * s) ≤ S.frate s :=
  le_of_tendsto_of_tendsto (S.tendsto_J1 (mul_pos (by exact_mod_cast hM) hs)) (S.tendsto_J1 hs)
    (Eventually.of_forall fun m => Jinfo_mul_le (S.prodW_cons_nonneg m) (S.prodW_cons_sum m) hs hM)

theorem frate_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ S.frate s :=
  ge_of_tendsto (S.tendsto_J1 hs) (Eventually.of_forall fun m =>
    Jinfo_nonneg (S.prodW_cons_nonneg m) (S.prodW_cons_sum m) hs)

/-- Entropy of the letter law. -/
def Hp : ℝ := ∑ i, negMulLog (S.p i)

theorem frate_le_Hp {s : ℝ} (hs : 0 < s) : S.frate s ≤ S.Hp :=
  le_of_tendsto (S.tendsto_J1 hs) (Eventually.of_forall fun m => by
    have h := Jinfo_le_ent (C := fun q : ι × (Fin m → ι) => q.1)
      (U := fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) (S.prodW_cons_nonneg m)
      (S.prodW_cons_sum m) hs
    have e := ent_prodW_fst (P₁ := S.p) (iidP_sum S.p_sum m) (id : ι → ι)
    simp only [id] at e
    rw [e, ent_id_eq] at h
    exact h)

/-- `I_* = sup_{s > 0} f(s)`. -/
def Istar : ℝ := ⨆ s : Set.Ioi (0:ℝ), S.frate s

lemma bddAbove_frate : BddAbove (Set.range fun s : Set.Ioi (0:ℝ) => S.frate s) :=
  ⟨S.Hp, by rintro _ ⟨s, rfl⟩; exact S.frate_le_Hp s.2⟩

lemma frate_le_Istar {s : ℝ} (hs : 0 < s) : S.frate s ≤ S.Istar :=
  le_ciSup (f := fun s : Set.Ioi (0:ℝ) => S.frate s) S.bddAbove_frate ⟨s, hs⟩

lemma Istar_le_Hp : S.Istar ≤ S.Hp := ciSup_le fun s => S.frate_le_Hp s.2

lemma Istar_nonneg : 0 ≤ S.Istar := (S.frate_nonneg one_pos).trans (S.frate_le_Istar one_pos)

/-- `f(s) → I_*` as `s ↓ 0`. -/
theorem tendsto_frate : Tendsto S.frate (𝓝[>] 0) (𝓝 S.Istar) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨⟨t, ht⟩, hft⟩ := exists_lt_of_lt_ciSup (f := fun s : Set.Ioi (0:ℝ) => S.frate s)
    (show S.Istar - ε / 2 < S.Istar by linarith)
  simp only at hft
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have ht0 : (0:ℝ) < t := ht
  refine ⟨min t (t * ε / (2 * log 2)), lt_min ht0 (by positivity), fun s hs hd => ?_⟩
  have hs0 : 0 < s := hs
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hd
  have hst : s ≤ t := (hd.trans_le (min_le_left _ _)).le
  have hsmall : s / t * log 2 < ε / 2 := by
    have := hd.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, div_lt_iff₀ ht]; nlinarith
  have h1 := S.frate_le_of_le hs0 hst
  have h2 := S.frate_le_Istar hs0
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end AffSys

end
end Okamoto.Info
