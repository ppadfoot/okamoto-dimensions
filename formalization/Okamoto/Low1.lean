import Okamoto.Pis8
/-!
# Theorem 10, lower certificate: information through a fixed partition

For a finite set `Br` of breakpoints, `cidx Br y` counts the breakpoints `≤ y`; its level sets
are the cells of a partition of the line into intervals.  If the stationary measure has no
atoms, the first-letter information is at least `H(p) - E`, where `E` is the conditional
entropy of the first letter given the cell of the output under the limit law.  Grid labels are
coarsened to the cell of the left end of their grid interval, which loses information, and at a
small fixed mesh and large depth the joint law of the first letter and this cell is uniformly
close to the limit law, by coupling the finite approximations with the coded output.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal

/-! ### Cells of a finite set of breakpoints -/

/-- The cell index: the number of breakpoints at or below `y`. -/
def cidx (Br : Finset ℝ) (y : ℝ) : ℕ := (Br.filter (· ≤ y)).card

lemma cidx_le (Br : Finset ℝ) (y : ℝ) : cidx Br y ≤ Br.card := Finset.card_filter_le _ _

lemma cidx_mono (Br : Finset ℝ) : Monotone (cidx Br) := by
  intro a b hab
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.trans hab⟩

lemma measurable_cidx (Br : Finset ℝ) : Measurable (cidx Br) := (cidx_mono Br).measurable

lemma exists_br_of_lt {Br : Finset ℝ} {y y' : ℝ} (h : cidx Br y < cidx Br y') :
    ∃ e ∈ Br, y < e ∧ e ≤ y' := by
  by_contra hc
  push Not at hc
  apply absurd h (not_lt.mpr (Finset.card_le_card fun e he => ?_))
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, (lt_or_ge y e).elim (fun hy => absurd he.2 (not_le.mpr (hc e he.1 hy))) id⟩

lemma exists_br_of_ne {Br : Finset ℝ} {y y' : ℝ} (h : cidx Br y ≠ cidx Br y') :
    ∃ e ∈ Br, |y' - e| ≤ |y - y'| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · obtain ⟨e, he, h1, h2⟩ := exists_br_of_lt h
    exact ⟨e, he, by rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; linarith⟩
  · obtain ⟨e, he, h1, h2⟩ := exists_br_of_lt h
    exact ⟨e, he, by rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; linarith⟩

/-! ### The conditional entropy as a function of the joint masses -/

/-- The conditional entropy of the first coordinate given the second, from joint masses. -/
def Φc {ι κ : Type*} [Fintype ι] [Fintype κ] (t : ι → κ → ℝ) : ℝ :=
  ∑ n, ((∑ i, negMulLog (t i n)) - negMulLog (∑ i, t i n))

lemma continuous_Φc {ι κ : Type*} [Fintype ι] [Fintype κ] : Continuous (Φc (ι := ι) (κ := κ)) := by
  unfold Φc
  refine continuous_finsetSum _ fun n _ => ?_
  refine (continuous_finsetSum _ fun i _ =>
    continuous_negMulLog.comp ((continuous_apply n).comp (continuous_apply i))).sub ?_
  exact continuous_negMulLog.comp (continuous_finsetSum _ fun i _ =>
    (continuous_apply n).comp (continuous_apply i))

section ent
variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]

lemma ent_eq_sum_superset (P : Ω → ℝ) (X : Ω → α) {s : Finset α}
    (hs : Finset.univ.image X ⊆ s) : ent P X = ∑ a ∈ s, negMulLog (mass P X a) := by
  rw [ent]
  refine Finset.sum_subset hs fun a _ ha => ?_
  have : mass P X a = 0 := by
    rw [mass]; refine Finset.sum_eq_zero fun ω hω => ?_
    exact absurd (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩) ha
  rw [this, negMulLog_zero]

lemma mass_eq_zero_of {P : Ω → ℝ} {X : Ω → α} {a : α} (h : ∀ ω, X ω ≠ a) : mass P X a = 0 := by
  rw [mass]; exact Finset.sum_eq_zero fun ω hω => absurd (Finset.mem_filter.mp hω).2 (h ω)

end ent

/-- **The conditional entropy identity.** `H(X,Y) - H(Y)` is `Φc` of the joint masses. -/
lemma ent_pr_sub_eq {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (P : Ω → ℝ) (X : Ω → ι) (Y : Ω → κ) :
    ent P (pr X Y) - ent P Y = Φc fun i n => mass P (pr X Y) (i, n) := by
  classical
  have h1 : ent P (pr X Y) = ∑ z ∈ (Finset.univ : Finset (ι × κ)), negMulLog (mass P (pr X Y) z) :=
    ent_eq_sum_superset P (pr X Y) (Finset.subset_univ _)
  have h2 : ent P Y = ∑ n, negMulLog (mass P Y n) :=
    ent_eq_sum_superset P Y (Finset.subset_univ _)
  have h3 : ∀ n, mass P Y n = ∑ i, mass P (pr X Y) (i, n) := by
    intro n
    rw [← mass_pr_marginal P X Y n]
    refine Finset.sum_subset (Finset.subset_univ (Finset.univ.image X)) fun i _ hi => ?_
    refine mass_eq_zero_of fun ω h => hi ?_
    simp only [pr, Prod.mk.injEq] at h
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, h.1⟩
  rw [h1, h2, ← Finset.univ_product_univ, Finset.sum_product_right, ← Finset.sum_sub_distrib, Φc]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [h3]

/-- The mutual information with a finite label, through the joint masses. -/
lemma minfo_eq_Φc {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (P : Ω → ℝ) (X : Ω → ι) (Y : Ω → κ) :
    minfo P X Y = ent P X - Φc fun i n => mass P (pr X Y) (i, n) := by
  rw [← ent_pr_sub_eq, minfo]; ring

/-! ### Small balls of a measure without atoms -/

/-- A finite measure without atoms, carried by a compact set, gives uniformly small mass to
small closed balls. -/
theorem ball_unif {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set ℝ} (hK : IsCompact K)
    (hKc : μ Kᶜ = 0) (hna : ∀ x, μ {x} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, μ.real (closedBall x δ) ≤ ε := by
  have hr : ∀ c : ℝ, ∃ r > 0, μ (cthickening r {c}) < ENNReal.ofReal ε := by
    intro c
    have ht := tendsto_measure_cthickening_of_isClosed (μ := μ) (s := {c})
      ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
    rw [hna c] at ht
    have hev := ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
    have hd : dist (δ / 2) 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    exact ⟨δ / 2, half_pos hδ, hδ' hd⟩
  choose r hr0 hr using hr
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (c := fun c : ℝ => ball c (r c)) hK
    (fun c => isOpen_ball) fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr0 x)⟩
  refine ⟨δ / 3, by positivity, fun x => ?_⟩
  by_cases hx : ∃ y ∈ K, dist x y ≤ δ / 3
  · obtain ⟨y, hyK, hxy⟩ := hx
    obtain ⟨c, hc⟩ := hcov y hyK
    have hsub : closedBall x (δ / 3) ⊆ cthickening (r c) {c} := by
      intro z hz
      have hz' : z ∈ ball y δ := by
        rw [mem_ball]; rw [mem_closedBall] at hz
        linarith [dist_triangle z x y]
      have := hc hz'
      rw [mem_ball] at this
      exact Metric.mem_cthickening_of_dist_le z c (r c) {c} (mem_singleton c) this.le
    calc μ.real (closedBall x (δ / 3)) ≤ μ.real (cthickening (r c) {c}) := measureReal_mono hsub
      _ ≤ ε := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal hε.le (hr c).le
  · push Not at hx
    have hsub : closedBall x (δ / 3) ⊆ Kᶜ := fun z hz hzK => by
      have := hx z hzK
      rw [mem_closedBall, dist_comm] at hz
      linarith
    rw [Measure.real, measure_mono_null hsub hKc, ENNReal.toReal_zero]
    exact hε.le

end
end Okamoto.Info
