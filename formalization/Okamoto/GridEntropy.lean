import Okamoto.Iid
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Averaged grid entropy (Section 3)

For a real random variable `U` on a finite sample space, `gridEnt P U s b` is
the entropy of the label `⌊(U + b)/s⌋`, and `avgEnt P U s` is its average over
the shift `b ∈ [0, s]`. The average is invariant under translation and
reflection, and scaling changes the mesh. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral

variable {Ω : Type*} [Fintype Ω]

/-- Entropy of the grid label at mesh `s` and shift `b`. -/
def gridEnt (P : Ω → ℝ) (U : Ω → ℝ) (s b : ℝ) : ℝ := ent P (fun ω => ⌊(U ω + b) / s⌋)

/-- Averaged grid entropy `𝓗_s(U) = s⁻¹ ∫_0^s H(⌊(U+b)/s⌋) db`. -/
def avgEnt (P : Ω → ℝ) (U : Ω → ℝ) (s : ℝ) : ℝ := (∫ b in (0:ℝ)..s, gridEnt P U s b) / s

variable {P : Ω → ℝ} {U : Ω → ℝ}

lemma gridEnt_eq (P : Ω → ℝ) (U : Ω → ℝ) (s b : ℝ) :
    gridEnt P U s b = ∑ ω, P ω * -log (∑ ω', if ⌊(U ω' + b) / s⌋ = ⌊(U ω + b) / s⌋
      then P ω' else 0) := by
  rw [gridEnt, ent_eq]
  refine sum_congr rfl fun ω _ => ?_
  rw [mass, sum_filter]

lemma measurable_gridEnt (P : Ω → ℝ) (U : Ω → ℝ) (s : ℝ) : Measurable (gridEnt P U s) := by
  have hfl : ∀ u : ℝ, Measurable fun b : ℝ => ⌊(u + b) / s⌋ := fun u =>
    ((measurable_const.add measurable_id).div_const s).floor
  rw [show gridEnt P U s = _ from funext (gridEnt_eq P U s)]
  refine Finset.measurable_sum _ fun ω _ => measurable_const.mul ?_
  refine (Real.measurable_log.comp ?_).neg
  refine Finset.measurable_sum _ fun ω' _ => ?_
  exact Measurable.ite (measurableSet_eq_fun (hfl _) (hfl _)) measurable_const measurable_const

lemma gridEnt_nonneg (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (s b : ℝ) : 0 ≤ gridEnt P U s b :=
  ent_nonneg hP h1

lemma nonempty_of_sum (h1 : ∑ ω, P ω = 1) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at h1

lemma gridEnt_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (s b : ℝ) :
    gridEnt P U s b ≤ log (Fintype.card Ω) := by
  classical
  have := nonempty_of_sum h1
  refine (ent_le_log_card hP h1 (univ.image fun ω => ⌊(U ω + b) / s⌋) fun ω _ =>
    mem_image_of_mem _ (mem_univ ω)).trans ?_
  apply log_le_log
  · exact_mod_cast (univ.image fun ω => ⌊(U ω + b) / s⌋).card_pos.mpr (univ_nonempty.image _)
  · exact_mod_cast Finset.card_image_le.trans (by simp)

variable (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
include hP h1

lemma intervalIntegrable_gridEnt (s c d : ℝ) :
    IntervalIntegrable (gridEnt P U s) volume c d := by
  refine (intervalIntegrable_const (c := log (Fintype.card Ω))).mono_fun'
    (measurable_gridEnt P U s).aestronglyMeasurable (Filter.Eventually.of_forall fun b => ?_)
  show ‖gridEnt P U s b‖ ≤ log (Fintype.card Ω)
  rw [Real.norm_eq_abs, abs_of_nonneg (gridEnt_nonneg hP h1 s b)]
  exact gridEnt_le hP h1 s b

omit hP h1 in
lemma gridEnt_periodic {s : ℝ} (hs : 0 < s) : Function.Periodic (gridEnt P U s) s := by
  intro b
  unfold gridEnt
  have : (fun ω => ⌊(U ω + (b + s)) / s⌋) = (fun k : ℤ => k + 1) ∘ (fun ω => ⌊(U ω + b) / s⌋) := by
    funext ω
    simp only [Function.comp]
    rw [show (U ω + (b + s)) / s = (U ω + b) / s + 1 by field_simp; ring, Int.floor_add_one]
  rw [this, ent_comp_injective (add_left_injective 1)]

omit hP h1 in
lemma avgEnt_eq_period {s : ℝ} (hs : 0 < s) (c : ℝ) :
    avgEnt P U s = (∫ b in c..c+s, gridEnt P U s b) / s := by
  have := (gridEnt_periodic (P := P) (U := U) hs).intervalIntegral_add_eq 0 c
  rw [zero_add] at this
  rw [avgEnt, this]

omit hP h1 in
/-- Translation invariance. -/
lemma avgEnt_add_const {s : ℝ} (hs : 0 < s) (c : ℝ) :
    avgEnt P (fun ω => U ω + c) s = avgEnt P U s := by
  have : ∀ b, gridEnt P (fun ω => U ω + c) s b = gridEnt P U s (b + c) := fun b => by
    unfold gridEnt; congr 1; funext ω; congr 2; ring
  rw [avgEnt, intervalIntegral.integral_congr (fun b _ => this b),
    intervalIntegral.integral_comp_add_right (gridEnt P U s), zero_add, add_comm s c,
    ← avgEnt_eq_period hs c]

omit hP h1 in
/-- Scaling by a positive factor changes the mesh. -/
lemma avgEnt_smul {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    avgEnt P (fun ω => l * U ω) s = avgEnt P U (s / l) := by
  have : ∀ b, gridEnt P (fun ω => l * U ω) s b = gridEnt P U (s / l) (b / l) := fun b => by
    unfold gridEnt; congr 1; funext ω; congr 1; field_simp
  rw [avgEnt, avgEnt, intervalIntegral.integral_congr (fun b _ => this b),
    intervalIntegral.integral_comp_div (gridEnt P U (s / l)) hl.ne', zero_div, smul_eq_mul]
  field_simp

omit hP h1 in
/-- Reflection invariance: the labels of `-U` and `U` correspond except at
countably many shifts. -/
lemma avgEnt_neg {s : ℝ} (hs : 0 < s) : avgEnt P (fun ω => -U ω) s = avgEnt P U s := by
  set E : Set ℝ := ⋃ ω, ⋃ k : ℤ, {U ω - k * s}
  have hE : E.Countable := Set.countable_iUnion fun ω => Set.countable_iUnion fun k =>
    Set.countable_singleton _
  have hEq : ∀ b, b ∉ E → gridEnt P (fun ω => -U ω) s b = gridEnt P U s (-b) := by
    intro b hb
    unfold gridEnt
    have hlab : ∀ ω, ⌊(-U ω + b) / s⌋ = -⌊(U ω + -b) / s⌋ - 1 := by
      intro ω
      set x := (U ω + -b) / s
      have hx : ∀ k : ℤ, x ≠ k := by
        intro k hk
        apply hb
        refine Set.mem_iUnion.mpr ⟨ω, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
        simp only [Set.mem_singleton_iff]
        have : U ω - b = k * s := by
          have := hk; simp only [x] at this; field_simp at this; linarith
        linarith
      rw [show (-U ω + b) / s = -x by simp only [x]; field_simp; ring, Int.floor_neg]
      have hc : ⌈x⌉ = ⌊x⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem x).mpr (by
        rintro ⟨k, hk⟩; exact hx k hk.symm)
      rw [hc]; ring
    have : (fun ω => ⌊(-U ω + b) / s⌋) = (fun k : ℤ => -k - 1) ∘ (fun ω => ⌊(U ω + -b) / s⌋) := by
      funext ω; exact hlab ω
    rw [this, ent_comp_injective (fun x y h => by simpa using h)]
  have hae : ∀ᵐ b ∂volume, b ∈ Set.uIoc 0 s →
      gridEnt P (fun ω => -U ω) s b = gridEnt P U s (-b) := by
    have : ∀ᵐ b ∂volume, b ∉ E := measure_eq_zero_iff_ae_notMem.mp (hE.measure_zero volume)
    filter_upwards [this] with b hb _ using hEq b hb
  rw [avgEnt, intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_comp_neg,
    neg_zero]
  have := avgEnt_eq_period (P := P) (U := U) hs (-s)
  rw [neg_add_cancel] at this
  rw [← this, avgEnt]

omit hP h1 in
/-- Any nonsingular affine image: `𝓗_s(λU + c) = 𝓗_{s/|λ|}(U)`. -/
lemma avgEnt_affine {s l c : ℝ} (hs : 0 < s) (hl : l ≠ 0) :
    avgEnt P (fun ω => l * U ω + c) s = avgEnt P U (s / |l|) := by
  rw [avgEnt_add_const (U := fun ω => l * U ω) hs c]
  rcases hl.lt_or_gt with h | h
  · rw [show (fun ω => l * U ω) = fun ω => -( -l * U ω) by funext ω; ring,
      avgEnt_neg (U := fun ω => -l * U ω) hs, avgEnt_smul hs (by linarith), abs_of_neg h]
  · rw [avgEnt_smul hs h, abs_of_pos h]

end
end Okamoto.Info
