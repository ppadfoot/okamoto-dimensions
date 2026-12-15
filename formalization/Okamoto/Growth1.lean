import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
/-!
# Theorem 19, part 1: the transfer operator of the random threshold map

For `1/2 < a < 1` and thresholds `1-a < b0 < b1 < a` we use the two inverse
branches `y ↦ y/a` and `y ↦ (y-1+a)/a`.  The deterministic map with threshold
`b` uses the first branch below `b`; its transfer operator is `Pb a b`.  The
random map chooses one of the two thresholds by a fair coin, with transfer
operator `P a b0 b1`.  We write iterates of `P` as averages of compositions of
the deterministic operators and represent each composition by an explicit
finite list of affine pieces.
-/
namespace Okamoto
namespace Growth
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable (a : ℝ)

/-- Transfer operator of the deterministic threshold map. -/
def Pb (b : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  a * ((if a * z < b then h (a * z) else 0) + (if b ≤ a * z + 1 - a then h (a * z + 1 - a) else 0))

/-- The two thresholds. -/
def thr (b0 b1 : ℝ) : Bool → ℝ
  | false => b0
  | true => b1

/-- Composition of deterministic transfer operators. -/
def Pl (b0 b1 : ℝ) : List Bool → (ℝ → ℝ) → ℝ → ℝ
  | [], h => h
  | c :: s, h => Pb a (thr b0 b1 c) (Pl b0 b1 s h)

/-- Transfer operator of the random threshold map. -/
def P (b0 b1 : ℝ) (h : ℝ → ℝ) : ℝ → ℝ := fun z => (Pb a b0 h z + Pb a b1 h z) / 2

/-- Prepending a coin. -/
def consB : Bool × List Bool ↪ List Bool where
  toFun p := p.1 :: p.2
  inj' := by rintro ⟨x, u⟩ ⟨y, v⟩; simp

@[simp] lemma consB_apply (p : Bool × List Bool) : consB p = p.1 :: p.2 := rfl

/-- All threshold sequences of length `l`. -/
def seqs : ℕ → Finset (List Bool)
  | 0 => {[]}
  | l + 1 => (Finset.univ ×ˢ seqs l).map consB

@[simp] lemma mem_seqs {l : ℕ} {s : List Bool} : s ∈ seqs l ↔ s.length = l := by
  induction l generalizing s with
  | zero => simp [seqs]
  | succ l ih => cases s <;> simp [seqs, ih]

@[simp] lemma card_seqs (l : ℕ) : (seqs l).card = 2 ^ l := by
  induction l with
  | zero => simp [seqs]
  | succ l ih => simp [seqs, ih, pow_succ']

lemma sum_seqs (l : ℕ) (F : List Bool → ℝ) :
    ∑ s ∈ seqs (l + 1), F s = ∑ s ∈ seqs l, F (false :: s) + ∑ s ∈ seqs l, F (true :: s) := by
  rw [seqs, Finset.sum_map, Finset.sum_product]
  simp [add_comm]

lemma Pb_sum {ι : Type*} (S : Finset ι) (b : ℝ) (F : ι → ℝ → ℝ) (z : ℝ) :
    Pb a b (fun x => ∑ i ∈ S, F i x) z = ∑ i ∈ S, Pb a b (F i) z := by
  unfold Pb
  by_cases h1 : a * z < b <;> by_cases h2 : b ≤ a * z + 1 - a <;>
    simp [h1, h2, Finset.mul_sum, Finset.sum_add_distrib, mul_add]

lemma Pb_div (b c : ℝ) (F : ℝ → ℝ) (z : ℝ) :
    Pb a b (fun x => F x / c) z = Pb a b F z / c := by
  simp only [Pb]; split_ifs <;> ring

lemma Pb_smul (b c : ℝ) (F : ℝ → ℝ) (z : ℝ) :
    Pb a b (fun x => c * F x) z = c * Pb a b F z := by
  simp only [Pb]; split_ifs <;> ring

/-- Iterates of the random operator are averages of compositions. -/
theorem iterate_P (b0 b1 : ℝ) (l : ℕ) (h : ℝ → ℝ) (z : ℝ) :
    (P a b0 b1)^[l] h z = (∑ s ∈ seqs l, Pl a b0 b1 s h z) / 2 ^ l := by
  induction l generalizing z with
  | zero => simp [seqs, Pl]
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have hf : (P a b0 b1)^[l] h = fun x => (∑ s ∈ seqs l, Pl a b0 b1 s h x) / 2 ^ l :=
      funext ih
    rw [hf, sum_seqs]
    simp only [P, Pb_div, Pb_sum, Pl, thr]
    ring

/-! ### Affine pieces -/

/-- A piece `(α, β, t)` stands for `z ↦ h (A z + t)` on `[α, β)`. -/
abbrev Term := ℝ × ℝ × ℝ

/-- Value of a piece. -/
def tval (A : ℝ) (h : ℝ → ℝ) (e : Term) (z : ℝ) : ℝ :=
  if e.1 ≤ z ∧ z < e.2.1 then h (A * z + e.2.2) else 0

/-- The two pieces produced by one more threshold. -/
def child (A b : ℝ) (e : Term) : List Term :=
  [(e.1 / a, min e.2.1 b / a, e.2.2),
   ((max e.1 b - 1 + a) / a, (e.2.1 - 1 + a) / a, A * (1 - a) + e.2.2)]

/-- The pieces of a composition. -/
def terms (b0 b1 : ℝ) : List Bool → List Term
  | [] => [(0, 1, 0)]
  | c :: s => (terms b0 b1 s).flatMap (child a (a ^ s.length) (thr b0 b1 c))

lemma sum_flatMap_map {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

lemma sum_map_mul {α : Type*} (L : List α) (g : α → ℝ) (c : ℝ) :
    (L.map fun x => c * g x).sum = c * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, mul_add]

lemma sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]; ring

variable {a}

/-- Threshold hypotheses. -/
structure Thr (a b0 b1 : ℝ) : Prop where
  ha : 1 / 2 < a
  ha1 : a < 1
  h0 : 1 - a < b0
  h01 : b0 < b1
  h1 : b1 < a

namespace Thr
variable {b0 b1 : ℝ} (T : Thr a b0 b1)
include T

lemma apos : 0 < a := by linarith [T.ha]
lemma thr_gt (c : Bool) : 1 - a < thr b0 b1 c := by
  cases c <;> simp [thr] <;> linarith [T.h0, T.h01]
lemma thr_lt (c : Bool) : thr b0 b1 c < a := by
  cases c <;> simp [thr] <;> linarith [T.h1, T.h01]

lemma mem_left {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : a * z ∈ Ico (0:ℝ) 1 := by
  have := T.apos
  exact ⟨by nlinarith [hz.1], by nlinarith [hz.2, T.ha1]⟩

lemma mem_right {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : a * z + 1 - a ∈ Ico (0:ℝ) 1 := by
  have := T.apos
  exact ⟨by nlinarith [hz.1, T.ha1], by nlinarith [hz.2]⟩

/-- Explicit form of a composition on `[0,1)`. -/
theorem Pl_eq (s : List Bool) (h : ℝ → ℝ) {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) :
    Pl a b0 b1 s h z =
      a ^ s.length * ((terms a b0 b1 s).map fun e => tval (a ^ s.length) h e z).sum := by
  induction s generalizing z with
  | nil =>
    simp [Pl, terms, tval, hz.1, hz.2]
  | cons c s ih =>
    have ha := T.apos
    simp only [Pl, terms, List.length_cons]
    rw [Pb, ih (T.mem_left hz), ih (T.mem_right hz), sum_flatMap_map]
    set A := a ^ s.length
    set b := thr b0 b1 c
    have key : ∀ e : Term,
        (if a * z < b then tval A h e (a * z) else 0) +
          (if b ≤ a * z + 1 - a then tval A h e (a * z + 1 - a) else 0) =
        ((child a A b e).map fun e' => tval (a * A) h e' z).sum := by
      intro e
      simp only [child, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tval]
      congr 1
      · by_cases h1 : a * z < b
        · simp only [h1, if_true]
          have e1 : (e.1 ≤ a * z ∧ a * z < e.2.1) ↔ (e.1 / a ≤ z ∧ z < min e.2.1 b / a) := by
            rw [div_le_iff₀ ha, lt_div_iff₀ ha, lt_min_iff]
            constructor
            · rintro ⟨h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
            · rintro ⟨h2, h3, _⟩; exact ⟨by linarith, by linarith⟩
          by_cases h2 : e.1 ≤ a * z ∧ a * z < e.2.1
          · rw [if_pos h2, if_pos (e1.mp h2)]; ring_nf
          · rw [if_neg h2, if_neg (fun h' => h2 (e1.mpr h'))]
        · simp only [h1, if_false]
          rw [if_neg]
          rintro ⟨_, h3⟩
          rw [lt_div_iff₀ ha, lt_min_iff] at h3
          exact h1 (by linarith [h3.2])
      · by_cases h1 : b ≤ a * z + 1 - a
        · simp only [h1, if_true]
          have e1 : (e.1 ≤ a * z + 1 - a ∧ a * z + 1 - a < e.2.1) ↔
              ((max e.1 b - 1 + a) / a ≤ z ∧ z < (e.2.1 - 1 + a) / a) := by
            rw [div_le_iff₀ ha, lt_div_iff₀ ha]
            constructor
            · rintro ⟨h2, h3⟩
              exact ⟨by rcases le_total e.1 b with h | h <;> simp [h] <;> linarith, by linarith⟩
            · rintro ⟨h2, h3⟩
              exact ⟨by linarith [le_max_left e.1 b], by linarith⟩
          by_cases h2 : e.1 ≤ a * z + 1 - a ∧ a * z + 1 - a < e.2.1
          · rw [if_pos h2, if_pos (e1.mp h2)]; ring_nf
          · rw [if_neg h2, if_neg (fun h' => h2 (e1.mpr h'))]
        · simp only [h1, if_false]
          rw [if_neg]
          rintro ⟨h3, _⟩
          rw [div_le_iff₀ ha] at h3
          exact h1 (by linarith [le_max_right e.1 b])
    rw [pow_succ', List.map_congr_left (fun e _ => (key e).symm), sum_map_add]
    by_cases h1 : a * z < b <;> by_cases h2 : b ≤ a * z + 1 - a <;>
      simp only [h1, h2, if_true, if_false, List.map_const', List.sum_replicate, smul_zero,
        mul_zero, add_zero, zero_add] <;> ring

/-- Invariants of the pieces. -/
structure Inv (A : ℝ) (e : Term) : Prop where
  i1 : 0 ≤ e.1
  i2 : e.2.1 ≤ 1
  i3 : 0 ≤ A * e.1 + e.2.2
  i4 : A * e.2.1 + e.2.2 ≤ 1
  i5 : e.2.1 < 1 → A * e.2.1 + e.2.2 < 1

theorem inv_terms (s : List Bool) : ∀ e ∈ terms a b0 b1 s, Inv (a ^ s.length) e := by
  induction s with
  | nil => intro e he; simp [terms] at he; subst he; exact ⟨le_rfl, le_rfl, by simp, by simp,
      fun h => absurd h (lt_irrefl _)⟩
  | cons c s ih =>
    intro e he
    simp only [terms, List.mem_flatMap] at he
    obtain ⟨e0, he0, he⟩ := he
    have I := ih e0 he0
    have ha := T.apos
    have hA : 0 < a ^ s.length := pow_pos ha _
    have hb1 := T.thr_gt c
    have hb2 := T.thr_lt c
    set A := a ^ s.length
    set b := thr b0 b1 c
    simp only [List.length_cons, pow_succ']
    simp only [child, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨div_nonneg I.i1 ha.le, ?_, ?_, ?_, ?_⟩
      · rw [div_le_one ha]; exact (min_le_right _ _).trans hb2.le
      · rw [show a * A * (e0.1 / a) = A * e0.1 by field_simp]; exact I.i3
      · rw [show a * A * (min e0.2.1 b / a) = A * min e0.2.1 b by field_simp]
        nlinarith [min_le_left e0.2.1 b, I.i4]
      · intro _
        rw [show a * A * (min e0.2.1 b / a) = A * min e0.2.1 b by field_simp]
        rcases le_total e0.2.1 b with h | h
        · rw [min_eq_left h]; exact I.i5 (by linarith [T.ha1])
        · rw [min_eq_right h]
          rcases h.lt_or_eq with h | h
          · nlinarith [I.i4]
          · have h5 : e0.2.1 < 1 := by linarith [T.ha1]
            rw [h]; exact I.i5 h5
    · refine ⟨div_nonneg (by linarith [le_max_right e0.1 b]) ha.le, ?_, ?_, ?_, ?_⟩
      · rw [div_le_one ha]; linarith [I.i2]
      · rw [show a * A * ((max e0.1 b - 1 + a) / a) + (A * (1 - a) + e0.2.2) =
          A * max e0.1 b + e0.2.2 by field_simp; ring]
        nlinarith [le_max_left e0.1 b, I.i3]
      · rw [show a * A * ((e0.2.1 - 1 + a) / a) + (A * (1 - a) + e0.2.2) =
          A * e0.2.1 + e0.2.2 by field_simp; ring]
        exact I.i4
      · intro h
        rw [show a * A * ((e0.2.1 - 1 + a) / a) + (A * (1 - a) + e0.2.2) =
          A * e0.2.1 + e0.2.2 by field_simp; ring]
        rw [div_lt_one ha] at h
        exact I.i5 (by linarith)

end Thr

/-! ### Measurability and mass -/

lemma measurable_Pb (b : ℝ) {h : ℝ → ℝ} (hh : Measurable h) : Measurable (Pb a b h) := by
  unfold Pb
  refine measurable_const.mul (Measurable.add ?_ ?_)
  · exact Measurable.ite (measurableSet_lt (measurable_const_mul a) measurable_const)
      (hh.comp (measurable_const_mul a)) measurable_const
  · exact Measurable.ite (measurableSet_le measurable_const
      (((measurable_const_mul a).add_const _).sub_const _))
      (hh.comp (((measurable_const_mul a).add_const _).sub_const _)) measurable_const

lemma measurable_P (b0 b1 : ℝ) {h : ℝ → ℝ} (hh : Measurable h) : Measurable (P a b0 b1 h) :=
  ((measurable_Pb b0 hh).add (measurable_Pb b1 hh)).div_const _

lemma measurable_iterate (b0 b1 : ℝ) (l : ℕ) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable ((P a b0 b1)^[l] h) := by
  induction l with
  | zero => exact hh
  | succ l ih => rw [Function.iterate_succ_apply']; exact measurable_P b0 b1 ih

lemma Pb_nonneg (ha : 0 < a) (b : ℝ) {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x) (z : ℝ) : 0 ≤ Pb a b h z := by
  unfold Pb
  refine mul_nonneg ha.le (add_nonneg ?_ ?_) <;> split_ifs <;> simp [hh]

lemma P_nonneg (ha : 0 < a) (b0 b1 : ℝ) {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x) (z : ℝ) :
    0 ≤ P a b0 b1 h z :=
  div_nonneg (add_nonneg (Pb_nonneg ha b0 hh z) (Pb_nonneg ha b1 hh z)) zero_le_two

lemma iterate_nonneg (ha : 0 < a) (b0 b1 : ℝ) (l : ℕ) {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x) (z : ℝ) :
    0 ≤ (P a b0 b1)^[l] h z := by
  induction l generalizing z with
  | zero => exact hh z
  | succ l ih => rw [Function.iterate_succ_apply']; exact P_nonneg ha b0 b1 ih z

/-- Affine change of variables for lower integrals over half-open intervals. -/
lemma lint_affine (f : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) (d p q : ℝ) :
    ∫⁻ z in Ico p q, f (c * z + d) = ENNReal.ofReal c⁻¹ * ∫⁻ y in Ico (c * p + d) (c * q + d), f y := by
  let g : ℝ ≃ᵐ ℝ := ((Homeomorph.mulLeft₀ c hc.ne').trans (Homeomorph.addRight d)).toMeasurableEquiv
  have hg : ∀ z, g z = c * z + d := fun z => rfl
  have hmap : Measure.map g volume = ENNReal.ofReal c⁻¹ • volume := by
    have e1 : (g : ℝ → ℝ) = (fun y => y + d) ∘ (fun z => c * z) := by ext z; simp [hg]
    rw [e1, ← Measure.map_map (measurable_add_const d) (measurable_const_mul c),
      Real.map_volume_mul_left hc.ne', Measure.map_smul, map_add_right_eq_self,
      abs_of_pos (inv_pos.mpr hc)]
  have hpre : g ⁻¹' Ico (c * p + d) (c * q + d) = Ico p q := by
    ext z; simp only [mem_preimage, mem_Ico, hg]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have := lintegral_map_equiv ((Ico (c * p + d) (c * q + d)).indicator f) g (μ := volume)
  rw [hmap, lintegral_smul_measure, lintegral_indicator measurableSet_Ico, smul_eq_mul] at this
  rw [this, ← hpre, ← lintegral_indicator (g.measurable measurableSet_Ico)]
  refine lintegral_congr fun z => ?_
  simp only [indicator, mem_preimage, hg]

namespace Thr
variable {b0 b1 : ℝ} (T : Thr a b0 b1)
include T

/-- The deterministic operators preserve mass on `[0,1)`. -/
theorem lint_Pb (c : Bool) {h : ℝ → ℝ} (hh : Measurable h) (h0 : ∀ x, 0 ≤ h x) :
    ∫⁻ z in Ico (0:ℝ) 1, ENNReal.ofReal (Pb a (thr b0 b1 c) h z) =
      ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (h y) := by
  have ha := T.apos
  set b := thr b0 b1 c
  have hb1 := T.thr_gt c
  have hb2 := T.thr_lt c
  have hm1 : Measurable fun y => ENNReal.ofReal (if y < b then h y else 0) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      hh measurable_const)
  have e : ∀ z, ENNReal.ofReal (Pb a b h z) =
      ENNReal.ofReal a * ENNReal.ofReal (if a * z < b then h (a * z) else 0) +
      ENNReal.ofReal a * ENNReal.ofReal (if b ≤ a * z + 1 - a then h (a * z + 1 - a) else 0) := by
    intro z
    rw [← mul_add, ← ENNReal.ofReal_add (by split_ifs <;> simp [h0])
      (by split_ifs <;> simp [h0]), ← ENNReal.ofReal_mul ha.le]
    rfl
  simp_rw [e]
  rw [lintegral_add_left (f := fun z => ENNReal.ofReal a *
      ENNReal.ofReal (if a * z < b then h (a * z) else 0))]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have l1 := lint_affine (fun y => ENNReal.ofReal (if y < b then h y else 0)) ha 0 0 1
    have l2 := lint_affine (fun y => ENNReal.ofReal (if b ≤ y then h y else 0)) ha (1 - a) 0 1
    simp only [add_zero, mul_zero, mul_one, zero_add] at l1 l2
    simp_rw [show ∀ z, a * z + 1 - a = a * z + (1 - a) from fun z => by ring]
    rw [l1, l2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_mul, one_mul, show a + (1 - a) = (1:ℝ) by ring]
    -- split `[0,1)` at `b`
    have s1 : ∫⁻ y in Ico (0:ℝ) a, ENNReal.ofReal (if y < b then h y else 0) =
        ∫⁻ y in Ico (0:ℝ) b, ENNReal.ofReal (h y) := by
      rw [← Ico_union_Ico_eq_Ico (show (0:ℝ) ≤ b by linarith [T.ha1]) hb2.le,
        lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
      have z1 : ∫⁻ y in Ico b a, ENNReal.ofReal (if y < b then h y else 0) = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) (fun y hy => by
          simp [not_lt.mpr hy.1])]
        simp
      rw [z1, add_zero]
      exact setLIntegral_congr_fun measurableSet_Ico fun y hy => by simp [hy.2]
    have s2 : ∫⁻ y in Ico (1 - a) 1, ENNReal.ofReal (if b ≤ y then h y else 0) =
        ∫⁻ y in Ico b 1, ENNReal.ofReal (h y) := by
      rw [← Ico_union_Ico_eq_Ico hb1.le (show b ≤ 1 by linarith [T.ha1]),
        lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
      have z1 : ∫⁻ y in Ico (1 - a) b, ENNReal.ofReal (if b ≤ y then h y else 0) = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) (fun y hy => by
          simp [not_le.mpr hy.2])]
        simp
      rw [z1, zero_add]
      exact setLIntegral_congr_fun measurableSet_Ico fun y hy => by
        simp only [show b ≤ y from hy.1, if_true]
    rw [s1, s2, ← lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same),
      Ico_union_Ico_eq_Ico (by linarith [T.ha1]) (by linarith [T.ha1])]
  · exact (measurable_const.mul (hm1.comp (measurable_const_mul a)))

theorem lint_P {h : ℝ → ℝ} (hh : Measurable h) (h0 : ∀ x, 0 ≤ h x) :
    ∫⁻ z in Ico (0:ℝ) 1, ENNReal.ofReal (P a b0 b1 h z) =
      ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (h y) := by
  have ha := T.apos
  have e : ∀ z, ENNReal.ofReal (P a b0 b1 h z) =
      ENNReal.ofReal (1/2) * ENNReal.ofReal (Pb a (thr b0 b1 false) h z) +
      ENNReal.ofReal (1/2) * ENNReal.ofReal (Pb a (thr b0 b1 true) h z) := by
    intro z
    rw [← mul_add, ← ENNReal.ofReal_add (Pb_nonneg ha _ h0 z) (Pb_nonneg ha _ h0 z),
      ← ENNReal.ofReal_mul (by norm_num)]
    simp only [P, thr]; ring_nf
  simp_rw [e]
  rw [lintegral_add_left (f := fun z => ENNReal.ofReal (1/2) *
      ENNReal.ofReal (Pb a (thr b0 b1 false) h z))
      ((ENNReal.measurable_ofReal.comp (measurable_Pb _ hh)).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    T.lint_Pb false hh h0, T.lint_Pb true hh h0, ← add_mul, ← ENNReal.ofReal_add (by norm_num)
    (by norm_num)]
  norm_num

theorem lint_iterate (l : ℕ) {h : ℝ → ℝ} (hh : Measurable h) (h0 : ∀ x, 0 ≤ h x) :
    ∫⁻ z in Ico (0:ℝ) 1, ENNReal.ofReal ((P a b0 b1)^[l] h z) =
      ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (h y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', T.lint_P (measurable_iterate b0 b1 l hh)
      (iterate_nonneg T.apos b0 b1 l h0), ih]

end Thr

end
end Growth
end Okamoto
