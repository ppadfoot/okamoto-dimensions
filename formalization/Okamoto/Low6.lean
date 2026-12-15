import Okamoto.Low4
import Okamoto.Low5
import Okamoto.InfoLemma5
import Okamoto.Stop1
import Okamoto.HZero
/-!
# Theorem 10, lower certificate: the golden vertical system of a symmetric law

For the law `(p, 1 - 2p, p)` on single digits at a golden parameter `g`, the block system has
the three vertical maps `y ↦ g y`, `y ↦ g - g³ y`, `y ↦ g² + g y`.  Its coded output has
positive information (the words `00` and `22` have disjoint images), hence no atoms, and it is
reflection symmetric.  Its distribution function is therefore a symmetric fixed law, so the
seven-measure identities apply to it.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys Golden
open scoped ENNReal

/-- The symmetric law `(p, 1 - 2p, p)` on single digits. -/
def Pg (p : ℝ) (ω : Fin 1 → Digit) : ℝ := if ω 0 = 1 then 1 - 2 * p else p

lemma Pg_sum (p : ℝ) : ∑ ω, Pg p ω = 1 := by
  have h : ∑ ω, Pg p ω = ∑ d : Digit, (if d = 1 then 1 - 2 * p else p) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Digit) _ _ (fun ω => rfl)
  rw [h, Fin.sum_univ_three]
  simp only [show (0 : Digit) ≠ 1 by decide, show (2 : Digit) ≠ 1 by decide, if_false, if_true]
  ring

instance (p : ℝ) : Nonempty (BAlph (Pg p)) := nonempty_BAlph (Pg_sum p)

section law
variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
include hp0 hp1

lemma Pg_pos (ω : Fin 1 → Digit) : 0 < Pg p ω := by
  unfold Pg; split_ifs <;> linarith

lemma Pg_nonneg : ∀ ω, 0 ≤ Pg p ω := fun ω => (Pg_pos hp0 hp1 ω).le

/-- The letter of a digit. -/
def dl (d : Digit) : BAlph (Pg p) := ⟨fun _ => d, mem_bsupp.mpr (Pg_pos hp0 hp1 _)⟩

omit hp0 hp1 in
lemma eq_dl' (ω : BAlph (Pg p)) : ω.1 = fun _ => ω.1 0 :=
  funext fun k => by rw [Subsingleton.elim k 0]

lemma eq_dl (ω : BAlph (Pg p)) : ω = dl hp0 hp1 (ω.1 0) := Subtype.ext (eq_dl' ω)

lemma exists_dl (ω : BAlph (Pg p)) : ∃ d, ω = dl hp0 hp1 d := ⟨_, eq_dl hp0 hp1 ω⟩

lemma dl_inj {d e : Digit} (h : dl hp0 hp1 d = dl hp0 hp1 e) : d = e :=
  congrFun (congrArg Subtype.val h) 0

/-- Letters are digits. -/
def dEquiv : Digit ≃ BAlph (Pg p) where
  toFun := dl hp0 hp1
  invFun ω := ω.1 0
  left_inv _ := rfl
  right_inv ω := (eq_dl hp0 hp1 ω).symm

lemma sum_letters {M : Type*} [AddCommMonoid M] (f : BAlph (Pg p) → M) :
    ∑ ω, f ω = f (dl hp0 hp1 0) + f (dl hp0 hp1 1) + f (dl hp0 hp1 2) := by
  rw [← (dEquiv hp0 hp1).sum_comp, Fin.sum_univ_three]; rfl

end law

/-! ### The golden system -/

section golden
variable {g p : ℝ} (hg : 0 < g) (hgg : g ^ 2 + g = 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)

include hg hgg in
lemma g_half : 1 / 2 < g := by nlinarith

include hg hgg in
lemma g_lt_one : g < 1 := by nlinarith

/-- The vertical block system of the symmetric law at the golden parameter. -/
abbrev gsys : AffSys (BAlph (Pg p)) :=
  blockSys (g_half hg hgg) (g_lt_one hg hgg) le_rfl (Pg p) (Pg_nonneg hp0 hp1) (Pg_sum p)

lemma gsys_u (d : Digit) : (gsys hg hgg hp0 hp1).u (dl hp0 hp1 d) = vert g d 0 := by
  simp [blockSys, dl, V]

lemma gsys_l (d : Digit) : (gsys hg hgg hp0 hp1).l (dl hp0 hp1 d) = coeff g d := by
  simp [blockSys, dl, sl]

lemma gsys_p (d : Digit) : (gsys hg hgg hp0 hp1).p (dl hp0 hp1 d) = Pg p (fun _ => d) := rfl

lemma u0 : (gsys hg hgg hp0 hp1).u (dl hp0 hp1 0) = 0 := by rw [gsys_u]; simp [vert]
lemma u1 : (gsys hg hgg hp0 hp1).u (dl hp0 hp1 1) = g := by rw [gsys_u]; simp [vert]
lemma u2 : (gsys hg hgg hp0 hp1).u (dl hp0 hp1 2) = 1 - g := by rw [gsys_u]; simp [vert]
lemma l0 : (gsys hg hgg hp0 hp1).l (dl hp0 hp1 0) = g := by rw [gsys_l]; simp [coeff]
lemma l1 : (gsys hg hgg hp0 hp1).l (dl hp0 hp1 1) = 1 - 2 * g := by rw [gsys_l]; simp [coeff]
lemma l2 : (gsys hg hgg hp0 hp1).l (dl hp0 hp1 2) = g := by rw [gsys_l]; simp [coeff]
lemma p0 : (gsys hg hgg hp0 hp1).p (dl hp0 hp1 0) = p := by rw [gsys_p]; simp [Pg]
lemma p1 : (gsys hg hgg hp0 hp1).p (dl hp0 hp1 1) = 1 - 2 * p := by rw [gsys_p]; simp [Pg]
lemma p2 : (gsys hg hgg hp0 hp1).p (dl hp0 hp1 2) = p := by
  rw [gsys_p]; simp [Pg, show (2 : Digit) ≠ 1 by decide]

/-- **Positive information**: the words `00` and `22` have disjoint images. -/
theorem gsys_Istar_pos : 0 < (gsys hg hgg hp0 hp1).Istar := by
  set S := gsys hg hgg hp0 hp1
  rw [S.Istar_eq_min]
  refine lt_min S.chi_pos (S.hrate_pos (L := 2) (by norm_num)
    (u := ![dl hp0 hp1 0, dl hp0 hp1 0]) (v := ![dl hp0 hp1 2, dl hp0 hp1 2]) ?_ ?_)
  · intro h
    have := dl_inj hp0 hp1 (congrFun h 0)
    exact absurd this (by decide)
  · intro t ht t' ht'
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.succ_zero_eq_one, trn, slp]
    rw [u0, l0, u2, l2]
    have h1 : g ^ 2 < 1 - g ^ 2 := by nlinarith [g_half hg hgg]
    intro h
    nlinarith [ht.1, ht.2, ht'.1, ht'.2, mul_nonneg (sq_nonneg g) ht'.1,
      mul_le_mul_of_nonneg_left ht.2 (sq_nonneg g)]

/-- **No atoms.** -/
theorem gsys_noatom (x : ℝ) : (gsys hg hgg hp0 hp1).nu {x} = 0 :=
  nu_noatom _ (gsys_Istar_pos hg hgg hp0 hp1) x

/-- The reflection of letters. -/
def rflx (ω : BAlph (Pg p)) : BAlph (Pg p) := dl hp0 hp1 (Fin.rev (ω.1 0))

lemma rflx_dl (d : Digit) : rflx hp0 hp1 (dl hp0 hp1 d) = dl hp0 hp1 (Fin.rev d) := rfl

/-- **Reflection symmetry.** -/
theorem gsys_reflect {E : Set ℝ} (hE : MeasurableSet E) :
    (gsys hg hgg hp0 hp1).nu ((fun x => 1 - x) ⁻¹' E) = (gsys hg hgg hp0 hp1).nu E := by
  set S := gsys hg hgg hp0 hp1
  refine S.nu_reflect (rflx hp0 hp1) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) hE
  · obtain ⟨d, rfl⟩ := exists_dl hp0 hp1 ω
    rw [rflx_dl, rflx_dl, Fin.rev_rev]
  · obtain ⟨d, rfl⟩ := exists_dl hp0 hp1 ω
    rw [rflx_dl, gsys_p, gsys_p]
    fin_cases d <;> simp [Pg] <;> decide
  · obtain ⟨d, rfl⟩ := exists_dl hp0 hp1 ω
    rw [rflx_dl]
    fin_cases d
    · exact (l2 hg hgg hp0 hp1).trans (l0 hg hgg hp0 hp1).symm
    · exact rfl
    · exact (l0 hg hgg hp0 hp1).trans (l2 hg hgg hp0 hp1).symm
  · obtain ⟨d, rfl⟩ := exists_dl hp0 hp1 ω
    rw [rflx_dl]
    fin_cases d
    · show S.u (dl hp0 hp1 2) = 1 - S.l (dl hp0 hp1 0) - S.u (dl hp0 hp1 0)
      rw [u2, l0, u0]; ring
    · show S.u (dl hp0 hp1 1) = 1 - S.l (dl hp0 hp1 1) - S.u (dl hp0 hp1 1)
      rw [u1, l1]; ring
    · show S.u (dl hp0 hp1 0) = 1 - S.l (dl hp0 hp1 2) - S.u (dl hp0 hp1 2)
      rw [u0, l2, u2]; ring

/-! ### The distribution function -/

/-- The distribution function of the coded output. -/
def Gcdf (x : ℝ) : ℝ := (gsys hg hgg hp0 hp1).nu.real (Iic x)

lemma set_le_pos {a l x c : ℝ} (hl : 0 < l) (hc : l * c = x - a) :
    {t : ℝ | a + l * t ≤ x} = Iic c := by
  ext t
  simp only [mem_setOf_eq, mem_Iic]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

lemma set_le_neg {a l x c : ℝ} (hl : l < 0) (hc : l * c = x - a) :
    {t : ℝ | a + l * t ≤ x} = Ici c := by
  ext t
  simp only [mem_setOf_eq, mem_Ici]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

lemma reflect_Ici (y : ℝ) : (fun x : ℝ => 1 - x) ⁻¹' Iic y = Ici (1 - y) := by
  ext t; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith

lemma reflect_Iic (y : ℝ) : (fun x : ℝ => 1 - x) ⁻¹' Ici y = Iic (1 - y) := by
  ext t; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith

lemma nu_real_Ici (y : ℝ) :
    (gsys hg hgg hp0 hp1).nu.real (Ici (1 - y)) = Gcdf hg hgg hp0 hp1 y := by
  rw [Gcdf, ← reflect_Ici, Measure.real, Measure.real,
    gsys_reflect hg hgg hp0 hp1 measurableSet_Iic]

lemma Gcdf_compl (x : ℝ) :
    (gsys hg hgg hp0 hp1).nu.real (Ici x) = 1 - Gcdf hg hgg hp0 hp1 x := by
  set S := gsys hg hgg hp0 hp1
  have h1 : S.nu.real (Ici x) = S.nu.real (Iio x)ᶜ := by rw [compl_Iio]
  rw [h1, measureReal_compl measurableSet_Iio, probReal_univ, Gcdf,
    Measure.real, Measure.real, measure_congr (Iio_ae_eq_Iic' (gsys_noatom hg hgg hp0 hp1 x))]

/-- **The distribution function is a symmetric fixed law.** -/
theorem Gcdf_fixed : FixedLaw g p (1 - 2 * p) (Gcdf hg hgg hp0 hp1) := by
  have hc := (gsys hg hgg hp0 hp1).nu_compl_Icc
  refine { mono := ?_, left := ?_, right := ?_, fixed := ?_, symm := ?_ }
  · intro x y hxy
    exact measureReal_mono (Iic_subset_Iic.mpr hxy)
  · intro x hx
    have h1 : (gsys hg hgg hp0 hp1).nu (Iic x) = 0 := by
      refine le_antisymm ((measure_mono (Iic_subset_Iic.mpr hx)).trans ?_) bot_le
      rw [measure_congr (Iio_ae_eq_Iic' (gsys_noatom hg hgg hp0 hp1 0)).symm]
      exact (measure_mono (show Iio (0:ℝ) ⊆ (Icc 0 1)ᶜ from fun t ht hmem => by
        simp only [mem_Iio] at ht; exact absurd hmem.1 (not_le.mpr ht))).trans hc.le
    rw [Gcdf, Measure.real, h1, ENNReal.toReal_zero]
  · intro x hx
    have h1 : (gsys hg hgg hp0 hp1).nu (Iic x)ᶜ = 0 :=
      measure_mono_null (show (Iic x)ᶜ ⊆ (Icc (0:ℝ) 1)ᶜ from fun t ht hmem => by
        simp only [mem_compl_iff, mem_Iic, not_le] at ht; linarith [hmem.2]) hc
    have h2 := measureReal_add_measureReal_compl (μ := (gsys hg hgg hp0 hp1).nu) (measurableSet_Iic (a := x))
    have h3 : (gsys hg hgg hp0 hp1).nu.real (Iic x)ᶜ = 0 := by rw [Measure.real, h1, ENNReal.toReal_zero]
    rw [h3, add_zero, probReal_univ] at h2
    exact h2
  · intro x
    have hone := (gsys hg hgg hp0 hp1).nu_one (measurableSet_Iic (a := x))
    have hreal : (gsys hg hgg hp0 hp1).nu.real (Iic x) =
        ∑ ω, (gsys hg hgg hp0 hp1).p ω * (gsys hg hgg hp0 hp1).nu.real ((gsys hg hgg hp0 hp1).wm [ω] ⁻¹' Iic x) := by
      rw [Measure.real, hone, ENNReal.toReal_sum fun ω _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((gsys hg hgg hp0 hp1).p_nonneg ω)]; rfl
    have hwm : ∀ ω, (gsys hg hgg hp0 hp1).wm [ω] ⁻¹' Iic x = {t | (gsys hg hgg hp0 hp1).u ω + (gsys hg hgg hp0 hp1).l ω * t ≤ x} := fun ω => by
      ext t; simp [AffSys.wm, trn, slp]
    unfold Gcdf op
    rw [hreal, sum_letters hp0 hp1]
    simp only [hwm]
    rw [u0, l0, u1, l1, u2, l2, p0, p1, p2]
    have hs : (g + 1) * g = 1 := by nlinarith
    rw [set_le_pos hg (c := (g + 1) * x) (by linear_combination x * hs),
      set_le_neg (show 1 - 2 * g < 0 by linarith [g_half hg hgg])
        (c := 1 - ((2 * g + 3) * x - (g + 1))) (by linear_combination (4 * x - 2) * hgg),
      set_le_pos hg (c := (g + 1) * x - g) (by linear_combination x * hs - hgg),
      nu_real_Ici]
    unfold Gcdf
    ring
  · intro x
    have h1 : Iic (1 - x) = (fun t : ℝ => 1 - t) ⁻¹' Ici x := by rw [reflect_Iic]
    rw [Gcdf, h1, Measure.real, gsys_reflect hg hgg hp0 hp1 measurableSet_Ici, ← Measure.real,
      Gcdf_compl]

include hg hgg hp0 hp1 in
lemma gpar : GPar g p (1 - 2 * p) := ⟨hg, hgg, hp0, by linarith, rfl⟩

/-- **The seven masses of a stopping cell.** -/
theorem gsys_col (w : Word) :
    col g (Gcdf hg hgg hp0 hp1) (point g w 0) (point g w 1) = act p (1 - 2 * p) w (column p) :=
  col_wordG (gpar hg hgg hp0 hp1) (Gcdf_fixed hg hgg hp0 hp1) w

end golden
end
end Okamoto
