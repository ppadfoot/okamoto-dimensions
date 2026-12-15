import Okamoto.Growth1
/-!
# Theorem 19, part 2: a Lasota–Yorke inequality

The variation of a composition of `l` deterministic threshold operators on
`[0,1)` is at most `3 a^l` times the variation of the input plus a constant times
its mass.  Averaging over the coin sequences gives the same bound for the
`l`-th iterate of the random operator, and hence a uniform variation bound for
the iterates of the constant density.
-/
namespace Okamoto
namespace Growth
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Elementary variation estimates -/

lemma evar_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc ∑ i ∈ Finset.range n, edist (f (u (i+1)) + g (u (i+1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i+1))) (f (u i)) + edist (g (u (i+1))) (g (u i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i))) +
          ∑ i ∈ Finset.range n, edist (g (u (i+1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

lemma evar_neg (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -f x) s ≤ eVariationOn f s := by
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu, us⟩⟩
  simp only [edist_neg_neg]
  exact eVariationOn.sum_le hu us

lemma evar_zero (s : Set ℝ) : eVariationOn (fun _ : ℝ => (0:ℝ)) s = 0 :=
  eVariationOn.constant_on (by simp [Set.Subsingleton])

lemma evar_listSum_le {ι : Type*} (L : List ι) (F : ι → ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => (L.map fun i => F i x).sum) s ≤ (L.map fun i => eVariationOn (F i) s).sum := by
  induction L with
  | nil => simp [evar_zero]
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (evar_add_le _ _ s).trans (add_le_add le_rfl ih)

lemma evar_finsetSum_le {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => ∑ i ∈ S, F i x) s ≤ ∑ i ∈ S, eVariationOn (F i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [evar_zero]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (evar_add_le _ _ s).trans (add_le_add le_rfl ih)

lemma evar_const_mul (c : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => c * f x) s ≤ ‖c‖ₑ * eVariationOn f s := by
  have h := eVariation_mul_le (f := fun _ : ℝ => c) (g := f) (s := s) (C := ‖c‖ₑ) (D := ⊤)
    (fun _ _ => le_rfl) (fun _ _ => le_top)
  have h0 : eVariationOn (fun _ : ℝ => c) s = 0 := eVariationOn.constant_on (by simp [Set.Subsingleton])
  rw [h0, mul_zero, add_zero] at h
  exact h

lemma evar_div_const (c : ℝ) (f : ℝ → ℝ) (s : Set ℝ) (hc : 0 < c) :
    eVariationOn (fun x => f x / c) s ≤ ENNReal.ofReal c⁻¹ * eVariationOn f s := by
  have := evar_const_mul c⁻¹ f s
  simp only [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hc)] at this
  simpa [div_eq_inv_mul] using this

/-- A monotone function with values in `[0,1]` has variation at most one. -/
lemma evar_mono_le_one {f : ℝ → ℝ} (hf : Monotone f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (s : Set ℝ) : eVariationOn f s ≤ 1 := by
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu, us⟩⟩
  have e : ∀ i, edist (f (u (i+1))) (f (u i)) = ENNReal.ofReal (f (u (i+1)) - f (u i)) := by
    intro i
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf (hu (Nat.le_succ i))))]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hf (hu (Nat.le_succ i)))),
    Finset.sum_range_sub (fun i => f (u i))]
  exact ENNReal.ofReal_le_one.mpr (by linarith [h1 (u n), h0 (u 0)])

/-- Indicator of a half-open interval: variation at most two. -/
lemma evar_ind_le (p q : ℝ) (s : Set ℝ) :
    eVariationOn (fun z : ℝ => if p ≤ z ∧ z < q then (1:ℝ) else 0) s ≤ 2 := by
  rcases le_or_gt q p with hqp | hpq
  · have : (fun z : ℝ => if p ≤ z ∧ z < q then (1:ℝ) else 0) = fun _ => 0 := by
      ext z; rw [if_neg]; rintro ⟨h1, h2⟩; linarith
    rw [this, evar_zero]; exact zero_le
  · have e : (fun z : ℝ => if p ≤ z ∧ z < q then (1:ℝ) else 0) =
        fun z => (if p ≤ z then (1:ℝ) else 0) + -(if q ≤ z then (1:ℝ) else 0) := by
      ext z
      by_cases h1 : p ≤ z <;> by_cases h2 : q ≤ z <;> simp [h1, h2] <;> first | linarith | skip
    have m : ∀ r : ℝ, Monotone fun z : ℝ => if r ≤ z then (1:ℝ) else 0 := by
      intro r x y hxy
      by_cases hx : r ≤ x
      · simp [hx, hx.trans hxy]
      · by_cases hy : r ≤ y <;> simp [hx, hy]
    have b : ∀ r : ℝ, eVariationOn (fun z : ℝ => if r ≤ z then (1:ℝ) else 0) s ≤ 1 := fun r =>
      evar_mono_le_one (m r) (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num) s
    rw [e]
    refine (evar_add_le _ _ s).trans ?_
    calc _ ≤ (1:ℝ≥0∞) + 1 := add_le_add (b p) ((evar_neg _ s).trans (b q))
      _ = 2 := one_add_one_eq_two

/-- Bound on the supremum of `|h|` on a set by its variation and its mean. -/
lemma enorm_le_of_var {h : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) {y : ℝ} (hy : y ∈ S) :
    volume S * ‖h y‖ₑ ≤ (∫⁻ x in S, ‖h x‖ₑ) + volume S * eVariationOn h S := by
  have hpt : ∀ x ∈ S, ‖h y‖ₑ ≤ ‖h x‖ₑ + eVariationOn h S := by
    intro x hx
    calc ‖h y‖ₑ = edist (h y) 0 := (edist_zero_right _).symm
      _ ≤ edist (h y) (h x) + edist (h x) 0 := edist_triangle _ _ _
      _ = edist (h x) 0 + edist (h y) (h x) := add_comm _ _
      _ ≤ ‖h x‖ₑ + eVariationOn h S := by
        rw [edist_zero_right]; exact add_le_add le_rfl (eVariationOn.edist_le h hy hx)
  calc volume S * ‖h y‖ₑ = ∫⁻ _ in S, ‖h y‖ₑ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in S, (‖h x‖ₑ + eVariationOn h S) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hS] with x hx using hpt x hx
    _ = (∫⁻ x in S, ‖h x‖ₑ) + volume S * eVariationOn h S := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]

/-! ### Variation of one piece -/

/-- Source set of a piece. -/
def Sset (A : ℝ) (e : Term) : Set ℝ := Icc (A * e.1 + e.2.2) (A * e.2.1 + e.2.2) ∩ Ico 0 1

lemma measurableSet_Sset (A : ℝ) (e : Term) : MeasurableSet (Sset A e) :=
  measurableSet_Icc.inter measurableSet_Ico

lemma piece_var {A : ℝ} (hA : 0 < A) {e : Term} (I : Thr.Inv A e) (h : ℝ → ℝ) (M : ℝ≥0∞)
    (hM : ∀ y ∈ Sset A e, ‖h y‖ₑ ≤ M) :
    eVariationOn (tval A h e) (Ico 0 1) ≤ eVariationOn h (Sset A e) + 2 * M := by
  rcases le_or_gt e.2.1 e.1 with hle | hlt
  · have : tval A h e = fun _ => 0 := by
      ext z; unfold tval; rw [if_neg]; rintro ⟨h1, h2⟩; linarith
    rw [this, evar_zero]; exact zero_le
  set φ : ℝ → ℝ := fun z => A * min (max z e.1) e.2.1 + e.2.2
  set ψ : ℝ → ℝ := fun z => h (φ z)
  set ι : ℝ → ℝ := fun z => if e.1 ≤ z ∧ z < e.2.1 then (1:ℝ) else 0
  have heq : EqOn (tval A h e) (fun z => ι z * ψ z) (Ico 0 1) := by
    intro z _
    simp only [tval, ι, ψ, φ]
    split_ifs with hc
    · rw [max_eq_left hc.1, min_eq_left hc.2.le, one_mul]
    · simp
  have hmaps : MapsTo φ (Ico 0 1) (Sset A e) := by
    intro z hz
    show φ z ∈ Icc (A * e.1 + e.2.2) (A * e.2.1 + e.2.2) ∩ Ico 0 1
    have m1 : e.1 ≤ min (max z e.1) e.2.1 := le_min (le_max_right _ _) hlt.le
    have m2 : min (max z e.1) e.2.1 ≤ e.2.1 := min_le_right _ _
    refine ⟨⟨by simp only [φ]; nlinarith, by simp only [φ]; nlinarith⟩, ?_, ?_⟩
    · simp only [φ]; nlinarith [I.i3]
    · simp only [φ]
      rcases I.i2.lt_or_eq with h2 | h2
      · nlinarith [I.i5 h2]
      · have m3 : min (max z e.1) e.2.1 < 1 :=
          (min_le_left _ _).trans_lt (max_lt hz.2 (by linarith))
        have := I.i4
        rw [h2] at this m3 ⊢
        nlinarith
  have hmono : MonotoneOn φ (Ico 0 1) := by
    intro x _ y _ hxy
    simp only [φ]
    have : min (max x e.1) e.2.1 ≤ min (max y e.1) e.2.1 :=
      min_le_min_right _ (max_le_max_right _ hxy)
    nlinarith
  have hψ : eVariationOn ψ (Ico 0 1) ≤ eVariationOn h (Sset A e) :=
    eVariationOn.comp_le_of_monotoneOn h φ hmono hmaps
  have hb : ∀ z ∈ Ico (0:ℝ) 1, ‖ψ z‖ₑ ≤ M := fun z hz => hM _ (hmaps hz)
  have hι : ∀ z ∈ Ico (0:ℝ) 1, ‖ι z‖ₑ ≤ 1 := by
    intro z _; simp only [ι]; split_ifs <;> simp
  rw [eVariationOn.congr heq]
  have := eVariation_mul_le (f := ι) (g := ψ) hι hb
  refine this.trans ?_
  rw [one_mul, mul_comm M]
  exact add_le_add hψ (by gcongr; exact evar_ind_le _ _ _)

/-- The volume of a nonempty source set. -/
lemma volume_Sset {A : ℝ} (hA : 0 < A) {e : Term} (I : Thr.Inv A e) (hlt : e.1 < e.2.1) :
    volume (Sset A e) = ENNReal.ofReal (A * (e.2.1 - e.1)) := by
  have e1 : A * (e.2.1 - e.1) = (A * e.2.1 + e.2.2) - (A * e.1 + e.2.2) := by ring
  rw [e1]
  refine le_antisymm ?_ ?_
  · rw [← Real.volume_Icc]; exact measure_mono inter_subset_left
  · rw [← Real.volume_Ico]
    refine measure_mono fun x hx => ⟨⟨hx.1, hx.2.le⟩, by linarith [I.i3, hx.1], ?_⟩
    linarith [I.i4, hx.2]

lemma list_sum_le {ι : Type*} (L : List ι) (f g : ι → ℝ≥0∞) (h : ∀ i ∈ L, f i ≤ g i) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma list_sum_ne_top {ι : Type*} (L : List ι) (f : ι → ℝ≥0∞) (h : ∀ i ∈ L, f i ≠ ⊤) :
    (L.map f).sum ≠ ⊤ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ENNReal.add_ne_top.mpr ⟨h i (by simp), ih fun j hj => h j (by simp [hj])⟩

lemma sum_flatMap_map' {α β M : Type*} [AddCommMonoid M] (L : List α) (f : α → List β)
    (g : β → M) : ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

/-- Constant attached to one piece. -/
def Kc (A : ℝ) (e : Term) : ℝ≥0∞ := if e.1 < e.2.1 then 2 / volume (Sset A e) else 0

lemma Kc_ne_top {A : ℝ} (hA : 0 < A) {e : Term} (I : Thr.Inv A e) : Kc A e ≠ ⊤ := by
  unfold Kc
  split_ifs with hlt
  · refine ENNReal.div_ne_top (by norm_num) ?_
    rw [volume_Sset hA I hlt]
    exact (ENNReal.ofReal_pos.mpr (mul_pos hA (by linarith))).ne'
  · simp

lemma piece_var' {A : ℝ} (hA : 0 < A) {e : Term} (I : Thr.Inv A e) (h : ℝ → ℝ) :
    eVariationOn (tval A h e) (Ico 0 1) ≤
      3 * eVariationOn h (Sset A e) + Kc A e * ∫⁻ x in Ico (0:ℝ) 1, ‖h x‖ₑ := by
  rcases le_or_gt e.2.1 e.1 with hle | hlt
  · have : tval A h e = fun _ => 0 := by
      ext z; unfold tval; rw [if_neg]; rintro ⟨h1, h2⟩; linarith
    rw [this, evar_zero]; exact zero_le
  set S := Sset A e
  set vol := volume S
  set Ji := ∫⁻ x in S, ‖h x‖ₑ
  have hv0 : vol ≠ 0 := by
    rw [show vol = _ from volume_Sset hA I hlt]
    exact (ENNReal.ofReal_pos.mpr (mul_pos hA (by linarith))).ne'
  have hvt : vol ≠ ⊤ := by rw [show vol = _ from volume_Sset hA I hlt]; exact ENNReal.ofReal_ne_top
  have hM : ∀ y ∈ S, ‖h y‖ₑ ≤ Ji / vol + eVariationOn h S := by
    intro y hy
    have := enorm_le_of_var (measurableSet_Sset A e) hy (h := h)
    calc ‖h y‖ₑ = vol * ‖h y‖ₑ / vol := by rw [mul_comm]; exact (ENNReal.mul_div_cancel_right hv0 hvt).symm
      _ ≤ (Ji + vol * eVariationOn h S) / vol := by gcongr
      _ = Ji / vol + eVariationOn h S := by
        rw [ENNReal.add_div, mul_comm vol, ENNReal.mul_div_cancel_right hv0 hvt]
  refine (piece_var hA I h _ hM).trans ?_
  have hJ : Ji ≤ ∫⁻ x in Ico (0:ℝ) 1, ‖h x‖ₑ := lintegral_mono_set inter_subset_right
  have hK : Kc A e = 2 / vol := by simp [Kc, hlt, vol, S]
  rw [hK]
  calc eVariationOn h S + 2 * (Ji / vol + eVariationOn h S)
      = 3 * eVariationOn h S + 2 / vol * Ji := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ 3 * eVariationOn h S + 2 / vol * ∫⁻ x in Ico (0:ℝ) 1, ‖h x‖ₑ := by gcongr

namespace Thr
variable {a b0 b1 : ℝ} (T : Thr a b0 b1)
include T

/-- The source sets of the pieces are almost disjoint. -/
theorem sum_var_terms (s : List Bool) (h : ℝ → ℝ) :
    ((terms a b0 b1 s).map fun e => eVariationOn h (Sset (a ^ s.length) e)).sum ≤
      eVariationOn h (Ico 0 1) := by
  induction s with
  | nil =>
    have : Sset 1 ((0:ℝ), (1:ℝ), (0:ℝ)) = Ico 0 1 := by
      ext x; simp only [Sset, mul_zero, add_zero, mul_one,
        mem_inter_iff, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h1, h2⟩
    simp [terms, this]
  | cons c s ih =>
    simp only [terms, List.length_cons]
    rw [sum_flatMap_map']
    refine le_trans (list_sum_le _ _ _ fun e he => ?_) ih
    have ha := T.apos
    have hA : 0 < a ^ s.length := pow_pos ha _
    set A := a ^ s.length
    set b := thr b0 b1 c
    have hb := T.thr_lt c
    simp only [child, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [pow_succ']
    have e1 : a * A * (e.1 / a) + e.2.2 = A * e.1 + e.2.2 := by field_simp
    have e2 : a * A * (min e.2.1 b / a) + e.2.2 = A * min e.2.1 b + e.2.2 := by field_simp
    have e3 : a * A * ((max e.1 b - 1 + a) / a) + (A * (1 - a) + e.2.2) = A * max e.1 b + e.2.2 := by
      field_simp; ring
    have e4 : a * A * ((e.2.1 - 1 + a) / a) + (A * (1 - a) + e.2.2) = A * e.2.1 + e.2.2 := by
      field_simp; ring
    have S0 : Sset (a * A) (e.1 / a, min e.2.1 b / a, e.2.2) =
        Icc (A * e.1 + e.2.2) (A * min e.2.1 b + e.2.2) ∩ Ico 0 1 := by
      simp only [Sset]; rw [e1, e2]
    have S1 : Sset (a * A) ((max e.1 b - 1 + a) / a, (e.2.1 - 1 + a) / a, A * (1 - a) + e.2.2) =
        Icc (A * max e.1 b + e.2.2) (A * e.2.1 + e.2.2) ∩ Ico 0 1 := by
      simp only [Sset]; rw [e3, e4]
    rw [S0, S1]
    have hord : ∀ x ∈ Icc (A * e.1 + e.2.2) (A * min e.2.1 b + e.2.2) ∩ Ico 0 1,
        ∀ y ∈ Icc (A * max e.1 b + e.2.2) (A * e.2.1 + e.2.2) ∩ Ico 0 1, x ≤ y := by
      intro x hx y hy
      have : A * min e.2.1 b ≤ A * max e.1 b :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_max_right _ _)) hA.le
      linarith [hx.1.2, hy.1.1]
    refine (eVariationOn.add_le_union h hord).trans (eVariationOn.mono h ?_)
    rintro x (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · refine ⟨⟨h1, h2.trans ?_⟩, h3⟩
      have := mul_le_mul_of_nonneg_left (min_le_left e.2.1 b) hA.le
      linarith
    · refine ⟨⟨le_trans ?_ h1, h2⟩, h3⟩
      have := mul_le_mul_of_nonneg_left (le_max_left e.1 b) hA.le
      linarith

/-- Constant of a composition. -/
def Ks (s : List Bool) : ℝ≥0∞ := ((terms a b0 b1 s).map (Kc (a ^ s.length))).sum

omit T in
lemma Ks_def (s : List Bool) : Ks (a := a) (b0 := b0) (b1 := b1) s =
    ((terms a b0 b1 s).map (Kc (a ^ s.length))).sum := rfl

lemma Ks_ne_top (s : List Bool) : Ks (a := a) (b0 := b0) (b1 := b1) s ≠ ⊤ :=
  list_sum_ne_top _ _ fun e he => Kc_ne_top (pow_pos T.apos _) (T.inv_terms s e he)

/-- Lasota–Yorke inequality for one composition. -/
theorem var_Pl (s : List Bool) (h : ℝ → ℝ) :
    eVariationOn (Pl a b0 b1 s h) (Ico 0 1) ≤
      ENNReal.ofReal (a ^ s.length) * (3 * eVariationOn h (Ico 0 1) +
        Ks (a := a) (b0 := b0) (b1 := b1) s * ∫⁻ x in Ico (0:ℝ) 1, ‖h x‖ₑ) := by
  have hA : 0 < a ^ s.length := pow_pos T.apos _
  rw [eVariationOn.congr (fun z hz => T.Pl_eq s h hz)]
  refine (evar_const_mul _ _ _).trans ?_
  rw [Real.enorm_of_nonneg hA.le]
  gcongr
  refine (evar_listSum_le _ _ _).trans ?_
  refine (list_sum_le _ _ (fun e => 3 * eVariationOn h (Sset (a ^ s.length) e) +
    Kc (a ^ s.length) e * ∫⁻ x in Ico (0:ℝ) 1, ‖h x‖ₑ) fun e he =>
      piece_var' hA (T.inv_terms s e he) h).trans ?_
  rw [List.sum_map_add, List.sum_map_mul_left, Ks_def, ← List.sum_map_mul_right]
  gcongr
  exact T.sum_var_terms s h

/-- Lasota–Yorke inequality for the iterates of the random operator. -/
theorem var_iter (l : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ h : ℝ → ℝ,
    eVariationOn ((P a b0 b1)^[l] h) (Ico 0 1) ≤
      3 * ENNReal.ofReal (a ^ l) * eVariationOn h (Ico 0 1) + K * ∫⁻ x in Ico (0:ℝ) 1, ‖h x‖ₑ := by
  set c : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ) ^ l)⁻¹
  refine ⟨c * ∑ s ∈ seqs l, ENNReal.ofReal (a ^ l) * Ks (a := a) (b0 := b0) (b1 := b1) s,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun s _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (T.Ks_ne_top s)), fun h => ?_⟩
  have hf : (P a b0 b1)^[l] h = fun z => (∑ s ∈ seqs l, Pl a b0 b1 s h z) / 2 ^ l :=
    funext fun z => iterate_P a b0 b1 l h z
  rw [hf]
  refine (evar_div_const _ _ _ (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (evar_finsetSum_le _ _ _) zero_le).trans ?_
  have hb : ∀ s ∈ seqs l, eVariationOn (Pl a b0 b1 s h) (Ico 0 1) ≤
      ENNReal.ofReal (a ^ l) * (3 * eVariationOn h (Ico 0 1) +
        Ks (a := a) (b0 := b0) (b1 := b1) s * ∫⁻ x in Ico (0:ℝ) 1, ‖h x‖ₑ) := by
    intro s hs
    have := T.var_Pl s h
    rwa [(mem_seqs.mp hs)] at this
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) zero_le).trans (le_of_eq ?_)
  have hcard : c * ((2:ℝ≥0∞) ^ l) = 1 := by
    simp only [c]
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel (by positivity) (by simp)]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, card_seqs, nsmul_eq_mul,
    Finset.mul_sum]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_mul]
  have : c * (2 ^ l * (ENNReal.ofReal (a ^ l) * (3 * eVariationOn h (Ico 0 1)))) =
      3 * ENNReal.ofReal (a ^ l) * eVariationOn h (Ico 0 1) := by
    rw [← mul_assoc, hcard, one_mul]; ring
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Densities of the random map started from the constant density. -/
def hseq (a b0 b1 : ℝ) (j : ℕ) : ℝ → ℝ := (P a b0 b1)^[j] (fun _ => 1)

lemma hseq_nonneg (j : ℕ) (z : ℝ) : 0 ≤ hseq a b0 b1 j z :=
  iterate_nonneg T.apos b0 b1 j (fun _ => zero_le_one) z

omit T in
lemma hseq_meas (j : ℕ) : Measurable (hseq a b0 b1 j) :=
  measurable_iterate b0 b1 j measurable_const

lemma lint_hseq (j : ℕ) : ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (hseq a b0 b1 j x) = 1 := by
  rw [hseq, T.lint_iterate j measurable_const (fun _ => zero_le_one)]
  simp

lemma lint_enorm_hseq (j : ℕ) : ∫⁻ x in Ico (0:ℝ) 1, ‖hseq a b0 b1 j x‖ₑ = 1 := by
  rw [← T.lint_hseq j]
  exact lintegral_congr fun x => Real.enorm_of_nonneg (T.hseq_nonneg j x)

/-- Uniform variation bound for the iterates of the constant density. -/
theorem var_hseq_bdd : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j, eVariationOn (hseq a b0 b1 j) (Ico 0 1) ≤ B := by
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/6 by norm_num) T.ha1
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; norm_num at hl
    · exact h
  choose K hKt hK using fun r => T.var_iter r
  set Bs := ∑ r ∈ Finset.range (l + 1), K r
  have hBs : Bs ≠ ⊤ := ENNReal.sum_ne_top.mpr fun r _ => hKt r
  refine ⟨2 * Bs, ENNReal.mul_ne_top (by simp) hBs, fun j => ?_⟩
  have h3 : 3 * ENNReal.ofReal (a ^ l) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hKl : K l ≤ Bs := Finset.single_le_sum (f := K) (fun _ _ => zero_le) (by simp)
  have hvar0 : eVariationOn (fun _ : ℝ => (1:ℝ)) (Ico 0 1) = 0 :=
    eVariationOn.constant_on (by simp [Set.Subsingleton])
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j l with hj | hj
    · have := hK j (fun _ => 1)
      have hint : ∫⁻ x in Ico (0:ℝ) 1, ‖(fun _ : ℝ => (1:ℝ)) x‖ₑ = 1 := by simp
      rw [hvar0, mul_zero, zero_add, hint, mul_one] at this
      exact this.trans ((Finset.single_le_sum (f := K) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (show j < l + 1 by omega))).trans (by
          calc Bs = 1 * Bs := (one_mul _).symm
            _ ≤ 2 * Bs := by gcongr; norm_num))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      have e : hseq a b0 b1 (l + m) = (P a b0 b1)^[l] (hseq a b0 b1 m) := by
        rw [hseq, hseq, Function.iterate_add_apply]
      rw [e]
      refine (hK l _).trans ?_
      rw [T.lint_enorm_hseq m, mul_one]
      have hm := ih m (by omega)
      calc 3 * ENNReal.ofReal (a ^ l) * eVariationOn (hseq a b0 b1 m) (Ico 0 1) + K l
          ≤ 2⁻¹ * (2 * Bs) + Bs := by gcongr
        _ = 2 * Bs := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, two_mul]

end Thr

end
end Growth
end Okamoto
