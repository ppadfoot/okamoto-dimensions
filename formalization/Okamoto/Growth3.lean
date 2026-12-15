import Okamoto.Growth2
/-!
# Theorem 19, part 3: frequent visits to the switching window

A density of bounded variation and unit mass is at least `1/4` on an interval
whose length depends only on the variation bound.  If the Cesàro averages of the
densities of the random map gave little mass to the window `[b0,b1)`, such an
interval would be transported forward, expanding by `1/a` at each step and
never meeting the window, which is impossible inside `[0,1)`.
-/
namespace Okamoto
namespace Growth
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### A positive interval for densities of bounded variation -/

theorem exists_good_interval (V : ℝ) (hV : 0 ≤ V) : ∃ ℓ > (0:ℝ), ∀ g : ℝ → ℝ, Measurable g →
    (∀ x, 0 ≤ g x) → ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (g x) = 1 →
    eVariationOn g (Ico 0 1) ≤ ENNReal.ofReal V →
    ∃ p, 0 ≤ p ∧ p + ℓ ≤ 1 ∧ ∀ x ∈ Ico p (p + ℓ), 1 / 4 ≤ g x := by
  classical
  set M : ℝ := 2 + V
  have hM : 0 < M := by positivity
  set k : ℕ := ⌊8 * V * M⌋₊ + 1
  have hk : (0:ℝ) < k := by positivity
  have hk' : 8 * V * M < k := by simpa [k] using Nat.lt_floor_add_one (8 * V * M)
  refine ⟨1 / k, by positivity, fun g hg hg0 h1 hvar => ?_⟩
  -- a point of small value
  obtain ⟨x1, hx1, hgx1⟩ : ∃ x1 ∈ Ico (0:ℝ) 1, g x1 ≤ 2 := by
    by_contra! hcon
    have : ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal 2 ≤ ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (g x) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact ENNReal.ofReal_le_ofReal (hcon x hx).le
    rw [h1, setLIntegral_const, Real.volume_Ico] at this
    norm_num at this
  -- a bound on all values
  have hbd : ∀ x ∈ Ico (0:ℝ) 1, g x ≤ M := by
    intro x hx
    have h := (eVariationOn.edist_le g hx hx1).trans hvar
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hV, Real.dist_eq] at h
    simp only [M]; linarith [le_abs_self (g x - g x1)]
  -- the set where `g ≥ 1/2` is not small
  set A := {x | x ∈ Ico (0:ℝ) 1 ∧ 1 / 2 ≤ g x}
  have hA : MeasurableSet A := measurableSet_Ico.inter (measurableSet_le measurable_const hg)
  have hvA : ENNReal.ofReal (1 / (2 * M)) ≤ volume A := by
    have hpt : ∀ x ∈ Ico (0:ℝ) 1, ENNReal.ofReal (g x) ≤
        ENNReal.ofReal (1 / 2) + ENNReal.ofReal M * A.indicator (fun _ => (1:ℝ≥0∞)) x := by
      intro x hx
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA, mul_one]
        exact (ENNReal.ofReal_le_ofReal (hbd x hx)).trans le_add_self
      · rw [indicator_of_notMem hxA, mul_zero, add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        by_contra h; exact hxA ⟨hx, (not_le.mp h).le⟩
    have : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal M * volume A := by
      rw [← h1]
      calc ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (g x)
          ≤ ∫⁻ x in Ico (0:ℝ) 1, (ENNReal.ofReal (1 / 2) +
              ENNReal.ofReal M * A.indicator (fun _ => (1:ℝ≥0∞)) x) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using hpt x hx
        _ = ENNReal.ofReal (1 / 2) + ENNReal.ofReal M * volume A := by
            rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ico,
              lintegral_const_mul _ (measurable_const.indicator hA), lintegral_indicator_const hA,
              one_mul, Measure.restrict_apply hA, inter_eq_left.mpr (fun x hx => hx.1)]
            norm_num
    have h2 : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal M * volume A := by
      have e : (1:ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [e] at this
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp this
    calc ENNReal.ofReal (1 / (2 * M)) = ENNReal.ofReal (1 / 2) / ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_div_of_pos hM]; congr 1; field_simp
      _ ≤ volume A := by
          rw [ENNReal.div_le_iff (by simpa using hM) ENNReal.ofReal_ne_top, mul_comm]; exact h2
  -- pieces of length `1/k`
  by_contra! hno
  set Q : ℕ → Set ℝ := fun i => Ico ((i:ℝ) / k) ((i + 1 : ℝ) / k)
  have hQsub : ∀ i < k, Q i ⊆ Ico (0:ℝ) 1 := by
    intro i hi x hx
    refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
    rw [div_le_one hk]; exact_mod_cast hi
  have hlow : ∀ i < k, ∃ x ∈ Q i, g x < 1 / 4 := by
    intro i hi
    have e : (i:ℝ) / k + 1 / k = ((i:ℝ) + 1) / k := by rw [add_div]
    have := hno ((i:ℝ) / k) (by positivity) (by
      rw [e, div_le_one hk]; exact_mod_cast hi)
    obtain ⟨x, hx, hgx⟩ := this
    rw [e] at hx
    exact ⟨x, hx, hgx⟩
  set Bad := (Finset.range k).filter fun i => (A ∩ Q i).Nonempty
  set W : ℕ → ℝ≥0∞ := fun i => eVariationOn g (Ico 0 1 ∩ Icc ((i:ℝ) / k) ((i + 1 : ℝ) / k))
  have hWbad : ∀ i ∈ Bad, ENNReal.ofReal (1 / 4) ≤ W i := by
    intro i hi
    obtain ⟨hik, ⟨y, hyA, hyQ⟩⟩ := Finset.mem_filter.mp hi
    obtain ⟨x, hxQ, hgx⟩ := hlow i (Finset.mem_range.mp hik)
    have hx' : x ∈ Ico (0:ℝ) 1 ∩ Icc ((i:ℝ) / k) ((i + 1 : ℝ) / k) :=
      ⟨hQsub i (Finset.mem_range.mp hik) hxQ, hxQ.1, hxQ.2.le⟩
    have hy' : y ∈ Ico (0:ℝ) 1 ∩ Icc ((i:ℝ) / k) ((i + 1 : ℝ) / k) := ⟨hyA.1, hyQ.1, hyQ.2.le⟩
    calc ENNReal.ofReal (1 / 4) ≤ edist (g y) (g x) := by
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (by
            rw [abs_of_pos (by linarith [hyA.2])]; linarith [hyA.2])
      _ ≤ W i := eVariationOn.edist_le g hy' hx'
  have hWsum : ∑ i ∈ Finset.range k, W i ≤ ENNReal.ofReal V := by
    have hmono : Monotone fun i : ℕ => (i:ℝ) / k := fun i j hij =>
      div_le_div_of_nonneg_right (by exact_mod_cast hij) hk.le
    have := eVariationOn.sum g (s := Ico (0:ℝ) 1) (hE := hmono) (n := k)
      (fun i hi0 hik => ⟨by positivity, by rw [div_lt_one hk]; exact_mod_cast hik⟩)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hk.ne'] at this
    simp only [W]
    rw [this]
    exact (eVariationOn.mono g inter_subset_left).trans hvar
  have hcard : (Bad.card : ℝ≥0∞) * ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal V := by
    calc (Bad.card : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = ∑ i ∈ Bad, ENNReal.ofReal (1 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bad, W i := Finset.sum_le_sum hWbad
      _ ≤ ∑ i ∈ Finset.range k, W i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ENNReal.ofReal V := hWsum
  have hcard' : (Bad.card : ℝ) ≤ 4 * V := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff hV] at hcard
    linarith
  have hcover : A ⊆ ⋃ i ∈ Finset.range k, A ∩ Q i := by
    intro x hx
    have hx0 := hx.1
    set i := ⌊x * k⌋₊
    have hi : i < k := by
      have : x * k < k := by nlinarith [hx0.2]
      exact_mod_cast (Nat.floor_lt (by nlinarith [hx0.1])).mpr this
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hx, ?_, ?_⟩
    · rw [div_le_iff₀ hk]; exact Nat.floor_le (by nlinarith [hx0.1])
    · rw [lt_div_iff₀ hk]; exact_mod_cast Nat.lt_floor_add_one (x * k)
  have hvol : volume A ≤ ENNReal.ofReal (4 * V / k) := by
    calc volume A ≤ volume (⋃ i ∈ Finset.range k, A ∩ Q i) := measure_mono hcover
      _ ≤ ∑ i ∈ Finset.range k, volume (A ∩ Q i) := measure_biUnion_finset_le _ _
      _ = ∑ i ∈ Bad, volume (A ∩ Q i) := by
          rw [Finset.sum_filter_of_ne]
          intro i _ hne
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          exact hne (by rw [hemp, measure_empty])
      _ ≤ ∑ i ∈ Bad, ENNReal.ofReal (1 / k) := by
          refine Finset.sum_le_sum fun i _ => (measure_mono inter_subset_right).trans ?_
          rw [Real.volume_Ico]; apply le_of_eq; congr 1; field_simp; ring
      _ = ENNReal.ofReal (Bad.card * (1 / k)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (4 * V / k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hcard' hk.le
  have := hvA.trans hvol
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), div_le_div_iff₀ (by positivity) hk] at this
  nlinarith

/-! ### Transport of an interval of positivity -/

namespace Thr
variable {a b0 b1 : ℝ} (T : Thr a b0 b1)
include T

lemma P_ge_left (g : ℝ → ℝ) (hg0 : ∀ x, 0 ≤ g x) {z : ℝ} (hz : a * z < b0) :
    a * g (a * z) ≤ P a b0 b1 g z := by
  have ha := T.apos
  have h1 : a * z < b1 := hz.trans T.h01
  simp only [P, Pb, hz, h1, if_true]
  have := hg0 (a * z + 1 - a)
  split_ifs <;> nlinarith [hg0 (a * z)]

lemma P_ge_right (g : ℝ → ℝ) (hg0 : ∀ x, 0 ≤ g x) {z : ℝ} (hz : b1 ≤ a * z + 1 - a) :
    a * g (a * z + 1 - a) ≤ P a b0 b1 g z := by
  have ha := T.apos
  have h1 : b0 ≤ a * z + 1 - a := T.h01.le.trans hz
  simp only [P, Pb, hz, h1, if_true]
  split_ifs <;> nlinarith [hg0 (a * z), hg0 (a * z + 1 - a)]

lemma volume_preimage_affine (d : ℝ) (S : Set ℝ) :
    volume ((fun z => a * z + d) ⁻¹' S) = ENNReal.ofReal a⁻¹ * volume S := by
  have ha := T.apos
  have e : (fun z => a * z + d) ⁻¹' S = (fun z => a * z) ⁻¹' ((fun y => y + d) ⁻¹' S) := rfl
  rw [e, Real.volume_preimage_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
    measure_preimage_add_right]

/-- One transport step. -/
theorem step {g E : ℝ → ℝ} (hg : Measurable g) (hE : Measurable E) (hE0 : ∀ z, 0 ≤ E z)
    (hg0 : ∀ z, 0 ≤ g z) (hPg : ∀ z, P a b0 b1 g z ≤ g z + E z)
    {η e c ε p q : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (he : 0 ≤ e) (hη : 0 ≤ η)
    (hEi : ∫⁻ z in Ico (0:ℝ) 1, ENNReal.ofReal (E z) ≤ ENNReal.ofReal e)
    (hJ : ∫⁻ z in Ico b0 b1, ENNReal.ofReal (g z) ≤ ENNReal.ofReal η)
    (hp : 0 ≤ p) (hq : q ≤ 1)
    (hgood : volume {x | x ∈ Ico p q ∧ g x < c} ≤ ENNReal.ofReal ε)
    (hd1 : η / c + ε < q - p) (hd2 : η / c + ε < b1 - b0) :
    ∃ p' q', 0 ≤ p' ∧ q' ≤ 1 ∧ (q - p - (η / c + ε)) / a ≤ q' - p' ∧
      volume {x | x ∈ Ico p' q' ∧ g x < a * c / 2} ≤ ENNReal.ofReal (ε / a + 2 * e / (a * c)) := by
  have ha := T.apos
  set δ := η / c + ε
  have hδ0 : 0 ≤ δ := add_nonneg (div_nonneg hη hc.le) hε
  have hmg : Measurable fun x => ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hg
  have hmE : Measurable fun x => ENNReal.ofReal (E x) := ENNReal.measurable_ofReal.comp hE
  -- mass of the window inside `[p,q)`
  have hwin : volume (Ico p q ∩ Ico b0 b1) ≤ ENNReal.ofReal δ := by
    have hsub : Ico p q ∩ Ico b0 b1 ⊆ {x | x ∈ Ico p q ∧ g x < c} ∪
        {x | x ∈ Ico b0 b1 ∧ ENNReal.ofReal c ≤ ENNReal.ofReal (g x)} := by
      intro x hx
      by_cases hgx : g x < c
      · exact Or.inl ⟨hx.1, hgx⟩
      · exact Or.inr ⟨hx.2, ENNReal.ofReal_le_ofReal (not_lt.mp hgx)⟩
    have hmk : volume {x | x ∈ Ico b0 b1 ∧ ENNReal.ofReal c ≤ ENNReal.ofReal (g x)} ≤
        ENNReal.ofReal (η / c) := by
      have h := meas_ge_le_lintegral_div (μ := volume.restrict (Ico b0 b1))
        (f := fun x => ENNReal.ofReal (g x)) hmg.aemeasurable
        (ε := ENNReal.ofReal c) (by simpa using hc) ENNReal.ofReal_ne_top
      rw [Measure.restrict_apply (measurableSet_le measurable_const hmg)] at h
      calc volume {x | x ∈ Ico b0 b1 ∧ ENNReal.ofReal c ≤ ENNReal.ofReal (g x)}
          = volume ({x | ENNReal.ofReal c ≤ ENNReal.ofReal (g x)} ∩ Ico b0 b1) := by
            congr 1; ext x; simp [and_comm]
        _ ≤ _ := h
        _ ≤ ENNReal.ofReal η / ENNReal.ofReal c := by gcongr
        _ = ENNReal.ofReal (η / c) := (ENNReal.ofReal_div_of_pos hc).symm
    calc volume (Ico p q ∩ Ico b0 b1) ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (η / c) := add_le_add hgood hmk
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add hε (div_nonneg hη hc.le)]; simp only [δ]; ring_nf
  -- the error term is small
  have hEbad : volume {z | z ∈ Ico (0:ℝ) 1 ∧ a * c / 2 < E z} ≤ ENNReal.ofReal (2 * e / (a * c)) := by
    have hac : 0 < a * c / 2 := by positivity
    have h := meas_ge_le_lintegral_div (μ := volume.restrict (Ico (0:ℝ) 1))
      (f := fun x => ENNReal.ofReal (E x)) hmE.aemeasurable
      (ε := ENNReal.ofReal (a * c / 2)) (by simpa using hac) ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply (measurableSet_le measurable_const hmE)] at h
    calc volume {z | z ∈ Ico (0:ℝ) 1 ∧ a * c / 2 < E z}
        ≤ volume ({x | ENNReal.ofReal (a * c / 2) ≤ ENNReal.ofReal (E x)} ∩ Ico 0 1) := by
          refine measure_mono fun x hx => ⟨ENNReal.ofReal_le_ofReal hx.2.le, hx.1⟩
      _ ≤ _ := h
      _ ≤ ENNReal.ofReal e / ENNReal.ofReal (a * c / 2) := by gcongr
      _ = ENNReal.ofReal (2 * e / (a * c)) := by
          rw [← ENNReal.ofReal_div_of_pos hac]; congr 1; field_simp
  have hlen : ∀ r s : ℝ, Ico p q ⊆ Ico r s ∪ (Ico p q ∩ Ico b0 b1) → r ≤ s →
      q - p - δ ≤ s - r := by
    intro r s hsub hrs
    have h := (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hwin))
    rw [Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) hδ0,
      ENNReal.ofReal_le_ofReal_iff (by linarith)] at h
    linarith
  rcases le_or_gt q b1 with hqb | hqb
  · -- the interval leaves the window on the left
    have hpb : p < b0 := by
      by_contra! hpb
      have : Ico p q ⊆ Ico p q ∩ Ico b0 b1 := fun x hx => ⟨hx, hpb.trans hx.1, hx.2.trans_le hqb⟩
      have h := (measure_mono this).trans hwin
      rw [Real.volume_Ico, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      linarith
    set r := min q b0
    have hpr : p < r := lt_min (by linarith) hpb
    have hsub : Ico p q ⊆ Ico p r ∪ (Ico p q ∩ Ico b0 b1) := by
      intro x hx
      by_cases hxb : x < b0
      · exact Or.inl ⟨hx.1, lt_min hx.2 hxb⟩
      · exact Or.inr ⟨hx, not_lt.mp hxb, hx.2.trans_le hqb⟩
    have hl := hlen p r hsub hpr.le
    refine ⟨p / a, r / a, div_nonneg hp ha.le, ?_, ?_, ?_⟩
    · rw [div_le_one ha]; exact (min_le_right _ _).trans (T.h01.trans T.h1).le
    · rw [← sub_div]; exact div_le_div_of_nonneg_right hl ha.le
    · have hsub2 : {x | x ∈ Ico (p / a) (r / a) ∧ g x < a * c / 2} ⊆
          (fun z => a * z + 0) ⁻¹' {x | x ∈ Ico p q ∧ g x < c} ∪
            {z | z ∈ Ico (0:ℝ) 1 ∧ a * c / 2 < E z} := by
        rintro z ⟨hz, hgz⟩
        have hz1 : p ≤ a * z := by have := hz.1; rw [div_le_iff₀ ha] at this; linarith
        have hz2 : a * z < r := by have := hz.2; rw [lt_div_iff₀ ha] at this; linarith
        by_cases hgaz : g (a * z) < c
        · left; simp only [mem_preimage, add_zero, mem_setOf_eq]
          exact ⟨⟨hz1, hz2.trans_le (min_le_left _ _)⟩, hgaz⟩
        · right
          have hP := T.P_ge_left g hg0 (z := z) (hz2.trans_le (min_le_right _ _))
          refine ⟨⟨(div_nonneg hp ha.le).trans hz.1, ?_⟩, ?_⟩
          · have := hz.2; rw [lt_div_iff₀ ha] at this
            nlinarith [min_le_right q b0, T.h01, T.h1, T.ha1]
          · nlinarith [hPg z, not_lt.mp hgaz]
      calc volume {x | x ∈ Ico (p / a) (r / a) ∧ g x < a * c / 2}
          ≤ _ := measure_mono hsub2
        _ ≤ _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal ε + ENNReal.ofReal (2 * e / (a * c)) := by
            rw [T.volume_preimage_affine]; exact add_le_add (by gcongr) hEbad
        _ = ENNReal.ofReal (ε / a + 2 * e / (a * c)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
            ring_nf
  · rcases lt_or_ge p b0 with hpb | hpb
    · -- the window lies inside `[p,q)`: impossible
      exfalso
      have : Ico b0 b1 ⊆ Ico p q ∩ Ico b0 b1 := fun x hx => ⟨⟨by linarith [hx.1], hx.2.trans hqb⟩, hx⟩
      have h := (measure_mono this).trans hwin
      rw [Real.volume_Ico, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      linarith
    · -- the interval leaves the window on the right
      set r := max p b1
      have hrq : r < q := max_lt (by linarith) hqb
      have hsub : Ico p q ⊆ Ico r q ∪ (Ico p q ∩ Ico b0 b1) := by
        intro x hx
        by_cases hxb : x < b1
        · exact Or.inr ⟨hx, hpb.trans hx.1, hxb⟩
        · exact Or.inl ⟨max_le hx.1 (not_lt.mp hxb), hx.2⟩
      have hl := hlen r q hsub hrq.le
      refine ⟨(r - 1 + a) / a, (q - 1 + a) / a, ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith [le_max_right p b1, T.h0, T.h01]) ha.le
      · rw [div_le_one ha]; linarith
      · rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) ha.le
      · have hsub2 : {x | x ∈ Ico ((r - 1 + a) / a) ((q - 1 + a) / a) ∧ g x < a * c / 2} ⊆
            (fun z => a * z + (1 - a)) ⁻¹' {x | x ∈ Ico p q ∧ g x < c} ∪
              {z | z ∈ Ico (0:ℝ) 1 ∧ a * c / 2 < E z} := by
          rintro z ⟨hz, hgz⟩
          have hz1 : r ≤ a * z + 1 - a := by
            have := hz.1; rw [div_le_iff₀ ha] at this; linarith
          have hz2 : a * z + 1 - a < q := by
            have := hz.2; rw [lt_div_iff₀ ha] at this; linarith
          have hrp : p ≤ r := le_max_left _ _
          by_cases hgaz : g (a * z + 1 - a) < c
          · left; simp only [mem_preimage, mem_setOf_eq]
            refine ⟨⟨by linarith, by linarith⟩, ?_⟩
            rw [show a * z + (1 - a) = a * z + 1 - a by ring]; exact hgaz
          · right
            have hP := T.P_ge_right g hg0 (z := z) ((le_max_right p b1).trans hz1)
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · nlinarith [le_max_right p b1, T.h0, T.h01]
            · nlinarith
            · nlinarith [hPg z, not_lt.mp hgaz]
        calc volume {x | x ∈ Ico ((r - 1 + a) / a) ((q - 1 + a) / a) ∧ g x < a * c / 2}
            ≤ _ := measure_mono hsub2
          _ ≤ _ := measure_union_le _ _
          _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal ε + ENNReal.ofReal (2 * e / (a * c)) := by
              rw [T.volume_preimage_affine]; exact add_le_add (by gcongr) hEbad
          _ = ENNReal.ofReal (ε / a + 2 * e / (a * c)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
                (by positivity)]
              ring_nf

end Thr

end
end Growth
end Okamoto
