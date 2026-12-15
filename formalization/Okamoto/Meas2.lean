import Okamoto.Meas1
import Mathlib.Probability.StrongLaw
/-!
# Averages of functions of consecutive letters

For a function `f` of `l` consecutive letters, its values on the windows
`r, r + l, r + 2l, …` are independent and identically distributed, so the
strong law of large numbers applies.  Splitting into residue classes gives the
convergence of averages over windows whose starting point and length both grow
linearly, as used repeatedly in the exact-dimension argument.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set ProbabilityTheory Function
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The window of `l` letters starting at `q`. -/
def win (l q : ℕ) (ω : ℕ → ι) : Fin l → ι := fun k => ω (q + k)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSingletonClass ι] in
lemma measurable_win (l q : ℕ) : Measurable (win (ι := ι) l q) :=
  measurable_pi_lambda _ fun k => measurable_pi_apply _

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma win_sh (l q j : ℕ) (ω : ℕ → ι) : win l q (sh j ω) = win l (j + q) ω := by
  ext k; simp [win, sh, add_assoc]

/-- Law of a window. -/
theorem seqM_win (l q : ℕ) (v : Fin l → ι) :
    S.seqM {ω | win l q ω = v} = ENNReal.ofReal (iidP S.p l v) := by
  have h1 : {ω : ℕ → ι | win l q ω = v} = sh q ⁻¹' {ω | (∀ k : Fin l, ω k = v k) ∧ sh l ω ∈ univ} := by
    ext ω; simp [win, sh, funext_iff]
  rw [h1, S.seqM_sh_preimage q (show MeasurableSet {ω : ℕ → ι | (∀ k : Fin l, ω k = v k) ∧
      sh l ω ∈ univ} from (measurableSet_cyl l v).inter (measurable_sh l MeasurableSet.univ)),
    S.cyl_prod l v MeasurableSet.univ, measure_univ, mul_one, iidP,
    ENNReal.ofReal_prod_of_nonneg fun k _ => S.p_nonneg _]

lemma map_win (l q : ℕ) : S.seqM.map (win l q) = ∑ v, ENNReal.ofReal (iidP S.p l v) • Measure.dirac v := by
  classical
  refine Measure.ext_iff_singleton.mpr fun v => ?_
  rw [Measure.map_apply (measurable_win l q) (measurableSet_singleton v)]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton v)]
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  simp only [indicator_of_mem (mem_singleton v), Pi.one_apply, mul_one]
  rw [← S.seqM_win l q v]
  rfl

/-- Mean of a function of a window. -/
theorem integral_win (l q : ℕ) (f : (Fin l → ι) → ℝ) :
    ∫ ω, f (win l q ω) ∂S.seqM = ∑ v, iidP S.p l v * f v := by
  rw [← integral_map (measurable_win l q).aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    map_win, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (iidP_nonneg S.p_nonneg l v),
      smul_eq_mul]
  · intro v _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Bound for a function on a finite type. -/
def fmax {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun v => |f v|

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma abs_le_fmax {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (v : α) : |f v| ≤ fmax f :=
  Finset.le_sup' (fun v => |f v|) (Finset.mem_univ v)

/-- Strong law along one residue class. -/
theorem slln_class (l r : ℕ) (hl : 0 < l) (f : (Fin l → ι) → ℝ) :
    ∀ᵐ ω ∂S.seqM, Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, f (win l (r + k * l) ω)) / K)
      atTop (𝓝 (∑ v, iidP S.p l v * f v)) := by
  classical
  set Z : ℕ → (ℕ → ι) → ℝ := fun k ω => f (win l (r + k * l) ω)
  have hZm : ∀ k, Measurable (Z k) := fun k => (measurable_of_finite f).comp (measurable_win _ _)
  -- independence
  have hind : Pairwise ((· ⟂ᵢ[S.seqM] ·) on Z) := by
    intro k k' hkk'
    have hI : iIndepFun (fun i (ω : ℕ → ι) => ω i) S.seqM :=
      iIndepFun_infinitePi (P := fun _ => S.letterM) (X := fun _ x => x) (fun _ => measurable_id)
    set A : Finset ℕ := (Finset.range l).image (r + k * l + ·)
    set B : Finset ℕ := (Finset.range l).image (r + k' * l + ·)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i', hi', he⟩ := Finset.mem_image.mp hx'
      simp only [Finset.mem_range] at hi hi'
      rcases lt_or_gt_of_ne hkk' with h | h
      · have : (k + 1) * l ≤ k' * l := Nat.mul_le_mul_right l h
        nlinarith
      · have : (k' + 1) * l ≤ k * l := Nat.mul_le_mul_right l h
        nlinarith
    have h := hI.indepFun_finset A B hAB (fun i => measurable_pi_apply i)
    have hFA : ∀ ω, Z k ω = (fun g : A → ι => f fun t => g ⟨r + k * l + t,
        Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr t.2, rfl⟩⟩) (fun i : A => ω i) := by
      intro ω; rfl
    have hFB : ∀ ω, Z k' ω = (fun g : B → ι => f fun t => g ⟨r + k' * l + t,
        Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr t.2, rfl⟩⟩) (fun i : B => ω i) := by
      intro ω; rfl
    have := h.comp (measurable_of_finite (fun g : A → ι => f fun t => g ⟨r + k * l + t,
        Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr t.2, rfl⟩⟩))
      (measurable_of_finite (fun g : B → ι => f fun t => g ⟨r + k' * l + t,
        Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr t.2, rfl⟩⟩))
    simpa only [Function.onFun, Function.comp_def, ← hFA, ← hFB] using this
  -- identical distribution
  have hid : ∀ k, IdentDistrib (Z k) (Z 0) S.seqM S.seqM := by
    intro k
    have e : Z k = Z 0 ∘ sh (k * l) := by
      ext ω; simp only [Z, Function.comp, win_sh]; congr 2; ring
    refine ⟨(hZm k).aemeasurable, (hZm 0).aemeasurable, ?_⟩
    rw [e, ← Measure.map_map (hZm 0) (measurable_sh _), S.seqM_sh]
  have hint : Integrable (Z 0) S.seqM := by
    refine Integrable.mono' (integrable_const (fmax f)) (hZm 0).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_le_fmax f _
  have hmean : ∫ ω, Z 0 ω ∂S.seqM = ∑ v, iidP S.p l v * f v := by
    simp only [Z, zero_mul, add_zero]; exact S.integral_win l r f
  filter_upwards [strong_law_ae Z hint hind hid] with ω hω
  rw [hmean] at hω
  refine hω.congr fun K => ?_
  simp only [Z, smul_eq_mul]
  ring

/-- Deterministic part of the moving-window argument. -/
lemma move_lim {l : ℕ} (Sq : ℕ → ℕ → ℝ) (E c B : ℝ)
    (hS : ∀ r < l, Tendsto (fun N : ℕ => (Sq r N - N * E) / N) atTop (𝓝 0))
    (ρ q K : ℕ → ℕ) (hρ : ∀ n, ρ n < l) (hq : ∀ n, 0 < n → (q n : ℝ) ≤ B * n)
    (hK : Tendsto (fun n : ℕ => (K n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (Sq (ρ n) (q n + K n) - Sq (ρ n) (q n)) / n) atTop (𝓝 (c * E)) := by
  -- write `Sq r N = N E + e r N` with `e r N = o(N)` uniformly in `r`
  set e : ℕ → ℕ → ℝ := fun r N => Sq r N - N * E
  have hB : 0 ≤ B ∨ True := Or.inr trivial
  have key : ∀ ε > 0, ∃ C, ∀ r < l, ∀ N : ℕ, |e r N| ≤ ε * N + C := by
    intro ε hε
    have : ∀ r < l, ∃ N0 : ℕ, ∀ N ≥ N0, |e r N| ≤ ε * N := by
      intro r hr
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp (hS r hr)) ε hε
      refine ⟨N0 + 1, fun N hN => ?_⟩
      have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have := hN0 N (by omega)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos] at this
      exact this.le
    choose! N0 hN0 using this
    set M := Finset.sup (Finset.range l) N0
    set C := ∑ r ∈ Finset.range l, ∑ N ∈ Finset.range M, |e r N|
    refine ⟨C, fun r hr N => ?_⟩
    rcases lt_or_ge N M with hNM | hNM
    · have h1 : |e r N| ≤ ∑ N ∈ Finset.range M, |e r N| :=
        Finset.single_le_sum (f := fun N => |e r N|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr hNM)
      have h2 : ∑ N ∈ Finset.range M, |e r N| ≤ C :=
        Finset.single_le_sum (f := fun r => ∑ N ∈ Finset.range M, |e r N|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr)
      have : 0 ≤ ε * N := by positivity
      linarith
    · have hle : N0 r ≤ M := Finset.le_sup (f := N0) (Finset.mem_range.mpr hr)
      have := hN0 r hr N (by omega)
      have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  have hdecomp : ∀ n, (Sq (ρ n) (q n + K n) - Sq (ρ n) (q n)) / n =
      (K n : ℝ) / n * E + (e (ρ n) (q n + K n) - e (ρ n) (q n)) / n := by
    intro n
    simp only [e]; push_cast; ring
  simp_rw [hdecomp]
  rw [show c * E = c * E + 0 by ring]
  refine (hK.mul_const E).add ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hKb : ∀ᶠ n : ℕ in atTop, (K n : ℝ) / n ≤ c + 1 :=
    hK.eventually (ge_mem_nhds (by linarith))
  set A : ℝ := 2 * |B| + |c| + 2
  have hA : 0 < A := by positivity
  obtain ⟨C, hC⟩ := key (ε / (2 * A)) (by positivity)
  have hCn : ∀ᶠ n : ℕ in atTop, 2 * |C| / n < ε / 2 := by
    have : Tendsto (fun n : ℕ => 2 * |C| / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hKb.and (hCn.and (eventually_gt_atTop 0)))
  refine ⟨N1, fun n hn => ?_⟩
  obtain ⟨hK1, hC1, hn0⟩ := hN1 n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have h1 := hC (ρ n) (hρ n) (q n + K n)
  have h2 := hC (ρ n) (hρ n) (q n)
  have h3 := hq n hn0
  have hK' : (K n : ℝ) ≤ (c + 1) * n := by rw [div_le_iff₀ hnpos] at hK1; exact hK1
  have hC' : 2 * |C| < ε / 2 * n := by rw [div_lt_iff₀ hnpos] at hC1; exact hC1
  push_cast at h1
  calc |e (ρ n) (q n + K n) - e (ρ n) (q n)| ≤ |e (ρ n) (q n + K n)| + |e (ρ n) (q n)| :=
        abs_sub _ _
    _ ≤ ε / (2 * A) * (q n + K n) + C + (ε / (2 * A) * q n + C) := add_le_add h1 h2
    _ ≤ ε / (2 * A) * (2 * (|B| * n) + (|c| + 1) * n) + 2 * |C| := by
        have hBn : (q n : ℝ) ≤ |B| * n := h3.trans (mul_le_mul_of_nonneg_right (le_abs_self B)
          hnpos.le)
        have hcn : (K n : ℝ) ≤ (|c| + 1) * n :=
          hK'.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hnpos.le)
        have hε' : 0 ≤ ε / (2 * A) := by positivity
        have := mul_le_mul_of_nonneg_left (show 2 * (q n : ℝ) + K n ≤
          2 * (|B| * n) + (|c| + 1) * n by linarith) hε'
        nlinarith [le_abs_self C]
    _ < ε / 2 * n + ε / 2 * n := by
        have : ε / (2 * A) * (2 * (|B| * n) + (|c| + 1) * n) ≤ ε / 2 * n := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : 2 * (|B| * (n:ℝ)) + (|c| + 1) * n ≤ A * n := by simp only [A]; nlinarith
          nlinarith
        linarith
    _ = ε * n := by ring

/-- Strong law for windows whose start and number grow linearly. -/
theorem slln_move (l : ℕ) (hl : 0 < l) (f : (Fin l → ι) → ℝ) {j K : ℕ → ℕ} {b c : ℝ}
    (hj : ∀ n, 0 < n → (j n : ℝ) ≤ b * n) (hK : Tendsto (fun n : ℕ => (K n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᵐ ω ∂S.seqM, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (K n), f (win l (j n + k * l) ω)) / n)
      atTop (𝓝 (c * ∑ v, iidP S.p l v * f v)) := by
  set E := ∑ v, iidP S.p l v * f v
  have hall : ∀ᵐ ω ∂S.seqM, ∀ r < l, Tendsto
      (fun K : ℕ => (∑ k ∈ Finset.range K, f (win l (r + k * l) ω)) / K) atTop (𝓝 E) := by
    have := (ae_all_iff (ι := Fin l)).mpr fun r => S.slln_class l r hl f
    filter_upwards [this] with ω hω r hr using hω ⟨r, hr⟩
  filter_upwards [hall] with ω hω
  set Sq : ℕ → ℕ → ℝ := fun r N => ∑ k ∈ Finset.range N, f (win l (r + k * l) ω)
  have hS : ∀ r < l, Tendsto (fun N : ℕ => (Sq r N - N * E) / N) atTop (𝓝 0) := by
    intro r hr
    have h := (hω r hr).sub_const E
    rw [sub_self] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [Sq]; field_simp
  have hsplit : ∀ n, ∑ k ∈ Finset.range (K n), f (win l (j n + k * l) ω) =
      Sq (j n % l) (j n / l + K n) - Sq (j n % l) (j n / l) := by
    intro n
    simp only [Sq, Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    have := Nat.mod_add_div (j n) l
    rw [add_mul, ← add_assoc, mul_comm (j n / l) l]
    omega
  simp_rw [hsplit]
  refine move_lim Sq E c (b / l) hS (fun n => j n % l) (fun n => j n / l) K
    (fun n => Nat.mod_lt _ hl) (fun n hn => ?_) hK
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have : ((j n / l : ℕ) : ℝ) ≤ (j n : ℝ) / l := Nat.cast_div_le
  calc ((j n / l : ℕ) : ℝ) ≤ (j n : ℝ) / l := this
    _ ≤ b * n / l := div_le_div_of_nonneg_right (hj n hn) hl'.le
    _ = b / l * n := by ring

/-- Strong law for sliding windows. -/
theorem slln_slide (L : ℕ) (hL : 0 < L) (f : (Fin L → ι) → ℝ) {j m : ℕ → ℕ} {b c : ℝ}
    (hj : ∀ n, 0 < n → (j n : ℝ) ≤ b * n) (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᵐ ω ∂S.seqM, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (m n), f (win L (j n + i) ω)) / n)
      atTop (𝓝 (c * ∑ v, iidP S.p L v * f v)) := by
  set E := ∑ v, iidP S.p L v * f v
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hq : Tendsto (fun n : ℕ => ((m n / L : ℕ) : ℝ) / n) atTop (𝓝 (c / L)) := by
    have h1 : Tendsto (fun n : ℕ => (m n : ℝ) / L / n) atTop (𝓝 (c / L)) := by
      have := hm.div_const (L:ℝ)
      refine this.congr fun n => ?_
      ring
    have h2 : Tendsto (fun n : ℕ => ((m n : ℝ) / L - ((m n / L : ℕ) : ℝ)) / n) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => ?_) (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat 1)
      · exact div_nonneg (sub_nonneg.mpr Nat.cast_div_le) (Nat.cast_nonneg _)
      · gcongr
        have := Nat.lt_div_mul_add (a := m n) hL
        have e1 : (m n : ℝ) < (m n / L : ℕ) * L + L := by exact_mod_cast this
        rw [sub_le_iff_le_add, div_le_iff₀ hL']
        nlinarith
    have := h1.sub h2
    simp only [sub_sub_cancel, sub_zero] at this
    refine this.congr fun n => ?_
    ring
  have hclass : ∀ t < L, ∀ᵐ ω ∂S.seqM, Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range (m n / L), f (win L (j n + t + k * L) ω)) / n)
      atTop (𝓝 (c / L * E)) := fun t _ =>
    S.slln_move L hL f (j := fun n => j n + t) (b := b + t)
      (fun n hn => by
        push_cast
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [hj n hn, (Nat.cast_nonneg t : (0:ℝ) ≤ t)]) hq
  have hall : ∀ᵐ ω ∂S.seqM, ∀ t < L, Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range (m n / L), f (win L (j n + t + k * L) ω)) / n)
      atTop (𝓝 (c / L * E)) := by
    have := (ae_all_iff (ι := Fin L)).mpr fun t => hclass t t.2
    filter_upwards [this] with ω hω t ht using hω ⟨t, ht⟩
  filter_upwards [hall] with ω hω
  -- regroup the sliding sum
  have hsum : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range L,
      (∑ k ∈ Finset.range (m n / L), f (win L (j n + t + k * L) ω)) / n) atTop
      (𝓝 (∑ t ∈ Finset.range L, c / L * E)) :=
    tendsto_finsetSum _ fun t ht => hω t (Finset.mem_range.mp ht)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (L:ℝ) * (c / L * E) = c * E by field_simp] at hsum
  have hregroup : ∀ n, ∑ i ∈ Finset.range (m n / L * L), f (win L (j n + i) ω) =
      ∑ t ∈ Finset.range L, ∑ k ∈ Finset.range (m n / L), f (win L (j n + t + k * L) ω) := by
    intro n
    generalize m n / L = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * L = q * L + L by ring, Finset.sum_range_add, ih,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_range_succ]
      congr 2
      ring_nf
  have hrest : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (m n), f (win L (j n + i) ω) -
      ∑ i ∈ Finset.range (m n / L * L), f (win L (j n + i) ω)) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (L * fmax f))
    set Q := m n / L * L with hQ
    have hle : Q ≤ m n := Nat.div_mul_le_self _ _
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hdL : d < L := by have := Nat.lt_div_mul_add (a := m n) hL; omega
    rw [hd, Finset.sum_range_add, add_sub_cancel_left, norm_div, Real.norm_natCast]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hn : (0:ℝ) < n := by exact_mod_cast h
      gcongr
      calc ‖∑ x ∈ Finset.range d, f (win L (j n + (Q + x)) ω)‖
          ≤ ∑ x ∈ Finset.range d, ‖f (win L (j n + (Q + x)) ω)‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ Finset.range d, fmax f := Finset.sum_le_sum fun x _ => by
            rw [Real.norm_eq_abs]; exact abs_le_fmax f _
        _ = d * fmax f := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ L * fmax f := by
            have : 0 ≤ fmax f := (abs_nonneg _).trans (abs_le_fmax f (Classical.arbitrary _))
            gcongr
  have := hsum.add hrest
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [← Finset.sum_div, ← hregroup, ← add_div]
  ring_nf

end AffSys
end
end Okamoto.Info
