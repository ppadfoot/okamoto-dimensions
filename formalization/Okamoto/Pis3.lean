import Okamoto.Pis2
/-!
# Theorem 11, strict drop: inverse branches and ball recursions

`cnt n y` counts the admissible inverse paths of length `n` from `y`.  It is at most the number
of words of length `n` whose image contains `y`, and it grows along reachable points.  When
`p_i = |l_i| / Z`, the stationarity of `ν` gives, for balls of radius below a separation scale,
`ν(B(y,r)) ≤ M r Z^{-n} cnt n y`, and a bounded density ratio at `x` bounds the number of words
whose image contains `x` by `C (n e_max + 1) Z^n`.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set NumberField
open scoped ENNReal Classical

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- `y` lies in the image of the letter `i`. -/
def adm (i : ι) (y : ℝ) : Prop := ∃ t ∈ Icc (0:ℝ) 1, S.u i + S.l i * t = y

/-- The inverse branch. -/
def inv (i : ι) (y : ℝ) : ℝ := (y - S.u i) / S.l i

lemma inv_spec {i : ι} {y : ℝ} (h : S.adm i y) :
    S.inv i y ∈ Icc (0:ℝ) 1 ∧ S.u i + S.l i * S.inv i y = y := by
  obtain ⟨t, ht, rfl⟩ := h
  have hl := S.l_ne i
  have : S.inv i (S.u i + S.l i * t) = t := by unfold inv; field_simp; ring
  rw [this]; exact ⟨ht, rfl⟩

lemma wm_nil (t : ℝ) : S.wm [] t = t := by simp [wm, trn, slp]

lemma wm_mem (w : List ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : S.wm w t ∈ Icc (0:ℝ) 1 := by
  induction w with
  | nil => rwa [wm_nil]
  | cons i w ih => rw [wm_cons]; exact S.maps i _ ih

/-- Admissible inverse paths of length `n`. -/
def cnt : ℕ → ℝ → ℕ
  | 0, _ => 1
  | n + 1, y => ∑ i, if S.adm i y then cnt n (S.inv i y) else 0

lemma cnt_succ (n : ℕ) (y : ℝ) :
    S.cnt (n+1) y = ∑ i, if S.adm i y then S.cnt n (S.inv i y) else 0 := by
  simp only [cnt]

/-- Words of length `n` whose image contains `y`. -/
def G (n : ℕ) (y : ℝ) : Finset (Fin n → ι) :=
  Finset.univ.filter fun v => ∃ t ∈ Icc (0:ℝ) 1, S.wm (List.ofFn v) t = y

lemma cnt_le_G (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : S.cnt n y ≤ (S.G n y).card := by
  classical
  induction n generalizing y with
  | zero =>
    simp only [cnt]
    refine Finset.card_pos.mpr ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, ?_⟩⟩
    simp [wm_nil]
  | succ n ih =>
    rw [cnt_succ]
    set T := (Finset.univ.filter fun i => S.adm i y).sigma fun i => S.G n (S.inv i y)
    have h1 : (∑ i, if S.adm i y then S.cnt n (S.inv i y) else 0) ≤ T.card := by
      rw [Finset.card_sigma, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact ih (S.inv_spec h).1
      · exact le_rfl
    refine h1.trans (Finset.card_le_card_of_injOn (fun q => (Fin.cons q.1 q.2 : Fin (n+1) → ι)) ?_ ?_)
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      have hadm := (Finset.mem_filter.mp hq1).2
      obtain ⟨t, ht, hte⟩ := (Finset.mem_filter.mp hq2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, ?_⟩
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
      rw [wm_cons, ← (S.inv_spec hadm).2, hte]
    · intro q _ q' _ h
      have h1 := congrFun h 0
      simp only [Fin.cons_zero] at h1
      obtain ⟨i, v⟩ := q
      obtain ⟨i', v'⟩ := q'
      simp only at h1
      subst h1
      have h2 : v = v' := funext fun k => by simpa using congrFun h k.succ
      subst h2; rfl

/-- Counts grow along reachable points. -/
lemma cnt_le_reach (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (w : List ι) :
    S.cnt n y ≤ S.cnt (n + w.length) (S.wm w y) := by
  classical
  induction w with
  | nil => simp [wm_nil]
  | cons i w ih =>
    have hx' := S.wm_mem w hy
    have hadm : S.adm i (S.wm (i :: w) y) := ⟨S.wm w y, hx', (S.wm_cons i w y).symm⟩
    have hinv : S.inv i (S.wm (i :: w) y) = S.wm w y := by
      rw [wm_cons]; unfold inv; have := S.l_ne i; field_simp; ring
    rw [List.length_cons, show n + (w.length + 1) = (n + w.length) + 1 by omega, cnt_succ]
    refine ih.trans ?_
    calc S.cnt (n + w.length) (S.wm w y)
        = if S.adm i (S.wm (i :: w) y) then S.cnt (n + w.length) (S.inv i (S.wm (i :: w) y))
            else 0 := by rw [if_pos hadm, hinv]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if S.adm j (S.wm (i :: w) y) then
            S.cnt (n + w.length) (S.inv j (S.wm (i :: w) y)) else 0)
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

/-! ### One step of stationarity on balls -/

lemma wm_single (i : ι) (t : ℝ) : S.wm [i] t = S.u i + S.l i * t := by
  rw [wm_cons, wm_nil]

/-- **One-step stationarity.** -/
theorem nu_one {E : Set ℝ} (hE : MeasurableSet E) :
    S.nu E = ∑ i, ENNReal.ofReal (S.p i) * S.nu (S.wm [i] ⁻¹' E) := by
  rw [S.nu_words 1 hE]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun v => ?_
  have hv : List.ofFn v = [v 0] := by simp
  simp only [hv, Equiv.funUnique_apply, wp, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rfl

lemma preimage_ball {i : ι} {y : ℝ} (h : S.adm i y) (r : ℝ) :
    S.wm [i] ⁻¹' Metric.closedBall y r = Metric.closedBall (S.inv i y) (r / |S.l i|) := by
  obtain ⟨-, hinv⟩ := S.inv_spec h
  have hl := abs_pos.mpr (S.l_ne i)
  ext t
  simp only [mem_preimage, Metric.mem_closedBall, Real.dist_eq, wm_single]
  rw [le_div_iff₀ hl, ← abs_mul, sub_mul]
  conv_lhs => rw [← hinv]
  rw [show S.u i + S.l i * t - (S.u i + S.l i * S.inv i y) = S.l i * (t - S.inv i y) by ring,
    abs_mul, mul_comm, ← abs_mul, sub_mul]

lemma nu_preimage_zero {i : ι} {E : Set ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, S.wm [i] t ∉ E) :
    S.nu (S.wm [i] ⁻¹' E) = 0 :=
  measure_mono_null (fun t ht hmem => h t hmem ht) S.nu_compl_Icc

/-- The smallest slope. -/
def lmin' : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => |S.l i|

lemma lmin_le (i : ι) : S.lmin' ≤ |S.l i| :=
  Finset.inf'_le (fun i => |S.l i|) (Finset.mem_univ i)

lemma lmin_pos : 0 < S.lmin' := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => |S.l i|
  unfold lmin'; rw [hi]; exact abs_pos.mpr (S.l_ne i)

namespace PData

variable {S} {K : Type*} [Field K] [NumberField K] (D : PData S K)

/-- `Z = ι₀ ζ`. -/
def Z : ℝ := D.ι0 D.ζ

lemma Z_pos : 0 < D.Z := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h := D.hp i
  have hl := abs_pos.mpr (S.l_ne i)
  have hp := S.p_pos i
  by_contra hz; push Not at hz
  have : S.p i * D.ι0 D.ζ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hz
  unfold Z at hz; linarith

lemma p_eq (i : ι) : S.p i = |S.l i| / D.Z := by
  rw [eq_div_iff D.Z_pos.ne']; exact D.hp i

lemma wp_eq (w : List ι) : S.wp w = |S.slp w| / D.Z ^ w.length := by
  induction w with
  | nil => simp [wp, slp]
  | cons i w ih =>
    rw [wp_cons, ih, D.p_eq, slp, abs_mul, List.length_cons, pow_succ]
    field_simp

/-- The largest cost of a letter. -/
def emax : ℕ := Finset.univ.sup' Finset.univ_nonempty D.e

lemma e_le_emax (i : ι) : D.e i ≤ D.emax := Finset.le_sup' D.e (Finset.mem_univ i)

lemma cst_le (w : List ι) : D.cst w ≤ w.length * D.emax := by
  induction w with
  | nil => simp [cst, cost]
  | cons i w ih =>
    simp only [cst, cost_cons, List.length_cons] at ih ⊢
    have := D.e_le_emax i; nlinarith

lemma b_pos : 0 < D.ι0 D.β := by linarith [D.one_lt]

/-- **Bounded density bounds the number of words through a point.** -/
theorem G_card_le {x C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ r, 0 < r → S.nu (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r)) (n : ℕ) :
    ((S.G n x).card : ℝ) ≤ C * (n * D.emax + 1) * D.Z ^ n := by
  set b := D.ι0 D.β
  have hb := D.b_pos
  have hZ := D.Z_pos
  have hsplit : (S.G n x).card = ∑ l ∈ Finset.range (n * D.emax + 1),
      ((S.G n x).filter fun v => D.cst (List.ofFn v) = l).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v => D.cst (List.ofFn v))]
    intro v _
    have := D.cst_le (List.ofFn v)
    rw [List.length_ofFn] at this
    exact Finset.mem_range.mpr (by show D.cst (List.ofFn v) < n * D.emax + 1; omega)
  have hl : ∀ l, (((S.G n x).filter fun v => D.cst (List.ofFn v) = l).card : ℝ) ≤ C * D.Z ^ n := by
    intro l
    set F := (S.G n x).filter fun v => D.cst (List.ofFn v) = l
    have hρ : 0 < b⁻¹ ^ l := pow_pos (inv_pos.mpr hb) l
    have hwp : ∀ v ∈ F, S.wp (List.ofFn v) = b⁻¹ ^ l / D.Z ^ n := by
      intro v hv
      rw [D.wp_eq, D.abs_slp, (Finset.mem_filter.mp hv).2, List.length_ofFn]
    have hone : ∀ v ∈ F, 1 ≤ S.nu (S.wm (List.ofFn v) ⁻¹' Metric.closedBall x (b⁻¹ ^ l)) := by
      intro v hv
      obtain ⟨t0, ht0, hx⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hcost := (Finset.mem_filter.mp hv).2
      rw [← S.nu_Icc]
      refine measure_mono fun t ht => ?_
      simp only [mem_preimage, Metric.mem_closedBall, Real.dist_eq]
      rw [← hx, wm, wm, show S.trn (List.ofFn v) + S.slp (List.ofFn v) * t -
        (S.trn (List.ofFn v) + S.slp (List.ofFn v) * t0) = S.slp (List.ofFn v) * (t - t0) by ring,
        abs_mul, D.abs_slp, hcost]
      have : |t - t0| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht0.1, ht0.2]
      calc b⁻¹ ^ l * |t - t0| ≤ b⁻¹ ^ l * 1 := mul_le_mul_of_nonneg_left this hρ.le
        _ = _ := mul_one _
    have key : (F.card : ℝ≥0∞) * ENNReal.ofReal (b⁻¹ ^ l / D.Z ^ n) ≤
        ENNReal.ofReal (C * b⁻¹ ^ l) := by
      refine le_trans ?_ (hbd _ hρ)
      rw [S.nu_words n measurableSet_closedBall]
      calc (F.card : ℝ≥0∞) * ENNReal.ofReal (b⁻¹ ^ l / D.Z ^ n)
          = ∑ v ∈ F, ENNReal.ofReal (S.wp (List.ofFn v)) * 1 := by
            rw [Finset.sum_congr rfl fun v hv => by rw [hwp v hv, mul_one], Finset.sum_const,
              nsmul_eq_mul]
        _ ≤ ∑ v ∈ F, ENNReal.ofReal (S.wp (List.ofFn v)) *
              S.nu (S.wm (List.ofFn v) ⁻¹' Metric.closedBall x (b⁻¹ ^ l)) :=
            Finset.sum_le_sum fun v hv => by gcongr; exact hone v hv
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => zero_le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hZ n)] at key
    have := le_of_mul_le_mul_right (a := b⁻¹ ^ l) (by linarith [key]) hρ
    nlinarith
  rw [hsplit]; push_cast
  calc ∑ l ∈ Finset.range (n * D.emax + 1),
        (((S.G n x).filter fun v => D.cst (List.ofFn v) = l).card : ℝ)
      ≤ ∑ _l ∈ Finset.range (n * D.emax + 1), C * D.Z ^ n := Finset.sum_le_sum fun l _ => hl l
    _ = C * (n * D.emax + 1) * D.Z ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **Iterated ball recursion.** -/
theorem ball_rec {R : Finset ℝ} (hR : ∀ y ∈ R, ∀ i, S.adm i y → S.inv i y ∈ R) {δ M : ℝ}
    (hsep : ∀ y ∈ R, ∀ i, ¬ S.adm i y → ∀ t ∈ Icc (0:ℝ) 1, δ < |S.u i + S.l i * t - y|)
    (hM0 : 0 ≤ M) (hM : ∀ y ∈ R, ∀ r, 0 < r → S.nu (Metric.closedBall y r) ≤ ENNReal.ofReal (M * r))
    (n : ℕ) : ∀ y ∈ R, ∀ r, 0 < r → r < δ * S.lmin' ^ n →
      S.nu (Metric.closedBall y r) ≤ ENNReal.ofReal (M * r * (S.cnt n y / D.Z ^ n)) := by
  have hZ := D.Z_pos
  have hrm := S.lmin_pos
  induction n with
  | zero =>
    intro y hy r hr _
    simp only [cnt, Nat.cast_one, pow_zero, div_one, mul_one]
    exact hM y hy r hr
  | succ n ih =>
    intro y hy r hr hrδ
    have hδ : 0 < δ := by
      by_contra h; push Not at h
      have : δ * S.lmin' ^ (n+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    rw [S.nu_one measurableSet_closedBall, cnt_succ]
    have hterm : ∀ i, ENNReal.ofReal (S.p i) * S.nu (S.wm [i] ⁻¹' Metric.closedBall y r) ≤
        ENNReal.ofReal (M * r / D.Z ^ (n+1) *
          ((if S.adm i y then S.cnt n (S.inv i y) else 0 : ℕ) : ℝ)) := by
      intro i
      by_cases h : S.adm i y
      · rw [S.preimage_ball h, if_pos h]
        have hl := abs_pos.mpr (S.l_ne i)
        have hr' : r / |S.l i| < δ * S.lmin' ^ n := by
          rw [div_lt_iff₀ hl]
          calc r < δ * S.lmin' ^ (n+1) := hrδ
            _ = δ * S.lmin' ^ n * S.lmin' := by ring
            _ ≤ δ * S.lmin' ^ n * |S.l i| :=
                mul_le_mul_of_nonneg_left (S.lmin_le i) (by positivity)
        have hih := ih _ (hR y hy i h) _ (by positivity) hr'
        refine (mul_le_mul' le_rfl hih).trans ?_
        rw [← ENNReal.ofReal_mul (S.p_nonneg i)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [D.p_eq i, pow_succ]
        field_simp
      · rw [if_neg h, S.nu_preimage_zero fun t ht hmem => ?_, mul_zero]
        · exact zero_le
        · have := hsep y hy i h t ht
          rw [Metric.mem_closedBall, Real.dist_eq, wm_single] at hmem
          have hr1 : r ≤ δ := by
            have : S.lmin' ^ (n+1) ≤ 1 := by
              refine pow_le_one₀ hrm.le ?_
              obtain ⟨j⟩ := (inferInstance : Nonempty ι)
              exact (S.lmin_le j).trans (S.l_lt j).le
            nlinarith
          linarith
    calc ∑ i, ENNReal.ofReal (S.p i) * S.nu (S.wm [i] ⁻¹' Metric.closedBall y r)
        ≤ ∑ i, ENNReal.ofReal (M * r / D.Z ^ (n+1) *
            ((if S.adm i y then S.cnt n (S.inv i y) else 0 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ENNReal.ofReal (M * r * ((∑ i, if S.adm i y then S.cnt n (S.inv i y) else 0 : ℕ) /
            D.Z ^ (n+1))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          congr 1
          rw [← Finset.mul_sum]; push_cast; ring

end PData

end AffSys
end
end Okamoto.Info
