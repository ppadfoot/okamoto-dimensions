import Okamoto.Carpet12
/-!
# Theorem 2, upper bound: a good atom

Along the address of an atom `z` of `μ`, with type `τ`, row `j`, `N = N_j` and slow
coordinate `π` at length `n`, consider
* (fine) `μ(π⁻¹B(πz, r)) ≤ N n^A r^s`,
* (coarse) `N^θ / Z ≤ n^A μ(π⁻¹B(πz, 2R))`,
* (axis) `X − Y > 2β`.
The atoms violating one of them at length `n` have mass at most
`(n+1)^d ((5C+1) n^{-A} + 2C e^{2β} e^{-2γαn})` when `P_n ≤ s − 2γ`; these bounds are summable,
so for large `n₀` some atom satisfies all three on `[n₀, n₁]`, uniformly in `n₁`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

lemma fmass_union_le {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) (E F : Set Plane) :
    fmass μ (E ∪ F) ≤ fmass μ E + fmass μ F := by
  have := fmass_le_sum hμ (E := E ∪ F) ({0, 1} : Finset ℕ) (fun k => if k = 0 then E else F)
    (fun x _ hx => by
      rcases hx with hx | hx
      · exact ⟨0, by simp, by simpa using hx⟩
      · exact ⟨1, by simp, by simpa using hx⟩)
  simpa using this

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)

/-! ### The three conditions along an address -/

/-- Fine condition at length `n`. -/
def fineOK (μ : Plane →₀ ℝ) (s : ℝ) (A : ℕ) (ω : ℕ → ι) (n : ℕ) : Prop :=
  fmass μ (strip (!S.fastX (S.tvec (cw ω n))) (crd (!S.fastX (S.tvec (cw ω n))) (S.cpt ω))
      (S.rs (S.tvec (cw ω n)))) ≤
    (S.colsT (S.tvec (cw ω n)) n (S.jcell (cw ω n))).card * (n:ℝ) ^ A *
      S.rs (S.tvec (cw ω n)) ^ s

/-- Coarse condition at length `n`. -/
def coarseOK (μ : Plane →₀ ℝ) (A : ℕ) (ω : ℕ → ι) (n : ℕ) : Prop :=
  ((S.colsT (S.tvec (cw ω n)) n (S.jcell (cw ω n))).card : ℝ) ^
      (S.Ye (S.tvec (cw ω n)) / S.Xe (S.tvec (cw ω n))) / S.Zt (S.tvec (cw ω n)) n ≤
    (n:ℝ) ^ A * fmass μ (strip (!S.fastX (S.tvec (cw ω n)))
      (crd (!S.fastX (S.tvec (cw ω n))) (S.cpt ω)) (2 * S.Rs (S.tvec (cw ω n))))

/-- Axis condition at length `n`. -/
def axisOK (ω : ℕ → ι) (n : ℕ) : Prop :=
  2 * S.bet < S.Xe (S.tvec (cw ω n)) - S.Ye (S.tvec (cw ω n))

/-! ### Counting cells -/

lemma fmin_le_one (w : List ι) : S.fmin w ≤ 1 := by
  have h := S.rect_wmap_sub w (lo_mem (S.wmap w))
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := h
  unfold fmin; split_ifs
  · exact h1
  · exact h2

lemma cols_le {n : ℕ} (hn : 1 ≤ n) {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) (j : ℕ) :
    ((S.colsT τ n j).card : ℝ) ≤ 2 * exp (S.Xe τ) := by
  have hr := S.rs_pos hτ
  have hr1 := S.rs_le_one hn hτ
  have hsub : S.colsT τ n j ⊆ Finset.range (⌊1 / S.rs τ⌋₊ + 1) := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    have hwt := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
    show S.fmin w / S.rs (S.tvec w) ≤ 1 / S.rs τ
    rw [hwt]
    exact div_le_div_of_nonneg_right (S.fmin_le_one w) hr.le
  have h1 : ((S.colsT τ n j).card : ℝ) ≤ ⌊1 / S.rs τ⌋₊ + 1 := by
    have := Finset.card_le_card hsub; rw [Finset.card_range] at this; exact_mod_cast this
  have h2 := Nat.floor_le (div_nonneg zero_le_one hr.le)
  have h3 : exp (S.Xe τ) = 1 / S.rs τ := by rw [Xe, exp_neg, exp_log hr, one_div]
  have h4 : 1 ≤ 1 / S.rs τ := by rw [le_div_iff₀ hr]; linarith
  rw [h3]; linarith

lemma sum_cols_le {n : ℕ} (hn : 1 ≤ n) {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) :
    ∑ j ∈ S.rowsT τ n, ((S.colsT τ n j).card : ℝ) ≤
      2 * exp (S.Xe τ - S.Ye τ) * S.Zt τ n := by
  obtain ⟨hθ0, hθ1⟩ := S.theta_mem hn hτ
  set θ := S.Ye τ / S.Xe τ
  have hX := S.Xe_pos hn hτ
  have hbound : ∀ j, ((S.colsT τ n j).card : ℝ) ≤
      2 * exp (S.Xe τ - S.Ye τ) * ((S.colsT τ n j).card : ℝ) ^ θ := by
    intro j
    set m := ((S.colsT τ n j).card : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    rcases hm0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_rpow hθ0.ne']; simp
    have hc := S.cols_le hn hτ j
    have e1 : m = m ^ θ * m ^ (1 - θ) := by
      rw [← rpow_add hpos]; simp
    have e2 : m ^ (1 - θ) ≤ (2 * exp (S.Xe τ)) ^ (1 - θ) :=
      rpow_le_rpow hm0 hc (by linarith)
    have e3 : (2 * exp (S.Xe τ)) ^ (1 - θ) ≤ 2 * exp (S.Xe τ - S.Ye τ) := by
      rw [mul_rpow (by norm_num) (exp_pos _).le, ← exp_mul]
      have : S.Xe τ * (1 - θ) = S.Xe τ - S.Ye τ := by
        simp only [θ]; field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      calc (2:ℝ) ^ (1 - θ) ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := rpow_one 2
    calc m = m ^ θ * m ^ (1 - θ) := e1
      _ ≤ m ^ θ * (2 * exp (S.Xe τ - S.Ye τ)) :=
          mul_le_mul_of_nonneg_left (e2.trans e3) (rpow_nonneg hm0 _)
      _ = _ := by ring
  calc ∑ j ∈ S.rowsT τ n, ((S.colsT τ n j).card : ℝ)
      ≤ ∑ j ∈ S.rowsT τ n, 2 * exp (S.Xe τ - S.Ye τ) * ((S.colsT τ n j).card : ℝ) ^ θ :=
        Finset.sum_le_sum fun j _ => hbound j
    _ = 2 * exp (S.Xe τ - S.Ye τ) * S.Zt τ n := by rw [← Finset.mul_sum]; rfl

/-! ### Bad masses -/

lemma rlo_le_rs {rlo : ℝ} {n : ℕ} (hrlo : rlo ≤ S.rmin ^ n) {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) :
    rlo ≤ S.rs τ := hrlo.trans (S.rs_ge hτ)


section bad

variable {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) (htot : fmass μ univ = 1) {C s rlo : ℝ}
  (hC : 0 ≤ C) (hball : ∀ z r, rlo ≤ r → r ≤ 1 → fmass μ (closedBall z r) ≤ C * r ^ s)
  (addr : Plane → ℕ → ι) (haddr : ∀ x ∈ μ.support, S.cpt (addr x) = x)
include hμ htot hC hball haddr

lemma bad_fine {n : ℕ} (hn : 1 ≤ n) (hrlo : rlo ≤ S.rmin ^ n) (A : ℕ) :
    fmass μ {x | ¬ S.fineOK μ s A (addr x) n} ≤ (S.tys n).card * (5 * C / (n:ℝ) ^ A) := by
  have hnA : (0:ℝ) < (n:ℝ) ^ A := pow_pos (by exact_mod_cast hn) A
  calc fmass μ {x | ¬ S.fineOK μ s A (addr x) n}
      ≤ ∑ q ∈ (S.tys n).sigma (fun τ => S.rowsT τ n),
          fmass μ {z | z ∈ S.Erow q.1 n q.2 ∧ (S.colsT q.1 n q.2).card * (n:ℝ) ^ A *
            S.rs q.1 ^ s < fmass μ (strip (!S.fastX q.1) (crd (!S.fastX q.1) z) (S.rs q.1))} := by
        refine fmass_le_sum hμ _ _ fun x hx hbad => ?_
        set ω := addr x
        have hx' : S.cpt ω = x := haddr x hx
        refine ⟨⟨S.tvec (cw ω n), S.jcell (cw ω n)⟩, Finset.mem_sigma.mpr
          ⟨(S.mem_tys).mpr ⟨_, cw_length ω n, rfl⟩, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨mem_iwords.mpr (cw_length ω n), rfl⟩)⟩, ?_, ?_⟩
        · rw [← hx']; exact S.mem_Erow_cw ω n
        · have := not_le.mp hbad
          unfold fineOK at this; rw [hx'] at this; exact this
    _ ≤ ∑ q ∈ (S.tys n).sigma (fun τ => S.rowsT τ n), C / (n:ℝ) ^ A *
          fmass μ {p | crd (!S.fastX q.1) p ∈
            Icc (((q.2:ℝ) - 1) * S.Rs q.1) (((q.2:ℝ) + 3) * S.Rs q.1)} := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hτ, hj⟩ := Finset.mem_sigma.mp hq
        exact S.fine_markov hμ hball hn hτ hj hnA (S.rlo_le_rs hrlo hτ)
    _ = ∑ τ ∈ S.tys n, C / (n:ℝ) ^ A * ∑ j ∈ S.rowsT τ n, fmass μ {p | crd (!S.fastX τ) p ∈
            Icc (((j:ℝ) - 1) * S.Rs τ) (((j:ℝ) + 3) * S.Rs τ)} := by
        rw [Finset.sum_sigma]; simp only [Finset.mul_sum]
    _ ≤ ∑ _τ ∈ S.tys n, C / (n:ℝ) ^ A * 5 := by
        refine Finset.sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := rows_mult hμ (!S.fastX τ) ((S.rs_pos hτ).trans_le (S.rs_le_Rs τ)) (S.rowsT τ n)
        rwa [htot, mul_one] at this
    _ = (S.tys n).card * (5 * C / (n:ℝ) ^ A) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma bad_coarse {n : ℕ} (hn : 1 ≤ n) (A : ℕ) :
    fmass μ {x | ¬ S.coarseOK μ A (addr x) n} ≤ (S.tys n).card / (n:ℝ) ^ A := by
  classical
  have hnA : (0:ℝ) < (n:ℝ) ^ A := pow_pos (by exact_mod_cast hn) A
  set light : (ι × Bool → ℕ) → ℕ → Prop := fun τ j => ∃ z ∈ S.Erow τ n j,
    (n:ℝ) ^ A * fmass μ (strip (!S.fastX τ) (crd (!S.fastX τ) z) (2 * S.Rs τ)) <
      ((S.colsT τ n j).card : ℝ) ^ (S.Ye τ / S.Xe τ) / S.Zt τ n
  calc fmass μ {x | ¬ S.coarseOK μ A (addr x) n}
      ≤ ∑ q ∈ (S.tys n).sigma (fun τ => S.rowsT τ n),
          fmass μ (if light q.1 q.2 then S.Erow q.1 n q.2 else ∅) := by
        refine fmass_le_sum hμ _ _ fun x hx hbad => ?_
        set ω := addr x
        have hx' : S.cpt ω = x := haddr x hx
        have hmem : x ∈ S.Erow (S.tvec (cw ω n)) n (S.jcell (cw ω n)) := by
          rw [← hx']; exact S.mem_Erow_cw ω n
        refine ⟨⟨S.tvec (cw ω n), S.jcell (cw ω n)⟩, Finset.mem_sigma.mpr
          ⟨(S.mem_tys).mpr ⟨_, cw_length ω n, rfl⟩, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨mem_iwords.mpr (cw_length ω n), rfl⟩)⟩, ?_⟩
        have hl : light (S.tvec (cw ω n)) (S.jcell (cw ω n)) := by
          refine ⟨x, hmem, ?_⟩
          have := not_le.mp hbad
          unfold coarseOK at this; rw [hx'] at this; exact this
        simp only [if_pos hl]; exact hmem
    _ ≤ ∑ q ∈ (S.tys n).sigma (fun τ => S.rowsT τ n),
          ((S.colsT q.1 n q.2).card : ℝ) ^ (S.Ye q.1 / S.Xe q.1) / S.Zt q.1 n / (n:ℝ) ^ A := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hτ, hj⟩ := Finset.mem_sigma.mp hq
        by_cases hl : light q.1 q.2
        · rw [if_pos hl]
          obtain ⟨z, hz, hlt⟩ := hl
          refine (S.Erow_le_strip hμ hball hz).trans ?_
          rw [le_div_iff₀ hnA, mul_comm]; exact hlt.le
        · rw [if_neg hl, fmass_eq_zero (E := ∅) fun x _ hx => hx]
          have hZ := (S.one_le_Zt hn hτ)
          positivity
    _ = ∑ τ ∈ S.tys n, (∑ j ∈ S.rowsT τ n, ((S.colsT τ n j).card : ℝ) ^ (S.Ye τ / S.Xe τ)) /
          S.Zt τ n / (n:ℝ) ^ A := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_div, Finset.sum_div]
    _ = ∑ _τ ∈ S.tys n, 1 / (n:ℝ) ^ A := by
        refine Finset.sum_congr rfl fun τ hτ => ?_
        have hZ := (S.one_le_Zt hn hτ)
        change S.Zt τ n / S.Zt τ n / (n:ℝ) ^ A = _
        rw [div_self (by linarith)]
    _ = (S.tys n).card / (n:ℝ) ^ A := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma bad_axis {n : ℕ} (hn : 1 ≤ n) (hrlo : rlo ≤ S.rmin ^ n) {γ : ℝ} (hγ : 0 < γ)
    (hP : S.Pn n ≤ s - 2 * γ) :
    fmass μ {x | ¬ S.axisOK (addr x) n} ≤
      (S.tys n).card * (2 * C * exp (2 * S.bet) * exp (-(2 * γ * S.alp * n))) := by
  classical
  calc fmass μ {x | ¬ S.axisOK (addr x) n}
      ≤ ∑ τ ∈ S.tys n, fmass μ (if S.Xe τ - S.Ye τ ≤ 2 * S.bet then
          ⋃ j ∈ (S.rowsT τ n : Set ℕ), S.Erow τ n j else ∅) := by
        refine fmass_le_sum hμ _ _ fun x hx hbad => ?_
        set ω := addr x
        have hx' : S.cpt ω = x := haddr x hx
        refine ⟨S.tvec (cw ω n), (S.mem_tys).mpr ⟨_, cw_length ω n, rfl⟩, ?_⟩
        have hb : S.Xe (S.tvec (cw ω n)) - S.Ye (S.tvec (cw ω n)) ≤ 2 * S.bet := not_lt.mp hbad
        rw [if_pos hb]
        refine mem_iUnion₂.mpr ⟨S.jcell (cw ω n), Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨mem_iwords.mpr (cw_length ω n), rfl⟩), ?_⟩
        rw [← hx']; exact S.mem_Erow_cw ω n
    _ ≤ ∑ _τ ∈ S.tys n, 2 * C * exp (2 * S.bet) * exp (-(2 * γ * S.alp * n)) := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        split_ifs with hb
        · have hR : rlo ≤ S.Rs τ := (S.rlo_le_rs hrlo hτ).trans (S.rs_le_Rs τ)
          refine (S.type_mass hμ hball hτ hR).trans ?_
          have h1 := S.sum_cols_le hn hτ
          have hZ := S.one_le_Zt hn hτ
          have hY := S.Ye_pos hn hτ
          have hYn := S.Ye_ge hτ
          have hRs : S.Rs τ ^ s = exp (-(s * S.Ye τ)) := by
            rw [rpow_def_of_pos ((S.rs_pos hτ).trans_le (S.rs_le_Rs τ)), Ye]
            congr 1; ring
          have hZe : S.Zt τ n = exp (S.Pt τ n * S.Ye τ) := by
            rw [Pt, div_mul_cancel₀ _ hY.ne', exp_log (by linarith)]
          have hPt : S.Pt τ n ≤ s - 2 * γ := (S.Pt_le_Pn hτ).trans hP
          have hcols0 : 0 ≤ ∑ j ∈ S.rowsT τ n, ((S.colsT τ n j).card : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hRs0 : 0 ≤ S.Rs τ ^ s := by rw [hRs]; exact (exp_pos _).le
          have hCR : 0 ≤ C * S.Rs τ ^ s := mul_nonneg hC hRs0
          calc (∑ j ∈ S.rowsT τ n, ((S.colsT τ n j).card : ℝ)) * (C * S.Rs τ ^ s)
              ≤ 2 * exp (S.Xe τ - S.Ye τ) * S.Zt τ n * (C * S.Rs τ ^ s) :=
                mul_le_mul_of_nonneg_right h1 hCR
            _ ≤ 2 * exp (2 * S.bet) * S.Zt τ n * (C * S.Rs τ ^ s) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (by norm_num)) (by linarith)) hCR
            _ = 2 * C * exp (2 * S.bet) * exp ((S.Pt τ n - s) * S.Ye τ) := by
                rw [hRs, hZe, show (S.Pt τ n - s) * S.Ye τ = S.Pt τ n * S.Ye τ + -(s * S.Ye τ) by
                  ring, exp_add]
                ring
            _ ≤ 2 * C * exp (2 * S.bet) * exp (-(2 * γ * S.alp * n)) := by
                refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
                nlinarith
        · rw [fmass_eq_zero (E := ∅) fun x _ hx => hx]; positivity
    _ = (S.tys n).card * (2 * C * exp (2 * S.bet) * exp (-(2 * γ * S.alp * n))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end bad

/-- **A good atom.** -/
theorem exists_good {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) (htot : fmass μ univ = 1) {C s rlo : ℝ}
    (hC : 0 ≤ C) (hball : ∀ z r, rlo ≤ r → r ≤ 1 → fmass μ (closedBall z r) ≤ C * r ^ s)
    (hsupp : ∀ x ∈ μ.support, x ∈ S.K) {n0 n1 : ℕ} (hn0 : 1 ≤ n0) (hrlo : rlo ≤ S.rmin ^ n1)
    {γ : ℝ} (hγ : 0 < γ) (hP : ∀ n ∈ Finset.Icc n0 n1, S.Pn n ≤ s - 2 * γ) (A : ℕ)
    (hsmall : ∑ n ∈ Finset.Icc n0 n1, (S.tys n).card * (5 * C / (n:ℝ) ^ A + 1 / (n:ℝ) ^ A +
      2 * C * exp (2 * S.bet) * exp (-(2 * γ * S.alp * n))) < 1) :
    ∃ ω : ℕ → ι, μ (S.cpt ω) ≠ 0 ∧ ∀ n ∈ Finset.Icc n0 n1,
      S.fineOK μ s A ω n ∧ S.coarseOK μ A ω n ∧ S.axisOK ω n := by
  classical
  set addr : Plane → ℕ → ι := fun x =>
    if h : ∃ ω, S.cpt ω = x then h.choose else fun _ => Classical.arbitrary ι
  have haddr : ∀ x ∈ μ.support, S.cpt (addr x) = x := by
    intro x hx
    have h : ∃ ω, S.cpt ω = x := hsupp x hx
    simp only [addr, dif_pos h]; exact h.choose_spec
  by_contra hno
  push Not at hno
  have hbad : ∀ x ∈ μ.support, ∃ n ∈ Finset.Icc n0 n1,
      x ∈ {x | ¬ S.fineOK μ s A (addr x) n} ∪ {x | ¬ S.coarseOK μ A (addr x) n} ∪
        {x | ¬ S.axisOK (addr x) n} := by
    intro x hx
    have hne : μ (S.cpt (addr x)) ≠ 0 := by rw [haddr x hx]; exact Finsupp.mem_support_iff.mp hx
    obtain ⟨n, hn, hn'⟩ := hno (addr x) hne
    refine ⟨n, hn, ?_⟩
    by_cases h1 : S.fineOK μ s A (addr x) n
    · by_cases h2 : S.coarseOK μ A (addr x) n
      · exact Or.inr (hn' h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  have h1 : fmass μ univ ≤ ∑ n ∈ Finset.Icc n0 n1, fmass μ
      ({x | ¬ S.fineOK μ s A (addr x) n} ∪ {x | ¬ S.coarseOK μ A (addr x) n} ∪
        {x | ¬ S.axisOK (addr x) n}) :=
    fmass_le_sum hμ _ _ fun x hx _ => hbad x hx
  have h2 : ∀ n ∈ Finset.Icc n0 n1, fmass μ
      ({x | ¬ S.fineOK μ s A (addr x) n} ∪ {x | ¬ S.coarseOK μ A (addr x) n} ∪
        {x | ¬ S.axisOK (addr x) n}) ≤ (S.tys n).card * (5 * C / (n:ℝ) ^ A + 1 / (n:ℝ) ^ A +
          2 * C * exp (2 * S.bet) * exp (-(2 * γ * S.alp * n))) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hn' : 1 ≤ n := hn0.trans hn1
    have hr : rlo ≤ S.rmin ^ n :=
      hrlo.trans (pow_le_pow_of_le_one S.rmin_pos.le S.rmin_le_one hn2)
    have b1 := S.bad_fine hμ htot hC hball addr haddr hn' hr A
    have b2 := S.bad_coarse hμ htot hC hball addr haddr hn' A
    have b3 := S.bad_axis hμ htot hC hball addr haddr hn' hr hγ (hP n hn)
    calc _ ≤ fmass μ ({x | ¬ S.fineOK μ s A (addr x) n} ∪ {x | ¬ S.coarseOK μ A (addr x) n}) +
          fmass μ {x | ¬ S.axisOK (addr x) n} := fmass_union_le hμ _ _
      _ ≤ fmass μ {x | ¬ S.fineOK μ s A (addr x) n} + fmass μ {x | ¬ S.coarseOK μ A (addr x) n} +
          fmass μ {x | ¬ S.axisOK (addr x) n} := by
          gcongr; exact fmass_union_le hμ _ _
      _ ≤ _ := by
          have : ((S.tys n).card : ℝ) / (n:ℝ) ^ A = (S.tys n).card * (1 / (n:ℝ) ^ A) := by ring
          rw [this] at b2
          nlinarith
  have := h1.trans_lt ((Finset.sum_le_sum h2).trans_lt hsmall)
  rw [htot] at this
  exact lt_irrefl _ this

end PSys
end Carpet
end
end Okamoto
