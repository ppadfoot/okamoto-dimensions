import Okamoto.Carpet11
/-!
# Theorem 2, upper bound: estimates for one type

Fix a finitely supported mass `μ` with `μ(B(z,r)) ≤ C r^s` for `r_lo ≤ r ≤ 1`, a type `τ` at
length `n` and a row `j`.  Let `E_j` be the union of the rectangles of the row and `π` the slow
coordinate.  Exchanging two finite sums, the atoms of `E_j` whose slow strips of width `r`
are heavier than `N_j K₀ r^s` have mass at most `(C/K₀) μ(π⁻¹[(j-1)R,(j+3)R])`, and these
intervals cover each point at most five times.  A row with a light strip of width `2R` around
one of its points has mass below that strip, and the whole type has mass at most
`Σ_j N_j C R^s`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

lemma fmass_mono {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) {E F : Set Plane} (h : E ⊆ F) :
    fmass μ E ≤ fmass μ F := by
  rw [fmass_eq, fmass_eq]
  exact Finset.sum_le_sum fun x _ => by
    by_cases hE : x ∈ E
    · rw [if_pos hE, if_pos (h hE)]
    · rw [if_neg hE]; split_ifs; exacts [hμ x, le_rfl]

/-- A point with prescribed coordinates along `e` and `!e`. -/
def mkpt (e : Bool) (a b : ℝ) : Plane := if e then (a, b) else (b, a)

lemma crd_mkpt (e : Bool) (a b : ℝ) : crd e (mkpt e a b) = a ∧ crd (!e) (mkpt e a b) = b := by
  cases e <;> simp [crd, mkpt]

lemma dist_le_of_crd {p q : Plane} {ρ : ℝ} (e : Bool) (h1 : |crd e p - crd e q| ≤ ρ)
    (h2 : |crd (!e) p - crd (!e) q| ≤ ρ) : dist p q ≤ ρ := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  cases e <;> simp only [crd, Bool.not_false, Bool.not_true, if_true, if_false,
    Bool.false_eq_true] at h1 h2 <;> exact max_le (by assumption) (by assumption)

/-- Points whose coordinate along `e` is within `ρ` of `y`. -/
def strip (e : Bool) (y ρ : ℝ) : Set Plane := {p | |crd e p - y| ≤ ρ}

lemma strip_mono {e : Bool} {y ρ ρ' : ℝ} (h : ρ ≤ ρ') : strip e y ρ ⊆ strip e y ρ' :=
  fun _ hp => le_trans hp h

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)

/-- The union of the rectangles of row `j` of a type. -/
def Erow (τ : ι × Bool → ℕ) (n j : ℕ) : Set Plane :=
  ⋃ w ∈ ((S.Wt τ n).filter fun w => S.jcell w = j : Set (List ι)), (S.wmap w).rect

lemma mem_Erow {τ : ι × Bool → ℕ} {n j : ℕ} {p : Plane} :
    p ∈ S.Erow τ n j ↔ ∃ w ∈ S.Wt τ n, S.jcell w = j ∧ p ∈ (S.wmap w).rect := by
  simp only [Erow, mem_iUnion, Finset.coe_filter, mem_setOf_eq, exists_prop, and_assoc]

lemma Erow_slow {τ : ι × Bool → ℕ} {n j : ℕ} {p : Plane} (hp : p ∈ S.Erow τ n j) :
    (j:ℝ) * S.Rs τ ≤ crd (!S.fastX τ) p ∧ crd (!S.fastX τ) p ≤ ((j:ℝ) + 2) * S.Rs τ := by
  obtain ⟨w, hw, rfl, hpw⟩ := (S.mem_Erow).mp hp
  have hwl := mem_iwords.mp (Finset.mem_filter.mp hw).1
  have hwt := (Finset.mem_filter.mp hw).2
  have h1 := (S.rect_fast_slow hpw).2
  have h2 := S.smin_cell hwl
  rw [hwt] at h1 h2
  rw [S.slowP_eq]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma Erow_fast {τ : ι × Bool → ℕ} {n j : ℕ} {p : Plane} (hp : p ∈ S.Erow τ n j) :
    ∃ i ∈ S.colsT τ n j, (i:ℝ) * S.rs τ ≤ crd (S.fastX τ) p ∧
      crd (S.fastX τ) p ≤ ((i:ℝ) + 2) * S.rs τ := by
  obtain ⟨w, hw, rfl, hpw⟩ := (S.mem_Erow).mp hp
  have hwl := mem_iwords.mp (Finset.mem_filter.mp hw).1
  have hwt := (Finset.mem_filter.mp hw).2
  refine ⟨S.icell w, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩, ?_⟩
  have h1 := (S.rect_fast_slow hpw).1
  have h2 := S.fmin_cell hwl
  rw [hwt] at h1 h2
  rw [S.fastP_eq]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma mem_Erow_cw (ω : ℕ → ι) (n : ℕ) :
    S.cpt ω ∈ S.Erow (S.tvec (cw ω n)) n (S.jcell (cw ω n)) :=
  (S.mem_Erow).mpr ⟨cw ω n, Finset.mem_filter.mpr ⟨mem_iwords.mpr (cw_length ω n), rfl⟩, rfl,
    S.cpt_mem_rect ω n⟩

lemma rs_le_one {n : ℕ} (hn : 1 ≤ n) {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) : S.rs τ ≤ 1 :=
  (S.rs_le_Rs τ).trans ((S.Rs_le hτ).trans (pow_le_one₀ S.rmax_nonneg S.rmax_lt_one.le))

lemma Rs_le_one {n : ℕ} {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) : S.Rs τ ≤ 1 :=
  (S.Rs_le hτ).trans (pow_le_one₀ S.rmax_nonneg S.rmax_lt_one.le)

section mass

variable {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) {C s rlo : ℝ}
  (hball : ∀ z r, rlo ≤ r → r ≤ 1 → fmass μ (closedBall z r) ≤ C * r ^ s)
include hμ hball

/-- A row meets a slow strip of width `r` in at most `N_j` balls of radius `r`. -/
lemma Erow_strip {n : ℕ} (hn : 1 ≤ n) {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) (j : ℕ) (y : ℝ)
    (hr : rlo ≤ S.rs τ) :
    fmass μ (S.Erow τ n j ∩ strip (!S.fastX τ) y (S.rs τ)) ≤
      (S.colsT τ n j).card * (C * S.rs τ ^ s) := by
  set r := S.rs τ
  calc fmass μ (S.Erow τ n j ∩ strip (!S.fastX τ) y r)
      ≤ ∑ i ∈ S.colsT τ n j, fmass μ (closedBall (mkpt (S.fastX τ) (((i:ℝ) + 1) * r) y) r) := by
        refine fmass_le_sum hμ _ _ fun x _ hx => ?_
        obtain ⟨i, hi, h1, h2⟩ := S.Erow_fast hx.1
        refine ⟨i, hi, mem_closedBall.mpr (dist_le_of_crd (S.fastX τ) ?_ ?_)⟩
        · rw [(crd_mkpt _ _ _).1, abs_le]; constructor <;> linarith
        · rw [(crd_mkpt _ _ _).2]; exact hx.2
    _ ≤ ∑ _i ∈ S.colsT τ n j, C * r ^ s :=
        Finset.sum_le_sum fun i _ => hball _ _ hr (S.rs_le_one hn hτ)
    _ = (S.colsT τ n j).card * (C * r ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Fine inequality, Markov form.** -/
lemma fine_markov {n : ℕ} (hn : 1 ≤ n) {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) {j : ℕ}
    (hj : j ∈ S.rowsT τ n) {K₀ : ℝ} (hK₀ : 0 < K₀) (hr : rlo ≤ S.rs τ) :
    fmass μ {z | z ∈ S.Erow τ n j ∧ (S.colsT τ n j).card * K₀ * S.rs τ ^ s <
        fmass μ (strip (!S.fastX τ) (crd (!S.fastX τ) z) (S.rs τ))} ≤
      C / K₀ * fmass μ {p | crd (!S.fastX τ) p ∈ Icc (((j:ℝ) - 1) * S.Rs τ) (((j:ℝ) + 3) * S.Rs τ)} := by
  classical
  set r := S.rs τ
  set R := S.Rs τ
  set e := !S.fastX τ
  set N := (S.colsT τ n j).card
  set E := S.Erow τ n j
  set Bd := {z | z ∈ E ∧ N * K₀ * r ^ s < fmass μ (strip e (crd e z) r)}
  set I := {p : Plane | crd e p ∈ Icc (((j:ℝ) - 1) * R) (((j:ℝ) + 3) * R)}
  have hr0 : 0 < r := S.rs_pos hτ
  have hrR : r ≤ R := S.rs_le_Rs τ
  have hN : (0:ℝ) < N := by exact_mod_cast Finset.card_pos.mpr (S.colsT_nonempty hj)
  have hden : 0 < N * K₀ * r ^ s := by positivity
  -- the double sum
  have hswap : ∑ z ∈ μ.support, (if z ∈ E then μ z else 0) * fmass μ (strip e (crd e z) r) =
      ∑ u ∈ μ.support, μ u * fmass μ (E ∩ strip e (crd e u) r) := by
    simp only [fmass_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
    have hsym : u ∈ strip e (crd e z) r ↔ z ∈ strip e (crd e u) r := by
      simp only [strip, mem_setOf_eq, abs_sub_comm]
    by_cases hz : z ∈ E <;> by_cases hu : u ∈ strip e (crd e z) r <;>
      simp [hz, hu, hsym.mp, mt hsym.mpr, mul_comm]
  have hrow : ∀ u, fmass μ (E ∩ strip e (crd e u) r) ≤
      (if u ∈ I then 1 else 0) * (N * (C * r ^ s)) := by
    intro u
    by_cases hu : u ∈ I
    · rw [if_pos hu, one_mul]; exact S.Erow_strip hμ hball hn hτ j _ hr
    · rw [if_neg hu, zero_mul]
      refine le_of_eq (fmass_eq_zero fun x _ hx => hu ?_)
      obtain ⟨h1, h2⟩ := S.Erow_slow hx.1
      have h3 := abs_le.mp (show |crd e x - crd e u| ≤ r from hx.2)
      exact ⟨by nlinarith, by nlinarith⟩
  have hC : 0 ≤ C := by
    by_contra hC; push Not at hC
    have := hball (0,0) 1 (hr.trans (S.rs_le_one hn hτ)) le_rfl
    have h0 := fmass_nonneg hμ (closedBall ((0:ℝ),(0:ℝ)) 1)
    rw [one_rpow] at this; linarith
  have hmain : fmass μ Bd * (N * K₀ * r ^ s) ≤ N * (C * r ^ s) * fmass μ I := by
    calc fmass μ Bd * (N * K₀ * r ^ s)
        = ∑ z ∈ μ.support, (if z ∈ Bd then μ z else 0) * (N * K₀ * r ^ s) := by
          rw [fmass_eq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
      _ ≤ ∑ z ∈ μ.support, (if z ∈ E then μ z else 0) * fmass μ (strip e (crd e z) r) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : z ∈ Bd
          · rw [if_pos hz, if_pos hz.1]
            exact mul_le_mul_of_nonneg_left hz.2.le (hμ z)
          · rw [if_neg hz, zero_mul]
            split_ifs
            · exact mul_nonneg (hμ z) (fmass_nonneg hμ _)
            · simp
      _ = ∑ u ∈ μ.support, μ u * fmass μ (E ∩ strip e (crd e u) r) := hswap
      _ ≤ ∑ u ∈ μ.support, μ u * ((if u ∈ I then 1 else 0) * (N * (C * r ^ s))) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrow u) (hμ u)
      _ = N * (C * r ^ s) * fmass μ I := by
          rw [fmass_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
  rw [← le_div_iff₀ hden] at hmain
  calc fmass μ Bd ≤ N * (C * r ^ s) * fmass μ I / (N * K₀ * r ^ s) := hmain
    _ = C / K₀ * fmass μ I := by field_simp

/-- A light slow strip of width `2R` around a point of a row bounds the mass of the row. -/
lemma Erow_le_strip {τ : ι × Bool → ℕ} {n j : ℕ} {z : Plane} (hz : z ∈ S.Erow τ n j) :
    fmass μ (S.Erow τ n j) ≤ fmass μ (strip (!S.fastX τ) (crd (!S.fastX τ) z) (2 * S.Rs τ)) := by
  refine fmass_mono hμ fun p hp => ?_
  obtain ⟨h1, h2⟩ := S.Erow_slow hz
  obtain ⟨h3, h4⟩ := S.Erow_slow hp
  show |crd (!S.fastX τ) p - crd (!S.fastX τ) z| ≤ 2 * S.Rs τ
  rw [abs_le]; constructor <;> linarith

/-- The whole type in balls of radius `R`, one per occupied cell. -/
lemma type_mass {n : ℕ} {τ : ι × Bool → ℕ} (hτ : τ ∈ S.tys n) (hR : rlo ≤ S.Rs τ) :
    fmass μ (⋃ j ∈ (S.rowsT τ n : Set ℕ), S.Erow τ n j) ≤
      (∑ j ∈ S.rowsT τ n, ((S.colsT τ n j).card : ℝ)) * (C * S.Rs τ ^ s) := by
  set r := S.rs τ
  set R := S.Rs τ
  have hrR : r ≤ R := S.rs_le_Rs τ
  calc fmass μ (⋃ j ∈ (S.rowsT τ n : Set ℕ), S.Erow τ n j)
      ≤ ∑ q ∈ (S.rowsT τ n).sigma (S.colsT τ n),
          fmass μ (closedBall (mkpt (S.fastX τ) (((q.2:ℝ) + 1) * r) (((q.1:ℝ) + 1) * R)) R) := by
        refine fmass_le_sum hμ _ _ fun x _ hx => ?_
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        obtain ⟨i, hi, h1, h2⟩ := S.Erow_fast hxj
        obtain ⟨h3, h4⟩ := S.Erow_slow hxj
        refine ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨hj, hi⟩,
          mem_closedBall.mpr (dist_le_of_crd (S.fastX τ) ?_ ?_)⟩
        · rw [(crd_mkpt _ _ _).1, abs_le]; constructor <;> nlinarith
        · rw [(crd_mkpt _ _ _).2, abs_le]; constructor <;> nlinarith
    _ ≤ ∑ _q ∈ (S.rowsT τ n).sigma (S.colsT τ n), C * R ^ s :=
        Finset.sum_le_sum fun q _ => hball _ _ hR (S.Rs_le_one hτ)
    _ = (∑ j ∈ S.rowsT τ n, ((S.colsT τ n j).card : ℝ)) * (C * R ^ s) := by
        rw [Finset.sum_const, Finset.card_sigma, nsmul_eq_mul]; push_cast; rfl

end mass

/-- Each point lies in at most five of the widened row intervals. -/
lemma rows_mult {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) (e : Bool) {R : ℝ} (hR : 0 < R)
    (T : Finset ℕ) :
    ∑ j ∈ T, fmass μ {p | crd e p ∈ Icc (((j:ℝ) - 1) * R) (((j:ℝ) + 3) * R)} ≤
      5 * fmass μ univ := by
  simp only [fmass_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  set t := crd e x
  have hcnt : ∀ F : Finset ℕ, (∀ j ∈ F, t ∈ Icc (((j:ℝ) - 1) * R) (((j:ℝ) + 3) * R)) →
      F.card ≤ 5 := by
    intro F hF
    set a := ⌈t / R - 3⌉₊
    refine (Finset.card_le_card (t := Finset.Icc a (a + 4)) fun j hj => ?_).trans
      (by rw [Nat.card_Icc]; omega)
    obtain ⟨h1, h2⟩ := hF j hj
    have h1' : t / R ≤ (j:ℝ) + 3 := by rw [div_le_iff₀ hR]; linarith
    have h2' : (j:ℝ) - 1 ≤ t / R := by rw [le_div_iff₀ hR]; linarith
    have ha := Nat.le_ceil (t / R - 3)
    have hb : a ≤ j := Nat.ceil_le.mpr (by linarith)
    have hc : (j:ℝ) ≤ a + 4 := by linarith
    exact Finset.mem_Icc.mpr ⟨hb, by exact_mod_cast hc⟩
  have key : (∑ j ∈ T, if t ∈ Icc (((j:ℝ) - 1) * R) (((j:ℝ) + 3) * R) then μ x else 0) ≤
      5 * μ x := by
    classical
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcnt _ fun j hj => (Finset.mem_filter.mp hj).2) (hμ x)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (key.trans_eq ?_)
  · by_cases h : t ∈ Icc (((j:ℝ) - 1) * R) (((j:ℝ) + 3) * R)
    · rw [if_pos h, if_pos (show x ∈ {p | crd e p ∈ Icc (((j:ℝ) - 1) * R) (((j:ℝ) + 3) * R)}
        from h)]
    · rw [if_neg h, if_neg (show x ∉ {p | crd e p ∈ Icc (((j:ℝ) - 1) * R) (((j:ℝ) + 3) * R)}
        from h)]
  · rw [if_pos (mem_univ x)]

end PSys
end Carpet
end
end Okamoto
