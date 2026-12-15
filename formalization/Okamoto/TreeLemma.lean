import Okamoto.Packing

/-! # Lemma 3: finitely supported Frostman measures from a finite dyadic tree

Let `K ⊆ [0,1]²` and `0 < s < dim_H K`.  Partition the square dyadically.  At
depth `D` give each occupied cell the weight `2^{-Ds}`; moving up, a node gets
the lesser of its side to the power `s` and the sum of its children.  Each node
weight is the cost of a cover of its part of `K` by nodes of its subtree, so the
root weights are bounded below (otherwise `H^s(K) = 0`).  Distributing the root
mass downwards without exceeding the weights and normalising gives a finitely
supported probability on `K` with `μ(B(z,r)) ≤ C r^s` for `2^{-D} ≤ r ≤ 1`,
`C` independent of `D` (a ball meets at most nine cells of side `≤ 2r`). -/

namespace Okamoto
noncomputable section
open Real Finset Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology Classical

/-! ## Dyadic cells -/

/-- Dyadic index of a coordinate of `[0,1]` at level `n` (`1` joins the last cell). -/
def didx (n : ℕ) (x : ℝ) : ℕ := min ⌊x * 2^n⌋₊ (2^n - 1)

/-- The dyadic cell of a point. -/
def dcell (n : ℕ) (p : Plane) : ℕ × ℕ := (didx n p.1, didx n p.2)

/-- Side length `2^{-n}`. -/
def side (n : ℕ) : ℝ := (1/2)^n

/-- The closed dyadic square. -/
def dsq (n : ℕ) (P : ℕ × ℕ) : Set Plane :=
  Icc (P.1 * side n) ((P.1 + 1) * side n) ×ˢ Icc (P.2 * side n) ((P.2 + 1) * side n)

/-- The four children of a cell. -/
def ch (Q : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(2*Q.1, 2*Q.2), (2*Q.1+1, 2*Q.2), (2*Q.1, 2*Q.2+1), (2*Q.1+1, 2*Q.2+1)}

lemma side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

lemma side_mul (n : ℕ) : side n * 2^n = 1 := by
  unfold side; rw [← mul_pow]; norm_num

lemma side_succ (n : ℕ) : side (n+1) = side n / 2 := by
  unfold side; rw [pow_succ]; ring

lemma didx_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (didx n x : ℝ) * side n ≤ x ∧ x ≤ (didx n x + 1) * side n := by
  have h2 : (0:ℝ) < 2^n := by positivity
  have hs := side_mul n
  have hy0 : 0 ≤ x * 2^n := mul_nonneg hx.1 h2.le
  unfold didx
  have h1 : (1:ℕ) ≤ 2^n := Nat.one_le_two_pow
  rcases le_total ⌊x * 2^n⌋₊ (2^n - 1) with h | h
  · rw [min_eq_left h]
    have a1 := Nat.floor_le hy0
    have a2 := Nat.lt_floor_add_one (x * 2^n)
    constructor <;> nlinarith [side_pos n]
  · rw [min_eq_right h]
    have hfl : (2^n : ℕ) ≤ ⌊x * 2^n⌋₊ ∨ ⌊x * 2^n⌋₊ = 2^n - 1 := by omega
    have hc : ((2^n - 1 : ℕ) : ℝ) = 2^n - 1 := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hc]
    have hle : x * 2^n ≤ 2^n := by nlinarith [hx.2]
    have hge : 2^n - 1 ≤ x * 2^n := by
      rcases hfl with hf | hf
      · have := Nat.floor_le hy0
        have : ((2^n : ℕ) : ℝ) ≤ x * 2^n := le_trans (by exact_mod_cast hf) this
        push_cast at this; linarith
      · have := Nat.floor_le hy0
        rw [hf, hc] at this; linarith
    constructor <;> nlinarith [side_pos n]

lemma didx_lt (n : ℕ) (x : ℝ) : didx n x < 2^n := by
  unfold didx; have : (1:ℕ) ≤ 2^n := Nat.one_le_two_pow; omega

lemma didx_zero (x : ℝ) : didx 0 x = 0 := by simp [didx]

lemma didx_succ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) : didx (n+1) x / 2 = didx n x := by
  have hy0 : 0 ≤ x * 2^n := mul_nonneg hx.1 (by positivity)
  have e : ⌊x * 2^(n+1)⌋₊ / 2 = ⌊x * 2^n⌋₊ := by
    have hxy : x * 2^(n+1) = 2 * (x * 2^n) := by rw [pow_succ]; ring
    rw [hxy]
    set y := x * 2^n
    have h1 : 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ :=
      Nat.le_floor (by push_cast; linarith [Nat.floor_le hy0])
    have h2 : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 :=
      (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith [Nat.lt_floor_add_one y])
    omega
  unfold didx
  have hp : (2:ℕ)^(n+1) = 2 * 2^n := by ring
  rw [hp]
  have h1 : (1:ℕ) ≤ 2^n := Nat.one_le_two_pow
  omega

lemma mem_dsq {p : Plane} (hp : p ∈ USq) (n : ℕ) : p ∈ dsq n (dcell n p) := by
  obtain ⟨a1, a2⟩ := didx_bounds hp.1 n
  obtain ⟨b1, b2⟩ := didx_bounds hp.2 n
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩

lemma dcell_succ_mem {p : Plane} (hp : p ∈ USq) (n : ℕ) : dcell (n+1) p ∈ ch (dcell n p) := by
  have h1 := didx_succ hp.1 n
  have h2 := didx_succ hp.2 n
  unfold ch dcell
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

lemma dcell_of_succ {p : Plane} (hp : p ∈ USq) (n : ℕ) {c Q : ℕ × ℕ} (hc : c ∈ ch Q)
    (h : dcell (n+1) p = c) : dcell n p = Q := by
  have h1 := didx_succ hp.1 n
  have h2 := didx_succ hp.2 n
  unfold ch at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  unfold dcell at h ⊢
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at h <;>
    exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- Coarser cells are determined by finer ones. -/
lemma dcell_anc {p q : Plane} (hp : p ∈ USq) (hq : q ∈ USq) {m n : ℕ} (hmn : m ≤ n)
    (h : dcell n p = dcell n q) : dcell m p = dcell m q := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n hmn ih =>
    apply ih
    have hp1 := didx_succ hp.1 n
    have hp2 := didx_succ hp.2 n
    have hq1 := didx_succ hq.1 n
    have hq2 := didx_succ hq.2 n
    unfold dcell at h ⊢
    simp only [Prod.mk.injEq] at h ⊢
    constructor <;> omega

lemma dcell_zero (p : Plane) : dcell 0 p = (0, 0) := by simp [dcell, didx_zero]

lemma sum_biUnion_le' {ι α : Type*} [DecidableEq α] (T : Finset ι) (S : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ T.biUnion S, f x ≤ ∑ c ∈ T, ∑ x ∈ S c, f x := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert c T hc ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hc]
    have := sum_union_inter (s₁ := S c) (s₂ := T.biUnion S) (f := f)
    have h0 : 0 ≤ ∑ x ∈ S c ∩ T.biUnion S, f x := sum_nonneg fun x _ => hf x
    linarith

/-! ## The weights -/

variable (K : Set Plane) (s : ℝ) (D : ℕ)

/-- Node weights, indexed by the distance `k` from the bottom level `D`. -/
def Wt : ℕ → ℕ × ℕ → ℝ
  | 0, Q => if ∃ p ∈ K, dcell D p = Q then side D ^ s else 0
  | k+1, Q => min (side (D - (k+1)) ^ s) (∑ c ∈ ch Q, Wt k c)

variable {K s D}

lemma Wt_nonneg (k : ℕ) (Q : ℕ × ℕ) : 0 ≤ Wt K s D k Q := by
  induction k generalizing Q with
  | zero => simp only [Wt]; split_ifs
            · exact rpow_nonneg (side_pos D).le _
            · exact le_rfl
  | succ k ih =>
    simp only [Wt]
    exact le_min (rpow_nonneg (side_pos _).le _) (sum_nonneg fun c _ => ih c)

lemma Wt_le_side (k : ℕ) (Q : ℕ × ℕ) : Wt K s D k Q ≤ side (D - k) ^ s := by
  cases k with
  | zero => simp only [Wt, Nat.sub_zero]; split_ifs
            · exact le_rfl
            · exact rpow_nonneg (side_pos D).le _
  | succ k => simp only [Wt]; exact min_le_left _ _

lemma dsq_ediam (n : ℕ) (P : ℕ × ℕ) : Metric.ediam (dsq n P) ≤ ENNReal.ofReal (side n) := by
  have e : dsq n P = square (P.1 * side n) (P.2 * side n) (side n) := by
    unfold dsq square; congr 1 <;> congr 1 <;> ring
  rw [e]; exact square_diam _ _ _

/-- Each weight is the cost of a cover of its part of `K` by nodes of its subtree. -/
lemma Wt_cover (hK : K ⊆ USq) (k : ℕ) (hk : k ≤ D) (Q : ℕ × ℕ) :
    ∃ S : Finset (ℕ × (ℕ × ℕ)),
      (K ∩ {p | dcell (D - k) p = Q} ⊆ ⋃ x ∈ S, dsq x.1 x.2) ∧
      ∑ x ∈ S, side x.1 ^ s ≤ Wt K s D k Q := by
  induction k generalizing Q with
  | zero =>
    by_cases h : ∃ p ∈ K, dcell D p = Q
    · refine ⟨{(D, Q)}, ?_, ?_⟩
      · rintro p ⟨hpK, hpQ⟩
        simp only [Nat.sub_zero, Set.mem_setOf_eq] at hpQ
        refine mem_iUnion₂.mpr ⟨(D, Q), mem_singleton_self _, ?_⟩
        rw [← hpQ]; exact mem_dsq (hK hpK) D
      · simp [Wt, h]
    · refine ⟨∅, ?_, ?_⟩
      · rintro p ⟨hpK, hpQ⟩
        exact absurd ⟨p, hpK, by simpa using hpQ⟩ h
      · simp only [sum_empty]; exact Wt_nonneg 0 Q
  | succ k ih =>
    have hkD : k ≤ D := by omega
    set n := D - (k+1)
    have hn : D - k = n + 1 := by omega
    by_cases hmin : side n ^ s ≤ ∑ c ∈ ch Q, Wt K s D k c
    · refine ⟨{(n, Q)}, ?_, ?_⟩
      · rintro p ⟨hpK, hpQ⟩
        refine mem_iUnion₂.mpr ⟨(n, Q), mem_singleton_self _, ?_⟩
        simp only [Set.mem_setOf_eq] at hpQ
        rw [← hpQ]; exact mem_dsq (hK hpK) n
      · simp only [sum_singleton, Wt]; exact le_min le_rfl hmin
    · push Not at hmin
      choose S hS using fun c => ih hkD c
      refine ⟨(ch Q).biUnion S, ?_, ?_⟩
      · rintro p ⟨hpK, hpQ⟩
        simp only [Set.mem_setOf_eq] at hpQ
        have hc := dcell_succ_mem (hK hpK) n
        rw [hpQ] at hc
        have hcov := (hS (dcell (n+1) p)).1 ⟨hpK, by simp only [Set.mem_setOf_eq, hn]⟩
        obtain ⟨x, hx, hxp⟩ := mem_iUnion₂.mp hcov
        exact mem_iUnion₂.mpr ⟨x, mem_biUnion.mpr ⟨_, hc, hx⟩, hxp⟩
      · calc ∑ x ∈ (ch Q).biUnion S, side x.1 ^ s
            ≤ ∑ c ∈ ch Q, ∑ x ∈ S c, side x.1 ^ s :=
              sum_biUnion_le' _ _ _ fun x => rpow_nonneg (side_pos _).le _
          _ ≤ ∑ c ∈ ch Q, Wt K s D k c := sum_le_sum fun c _ => (hS c).2
          _ = Wt K s D (k+1) Q := by simp only [Wt]; rw [min_eq_right hmin.le]

/-! ## The root weights are bounded below -/

lemma Wt_le_root_cover (hK : K ⊆ USq) (D : ℕ) : ∃ S : Finset (ℕ × (ℕ × ℕ)),
    K ⊆ ⋃ x ∈ S, dsq x.1 x.2 ∧ ∑ x ∈ S, side x.1 ^ s ≤ Wt K s D D (0, 0) := by
  obtain ⟨S, h1, h2⟩ := Wt_cover (s := s) hK D le_rfl (0, 0)
  exact ⟨S, fun p hp => h1 ⟨hp, by simp [dcell_zero]⟩, h2⟩

/-- If `s < dim_H K` the root weights stay away from zero. -/
lemma root_lower (hK : K ⊆ USq) (hs : 0 < s) (hdim : ENNReal.ofReal s < dimH K) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, c ≤ Wt K s D D (0, 0) := by
  by_contra hcon
  push Not at hcon
  have hj : ∀ j : ℕ, ∃ D, Wt K s D D (0, 0) < 1 / ((j:ℝ) + 1) := fun j =>
    hcon _ (by positivity)
  choose Dj hDj using hj
  have hcov : ∀ j : ℕ, ∃ S : Finset (ℕ × (ℕ × ℕ)), K ⊆ ⋃ x ∈ S, dsq x.1 x.2 ∧
      ∑ x ∈ S, side x.1 ^ s < 1 / ((j:ℝ) + 1) := fun j => by
    obtain ⟨S, h1, h2⟩ := Wt_le_root_cover (s := s) hK (Dj j)
    exact ⟨S, h1, h2.trans_lt (hDj j)⟩
  choose S hS using hcov
  have hside : ∀ j, ∀ x ∈ S j, side x.1 ≤ (1 / ((j:ℝ) + 1))^s⁻¹ := by
    intro j x hx
    have h1 : side x.1 ^ s ≤ 1 / ((j:ℝ) + 1) :=
      (single_le_sum (f := fun x : ℕ × (ℕ × ℕ) => side x.1 ^ s)
        (fun y _ => rpow_nonneg (side_pos _).le _) hx).trans (hS j).2.le
    calc side x.1 = (side x.1 ^ s)^s⁻¹ := (rpow_rpow_inv (side_pos _).le hs.ne').symm
      _ ≤ (1 / ((j:ℝ) + 1))^s⁻¹ :=
        rpow_le_rpow (rpow_nonneg (side_pos _).le _) h1 (inv_nonneg.mpr hs.le)
  have hzero : μH[s] K = 0 := by
    refine le_antisymm ?_ (zero_le)
    have hr : Tendsto (fun j : ℕ => ENNReal.ofReal ((1 / ((j:ℝ) + 1))^s⁻¹)) atTop (𝓝 0) := by
      have h : Tendsto (fun j : ℕ => (1 / ((j:ℝ) + 1))^s⁻¹) atTop (𝓝 ((0:ℝ)^s⁻¹)) :=
        Filter.Tendsto.rpow_const tendsto_one_div_add_atTop_nhds_zero_nat
          (Or.inr (inv_nonneg.mpr hs.le))
      rw [zero_rpow (inv_ne_zero hs.ne')] at h
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal h
    have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (X := Plane) s K (l := atTop)
      (fun j : ℕ => ENNReal.ofReal ((1 / ((j:ℝ) + 1))^s⁻¹)) hr
      (fun j (x : S j) => dsq x.1.1 x.1.2)
      (Eventually.of_forall fun j x => (dsq_ediam _ _).trans
        (ENNReal.ofReal_le_ofReal (hside j x.1 x.2)))
      (Eventually.of_forall fun j p hp => by
        obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp ((hS j).1 hp)
        exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpx⟩)
    refine hle.trans ?_
    have hbound : ∀ j : ℕ, ∑ x : S j, Metric.ediam (dsq x.1.1 x.1.2) ^ s ≤
        ENNReal.ofReal (1 / ((j:ℝ) + 1)) := by
      intro j
      calc ∑ x : S j, Metric.ediam (dsq x.1.1 x.1.2) ^ s
          ≤ ∑ x : S j, ENNReal.ofReal (side x.1.1 ^ s) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← ENNReal.ofReal_rpow_of_nonneg (side_pos _).le hs.le]
            exact ENNReal.rpow_le_rpow (dsq_ediam _ _) hs.le
        _ = ENNReal.ofReal (∑ x ∈ S j, side x.1 ^ s) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun x _ => rpow_nonneg (side_pos _).le _]
            exact Finset.sum_coe_sort (S j) (fun x => ENNReal.ofReal (side x.1 ^ s))
        _ ≤ ENNReal.ofReal (1 / ((j:ℝ) + 1)) := ENNReal.ofReal_le_ofReal (hS j).2.le
    have ht : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j:ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    calc liminf (fun j : ℕ => ∑ x : S j, Metric.ediam (dsq x.1.1 x.1.2) ^ s) atTop
        ≤ liminf (fun j : ℕ => ENNReal.ofReal (1 / ((j:ℝ) + 1))) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound)
      _ = 0 := ht.liminf_eq
  have hd : dimH K ≤ ((s.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    apply dimH_le_of_hausdorffMeasure_ne_top
    rw [Real.coe_toNNReal _ hs.le, hzero]; exact ENNReal.zero_ne_top
  rw [← ENNReal.ofReal] at hd
  exact absurd hd (not_le.mpr hdim)

/-! ## Distributing the mass -/

/-- Mass of a finitely supported weight on a set. -/
def fmass (μ : Plane →₀ ℝ) (E : Set Plane) : ℝ := μ.sum fun x v => if x ∈ E then v else 0

lemma fmass_add (μ ν : Plane →₀ ℝ) (E : Set Plane) : fmass (μ + ν) E = fmass μ E + fmass ν E := by
  unfold fmass
  exact Finsupp.sum_add_index' (fun x => by simp) (fun x v w => by split_ifs <;> simp)

lemma fmass_zero (E : Set Plane) : fmass 0 E = 0 := by simp [fmass]

lemma fmass_single (p : Plane) (m : ℝ) (E : Set Plane) :
    fmass (Finsupp.single p m) E = if p ∈ E then m else 0 := by
  unfold fmass; rw [Finsupp.sum_single_index]; simp

lemma fmass_sum {ι : Type*} (T : Finset ι) (μ : ι → Plane →₀ ℝ) (E : Set Plane) :
    fmass (∑ c ∈ T, μ c) E = ∑ c ∈ T, fmass (μ c) E := by
  induction T using Finset.induction_on with
  | empty => simp [fmass_zero]
  | insert c T hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, fmass_add, ih]

lemma fmass_smul (r : ℝ) (μ : Plane →₀ ℝ) (E : Set Plane) : fmass (r • μ) E = r * fmass μ E := by
  unfold fmass
  rw [Finsupp.sum_smul_index (fun x => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun x _ => ?_
  split_ifs <;> simp

lemma fmass_eq (μ : Plane →₀ ℝ) (E : Set Plane) :
    fmass μ E = ∑ x ∈ μ.support, if x ∈ E then μ x else 0 := rfl

lemma fmass_nonneg {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : Set Plane) : 0 ≤ fmass μ E := by
  rw [fmass_eq]; exact Finset.sum_nonneg fun x _ => by split_ifs; exacts [hμ x, le_rfl]

lemma fmass_le_univ {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : Set Plane) :
    fmass μ E ≤ fmass μ Set.univ := by
  rw [fmass_eq, fmass_eq]
  exact Finset.sum_le_sum fun x _ => by split_ifs <;> simp_all

lemma fmass_eq_zero {μ : Plane →₀ ℝ} {E : Set Plane} (h : ∀ x ∈ μ.support, x ∉ E) :
    fmass μ E = 0 := by
  rw [fmass_eq]; exact Finset.sum_eq_zero fun x hx => by rw [if_neg (h x hx)]

/-- Cover the mass of a set by the masses of finitely many sets. -/
lemma fmass_le_sum {μ : Plane →₀ ℝ} (hμ : ∀ x, 0 ≤ μ x) {E : Set Plane} {ι : Type*}
    (B : Finset ι) (F : ι → Set Plane) (h : ∀ x ∈ μ.support, x ∈ E → ∃ P ∈ B, x ∈ F P) :
    fmass μ E ≤ ∑ P ∈ B, fmass μ (F P) := by
  simp only [fmass_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases hE : x ∈ E
  · obtain ⟨P, hP, hxP⟩ := h x hx hE
    rw [if_pos hE]
    calc μ x = if x ∈ F P then μ x else 0 := by rw [if_pos hxP]
      _ ≤ ∑ P ∈ B, if x ∈ F P then μ x else 0 :=
        Finset.single_le_sum (f := fun P => if x ∈ F P then μ x else 0)
          (fun Q _ => by split_ifs; exacts [hμ x, le_rfl]) hP
  · rw [if_neg hE]; exact Finset.sum_nonneg fun P _ => by split_ifs; exacts [hμ x, le_rfl]

/-- **Downward distribution**: any mass up to a node weight can be spread over
points of `K` in the node without exceeding the weights of its descendants. -/
lemma distribute (hK : K ⊆ USq) (k : ℕ) (hk : k ≤ D) (Q : ℕ × ℕ) (m : ℝ) (hm0 : 0 ≤ m)
    (hmW : m ≤ Wt K s D k Q) :
    ∃ μ : Plane →₀ ℝ, (∀ x, 0 ≤ μ x) ∧ (∀ x ∈ μ.support, x ∈ K ∧ dcell (D - k) x = Q) ∧
      fmass μ Set.univ = m ∧
      ∀ j ≤ k, ∀ P, fmass μ {x | dcell (D - j) x = P} ≤ Wt K s D j P := by
  induction k generalizing Q m with
  | zero =>
    rcases hm0.lt_or_eq with hm | hm
    · have hW : 0 < Wt K s D 0 Q := hm.trans_le hmW
      have hex : ∃ p ∈ K, dcell D p = Q := by
        by_contra h; simp only [Wt, if_neg h] at hW; exact lt_irrefl _ hW
      obtain ⟨p, hpK, hpQ⟩ := hex
      refine ⟨Finsupp.single p m, fun x => ?_, fun x hx => ?_, ?_, fun j hj P => ?_⟩
      · rw [Finsupp.single_apply]; split_ifs; exacts [hm.le, le_rfl]
      · have := Finsupp.support_single_subset hx
        rw [Finset.mem_singleton] at this; subst this; exact ⟨hpK, by simpa using hpQ⟩
      · rw [fmass_single, if_pos (Set.mem_univ _)]
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [fmass_single]
        split_ifs with h
        · simp only [Set.mem_setOf_eq, Nat.sub_zero] at h
          rw [← h, hpQ]; exact hmW
        · exact Wt_nonneg 0 P
    · subst hm
      refine ⟨0, fun x => le_rfl, fun x hx => by simp at hx, fmass_zero _, fun j _ P => ?_⟩
      rw [fmass_zero]; exact Wt_nonneg j P
  | succ k ih =>
    have hkD : k ≤ D := by omega
    set n := D - (k+1)
    have hn : D - k = n + 1 := by omega
    set Sc := ∑ c ∈ ch Q, Wt K s D k c
    have hS0 : 0 ≤ Sc := Finset.sum_nonneg fun c _ => Wt_nonneg k c
    have hmS : m ≤ Sc := hmW.trans (by simp only [Wt]; exact min_le_right _ _)
    rcases hS0.lt_or_eq with hSp | hSp
    · have hmc : ∀ c, 0 ≤ m * Wt K s D k c / Sc ∧ m * Wt K s D k c / Sc ≤ Wt K s D k c := by
        intro c
        have hw := Wt_nonneg (K := K) (s := s) (D := D) k c
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hSp]; nlinarith
      choose μc hμc using fun c => ih hkD c (m * Wt K s D k c / Sc) (hmc c).1 (hmc c).2
      refine ⟨∑ c ∈ ch Q, μc c, fun x => ?_, fun x hx => ?_, ?_, fun j hj P => ?_⟩
      · rw [Finsupp.finset_sum_apply]; exact Finset.sum_nonneg fun c _ => (hμc c).1 x
      · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hx)
        obtain ⟨hxK, hxQ⟩ := (hμc c).2.1 x hxc
        rw [hn] at hxQ
        exact ⟨hxK, dcell_of_succ (hK hxK) n hc hxQ⟩
      · rw [fmass_sum]
        rw [Finset.sum_congr rfl fun c _ => (hμc c).2.2.1, ← Finset.sum_div, ← Finset.mul_sum]
        field_simp; rfl
      · rcases (show j = k + 1 ∨ j ≤ k by omega) with rfl | hjk
        · -- the node's own level
          by_cases hPQ : P = Q
          · subst hPQ
            calc fmass (∑ c ∈ ch P, μc c) {x | dcell (D - (k+1)) x = P}
                ≤ fmass (∑ c ∈ ch P, μc c) Set.univ :=
                  fmass_le_univ (fun x => by
                    rw [Finsupp.finset_sum_apply]
                    exact Finset.sum_nonneg fun c _ => (hμc c).1 x) _
              _ = m := by
                  rw [fmass_sum, Finset.sum_congr rfl fun c _ => (hμc c).2.2.1,
                    ← Finset.sum_div, ← Finset.mul_sum]; field_simp; rfl
              _ ≤ _ := hmW
          · rw [fmass_eq_zero]
            · exact Wt_nonneg _ P
            · intro x hx hxP
              obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hx)
              obtain ⟨hxK, hxQ⟩ := (hμc c).2.1 x hxc
              rw [hn] at hxQ
              exact hPQ (hxP.symm.trans (dcell_of_succ (hK hxK) n hc hxQ))
        · rw [fmass_sum]
          by_cases hex : ∃ c ∈ ch Q, ∃ x ∈ (μc c).support, dcell (D - j) x = P
          · obtain ⟨c0, hc0, x0, hx0, hx0P⟩ := hex
            rw [Finset.sum_eq_single c0]
            · exact (hμc c0).2.2.2 j hjk P
            · intro c hc hne
              apply fmass_eq_zero
              intro y hy hyP
              obtain ⟨hyK, hyc⟩ := (hμc c).2.1 y hy
              obtain ⟨hxK, hxc⟩ := (hμc c0).2.1 x0 hx0
              rw [hn] at hyc hxc
              have : dcell (n+1) y = dcell (n+1) x0 :=
                dcell_anc (hK hyK) (hK hxK) (by omega) (hyP.trans hx0P.symm)
              exact hne (hyc.symm.trans (this.trans hxc))
            · intro h; exact absurd hc0 h
          · push Not at hex
            rw [Finset.sum_eq_zero]
            · exact Wt_nonneg j P
            · intro c hc
              exact fmass_eq_zero fun x hx hxP => hex c hc x hx hxP
    · have hm : m = 0 := le_antisymm (hmS.trans hSp.symm.le) hm0
      subst hm
      refine ⟨0, fun x => le_rfl, fun x hx => by simp at hx, fmass_zero _, fun j _ P => ?_⟩
      rw [fmass_zero]; exact Wt_nonneg j P

/-! ## Balls meet at most nine cells -/

lemma didx_mem_I3 {x w r : ℝ} {n : ℕ} (hx : x ∈ Icc (0:ℝ) 1) (hr : r * 2^n ≤ 1)
    (hxw : |x - w| ≤ r) :
    didx n x ∈ (Finset.range 3).image (fun t => min (⌊(w - r) * 2^n⌋₊ + t) (2^n - 1)) := by
  have h2 : (0:ℝ) < 2^n := by positivity
  obtain ⟨h1, h2'⟩ := abs_le.mp hxw
  have hy : (w - r) * 2^n ≤ x * 2^n := by nlinarith
  have hy2 : x * 2^n ≤ (w - r) * 2^n + 2 := by nlinarith
  have hy0 : 0 ≤ x * 2^n := mul_nonneg hx.1 h2.le
  have f1 : ⌊(w - r) * 2^n⌋₊ ≤ ⌊x * 2^n⌋₊ := Nat.floor_le_floor hy
  have f2 : ⌊x * 2^n⌋₊ ≤ ⌊(w - r) * 2^n⌋₊ + 2 := by
    rcases le_or_gt 0 ((w - r) * 2^n) with h | h
    · have := Nat.floor_le_floor hy2
      rwa [show (w - r) * 2^n + 2 = (w - r) * 2^n + ((2:ℕ):ℝ) by norm_num,
        Nat.floor_add_natCast h] at this
    · rw [Nat.floor_of_nonpos h.le]
      have hlt : x * 2^n < ((2:ℕ):ℝ) := by push_cast; linarith
      have := (Nat.floor_lt hy0).mpr hlt
      omega
  refine Finset.mem_image.mpr ⟨⌊x * 2^n⌋₊ - ⌊(w - r) * 2^n⌋₊,
    Finset.mem_range.mpr (by omega), ?_⟩
  unfold didx
  omega

/-- **Lemma 3** (finite Frostman measures): if `0 < s < dim_H K` with
`K ⊆ [0,1]²`, there is `C` such that at every depth `D` some finitely supported
probability on `K` satisfies `μ(B(z,r)) ≤ C r^s` for `2^{-D} ≤ r ≤ 1`. -/
theorem tree_lemma (hK : K ⊆ USq) (hs : 0 < s) (hdim : ENNReal.ofReal s < dimH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, ∃ μ : Plane →₀ ℝ, (∀ x, 0 ≤ μ x) ∧ (∀ x ∈ μ.support, x ∈ K) ∧
      fmass μ Set.univ = 1 ∧
      ∀ (z : Plane) (r : ℝ), side D ≤ r → r ≤ 1 → fmass μ (closedBall z r) ≤ C * r^s := by
  obtain ⟨c, hc, hroot⟩ := root_lower hK hs hdim
  refine ⟨9 * 2^s / c, by positivity, fun D => ?_⟩
  set R := Wt K s D D (0,0)
  have hR : c ≤ R := hroot D
  have hR0 : 0 < R := hc.trans_le hR
  obtain ⟨μ0, hμ0, hsupp, htot, hcell⟩ :=
    distribute (s := s) hK D le_rfl (0,0) R hR0.le le_rfl
  refine ⟨R⁻¹ • μ0, fun x => ?_, fun x hx => ?_, ?_, fun z r hr1 hr2 => ?_⟩
  · simp only [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hR0.le) (hμ0 x)
  · exact (hsupp x (Finsupp.support_smul hx)).1
  · rw [fmass_smul, htot, inv_mul_cancel₀ hR0.ne']
  · rw [fmass_smul]
    have hr0 : 0 < r := (side_pos D).trans_le hr1
    set n := Nat.findGreatest (fun n => r ≤ side n) D
    have hn1 : r ≤ side n :=
      Nat.findGreatest_spec (P := fun n => r ≤ side n) (Nat.zero_le D) (by simp [side]; exact hr2)
    have hnD : n ≤ D := Nat.findGreatest_le D
    have hn2 : side n ≤ 2 * r := by
      rcases hnD.lt_or_eq with h | h
      · have := Nat.findGreatest_is_greatest (P := fun n => r ≤ side n) (Nat.lt_succ_self n)
          (by omega : n + 1 ≤ D)
        push Not at this; rw [side_succ] at this; linarith
      · rw [h]; linarith
    set j := D - n
    have hjD : j ≤ D := Nat.sub_le D n
    have hDj : D - j = n := by omega
    set B9 := ((range 3).image (fun t => min (⌊(z.1 - r) * 2^n⌋₊ + t) (2^n - 1))) ×ˢ
      ((range 3).image (fun t => min (⌊(z.2 - r) * 2^n⌋₊ + t) (2^n - 1)))
    have hr2n : r * 2^n ≤ 1 := by
      have := side_mul n
      have : r * 2^n ≤ side n * 2^n := mul_le_mul_of_nonneg_right hn1 (by positivity)
      linarith
    have hcover : fmass μ0 (closedBall z r) ≤ ∑ P ∈ B9, fmass μ0 {x | dcell (D - j) x = P} := by
      apply fmass_le_sum hμ0
      intro x hx hxb
      have hxU := hK (hsupp x hx).1
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hxb
      refine ⟨dcell n x, Finset.mem_product.mpr
        ⟨didx_mem_I3 hxU.1 hr2n hxb.1, didx_mem_I3 hxU.2 hr2n hxb.2⟩, ?_⟩
      show dcell (D - j) x = dcell n x
      rw [hDj]
    have hcard : B9.card ≤ 9 := by
      rw [Finset.card_product]
      have h3 : ∀ f : ℕ → ℕ, ((range 3).image f).card ≤ 3 := fun f =>
        Finset.card_image_le.trans (by simp)
      calc _ ≤ 3 * 3 := Nat.mul_le_mul (h3 _) (h3 _)
        _ = 9 := by norm_num
    have hsn : 0 ≤ side n ^ s := rpow_nonneg (side_pos n).le _
    have hsum : ∑ P ∈ B9, fmass μ0 {x | dcell (D - j) x = P} ≤ 9 * side n ^ s := by
      calc _ ≤ ∑ _P ∈ B9, side n ^ s := Finset.sum_le_sum fun P _ =>
            (hcell j hjD P).trans ((Wt_le_side j P).trans_eq (by rw [hDj]))
        _ = B9.card * side n ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * side n ^ s := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hsn
    have hpow : side n ^ s ≤ 2^s * r^s := by
      rw [← mul_rpow (by norm_num) hr0.le]
      exact rpow_le_rpow (side_pos n).le hn2 hs.le
    have hmass : fmass μ0 (closedBall z r) ≤ 9 * (2^s * r^s) := by
      have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 9)
      linarith
    have hpos : 0 ≤ 9 * (2^s * r^s) := by positivity
    calc R⁻¹ * fmass μ0 (closedBall z r) ≤ R⁻¹ * (9 * (2^s * r^s)) :=
          mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hR0.le)
      _ ≤ c⁻¹ * (9 * (2^s * r^s)) := mul_le_mul_of_nonneg_right (inv_anti₀ hc hR) hpos
      _ = 9 * 2^s / c * r^s := by ring

end
end Okamoto
