import Okamoto.Carpet5
import Mathlib.Probability.ProductMeasure
/-!
# Theorem 2: counting branches and uniform Bernoulli measures

A finite set of words in which, after a common prefix of length `q`, two different next letters
are always related by `allowed q` has at most `∏ f q` elements, if every set of letters that
is pairwise related at `q` has at most `f q` elements.

For letters `Fin B × Fin L` (rows and columns) and a ball, branching at depth `q` is possible
only between rows once `k₂ ≤ q` and only within a row once `k₁ ≤ q`.  The uniform Bernoulli
measure of the codes landing in the ball is then at most `L^{-k₁} B^{-k₂}`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet

/-! ### Counting -/

theorem tree_count {V : Type*} [DecidableEq V] (allowed : ℕ → V → V → Prop) (f : ℕ → ℕ)
    (hf : ∀ q (T : Finset V), (∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → allowed q v v') → T.card ≤ f q) :
    ∀ (n : ℕ) (A : Finset (Fin n → V)),
      (∀ x ∈ A, ∀ y ∈ A, ∀ q : Fin n, (∀ k : Fin n, k < q → x k = y k) → x q ≠ y q →
        allowed q (x q) (y q)) → A.card ≤ ∏ q ∈ Finset.range n, f q := by
  classical
  intro n
  induction n with
  | zero =>
    intro A _
    simp only [Finset.range_zero, Finset.prod_empty]
    exact Finset.card_le_one.mpr fun x _ y _ => funext fun k => k.elim0
  | succ n ih =>
    intro A hA
    set A' := A.image (Fin.init (α := fun _ => V))
    have hA' : A'.card ≤ ∏ q ∈ Finset.range n, f q := by
      refine ih A' fun x hx y hy q hpre hne => ?_
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      have := hA x' hx' y' hy' q.castSucc (fun k hk => ?_) hne
      · exact this
      · have hk' : k.val < n := lt_of_lt_of_le hk (Nat.le_of_lt_succ q.castSucc.isLt |>.trans
          (by simp))
        have := hpre ⟨k.val, hk'⟩ (Fin.mk_lt_mk.mpr hk)
        simpa [Fin.init] using this
    have hfib : ∀ g ∈ A', (A.filter fun x => Fin.init x = g).card ≤ f n := by
      intro g _
      set T := A.filter fun x => Fin.init x = g
      have hinj : Set.InjOn (fun x : Fin (n+1) → V => x (Fin.last n)) T := by
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hx', hy']
        simp only at hxy; rw [hxy]
      rw [← Finset.card_image_of_injOn hinj]
      refine hf n _ fun v hv v' hv' hne => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv'
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have := hA x hx'.1 y hy'.1 (Fin.last n) (fun k hk => ?_) hne
      · simpa using this
      · have e1 := congrFun hx'.2 ⟨k.val, hk⟩
        have e2 := congrFun hy'.2 ⟨k.val, hk⟩
        simp only [Fin.init] at e1 e2
        have hk2 : (⟨k.val, hk⟩ : Fin n).castSucc = k := Fin.ext rfl
        rw [hk2] at e1 e2; rw [e1, e2]
    calc A.card ≤ f n * A'.card := Finset.card_le_mul_card_image A (f n) hfib
      _ ≤ f n * ∏ q ∈ Finset.range n, f q := Nat.mul_le_mul_left _ hA'
      _ = ∏ q ∈ Finset.range (n+1), f q := by rw [Finset.prod_range_succ, mul_comm]

/-! ### Uniform Bernoulli measures -/

variable {B L : ℕ} [NeZero B] [NeZero L]

/-- The uniform law on letters. -/
def unifL (B L : ℕ) : Measure (Fin B × Fin L) :=
  ∑ v, ((B * L : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac v

lemma unifL_singleton (v : Fin B × Fin L) : unifL B L {v} = ((B * L : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [unifL, Measure.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [Measure.dirac_apply' _ (measurableSet_singleton _), hb]
  · simp

instance : IsProbabilityMeasure (unifL B L) := by
  constructor
  rw [unifL, Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have h : ((B * L : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < B * L := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne B))
      (Nat.pos_of_ne_zero (NeZero.ne L))
    exact_mod_cast this.ne'
  exact ENNReal.mul_inv_cancel h (ENNReal.natCast_ne_top _)

/-- The uniform Bernoulli measure on codes over `Fin B × Fin L`. -/
def bern (B L : ℕ) [NeZero B] [NeZero L] : Measure (ℕ → Fin B × Fin L) :=
  Measure.infinitePi fun _ => unifL B L

instance : IsProbabilityMeasure (bern B L) := by unfold bern; infer_instance

lemma bern_cyl (ω0 : ℕ → Fin B × Fin L) (n : ℕ) :
    bern B L {ω | ∀ k < n, ω k = ω0 k} = ((B * L : ℕ) : ℝ≥0∞)⁻¹ ^ n := by
  have e : {ω : ℕ → Fin B × Fin L | ∀ k < n, ω k = ω0 k} =
      Set.pi (↑(Finset.range n)) (fun k => {ω0 k}) := by
    ext ω; simp [Set.mem_pi]
  rw [e, bern, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp [unifL_singleton, Finset.prod_const]

/-- **Branch counting for the Bernoulli measure.** -/
theorem bern_le (A : Set (ℕ → Fin B × Fin L)) (k₁ k₂ : ℕ)
    (hA : ∀ ω ∈ A, ∀ ω' ∈ A, ∀ q, (∀ k < q, ω k = ω' k) → ω q ≠ ω' q →
      ((ω q).1 ≠ (ω' q).1 → k₂ ≤ q) ∧ ((ω q).1 = (ω' q).1 → k₁ ≤ q)) :
    bern B L A ≤ ((L ^ k₁ * B ^ k₂ : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  set n := max k₁ k₂
  set allowed : ℕ → Fin B × Fin L → Fin B × Fin L → Prop := fun q v v' =>
    (v.1 ≠ v'.1 → k₂ ≤ q) ∧ (v.1 = v'.1 → k₁ ≤ q)
  set f : ℕ → ℕ := fun q => if q < k₁ ∧ q < k₂ then 1 else if q < k₂ then L else if q < k₁ then B
    else B * L
  have hf : ∀ q (T : Finset (Fin B × Fin L)), (∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → allowed q v v') →
      T.card ≤ f q := by
    intro q T hT
    simp only [f]
    split_ifs with h1 h2 h3
    · refine Finset.card_le_one.mpr fun v hv v' hv' => ?_
      by_contra hne
      have := hT v hv v' hv' hne
      by_cases hr : v.1 = v'.1
      · exact absurd (this.2 hr) (not_le.mpr h1.1)
      · exact absurd (this.1 hr) (not_le.mpr h1.2)
    · -- branching only within a row
      have hk1 : k₁ ≤ q := by by_contra h; exact h1 ⟨not_le.mp h, h2⟩
      have hrow : ∀ v ∈ T, ∀ v' ∈ T, v.1 = v'.1 := fun v hv v' hv' => by
        by_contra hr
        have hne : v ≠ v' := fun e => hr (by rw [e])
        exact absurd ((hT v hv v' hv' hne).1 hr) (not_le.mpr h2)
      have hinj : Set.InjOn Prod.snd (T : Set (Fin B × Fin L)) := fun v hv v' hv' e =>
        Prod.ext (hrow v hv v' hv') e
      calc T.card = (T.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
        _ = L := by simp
    · have hinj : Set.InjOn Prod.fst (T : Set (Fin B × Fin L)) := fun v hv v' hv' e => by
        by_contra hne
        exact absurd ((hT v hv v' hv' hne).2 e) (not_le.mpr h3)
      calc T.card = (T.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_le_univ _
        _ = B := by simp
    · calc T.card ≤ (Finset.univ : Finset (Fin B × Fin L)).card := Finset.card_le_univ _
        _ = B * L := by simp
  -- prefixes of length `n`
  set Sn : Finset (Fin n → Fin B × Fin L) :=
    Finset.univ.filter fun x => ∃ ω ∈ A, ∀ k : Fin n, ω k = x k
  have hSn : Sn.card ≤ ∏ q ∈ Finset.range n, f q := by
    refine tree_count allowed f hf n Sn fun x hx y hy q hpre hne => ?_
    obtain ⟨ω, hω, hωx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨ω', hω', hωy⟩ := (Finset.mem_filter.mp hy).2
    rw [← hωx q, ← hωy q] at hne ⊢
    refine hA ω hω ω' hω' q (fun k hk => ?_) hne
    have hkn : k < n := hk.trans q.isLt
    have := hpre ⟨k, hkn⟩ hk
    rw [← hωx ⟨k, hkn⟩, ← hωy ⟨k, hkn⟩] at this; exact this
  have hprod : ∏ q ∈ Finset.range n, f q = L ^ (n - k₁) * B ^ (n - k₂) := by
    rcases le_total k₁ k₂ with h | h
    · have hn : n = k₂ := max_eq_right h
      have : ∀ q ∈ Finset.range n, f q = if q < k₁ then 1 else L := by
        intro q hq
        have hq2 : q < k₂ := hn ▸ Finset.mem_range.mp hq
        simp only [f]; split_ifs <;> simp_all
      rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const_one, one_mul,
        Finset.prod_const, hn, Nat.sub_self, pow_zero, mul_one]
      congr 1
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp only [Finset.card_range]
      have : (Finset.filter (fun q => q < k₁) (Finset.range k₂)).card = k₁ := by
        rw [show Finset.filter (fun q => q < k₁) (Finset.range k₂) = Finset.range k₁ by
          ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        simp
      omega
    · have hn : n = k₁ := max_eq_left h
      have : ∀ q ∈ Finset.range n, f q = if q < k₂ then 1 else B := by
        intro q hq
        have hq1 : q < k₁ := hn ▸ Finset.mem_range.mp hq
        simp only [f]; split_ifs <;> simp_all
      rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const_one, one_mul,
        Finset.prod_const, hn, Nat.sub_self, pow_zero, one_mul]
      congr 1
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp only [Finset.card_range]
      have : (Finset.filter (fun q => q < k₂) (Finset.range k₁)).card = k₂ := by
        rw [show Finset.filter (fun q => q < k₂) (Finset.range k₁) = Finset.range k₂ by
          ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        simp
      omega
  -- cover by cylinders
  set ext : (Fin n → Fin B × Fin L) → ℕ → Fin B × Fin L :=
    fun x k => if h : k < n then x ⟨k, h⟩ else default
  have hcov : A ⊆ ⋃ x ∈ Sn, {ω | ∀ k < n, ω k = ext x k} := by
    intro ω hω
    refine mem_iUnion₂.mpr ⟨fun k => ω k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ω, hω, fun k => rfl⟩, fun k hk => ?_⟩
    simp [ext, hk]
  have hBL : ((B * L : ℕ) : ℝ≥0∞) ^ n =
      ((L ^ (n - k₁) * B ^ (n - k₂) : ℕ) : ℝ≥0∞) * ((L ^ k₁ * B ^ k₂ : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]; congr 1
    have h1 : n - k₁ + k₁ = n := Nat.sub_add_cancel (le_max_left _ _)
    have h2 : n - k₂ + k₂ = n := Nat.sub_add_cancel (le_max_right _ _)
    calc (B * L) ^ n = L ^ (n - k₁ + k₁) * B ^ (n - k₂ + k₂) := by rw [h1, h2, mul_pow, mul_comm]
      _ = _ := by rw [pow_add, pow_add]; ring
  have hP0 : ((L ^ (n - k₁) * B ^ (n - k₂) : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < L ^ (n - k₁) * B ^ (n - k₂) :=
      Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne B)) _)
    exact_mod_cast this.ne'
  calc bern B L A ≤ bern B L (⋃ x ∈ Sn, {ω | ∀ k < n, ω k = ext x k}) := measure_mono hcov
    _ ≤ ∑ x ∈ Sn, bern B L {ω | ∀ k < n, ω k = ext x k} := measure_biUnion_finset_le _ _
    _ = Sn.card * ((B * L : ℕ) : ℝ≥0∞)⁻¹ ^ n := by
        simp only [bern_cyl, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((L ^ (n - k₁) * B ^ (n - k₂) : ℕ) : ℝ≥0∞) * ((B * L : ℕ) : ℝ≥0∞)⁻¹ ^ n := by
        gcongr; rw [← hprod]; exact_mod_cast hSn
    _ = ((L ^ k₁ * B ^ k₂ : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.inv_pow, hBL, ENNReal.mul_inv (Or.inl hP0) (Or.inl (ENNReal.natCast_ne_top _)),
          ← mul_assoc, ENNReal.mul_inv_cancel hP0 (ENNReal.natCast_ne_top _), one_mul]

end Carpet
end
end Okamoto
