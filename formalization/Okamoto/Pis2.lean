import Okamoto.Pis1
import Okamoto.PisotFamily
/-!
# Theorem 11, strict drop: Pisot structure of an affine system

An affine system has a Pisot structure if, inside a number field `K` with a real embedding
`ι₀`, its translations are algebraic integers, its slopes are `±β^{-e_i}` for a Pisot unit
`β`, and `p_i = |l_i| / Z` with `Z = ι₀ ζ` while every other conjugate of `ζ` has modulus larger
than the number of letters.  Translations of words then satisfy `β^{ℓ(w)} t_w ∈ ℤ[β]` with
bounded conjugates, and the points reachable from an algebraic point by inverse branches form
a finite set.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set NumberField
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

/-- A Pisot structure of an affine system. -/
structure PData (K : Type*) [Field K] [NumberField K] where
  ι0 : K →+* ℝ
  β : K
  U : ι → K
  e : ι → ℕ
  sg : ι → Bool
  ζ : K
  int_β : IsIntegral ℤ β
  int_βinv : IsIntegral ℤ β⁻¹
  int_U : ∀ i, IsIntegral ℤ (U i)
  one_lt : 1 < ι0 β
  pisot : ∀ σ : K →+* ℂ, σ ≠ Complex.ofRealHom.comp ι0 → ‖σ β‖ < 1
  he : ∀ i, 1 ≤ e i
  hu : ∀ i, S.u i = ι0 (U i)
  hl : ∀ i, S.l i = ι0 ((if sg i then -1 else 1) * β⁻¹ ^ e i)
  hp : ∀ i, S.p i * ι0 ζ = |S.l i|
  hζ : ∀ σ : K →+* ℂ, σ ≠ Complex.ofRealHom.comp ι0 → (Fintype.card ι : ℝ) < ‖σ ζ‖
  exists_σ : ∃ σ : K →+* ℂ, σ ≠ Complex.ofRealHom.comp ι0

/-- Points of `[0,1]` mapped to `x` by some word. -/
def Reach (x : ℝ) : Set ℝ := {y | y ∈ Icc (0:ℝ) 1 ∧ ∃ w : List ι, S.wm w y = x}

namespace PData

variable {S} {K : Type*} [Field K] [NumberField K] (D : PData S K)

/-- The slope of a letter in `K`. -/
def Λ (i : ι) : K := (if D.sg i then -1 else 1) * D.β⁻¹ ^ D.e i

/-- Translation of a word in `K`. -/
def trnK : List ι → K
  | [] => 0
  | i :: w => D.U i + D.Λ i * trnK w

/-- The cost of a word. -/
def cst (w : List ι) : ℕ := cost D.e w

lemma β_ne : D.β ≠ 0 := by
  intro h; have := D.one_lt; rw [h, map_zero] at this; linarith

lemma ι0_trnK (w : List ι) : D.ι0 (D.trnK w) = S.trn w := by
  induction w with
  | nil => simp [trnK, trn]
  | cons i w ih => simp only [trnK, trn, map_add, map_mul, ih, ← D.hu, Λ, ← D.hl]

lemma Λ_ne (i : ι) : D.Λ i ≠ 0 := by
  unfold Λ; have := D.β_ne; split_ifs <;> simp [this]

lemma abs_l (i : ι) : |S.l i| = (D.ι0 D.β)⁻¹ ^ D.e i := by
  rw [D.hl i, map_mul, map_pow, map_inv₀]
  have hb : 0 < D.ι0 D.β := by linarith [D.one_lt]
  split_ifs <;> simp [abs_of_pos hb]

lemma abs_slp (w : List ι) : |S.slp w| = (D.ι0 D.β)⁻¹ ^ D.cst w := by
  induction w with
  | nil => simp [slp, cst, cost]
  | cons i w ih =>
    simp only [slp, abs_mul, ih, D.abs_l, cst, cost_cons, pow_add]

/-- `β^{ℓ(w)} t_w`. -/
def sK (w : List ι) : K := D.β ^ D.cst w * D.trnK w

lemma sK_cons (i : ι) (w : List ι) :
    D.sK (i :: w) = D.β ^ D.cst (i :: w) * D.U i +
      (if D.sg i then -1 else 1) * D.sK w := by
  have hβ := D.β_ne
  have key : D.β ^ (D.e i + cost D.e w) * D.β⁻¹ ^ D.e i = D.β ^ cost D.e w := by
    rw [pow_add, inv_pow, mul_comm (D.β ^ D.e i), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hβ),
      mul_one]
  simp only [sK, trnK, cst, cost_cons, Λ]
  rw [mul_add]
  congr 1
  rw [← key]; ring

lemma int_βpow (n : ℕ) : IsIntegral ℤ (D.β ^ n) := D.int_β.pow n

lemma int_sK (w : List ι) : IsIntegral ℤ (D.sK w) := by
  induction w with
  | nil => simp [sK, trnK, isIntegral_zero]
  | cons i w ih =>
    rw [sK_cons]
    refine ((D.int_βpow _).mul (D.int_U i)).add ?_
    split_ifs
    · exact (isIntegral_one.neg).mul ih
    · exact isIntegral_one.mul ih

/-- The largest conjugate of the letter translations. -/
def Umax (σ : K →+* ℂ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => ‖σ (D.U i)‖

lemma U_le (σ : K →+* ℂ) (i : ι) : ‖σ (D.U i)‖ ≤ D.Umax σ :=
  Finset.le_sup' (fun i => ‖σ (D.U i)‖) (Finset.mem_univ i)

lemma Umax_nonneg (σ : K →+* ℂ) : 0 ≤ D.Umax σ := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact (norm_nonneg _).trans (D.U_le σ i)

/-- The conjugate bound. -/
def Bσ (σ : K →+* ℂ) : ℝ := D.Umax σ / (1 - ‖σ D.β‖)

/-- **Conjugates of `β^{ℓ(w)} t_w` are bounded.** -/
lemma sK_le {σ : K →+* ℂ} (hσ : σ ≠ Complex.ofRealHom.comp D.ι0) (w : List ι) :
    ‖σ (D.sK w)‖ ≤ D.Bσ σ := by
  set q := ‖σ D.β‖
  have hq : q < 1 := D.pisot σ hσ
  have hq0 : 0 ≤ q := norm_nonneg _
  have h1q : 0 < 1 - q := by linarith
  have hM := D.Umax_nonneg σ
  suffices h : ‖σ (D.sK w)‖ ≤ D.Umax σ * ((q - q ^ (D.cst w + 1)) / (1 - q)) by
    refine h.trans ?_
    unfold Bσ
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ h1q.le
    have : 0 ≤ q ^ (D.cst w + 1) := pow_nonneg hq0 _
    nlinarith
  induction w with
  | nil => simp [sK, trnK, cst, cost]
  | cons i w ih =>
    rw [sK_cons, map_add, map_mul, map_mul, map_pow]
    have hsg : ‖σ (if D.sg i then -1 else 1)‖ = 1 := by split_ifs <;> simp
    have ht := norm_add_le (σ D.β ^ D.cst (i :: w) * σ (D.U i))
      (σ (if D.sg i then -1 else 1) * σ (D.sK w))
    rw [norm_mul, norm_mul, norm_pow, hsg, one_mul] at ht
    have hl : D.cst w + 1 ≤ D.cst (i :: w) := by
      simp only [cst, cost_cons]; have := D.he i; omega
    have hpow : q ^ D.cst (i :: w) ≤ q ^ (D.cst w + 1) := pow_le_pow_of_le_one hq0 hq.le hl
    have hpow' : q ^ (D.cst (i :: w) + 1) ≤ q ^ (D.cst w + 2) :=
      pow_le_pow_of_le_one hq0 hq.le (by omega)
    have h2 := mul_le_mul_of_nonneg_left (D.U_le σ i) (pow_nonneg hq0 (D.cst (i :: w)))
    have e : D.Umax σ * ((q - q ^ (D.cst w + 2)) / (1 - q)) =
        D.Umax σ * ((q - q ^ (D.cst w + 1)) / (1 - q)) + q ^ (D.cst w + 1) * D.Umax σ := by
      field_simp; ring
    have h3 : D.Umax σ * ((q - q ^ (D.cst w + 2)) / (1 - q)) ≤
        D.Umax σ * ((q - q ^ (D.cst (i :: w) + 1)) / (1 - q)) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) h1q.le) hM
    nlinarith

/-- Slope of a word in `K`. -/
def slpK (w : List ι) : K := (w.map D.Λ).prod

lemma ι0_slpK (w : List ι) : D.ι0 (D.slpK w) = S.slp w := by
  induction w with
  | nil => simp [slpK, slp]
  | cons i w ih =>
    simp only [slpK, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    rw [ih, slp, Λ, ← D.hl]

lemma slpK_sign (w : List ι) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ D.slpK w = ε * D.β⁻¹ ^ D.cst w := by
  induction w with
  | nil => exact ⟨1, Or.inl rfl, by simp [slpK, cst, cost]⟩
  | cons i w ih =>
    obtain ⟨ε, hε, he⟩ := ih
    refine ⟨(if D.sg i then -1 else 1) * ε, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> split_ifs <;> simp
    · simp only [slpK, List.map_cons, List.prod_cons] at he ⊢
      rw [he, Λ]; simp only [cst, cost_cons, pow_add]; ring

lemma slpK_ne (w : List ι) : D.slpK w ≠ 0 := by
  obtain ⟨ε, hε, he⟩ := D.slpK_sign w
  rw [he]
  refine mul_ne_zero ?_ (pow_ne_zero _ (inv_ne_zero D.β_ne))
  rcases hε with rfl | rfl <;> norm_num

lemma slpK_inv (w : List ι) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ (D.slpK w)⁻¹ = ε * D.β ^ D.cst w := by
  obtain ⟨ε, hε, he⟩ := D.slpK_sign w
  refine ⟨ε, hε, ?_⟩
  rw [he, mul_inv, inv_pow, inv_inv]
  congr 1
  rcases hε with rfl | rfl <;> norm_num

lemma int_slpK_inv (w : List ι) : IsIntegral ℤ (D.slpK w)⁻¹ := by
  obtain ⟨ε, hε, he⟩ := D.slpK_inv w
  rw [he]
  refine IsIntegral.mul ?_ (D.int_βpow _)
  rcases hε with rfl | rfl
  · exact isIntegral_one
  · exact isIntegral_one.neg

lemma int_trnK (w : List ι) : IsIntegral ℤ (D.trnK w) := by
  have : D.trnK w = D.β⁻¹ ^ D.cst w * D.sK w := by
    rw [sK, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ D.β_ne), one_mul]
  rw [this]; exact (D.int_βinv.pow _).mul (D.int_sK w)

lemma norm_trn_div {σ : K →+* ℂ} (hσ : σ ≠ Complex.ofRealHom.comp D.ι0) (w : List ι) :
    ‖σ (D.trnK w * (D.slpK w)⁻¹)‖ ≤ D.Bσ σ := by
  obtain ⟨ε, hε, he⟩ := D.slpK_inv w
  have : D.trnK w * (D.slpK w)⁻¹ = ε * D.sK w := by rw [he, sK]; ring
  rw [this, map_mul, norm_mul]
  have hε1 : ‖σ ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  rw [hε1, one_mul]; exact D.sK_le hσ w

lemma norm_slpK_inv_le {σ : K →+* ℂ} (hσ : σ ≠ Complex.ofRealHom.comp D.ι0) (w : List ι) :
    ‖σ (D.slpK w)⁻¹‖ ≤ 1 := by
  obtain ⟨ε, hε, he⟩ := D.slpK_inv w
  rw [he, map_mul, norm_mul, map_pow, norm_pow]
  have hε1 : ‖σ ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  rw [hε1, one_mul]
  exact pow_le_one₀ (norm_nonneg _) (D.pisot σ hσ).le

/-! ### Points reached by inverse branches -/

/-- **Finitely many points are reachable from an algebraic point.** -/
theorem reach_finite {ξ : K} {d : ℕ} (hd : 0 < d) (hint : IsIntegral ℤ ((d:K) * ξ)) :
    (S.Reach (D.ι0 ξ)).Finite := by
  classical
  set Bnd : ℝ := d * (1 + ∑ φ : K →+* ℂ, (‖φ ξ‖ + |D.Bσ φ|))
  have hfin := NumberField.Embeddings.finite_of_norm_le K ℂ Bnd
  refine (hfin.image fun z => D.ι0 z / d).subset ?_
  rintro y ⟨hy, w, hw⟩
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdK : (d:K) ≠ 0 := by exact_mod_cast hd.ne'
  set η : K := (ξ - D.trnK w) * (D.slpK w)⁻¹
  have hslp : S.slp w ≠ 0 := by rw [← D.ι0_slpK]; exact (map_ne_zero _).mpr (D.slpK_ne w)
  have hyη : D.ι0 η = y := by
    simp only [η, map_mul, map_sub, map_inv₀, D.ι0_trnK, D.ι0_slpK]
    rw [← hw, wm]; field_simp; ring
  refine ⟨(d:K) * η, ⟨?_, fun φ => ?_⟩, ?_⟩
  · have : (d:K) * η = ((d:K) * ξ) * (D.slpK w)⁻¹ - ((d:K) * D.trnK w) * (D.slpK w)⁻¹ := by
      simp only [η]; ring
    rw [this]
    refine (hint.mul (D.int_slpK_inv w)).sub ?_
    have hdi : IsIntegral ℤ (d:K) := by
      have := isIntegral_algebraMap (R := ℤ) (A := K) (x := (d:ℤ))
      simpa using this
    exact (hdi.mul (D.int_trnK w)).mul (D.int_slpK_inv w)
  · have hBnd : ‖φ ξ‖ + |D.Bσ φ| ≤ ∑ φ : K →+* ℂ, (‖φ ξ‖ + |D.Bσ φ|) :=
      Finset.single_le_sum (f := fun φ => ‖φ ξ‖ + |D.Bσ φ|)
        (fun φ _ => add_nonneg (norm_nonneg _) (abs_nonneg _)) (Finset.mem_univ φ)
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    by_cases hφ : φ = Complex.ofRealHom.comp D.ι0
    · subst hφ
      have : ‖(Complex.ofRealHom.comp D.ι0) η‖ = |y| := by
        rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
          hyη]
      rw [this, abs_of_nonneg hy.1]
      have := add_nonneg (norm_nonneg ((Complex.ofRealHom.comp D.ι0) ξ))
        (abs_nonneg (D.Bσ (Complex.ofRealHom.comp D.ι0)))
      linarith [hy.2]
    · have e : η = ξ * (D.slpK w)⁻¹ - D.trnK w * (D.slpK w)⁻¹ := by simp only [η]; ring
      rw [e, map_sub, map_mul]
      have h1 := D.norm_trn_div hφ w
      have h2 := D.norm_slpK_inv_le hφ w
      calc ‖φ ξ * φ (D.slpK w)⁻¹ - φ (D.trnK w * (D.slpK w)⁻¹)‖
          ≤ ‖φ ξ‖ * ‖φ (D.slpK w)⁻¹‖ + D.Bσ φ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]; linarith
        _ ≤ ‖φ ξ‖ * 1 + |D.Bσ φ| := by
            gcongr
            · exact le_abs_self _
        _ ≤ 1 + ∑ φ : K →+* ℂ, (‖φ ξ‖ + |D.Bσ φ|) := by linarith
  · show D.ι0 ((d:K) * η) / d = y
    rw [map_mul, map_natCast, hyη]; field_simp

end PData
end AffSys
end
end Okamoto.Info
