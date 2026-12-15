import Okamoto.Pis5
/-!
# Theorem 11, strict drop: zooming into a dyadic cell

Let `P` be a dyadic cell of length `L ≤ 1` and positive mass, and `k` minimal with
`β^k L ≥ 1`.  Expanding the stationary measure over the words first reaching cost `k`,
only words whose image meets `P` contribute to subsets of `P`.  In the coordinates
`z = β^k (y - t_*)` these words act by `z = b + α x` with `b = β^k (t_w - t_*)` and
`α = ±β^{-e}`, `0 ≤ e ≤ e_max`.  The numbers `b` are algebraic integers whose conjugates
are bounded, so all triples `(b, e, ±)` lie in one finite set independent of `P`.  The
normalized mass of a ball inside `P` around a point of the grid `ℤ/4` is therefore a
nonnegative combination, over this fixed finite set, of masses of balls around algebraic
points.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set NumberField Metric
open scoped ENNReal Classical

lemma preimage_affine_ball {t s : ℝ} (hs : s ≠ 0) (y ρ : ℝ) :
    (fun x => t + s * x) ⁻¹' closedBall y ρ = closedBall ((y - t) / s) (ρ / |s|) := by
  ext x
  simp only [mem_preimage, mem_closedBall, Real.dist_eq]
  rw [le_div_iff₀ (abs_pos.mpr hs), ← abs_mul]
  rw [show (x - (y - t) / s) * s = t + s * x - y by field_simp; ring]

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : AffSys ι}
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

namespace PData
variable {K : Type*} [Field K] [NumberField K] (D : PData S K)

/-- The real number `β`. -/
abbrev bR : ℝ := D.ι0 D.β

/-- A bound for all conjugates of the normalized translations. -/
def Bnd : ℝ := (D.bR + 2) + ∑ φ : K →+* ℂ, 2 * (‖φ D.β‖⁻¹ ^ D.emax * |D.Bσ φ|)

/-- Algebraic integers with all conjugates bounded by `Bnd`. -/
def Bset : Set K := {ξ | IsIntegral ℤ ξ ∧ ∀ φ : K →+* ℂ, ‖φ ξ‖ ≤ D.Bnd}

lemma Bset_finite : D.Bset.Finite := Embeddings.finite_of_norm_le K ℂ D.Bnd

/-- The fixed finite index set: normalized translation, excess cost and sign. -/
def Fidx : Finset (K × ℕ × Bool) :=
  D.Bset_finite.toFinset ×ˢ (Finset.range (D.emax + 1) ×ˢ Finset.univ)

/-- A sign in `ℝ`. -/
def sgnR (s : Bool) : ℝ := if s then -1 else 1

/-- A sign in `K`. -/
def sgnK (s : Bool) : K := if s then -1 else 1

/-- The inverse image of the grid point `i/4` under the map indexed by `τ`. -/
def xpt (i : ℤ) (τ : K × ℕ × Bool) : K := ((i:K) / 4 - τ.1) * (sgnK τ.2.2 * D.β ^ τ.2.1)

/-- The radius scale of the map indexed by `τ`. -/
def scl (τ : K × ℕ × Bool) : ℝ := D.bR ^ τ.2.1

/-- The grid bound. -/
def Mg : ℤ := ⌈4 * D.bR + 5⌉

lemma ι0_sgnK (s : Bool) : D.ι0 (sgnK s) = sgnR s := by cases s <;> simp [sgnK, sgnR]

lemma sgnR_sq (s : Bool) : sgnR s * sgnR s = 1 := by cases s <;> simp [sgnR]

lemma scl_pos (τ : K × ℕ × Bool) : 0 < D.scl τ := pow_pos D.b_pos _

lemma stop_cst_le {k : ℕ} {w : List ι} (hw : isStop D.e k w) : D.cst w ≤ k + D.emax := by
  rcases w.eq_nil_or_concat with h | ⟨v, i, rfl⟩
  · subst h; simp [cst, cost]
  · rw [List.concat_eq_append] at hw ⊢
    have h1 := hw.2 v.length (by simp)
    have e1 : (v ++ [i]).take v.length = v := by simp
    rw [e1] at h1
    have h2 := D.e_le_emax i
    have : D.cst (v ++ [i]) = cost D.e v + D.e i := by
      simp [cst, cost_append, cost]
    rw [this]; unfold cst at *; omega

lemma ι0_βinv_pow (e : ℕ) : D.ι0 (D.β⁻¹ ^ e) = D.bR⁻¹ ^ e := by
  rw [map_pow, map_inv₀]

lemma slp_eq (w : List ι) :
    S.slp w = sgnR (decide (S.slp w < 0)) * D.bR⁻¹ ^ D.cst w := by
  rw [← D.abs_slp w]
  by_cases h : S.slp w < 0
  · simp [sgnR, h, abs_of_neg h]
  · push Not at h; simp [sgnR, not_lt.mpr h, abs_of_nonneg h]

/-- `β^k t_w` for a word of cost at least `k`, as an element of `ℤ[β]`. -/
lemma βk_trnK {k : ℕ} {w : List ι} (hk : k ≤ D.cst w) :
    D.β ^ k * D.trnK w = D.β⁻¹ ^ (D.cst w - k) * D.sK w := by
  have hβ := D.β_ne
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  rw [sK, hj, Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

lemma int_βk_trnK {k : ℕ} {w : List ι} (hk : k ≤ D.cst w) : IsIntegral ℤ (D.β ^ k * D.trnK w) := by
  rw [D.βk_trnK hk]; exact (D.int_βinv.pow _).mul (D.int_sK w)

lemma norm_βk_trnK {k : ℕ} {w : List ι} (hk : k ≤ D.cst w) (he : D.cst w - k ≤ D.emax)
    {φ : K →+* ℂ} (hφ : φ ≠ Complex.ofRealHom.comp D.ι0) :
    ‖φ (D.β ^ k * D.trnK w)‖ ≤ ‖φ D.β‖⁻¹ ^ D.emax * |D.Bσ φ| := by
  rw [D.βk_trnK hk, map_mul, norm_mul, map_pow, map_inv₀, norm_pow, norm_inv]
  have hq := D.pisot φ hφ
  have hq0 : 0 < ‖φ D.β‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr D.β_ne)
  have h1 : ‖φ D.β‖⁻¹ ^ (D.cst w - k) ≤ ‖φ D.β‖⁻¹ ^ D.emax :=
    pow_le_pow_right₀ (one_le_inv₀ hq0 |>.mpr hq.le) he
  exact mul_le_mul h1 ((D.sK_le hφ w).trans (le_abs_self _)) (norm_nonneg _) (by positivity)

lemma Bnd_ge : D.bR + 2 ≤ D.Bnd :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun φ _ => by positivity)

lemma term_le_Bnd (φ : K →+* ℂ) : 2 * (‖φ D.β‖⁻¹ ^ D.emax * |D.Bσ φ|) ≤ D.Bnd := by
  have h := Finset.single_le_sum (f := fun φ : K →+* ℂ => 2 * (‖φ D.β‖⁻¹ ^ D.emax * |D.Bσ φ|))
    (fun φ _ => by positivity) (Finset.mem_univ φ)
  have : 0 ≤ D.bR + 2 := by linarith [D.b_pos]
  unfold Bnd; linarith

/-- **Zooming into a dyadic cell.** The normalized masses of balls in a cell are
nonnegative combinations, over a fixed finite index set, of masses of balls around the
inverse images of one grid point. -/
theorem zoom {n m : ℕ} (hP : 0 < S.nu.real (Okamoto.dyc n m)) :
    ∃ (i : ℤ) (C : K × ℕ × Bool → ℝ) (Λ : ℝ), i ∈ Finset.Icc (-D.Mg) D.Mg ∧ (∀ τ, 0 ≤ C τ) ∧
      1 ≤ Λ ∧ Λ < D.bR ∧ ∀ r, 0 < r → r ≤ 1 / 4 → ∃ a b, a ≤ b ∧
        Icc a b ⊆ Okamoto.dyc n m ∧ 2 ^ n * (b - a) = 2 * r / Λ ∧
        S.nu.real (Icc a b) / S.nu.real (Okamoto.dyc n m) =
          ∑ τ ∈ D.Fidx, C τ * S.nu.real (closedBall (D.ι0 (D.xpt i τ)) (r * D.scl τ)) := by
  set b := D.bR with hbdef
  have hb1 : 1 < b := D.one_lt
  have hb0 : 0 < b := D.b_pos
  set L : ℝ := (2:ℝ)⁻¹ ^ n with hLdef
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2n : (2:ℝ) ^ n * L = 1 := by rw [hLdef, ← mul_pow]; norm_num
  set p0 : ℝ := (m:ℝ) / 2 ^ n with hp0
  have hcell : ∀ y, y ∈ Okamoto.dyc n m ↔ p0 ≤ y ∧ y < p0 + L := by
    intro y
    simp only [Okamoto.dyc, mem_Ico, hp0, hLdef, inv_pow]
    rw [add_div, one_div]
  -- the scale `k`
  have hex : ∃ k : ℕ, 1 ≤ b ^ k * L := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt L⁻¹ hb1
    refine ⟨k, ?_⟩
    have := mul_lt_mul_of_pos_right hk hL0
    rw [inv_mul_cancel₀ hL0.ne'] at this; exact this.le
  set k := Nat.find hex with hkdef
  have hk1 : 1 ≤ b ^ k * L := Nat.find_spec hex
  have hkb : b ^ k * L < b := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero, one_mul]; linarith
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      have e : b ^ k = b * b ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      rw [e, mul_assoc]; nlinarith
  set Λ := b ^ k * L with hΛ
  have hbk : 0 < b ^ k := pow_pos hb0 k
  -- stopping words
  set T := stopSet D.e k with hT
  have hTst : ∀ w ∈ T, isStop D.e k w := fun w hw => (mem_stopSet D.e D.he).mp hw
  set W := T.filter fun w => ∃ x ∈ Icc (0:ℝ) 1, S.wm w x ∈ Okamoto.dyc n m with hW
  have hdec : ∀ E, MeasurableSet E → E ⊆ Okamoto.dyc n m →
      S.nu E = ∑ w ∈ W, ENNReal.ofReal (S.wp w) * S.nu (S.wm w ⁻¹' E) := by
    intro E hE hEP
    rw [S.nu_stop D.e D.he k hE]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnW => ?_
    have : S.nu (S.wm w ⁻¹' E) = 0 := by
      refine measure_mono_null (t := (Icc (0:ℝ) 1)ᶜ) (fun x hx => ?_) S.nu_compl_Icc
      intro hx01
      exact hnW (Finset.mem_filter.mpr ⟨hw, x, hx01, hEP hx⟩)
    rw [this, mul_zero]
  obtain ⟨ws, hwsW⟩ : W.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hdec _ (Okamoto.measurableSet_dyc n m) le_rfl
    rw [h, Finset.sum_empty] at this
    rw [measureReal_def, this] at hP; simp at hP
  obtain ⟨hwsT, xs, hxs01, hxsP⟩ := Finset.mem_filter.mp hwsW
  set ts := S.trn ws with hts
  -- costs and slopes of stopping words
  have hcst : ∀ w ∈ T, k ≤ D.cst w ∧ D.cst w ≤ k + D.emax := fun w hw =>
    ⟨(hTst w hw).1, D.stop_cst_le (hTst w hw)⟩
  have hslp : ∀ w ∈ T, |S.slp w| ≤ (b ^ k)⁻¹ := by
    intro w hw
    rw [D.abs_slp w, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb1.le) (hcst w hw).1
  have hshift : ∀ w ∈ T, ∀ x ∈ Icc (0:ℝ) 1, |S.slp w * x| ≤ (b ^ k)⁻¹ := by
    intro w hw x hx
    rw [abs_mul, abs_of_nonneg hx.1]
    calc |S.slp w| * x ≤ |S.slp w| * 1 := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
      _ ≤ (b ^ k)⁻¹ := by rw [mul_one]; exact hslp w hw
  -- translations of contributing words are close to `ts`
  have htrn : ∀ w ∈ W, |b ^ k * (S.trn w - ts)| ≤ b + 2 := by
    intro w hw
    obtain ⟨hwT, x, hx01, hxP⟩ := Finset.mem_filter.mp hw
    have e1 : S.trn w = S.wm w x - S.slp w * x := by simp [wm]
    have e2 : ts = S.wm ws xs - S.slp ws * xs := by simp [wm, hts]
    have h1 := hshift w hwT x hx01
    have h2 := hshift ws hwsT xs hxs01
    have h3 : |S.wm w x - S.wm ws xs| ≤ L := by
      rw [hcell] at hxP hxsP
      rw [abs_le]; constructor <;> linarith [hxP.1, hxP.2, hxsP.1, hxsP.2]
    have h4 : |S.trn w - ts| ≤ L + 2 * (b ^ k)⁻¹ := by
      rw [e1, e2]
      calc |S.wm w x - S.slp w * x - (S.wm ws xs - S.slp ws * xs)|
          = |(S.wm w x - S.wm ws xs) - S.slp w * x + S.slp ws * xs| := by ring_nf
        _ ≤ |(S.wm w x - S.wm ws xs) - S.slp w * x| + |S.slp ws * xs| := abs_add_le _ _
        _ ≤ |S.wm w x - S.wm ws xs| + |S.slp w * x| + |S.slp ws * xs| := by
            gcongr; exact abs_sub _ _
        _ ≤ L + 2 * (b ^ k)⁻¹ := by linarith
    rw [abs_mul, abs_of_pos hbk]
    calc b ^ k * |S.trn w - ts| ≤ b ^ k * (L + 2 * (b ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left h4 hbk.le
      _ = Λ + 2 := by rw [hΛ, mul_add, ← mul_assoc, mul_comm (b ^ k) 2, mul_assoc,
            mul_inv_cancel₀ hbk.ne', mul_one]
      _ ≤ b + 2 := by linarith
  -- the index of a word
  set τf : List ι → K × ℕ × Bool := fun w =>
    (D.β ^ k * (D.trnK w - D.trnK ws), D.cst w - k, decide (S.slp w < 0)) with hτf
  have hτF : ∀ w ∈ W, τf w ∈ D.Fidx := by
    intro w hw
    have hwT := (Finset.mem_filter.mp hw).1
    obtain ⟨hk1w, hk2w⟩ := hcst w hwT
    obtain ⟨hk1s, hk2s⟩ := hcst ws hwsT
    simp only [Fidx, Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_range,
      Finset.mem_univ, and_true, hτf]
    refine ⟨⟨?_, fun φ => ?_⟩, by omega⟩
    · rw [mul_sub]; exact (D.int_βk_trnK hk1w).sub (D.int_βk_trnK hk1s)
    · by_cases hφ : φ = Complex.ofRealHom.comp D.ι0
      · subst hφ
        have hval : D.ι0 (D.β ^ k * (D.trnK w - D.trnK ws)) = b ^ k * (S.trn w - ts) := by
          simp only [map_mul, map_sub, map_pow, D.ι0_trnK]; rfl
        rw [RingHom.comp_apply, hval]
        show ‖((b ^ k * (S.trn w - ts) : ℝ) : ℂ)‖ ≤ D.Bnd
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (htrn w hw).trans D.Bnd_ge
      · rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ?_
        have h1 := D.norm_βk_trnK hk1w (by omega) hφ
        have h2 := D.norm_βk_trnK hk1s (by omega) hφ
        have := D.term_le_Bnd φ
        linarith
  -- the grid point
  set A := b ^ k * (p0 - ts) with hA
  set i : ℤ := ⌈4 * A⌉ + 1 with hi
  have hA_bd : -(b + 1) ≤ A ∧ A ≤ 1 := by
    have e2 : ts = S.wm ws xs - S.slp ws * xs := by simp [wm, hts]
    have h2 := hshift ws hwsT xs hxs01
    rw [hcell] at hxsP
    rw [abs_le] at h2
    have hl : -(L + (b ^ k)⁻¹) ≤ p0 - ts := by rw [e2]; linarith [hxsP.2, h2.2]
    have hu : p0 - ts ≤ (b ^ k)⁻¹ := by rw [e2]; linarith [hxsP.1, h2.1]
    constructor
    · have := mul_le_mul_of_nonneg_left hl hbk.le
      rw [mul_neg, mul_add, mul_inv_cancel₀ hbk.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_left hu hbk.le
      rwa [mul_inv_cancel₀ hbk.ne'] at this
  have hceil1 : 4 * A ≤ ⌈4 * A⌉ := Int.le_ceil _
  have hceil2 : (⌈4 * A⌉ : ℝ) < 4 * A + 1 := Int.ceil_lt_add_one _
  have hiMg : i ∈ Finset.Icc (-D.Mg) D.Mg := by
    have hM : 4 * b + 5 ≤ (D.Mg : ℝ) := Int.le_ceil _
    rw [Finset.mem_Icc]
    constructor
    · have : (-(D.Mg) : ℝ) ≤ i := by push_cast [hi]; linarith [hA_bd.1]
      exact_mod_cast this
    · have : (i : ℝ) ≤ D.Mg := by push_cast [hi]; linarith [hA_bd.2]
      exact_mod_cast this
  -- coefficients
  set C : K × ℕ × Bool → ℝ := fun τ =>
    (∑ w ∈ W.filter (fun w => τf w = τ), S.wp w) / S.nu.real (Okamoto.dyc n m) with hC
  refine ⟨i, C, Λ, hiMg, fun τ => div_nonneg (Finset.sum_nonneg fun w _ => S.wp_nonneg w) hP.le,
    hk1, hkb, fun r hr hr4 => ?_⟩
  set y0 := ts + (b ^ k)⁻¹ * ((i:ℝ) / 4) with hy0
  set ρ := (b ^ k)⁻¹ * r with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : Icc (y0 - ρ) (y0 + ρ) ⊆ Okamoto.dyc n m := by
    intro y hy
    rw [hcell]
    have hbki : 0 < (b ^ k)⁻¹ := by positivity
    have hiR : (i:ℝ) = ⌈4 * A⌉ + 1 := by push_cast [hi]; ring
    have hpA : p0 = ts + (b ^ k)⁻¹ * A := by
      rw [hA]; field_simp; ring
    have hpL : p0 + L = ts + (b ^ k)⁻¹ * (A + Λ) := by
      have h1 : (b ^ k)⁻¹ * (b ^ k * L) = L := by
        rw [← mul_assoc, inv_mul_cancel₀ hbk.ne', one_mul]
      rw [hΛ, mul_add, h1]; linarith [hpA]
    constructor
    · have : (b ^ k)⁻¹ * A ≤ (b ^ k)⁻¹ * ((i:ℝ) / 4 - r) := by
        apply mul_le_mul_of_nonneg_left _ hbki.le
        rw [hiR]; linarith
      linarith [hy.1]
    · have : (b ^ k)⁻¹ * ((i:ℝ) / 4 + r) < (b ^ k)⁻¹ * (A + Λ) := by
        apply mul_lt_mul_of_pos_left _ hbki
        rw [hiR]; linarith
      linarith [hy.2]
  refine ⟨y0 - ρ, y0 + ρ, by linarith, hsub, ?_, ?_⟩
  · have hinv : (b ^ k)⁻¹ * b ^ k = 1 := inv_mul_cancel₀ hbk.ne'
    rw [eq_div_iff (by positivity), hρ, hΛ]
    linear_combination (2 * r * 2 ^ n * L) * hinv + (2 * r) * h2n
  · have hball : Icc (y0 - ρ) (y0 + ρ) = closedBall y0 ρ := (Real.closedBall_eq_Icc).symm
    rw [measureReal_def, hdec _ measurableSet_Icc hsub, hball]
    rw [ENNReal.toReal_sum fun w _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (S.wp_nonneg _)]
    -- each preimage is a ball around the inverse grid point
    have hpre : ∀ w ∈ W, S.nu.real (S.wm w ⁻¹' closedBall y0 ρ) =
        S.nu.real (closedBall (D.ι0 (D.xpt i (τf w))) (r * D.scl (τf w))) := by
      intro w hw
      have hwT := (Finset.mem_filter.mp hw).1
      have hk1w := (hcst w hwT).1
      have hs0 : S.slp w ≠ 0 := by
        rw [← D.ι0_slpK]; exact (map_ne_zero _).mpr (D.slpK_ne w)
      have hwm : S.wm w = fun x => S.trn w + S.slp w * x := rfl
      rw [hwm, preimage_affine_ball hs0]
      set σ := sgnR (decide (S.slp w < 0)) with hσdef
      set e := D.cst w - k with hedef
      have hsq : σ * σ = 1 := sgnR_sq _
      have hbe : 0 < b ^ e := pow_pos hb0 _
      have h2 : D.bR⁻¹ ^ D.cst w = (b ^ k * b ^ e)⁻¹ := by
        rw [inv_pow, ← pow_add, hedef, Nat.add_sub_cancel' hk1w]
      have hslp' : S.slp w = σ * (b ^ k * b ^ e)⁻¹ := by
        have h1 := D.slp_eq w
        rw [h2] at h1; exact h1
      have habs : |S.slp w| = (b ^ k * b ^ e)⁻¹ := by rw [D.abs_slp w, h2]
      congr 2
      · -- the centre
        have hR : D.ι0 (D.xpt i (τf w)) = ((i:ℝ) / 4 - b ^ k * (S.trn w - ts)) * (σ * b ^ e) := by
          simp only [xpt, hτf, map_mul, map_sub, map_div₀, map_intCast, map_pow, D.ι0_trnK,
            D.ι0_sgnK, map_ofNat]
          rfl
        rw [hR, hslp', hy0]
        have hbkinv : b ^ k * (b ^ k)⁻¹ = 1 := mul_inv_cancel₀ hbk.ne'
        have hσ0 : σ ≠ 0 := by intro h; rw [h, zero_mul] at hsq; norm_num at hsq
        rw [div_eq_iff (mul_ne_zero hσ0 (inv_ne_zero (mul_pos hbk hbe).ne'))]
        have hkey : b ^ e * (b ^ k * b ^ e)⁻¹ = (b ^ k)⁻¹ := by field_simp
        calc ts + (b ^ k)⁻¹ * ((i:ℝ) / 4) - S.trn w
            = ((i:ℝ) / 4 - b ^ k * (S.trn w - ts)) * (b ^ k)⁻¹ := by
              linear_combination (S.trn w - ts) * hbkinv
          _ = ((i:ℝ) / 4 - b ^ k * (S.trn w - ts)) * (σ * σ) * (b ^ e * (b ^ k * b ^ e)⁻¹) := by
              rw [hsq, hkey, mul_one]
          _ = _ := by ring
      · -- the radius
        rw [habs, hρ]
        show (b ^ k)⁻¹ * r / (b ^ k * b ^ e)⁻¹ = r * b ^ e
        field_simp
    rw [Finset.sum_congr rfl fun w hw => by rw [← measureReal_def, hpre w hw]]
    rw [← Finset.sum_fiberwise_of_maps_to (g := τf) (t := D.Fidx) hτF]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hC]
    simp only
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [(Finset.mem_filter.mp hw).2]

end PData
end AffSys
end
end Okamoto.Info
