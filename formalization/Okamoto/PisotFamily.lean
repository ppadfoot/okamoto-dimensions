import Okamoto.PisotError

/-! # Theorem 11, the explicit Pisot family

For `m ≥ 2` let `a_m ∈ (1/2, 1)` solve `a + a² + ⋯ + a^m = 1`.  Then
`β = 1/a_m` satisfies `β^{m+1} - 2β^m + 1 = 0`, so `a = β^{-1}` and
`2a - 1 = β^{-(m+1)}`.  Every other root `z` of this polynomial with `|z| ≥ 1`
equals `β`: from `z^m = z^{m-1} + ⋯ + 1` we get `|z| ≤ β`, from
`|2 - z| = |z|^{-m} ≥ 2 - |z|` we get `|z| ∉ (1, β)`, and equality forces `z`
to be a positive real.  Hence `β` is a Pisot number, `ℚ(β)` satisfies the
hypotheses of the Pisot error bound, and the `a_m` decrease strictly to `1/2`. -/

namespace Okamoto
noncomputable section
open Real Finset NumberField Polynomial
open scoped ComplexConjugate

/-- `g_m(r) = ∑_{i=1}^m r^{-i}`. -/
def gsum (m : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range m, (r^(i+1))⁻¹

lemma gsum_strictAnti {m : ℕ} (hm : 1 ≤ m) : StrictAntiOn (gsum m) (Set.Ioi 0) := by
  intro r hr s hs hrs
  have hr0 : (0:ℝ) < r := hr
  refine Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hm⟩ fun i _ => ?_
  exact inv_strictAnti₀ (pow_pos hr0 _) (pow_lt_pow_left₀ hrs hr0.le (by omega))

lemma gsum_cont (m : ℕ) : ContinuousOn (gsum m) (Set.Ioi 0) := by
  unfold gsum
  exact continuousOn_finset_sum _ fun i _ =>
    ((continuous_pow (i+1)).continuousOn).inv₀ fun r hr => (pow_pos hr _).ne'

lemma gsum_one (m : ℕ) : gsum m 1 = m := by simp [gsum]

lemma gsum_two (m : ℕ) : gsum m 2 = 1 - 1/2^m := by
  induction m with
  | zero => simp [gsum]
  | succ m ih =>
    unfold gsum at ih ⊢
    rw [sum_range_succ, ih, pow_succ]; field_simp; ring

/-- The real root `β_m ∈ (1, 2)` with `g_m(β_m) = 1`. -/
lemma exists_beta {m : ℕ} (hm : 2 ≤ m) : ∃ β : ℝ, 1 < β ∧ β < 2 ∧ gsum m β = 1 := by
  have hc : ContinuousOn (gsum m) (Set.Icc 1 2) :=
    (gsum_cont m).mono fun r hr => lt_of_lt_of_le one_pos hr.1
  have h1 : gsum m 2 ≤ 1 := by
    rw [gsum_two]; have : (0:ℝ) < 1/2^m := by positivity
    linarith
  have h2 : 1 ≤ gsum m 1 := by rw [gsum_one]; exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨β, hβ, hg⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2) hc ⟨h1, h2⟩
  refine ⟨β, ?_, ?_, hg⟩
  · rcases hβ.1.lt_or_eq with h | h
    · exact h
    · subst h; rw [gsum_one] at hg
      have : (m:ℝ) ≥ 2 := by exact_mod_cast hm
      linarith
  · rcases hβ.2.lt_or_eq with h | h
    · exact h
    · subst h; rw [gsum_two] at hg
      have : (0:ℝ) < 1/2^m := by positivity
      linarith

/-- `β^m = β^{m-1} + ⋯ + 1` from `g_m(β) = 1`. -/
lemma pow_eq_geom {m : ℕ} {β : ℝ} (hβ : 0 < β) (hg : gsum m β = 1) :
    β^m = ∑ i ∈ range m, β^i := by
  have e : ∑ i ∈ range m, β^i = β^m * gsum m β := by
    unfold gsum
    rw [mul_sum]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show β^m = β^(m - 1 - i) * β^(i+1) by rw [← pow_add]; congr 1; omega]
    field_simp
  rw [e, hg, mul_one]

lemma poly_beta {m : ℕ} {β : ℝ} (hβ : 0 < β) (hg : gsum m β = 1) :
    β^(m+1) - 2*β^m + 1 = 0 := by
  have h := pow_eq_geom hβ hg
  have hgeom := geom_sum_mul β m
  rw [← h] at hgeom
  rw [pow_succ]; linarith

/-- Equality in `|2 - z| ≥ 2 - |z|` forces `z` to be a nonnegative real. -/
lemma eq_norm_of_norm_sub {z : ℂ} (h : ‖2 - z‖ = 2 - ‖z‖) : z = (‖z‖ : ℂ) := by
  have h1 := Complex.sq_norm (2 - z)
  have h2 := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at h1
  rw [Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat] at h1
  have hre : z.re = ‖z‖ := by nlinarith
  have him : z.im = 0 := by nlinarith
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- **Root analysis**: a root `z ≠ 1` of `z^{m+1} - 2z^m + 1` with `|z| ≥ 1` is `β`. -/
theorem root_eq_beta {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ1 : 1 < β) (hg : gsum m β = 1) {z : ℂ}
    (hz : z^(m+1) - 2*z^m + 1 = 0) (hz1 : z ≠ 1) (hn : 1 ≤ ‖z‖) : z = β := by
  set r := ‖z‖ with hr
  have hr0 : 0 < r := by linarith
  have hβ0 : 0 < β := by linarith
  -- `z^m = ∑_{i<m} z^i`
  have hgeom := geom_sum_mul z m
  have hzm : z^m = ∑ i ∈ range m, z^i := by
    have h1 : (z - 1) * (z^m - ∑ i ∈ range m, z^i) = 0 := by
      have : (z - 1) * (z^m - ∑ i ∈ range m, z^i) = z^(m+1) - 2*z^m + 1 := by
        rw [mul_sub, mul_comm (z - 1) (∑ i ∈ range m, z^i), hgeom, pow_succ]; ring
      rw [this, hz]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h) hz1
    · exact sub_eq_zero.mp h
  -- `|z| ≤ β`
  have hle : gsum m r ≥ 1 := by
    have hn' : r^m ≤ ∑ i ∈ range m, r^i := by
      rw [hr, ← norm_pow, hzm]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_pow]
    have e := pow_eq_geom (m := m) hr0
    have e2 : ∑ i ∈ range m, r^i = r^m * gsum m r := by
      unfold gsum
      rw [mul_sum, ← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show r^m = r^(m - 1 - i) * r^(i+1) by rw [← pow_add]; congr 1; omega]
      field_simp
    rw [e2] at hn'
    have hrm : 0 < r^m := pow_pos hr0 m
    by_contra hlt; push Not at hlt
    nlinarith
  have hrβ : r ≤ β := by
    by_contra hlt; push Not at hlt
    have := gsum_strictAnti (by omega : 1 ≤ m) hβ0 (show (0:ℝ) < r from hr0) hlt
    linarith
  -- `|2 - z| = r^{-m}`
  have h2z : ‖2 - z‖ * r^m = 1 := by
    have : z^m * (2 - z) = 1 := by linear_combination -hz
    have h := congrArg norm this
    rw [norm_mul, norm_pow, norm_one] at h
    rw [hr]; linarith
  have htri : 2 - r ≤ ‖2 - z‖ := by
    have := norm_sub_norm_le (2:ℂ) z
    simp only [Complex.norm_ofNat] at this; linarith
  -- the polynomial is negative on `(1, β)`
  rcases hn.lt_or_eq with h1 | h1
  · rcases hrβ.lt_or_eq with h2 | h2
    · exfalso
      have hg' : 1 < gsum m r := by
        have := gsum_strictAnti (by omega : 1 ≤ m) (show (0:ℝ) < r from hr0) hβ0 h2
        linarith
      have e : ∑ i ∈ range m, r^i = r^m * gsum m r := by
        unfold gsum
        rw [mul_sum, ← sum_range_reflect]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        rw [show r^m = r^(m - 1 - i) * r^(i+1) by rw [← pow_add]; congr 1; omega]
        field_simp
      have hgr := geom_sum_mul r m
      rw [e] at hgr
      have hrm : 0 < r^m := pow_pos hr0 m
      -- `r^m (2 - r) > 1`
      have hpos : 0 < r^m * (r - 1) * (gsum m r - 1) :=
        mul_pos (mul_pos hrm (by linarith)) (by linarith)
      have hp : 1 < r^m * (2 - r) := by nlinarith
      have hm2 := mul_le_mul_of_nonneg_right htri hrm.le
      nlinarith
    · -- `|z| = β`
      have hp := poly_beta hβ0 hg
      have hβm : 0 < β^m := pow_pos hβ0 m
      have heq : ‖2 - z‖ = 2 - r := by
        rw [h2] at h2z ⊢
        have : β^m * (2 - β) = 1 := by rw [pow_succ] at hp; linarith
        nlinarith
      have := eq_norm_of_norm_sub heq
      rw [this, ← hr, h2]
  · exfalso
    have heq : ‖2 - z‖ = 2 - r := by rw [← h1] at h2z ⊢; simp at h2z ⊢; linarith
    have := eq_norm_of_norm_sub heq
    rw [← hr, ← h1] at this
    exact hz1 (by rw [this]; simp)

lemma isIntegral_of_root {A : Type*} [CommRing A] (m : ℕ) (x : A)
    (h : x^(m+1) - 2*x^m + 1 = 0) : IsIntegral ℤ x := by
  refine ⟨Polynomial.X^(m+1) + (Polynomial.C (-2) * Polynomial.X^m + 1), monic_X_pow_add ?_, ?_⟩
  · have : degree (Polynomial.C (-2 : ℤ) * Polynomial.X^m + 1) ≤ m := by
      compute_degree; exact le_rfl
    exact this.trans_lt (by exact_mod_cast Nat.lt_succ_self m)
  · simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_one]
    simp
    linear_combination h

/-- The real root `β_m` (defined as `2` for `m < 2`). -/
def βm (m : ℕ) : ℝ := if h : 2 ≤ m then Classical.choose (exists_beta h) else 2

/-- The parameter `a_m = 1/β_m`. -/
def am (m : ℕ) : ℝ := 1 / βm m

lemma βm_spec {m : ℕ} (hm : 2 ≤ m) : 1 < βm m ∧ βm m < 2 ∧ gsum m (βm m) = 1 := by
  rw [βm, dif_pos hm]; exact Classical.choose_spec (exists_beta hm)

lemma am_sum {m : ℕ} (hm : 2 ≤ m) : ∑ i ∈ range m, am m ^ (i+1) = 1 := by
  have h := (βm_spec hm).2.2
  unfold gsum at h; rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [am, one_div, inv_pow]

lemma am_bounds {m : ℕ} (hm : 2 ≤ m) : 1/2 < am m ∧ am m < 1 := by
  obtain ⟨h1, h2, -⟩ := βm_spec hm
  unfold am
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; exact h1

/-- `a_m` is the only root of `a + ⋯ + a^m = 1` in `(0, ∞)`. -/
lemma am_unique {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a) (hs : ∑ i ∈ range m, a^(i+1) = 1) :
    a = am m := by
  obtain ⟨h1, -, hg⟩ := βm_spec hm
  have hga : gsum m (1/a) = 1 := by
    have e : gsum m (1/a) = ∑ i ∈ range m, a^(i+1) := by
      unfold gsum; refine sum_congr rfl fun i _ => ?_
      rw [one_div, inv_pow, inv_inv]
    rw [e, hs]
  have : 1/a = βm m := (gsum_strictAnti (by omega : 1 ≤ m)).injOn
    (show (0:ℝ) < 1/a by positivity) (show (0:ℝ) < βm m by linarith) (hga.trans hg.symm)
  rw [am, ← this, one_div_one_div]

/-- The `a_m` decrease strictly. -/
lemma am_strictAnti {m : ℕ} (hm : 2 ≤ m) : am (m+1) < am m := by
  obtain ⟨h1, -, hg⟩ := βm_spec hm
  obtain ⟨h1', -, hg'⟩ := βm_spec (by omega : 2 ≤ m+1)
  have hlt : βm m < βm (m+1) := by
    by_contra hle; push Not at hle
    have hmono := (gsum_strictAnti (by omega : 1 ≤ m+1)).antitoneOn
      (show (0:ℝ) < βm (m+1) by linarith) (show (0:ℝ) < βm m by linarith) hle
    have e : gsum (m+1) (βm m) = gsum m (βm m) + (βm m ^ (m+1))⁻¹ := by
      unfold gsum; rw [sum_range_succ]
    have : (0:ℝ) < (βm m ^ (m+1))⁻¹ := by have := pow_pos (show (0:ℝ) < βm m by linarith) (m+1)
                                          positivity
    linarith
  unfold am
  exact one_div_lt_one_div_of_lt (by linarith) hlt

/-- `2 a_m - 1 = a_m^{m+1}`. -/
lemma am_rel {m : ℕ} (hm : 2 ≤ m) : 2 * am m - 1 = am m ^ (m+1) := by
  obtain ⟨h1, -, hg⟩ := βm_spec hm
  have hp := poly_beta (show 0 < βm m by linarith) hg
  have hb0 : 0 < βm m := by linarith
  have hk : βm m ^ m * (2 - βm m) = 1 := by rw [pow_succ] at hp; linarith
  have key : (2 * (1 / βm m) - 1) * βm m ^ (m+1) = 1 := by
    rw [pow_succ]
    have : (2 * (1 / βm m) - 1) * (βm m ^ m * βm m) = βm m ^ m * (2 - βm m) := by
      field_simp
    rw [this, hk]
  unfold am
  rw [div_pow, one_pow]
  exact eq_div_of_mul_eq (pow_pos hb0 _).ne' key

lemma am_le_am2 {m : ℕ} (hm : 2 ≤ m) : am m ≤ am 2 := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (am_strictAnti hk).le.trans ih

/-- The `a_m` accumulate at `1/2`. -/
lemma am_tendsto : Filter.Tendsto am Filter.atTop (nhds (1/2)) := by
  have h2 := am_bounds (le_refl 2)
  set q := am 2
  have hq0 : 0 ≤ q := by linarith [h2.1]
  have hqt : Filter.Tendsto (fun m : ℕ => 1/2 + q^(m+1)/2) Filter.atTop (nhds (1/2)) := by
    have h0 : Filter.Tendsto (fun m : ℕ => q^(m+1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 h2.2).comp (Filter.tendsto_add_atTop_nat 1)
    have := (h0.div_const 2).const_add (1/2)
    rwa [zero_div, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqt ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact (am_bounds hm).1.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hr := am_rel hm
    have hb := am_bounds hm
    have hle : am m ≤ q := am_le_am2 hm
    have : am m ^ (m+1) ≤ q^(m+1) := pow_le_pow_left₀ (by linarith [hb.1]) hle _
    linarith

section NumberFieldSetup

variable {m : ℕ} (hm : 2 ≤ m)

/-- `ℚ(β_m)` as a subfield of `ℝ`. -/
abbrev Km (m : ℕ) := IntermediateField.adjoin ℚ ({βm m} : Set ℝ)

include hm in
lemma βm_poly : βm m ^ (m+1) - 2 * βm m ^ m + 1 = 0 := by
  obtain ⟨h1, -, hg⟩ := βm_spec hm
  exact poly_beta (by linarith) hg

include hm in
lemma Km_fd : FiniteDimensional ℚ (Km m) :=
  IntermediateField.adjoin.finiteDimensional
    ((isIntegral_of_root m (βm m) (βm_poly hm)).tower_top)

/-- The generator `β ∈ ℚ(β)`. -/
def βK (m : ℕ) : Km m := IntermediateField.AdjoinSimple.gen ℚ (βm m)

/-- The real embedding. -/
def ιK (m : ℕ) : Km m →+* ℝ := algebraMap (Km m) ℝ

lemma ιK_βK : ιK m (βK m) = βm m := IntermediateField.AdjoinSimple.algebraMap_gen ℚ (βm m)

include hm in
lemma βK_poly : βK m ^ (m+1) - 2 * βK m ^ m + 1 = 0 := by
  apply (ιK m).injective
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat, ιK_βK]
  exact βm_poly hm

include hm in
/-- **`β_m` is a Pisot number**: every embedding other than the real one sends it
into the open unit disc. -/
theorem βK_pisot (σ : Km m →+* ℂ) (hσ : σ ≠ Complex.ofRealHom.comp (ιK m)) : ‖σ (βK m)‖ < 1 := by
  by_contra hge; push Not at hge
  obtain ⟨h1, -, hg⟩ := βm_spec hm
  have hz : (σ (βK m))^(m+1) - 2 * (σ (βK m))^m + 1 = 0 := by
    have := congrArg σ (βK_poly hm)
    simpa [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] using this
  have hz1 : σ (βK m) ≠ 1 := by
    intro h
    have : βK m = 1 := σ.injective (by rw [h, map_one])
    have := congrArg (ιK m) this
    rw [ιK_βK, map_one] at this; linarith
  have heq := root_eq_beta hm h1 hg hz hz1 hge
  apply hσ
  have hext := IntermediateField.adjoin_algHom_ext ℚ (φ₁ := σ.toRatAlgHom)
    (φ₂ := (Complex.ofRealHom.comp (ιK m)).toRatAlgHom) (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change σ (βK m) = Complex.ofRealHom (ιK m (βK m))
      rw [heq, ιK_βK]; rfl)
  ext x
  exact congrArg (fun f : Km m →ₐ[ℚ] ℂ => f x) hext

include hm in
/-- **Theorem 11** for the explicit family: at `a_m` the two-sided error
`0 ≤ U_N - dim_H G_{a_m} ≤ log (C_m (N+1)) / (N log (1/a_m))` holds with an
explicit constant `C_m = C_β ≥ 1`. -/
theorem am_error : ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    0 ≤ UN (am m) N - hdim (am m) ∧
      UN (am m) N - hdim (am m) ≤ log (C * (N + 1)) / (N * log (1 / am m)) := by
  haveI := Km_fd hm
  haveI : NumberField (Km m) := ⟨⟩
  obtain ⟨h1, -, hg⟩ := βm_spec hm
  have hint : IsIntegral ℤ (βK m) := isIntegral_of_root m _ (βK_poly hm)
  have hb : 1 < βm m := h1
  have hau : am m * βm m ^ 1 = 1 := by unfold am; field_simp
  have hav : (2 * am m - 1) * βm m ^ (m+1) = 1 := by
    rw [am_rel hm]; unfold am; rw [div_pow, one_pow]; field_simp
  refine ⟨CP (ιK m) (βK m) 1, CP_ge_one (ιK m) ιK_βK hint hb (βK_pisot hm) one_pos
    (by omega) hau hav, fun N hN => ?_⟩
  have h := pisot_error (ιK m) ιK_βK hint hb (βK_pisot hm) one_pos (by omega) hau hav hN
  have hla : log (1 / am m) = 1 * log (βm m) := by rw [am, one_div_one_div, one_mul]
  rw [hla, ← mul_assoc]; simpa using h

end NumberFieldSetup

end
end Okamoto
