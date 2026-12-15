import Okamoto.Pis7
import Okamoto.PisotFamily
import Okamoto.Cor8
/-!
# Theorem 11: strict drops at Pisot parameters

If `β` is Pisot with `a = β^{-u}` and `2a - 1 = β^{-v}`, `0 < u < v`, the one-letter system
of Okamoto's height law is a Pisot system: its letters have translations in `ℤ[β]`, slopes
`±β^{-u}, ±β^{-v}`, and probabilities proportional to the absolute slopes with normalizer
`Z = 4β^{-u} - 1`, whose other conjugates have modulus `> 3`.  Equality
`dim_H G_a = D_B(a)` would give `I_* = χ`, hence a stationary measure of local dimension
one almost everywhere, which a Pisot system cannot have.  Hence `dim_H G_a < D_B(a)`.
In particular every root `a_m` of `a + ⋯ + a^m = 1`, `m ≥ 2`, is an exception, and the
discontinuity set of the graph dimension is countably infinite and accumulates at `1/2`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info NumberField

section Drop
variable {a : ℝ} (ha12 : 1/2 < a) (ha1 : a < 1)

/-- **A Pisot structure on the height system forces a strict drop.** -/
theorem strict_drop_of_PData [Nonempty (BAlph (P1 a))] {K : Type*} [Field K] [NumberField K]
    (D : AffSys.PData (blockSys ha12 ha1 le_rfl (P1 a) (P1_nonneg ha12) (P1_sum ha12)) K) :
    hdim a < boxD a := by
  set S := blockSys ha12 ha1 le_rfl (P1 a) (P1_nonneg ha12) (P1_sum ha12)
  have hup := hdim_le_box (by linarith) ha1
  rw [fullBox_high ha12] at hup
  refine lt_of_le_of_ne hup fun heq => ?_
  have hcrit := (crit ha12 ha1).mp heq
  have hχ : S.chi = chiA a := chi_P1 ha12 ha1
  have hrate : chiA a ≤ S.hrate := by
    unfold AffSys.hrate
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 1 ≤ n from hn)
    rw [le_div_iff₀ hn0, hS_P1 ha12 ha1, mul_comm]
    exact hcrit n hn
  have hI : S.Istar = S.chi := by rw [S.Istar_eq_min, hχ, min_eq_left hrate]
  have hex := S.nu_exact
  rw [hI, div_self S.chi_pos.ne'] at hex
  exact D.not_full_dim hex

end Drop

/-- A real algebraic integer strictly between `1` and `2` has a second complex embedding. -/
lemma exists_other_emb {K : Type*} [Field K] [NumberField K] (ι : K →+* ℝ) {β : K}
    (hint : IsIntegral ℤ β) (h1 : 1 < ι β) (h2 : ι β < 2) :
    ∃ σ : K →+* ℂ, σ ≠ Complex.ofRealHom.comp ι := by
  have hcard : 1 < Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card]
    by_contra h
    push Not at h
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have h1' : Module.finrank ℚ K = 1 := by omega
    have hbot := Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr h1'
    have hmem : β ∈ (⊥ : Subalgebra ℚ K) := hbot ▸ Algebra.mem_top
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp hmem
    have hqint : IsIntegral ℤ q := by
      rw [← hq] at hint
      exact (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hint
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
    have hιz : ι β = (z : ℝ) := by
      rw [← hq, ← hz]; simp
    rw [hιz] at h1 h2
    have h1z : (1:ℤ) < z := by exact_mod_cast h1
    have h2z : z < 2 := by exact_mod_cast h2
    omega
  exact Fintype.exists_ne_of_one_lt_card hcard _

lemma ofFn_letter {a : ℝ} (ω : BAlph (P1 a)) : List.ofFn ω.1 = [ω.1 0] := by
  simp [List.ofFn_succ]

section Pisot

variable {K : Type*} [Field K] [NumberField K] {β : K} (ι : K →+* ℝ) {b : ℝ} (hιβ : ι β = b)
  (hint : IsIntegral ℤ β) (hb : 1 < b)
  (hpisot : ∀ σ : K →+* ℂ, σ ≠ Complex.ofRealHom.comp ι → ‖σ β‖ < 1)
  {u v : ℕ} (hu : 0 < u) (huv : u < v) {a : ℝ} (hau : a * b^u = 1) (hav : (2*a - 1) * b^v = 1)

include hb hu huv hau hav in
lemma pisot_bounds : 1/2 < a ∧ a < 1 ∧ b < 2 := by
  have hb0 : 0 < b := by linarith
  have hbu : 1 < b^u := one_lt_pow₀ hb hu.ne'
  have hbv : 0 < b^v := pow_pos hb0 v
  have ha0 : a = 1 / b^u := by field_simp; linarith
  have h2a : 2*a - 1 = 1 / b^v := by field_simp; linarith
  have ha12 : 1/2 < a := by
    have : 0 < 2*a - 1 := by rw [h2a]; positivity
    linarith
  have ha1 : a < 1 := by rw [ha0, div_lt_one (by linarith)]; exact hbu
  refine ⟨ha12, ha1, ?_⟩
  have hbu2 : b^u < 2 := by
    have : 1 / b^u > 1/2 := by rw [← ha0]; exact ha12
    rw [gt_iff_lt, lt_div_iff₀ (by positivity)] at this; linarith
  calc b = b^1 := (pow_one b).symm
    _ ≤ b^u := pow_le_pow_right₀ hb.le hu
    _ < 2 := hbu2

include hιβ hint hb hpisot hu huv hau hav in
/-- **Theorem 11**, strict drop: if `β` is Pisot, `a = β^{-u}` and `2a - 1 = β^{-v}` with
`0 < u < v`, then `dim_H G_a < D_B(a)`. -/
theorem pisot_strict_drop : hdim a < boxD a := by
  obtain ⟨ha12, ha1, hb2⟩ := pisot_bounds hb hu huv hau hav
  haveI := nonempty_BAlph_P1 ha12
  have hb0 : 0 < b := by linarith
  have hβ0 : β ≠ 0 := β_ne ι hιβ hb
  have hinv := int_inv ι hιβ hint hb huv hau hav
  have hαι : ι (αP β u) = a := ι_αP ι hιβ hb hau
  have hbv : ι (β⁻¹ ^ v) = 2 * a - 1 := by
    rw [map_pow, map_inv₀, hιβ, inv_pow]
    exact (eq_inv_of_mul_eq_one_left hav).symm
  have hbu : ι (β⁻¹ ^ u) = a := hαι
  have hcard : (Fintype.card (BAlph (P1 a)) : ℝ) = 3 := by
    rw [Fintype.card_congr (letterEquiv ha12)]; simp [Digit]
  refine strict_drop_of_PData ha12 ha1
    { ι0 := ι
      β := β
      U := fun ω => VK (αP β u) (List.ofFn ω.1)
      e := fun ω => if ω.1 0 = 1 then v else u
      sg := fun ω => decide (ω.1 0 = 1)
      ζ := 4 * αP β u - 1
      int_β := hint
      int_βinv := hinv
      int_U := fun ω => int_VK (hinv.pow u) _
      one_lt := by rw [hιβ]; exact hb
      pisot := hpisot
      he := fun ω => by split_ifs <;> omega
      hu := fun ω => (ι_VK _ ι hαι _).symm
      hl := fun ω => ?_
      hp := fun ω => ?_
      hζ := fun σ hσ => ?_
      exists_σ := exists_other_emb ι hint (by rw [hιβ]; exact hb) (by rw [hιβ]; exact hb2) }
  · show sl a (List.ofFn ω.1) = _
    rw [ofFn_letter]
    simp only [sl, coeff, mul_one]
    by_cases h : ω.1 0 = 1
    · simp only [h, if_true, decide_true]
      rw [map_mul, map_neg, map_one, hbv]; ring
    · simp only [h, if_false, decide_false, Bool.false_eq_true]
      rw [map_mul, map_one, hbu, one_mul]
  · show pvec a (ω.1 0) * ι (4 * αP β u - 1) = |sl a (List.ofFn ω.1)|
    rw [ofFn_letter]
    simp only [sl, coeff, mul_one, pvec]
    rw [map_sub, map_mul, hαι, map_one, map_ofNat]
    have h4 : 4 * a - 1 ≠ 0 := by linarith
    by_cases h : ω.1 0 = 1
    · simp only [h, if_true]
      rw [abs_of_neg (by linarith), div_mul_cancel₀ _ h4]; ring
    · simp only [h, if_false]
      rw [abs_of_pos (by linarith), div_mul_cancel₀ _ h4]
  · rw [hcard]
    have hq := hpisot σ hσ
    have hq0 : 0 < ‖σ β‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hβ0)
    have hx : 1 < ‖σ β‖⁻¹ ^ u := one_lt_pow₀ ((one_lt_inv₀ hq0).mpr hq) hu.ne'
    have hn := norm_sub_norm_le (4 * (σ β)⁻¹ ^ u) (1 : ℂ)
    rw [norm_mul, norm_pow, norm_inv, norm_one] at hn
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4] at hn
    rw [map_sub, map_mul, map_one, map_ofNat, αP, map_pow, map_inv₀]
    linarith

end Pisot

/-- **Theorem 11** for the explicit family: every `a_m`, `m ≥ 2`, is a strict drop. -/
theorem am_strict_drop {m : ℕ} (hm : 2 ≤ m) : hdim (am m) < boxD (am m) := by
  haveI := Km_fd hm
  haveI : NumberField (Km m) := ⟨⟩
  obtain ⟨h1, -, -⟩ := βm_spec hm
  have hint : IsIntegral ℤ (βK m) := isIntegral_of_root m _ (βK_poly hm)
  have hau : am m * βm m ^ 1 = 1 := by unfold am; field_simp
  have hav : (2 * am m - 1) * βm m ^ (m+1) = 1 := by
    rw [am_rel hm]; unfold am; rw [div_pow, one_pow]; field_simp
  exact pisot_strict_drop (ιK m) ιK_βK hint h1 (βK_pisot hm) one_pos (by omega) hau hav

lemma am_lt_of_lt {m m' : ℕ} (hm : 2 ≤ m) (h : m < m') : am m' < am m := by
  induction m', h using Nat.le_induction with
  | base => exact am_strictAnti hm
  | succ k hk ih => exact (am_strictAnti (by omega)).trans ih

/-- **Theorem 11**, last clause: the discontinuity set of `a ↦ dim_H G_a` on `(0,1)` is
countably infinite and accumulates at `1/2`. -/
theorem discontinuities_infinite :
    {a ∈ Ioo (0:ℝ) 1 | ¬ ContinuousAt hdim a}.Countable ∧
      {a ∈ Ioo (0:ℝ) 1 | ¬ ContinuousAt hdim a}.Infinite ∧
      AccPt (1/2 : ℝ) (𝓟 {a ∈ Ioo (0:ℝ) 1 | ¬ ContinuousAt hdim a}) := by
  set Disc := {a ∈ Ioo (0:ℝ) 1 | ¬ ContinuousAt hdim a}
  have hmem : ∀ m, 2 ≤ m → am m ∈ Disc := by
    intro m hm
    obtain ⟨h12, h1⟩ := am_bounds hm
    exact ⟨⟨by linarith, h1⟩, discontinuous_of_drop h12 h1 (am_strict_drop hm)⟩
  refine ⟨cor8.2.2, ?_, ?_⟩
  · have hinj : Set.InjOn am (Set.Ici 2) := by
      intro m hm m' hm' heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact (am_lt_of_lt hm hlt).ne' heq
      · exact (am_lt_of_lt hm' hlt).ne heq
    refine Set.infinite_of_injOn_mapsTo hinj (fun m hm => hmem m hm) (Set.Ici_infinite 2)
  · rw [accPt_iff_frequently]
    have hev : ∀ᶠ m in atTop, am m ≠ 1/2 ∧ am m ∈ Disc := by
      filter_upwards [eventually_ge_atTop 2] with m hm
      exact ⟨(am_bounds hm).1.ne', hmem m hm⟩
    exact am_tendsto.frequently hev.frequently

end
end Okamoto
