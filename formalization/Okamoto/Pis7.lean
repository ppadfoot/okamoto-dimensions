import Okamoto.Pis6
/-!
# Theorem 11, strict drop: the stationary measure is not of full dimension

Suppose the stationary measure of a Pisot system had local dimension one almost
everywhere.  Nearly uniform dyadic cells exist at every precision, and zooming into them
writes the normalized mass of every small ball around a grid point as a fixed finite
combination of masses of balls around algebraic points.  At an algebraic point a density
ratio is either unbounded or tends to zero; unbounded ratios force their coefficients to
vanish in the limit, and the other terms are eventually smaller than any multiple of the
radius.  This contradicts the lower bound `2r/β` coming from the near uniformity.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal Classical

lemma exists_pos_forall_finset {α : Type*} (F : Finset α) (Q : α → ℝ → Prop)
    (h : ∀ a ∈ F, ∃ η > 0, ∀ η', 0 < η' → η' ≤ η → Q a η') :
    ∃ η > 0, ∀ a ∈ F, ∀ η', 0 < η' → η' ≤ η → Q a η' := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F ha ih =>
    obtain ⟨η1, h1, hq1⟩ := h a (Finset.mem_insert_self a F)
    obtain ⟨η2, h2, hq2⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min η1 η2, lt_min h1 h2, fun b hb η' hη' hle => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hq1 η' hη' (hle.trans (min_le_left _ _))
    · exact hq2 b hb η' hη' (hle.trans (min_le_right _ _))

lemma pigeon_eta {α : Type*} (I : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ a η η', η ≤ η' → P a η → P a η') (h : ∀ η > 0, ∃ a ∈ I, P a η) :
    ∃ a ∈ I, ∀ η > 0, P a η := by
  by_contra H
  push Not at H
  obtain ⟨η0, h0, hall⟩ := exists_pos_forall_finset I (fun a η => ¬ P a η) fun a ha => by
    obtain ⟨η, hη, hn⟩ := H a ha
    exact ⟨η, hη, fun η' _ hle hp => hn (hmono a η' η hle hp)⟩
  obtain ⟨a, ha, hp⟩ := h η0 h0
  exact hall a ha η0 h0 le_rfl hp

/-- **No flat combination.** A probability measure whose density ratios at finitely many
points are either unbounded or tend to zero cannot make a fixed finite combination of
balls around them have mass between `2r/β - η` and `2r + η` for every `η > 0`. -/
theorem no_flat_combination {Θ : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν] (F : Finset Θ)
    (x : Θ → ℝ) (s : Θ → ℝ) (hs : ∀ τ, 0 < s τ) {β : ℝ} (hβ : 0 < β)
    (hgood : ∀ τ ∈ F, (∃ C r0, 0 < r0 ∧ ∀ r, 0 < r → r < r0 →
        ν.real (closedBall (x τ) r) ≤ C * r) →
      ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ν.real (closedBall (x τ) r) ≤ ε * r)
    (hcfg : ∀ η > 0, ∃ c : Θ → ℝ, (∀ τ, 0 ≤ c τ) ∧ ∀ r, 0 < r → r ≤ 1 / 4 →
      2 * r / β - η ≤ ∑ τ ∈ F, c τ * ν.real (closedBall (x τ) (r * s τ)) ∧
      ∑ τ ∈ F, c τ * ν.real (closedBall (x τ) (r * s τ)) ≤ 2 * r + η) : False := by
  set f : Θ → ℝ → ℝ := fun τ r => ν.real (closedBall (x τ) (r * s τ)) with hf
  set cfg : (Θ → ℝ) → ℝ → Prop := fun c η => (∀ τ, 0 ≤ c τ) ∧ ∀ r, 0 < r → r ≤ 1 / 4 →
    2 * r / β - η ≤ ∑ τ ∈ F, c τ * f τ r ∧ ∑ τ ∈ F, c τ * f τ r ≤ 2 * r + η with hcfgdef
  have hf0 : ∀ τ r, 0 ≤ f τ r := fun τ r => measureReal_nonneg
  have hf1 : ∀ τ r, f τ r ≤ 1 := fun τ r => measureReal_le_one
  -- one term is at most the sum
  have hterm : ∀ c η, cfg c η → ∀ τ ∈ F, ∀ r, 0 < r → r ≤ 1 / 4 → c τ * f τ r ≤ 2 * r + η := by
    intro c η hc τ hτ r hr hr4
    exact (Finset.single_le_sum (f := fun τ => c τ * f τ r)
      (fun τ _ => mul_nonneg (hc.1 τ) (hf0 τ r)) hτ).trans (hc.2 r hr hr4).2
  set bdd : Θ → Prop := fun τ => ∃ C r0, 0 < r0 ∧ ∀ r, 0 < r → r < r0 →
    ν.real (closedBall (x τ) r) ≤ C * r with hbdd
  set G := F.filter bdd with hG
  -- coefficient bounds for good indices
  set Kc : Θ → ℝ := fun τ => if 0 < f τ (1 / 4) then 1 / f τ (1 / 4) else 0 with hKc
  have hK0 : ∀ τ, 0 ≤ Kc τ := fun τ => by
    simp only [hKc]; split_ifs with h
    · exact (one_div_pos.mpr h).le
    · exact le_rfl
  have hKbound : ∀ c η, η ≤ 1 / 2 → cfg c η → ∀ τ ∈ F, ∀ r, 0 < r → r ≤ 1 / 4 →
      c τ * f τ r ≤ Kc τ * f τ r := by
    intro c η hη hc τ hτ r hr hr4
    have h14 := hterm c η hc τ hτ (1 / 4) (by norm_num) le_rfl
    have hmono : f τ r ≤ f τ (1 / 4) := by
      simp only [hf]
      exact measureReal_mono (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hr4 (hs τ).le))
    simp only [hKc]
    split_ifs with hpos
    · apply mul_le_mul_of_nonneg_right _ (hf0 τ r)
      rw [le_div_iff₀ hpos]; linarith
    · have : f τ (1 / 4) = 0 := le_antisymm (not_lt.mp hpos) (hf0 τ _)
      have : f τ r = 0 := le_antisymm (hmono.trans_eq this) (hf0 τ r)
      rw [this]; simp
  -- choose the radius
  set Ss := ∑ τ ∈ G, Kc τ * s τ with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun τ _ => mul_nonneg (hK0 τ) (hs τ).le
  set ε := 1 / (2 * β * (Ss + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ τ ∈ G, f τ r ≤ ε * (r * s τ) := by
    rw [Filter.eventually_all_finset]
    intro τ hτ
    obtain ⟨hτF, hτb⟩ := Finset.mem_filter.mp hτ
    have h := hgood τ hτF hτb ε hεpos
    have ht : Tendsto (fun r : ℝ => r * s τ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => r * s τ) (𝓝 0) (𝓝 (0 * s τ)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hr (hs τ)
    exact ht.eventually h
  obtain ⟨r, hrG, hr⟩ := (hev.and (Ioc_mem_nhdsGT (show (0:ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨hr0, hr4⟩ := hr
  -- bad indices have small coefficients
  set θ := r / (2 * β * ((F.card : ℝ) + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨η1, hη1, hbad⟩ := exists_pos_forall_finset (F.filter fun τ => ¬ bdd τ)
    (fun τ η => ∀ c, cfg c η → c τ ≤ θ) fun τ hτ => by
      obtain ⟨hτF, hτb⟩ := Finset.mem_filter.mp hτ
      simp only [hbdd] at hτb
      push Not at hτb
      obtain ⟨ρ, hρ0, hρs, hρM⟩ := hτb (4 / (θ * s τ)) (s τ / 4) (by linarith [hs τ])
      refine ⟨2 * ρ / s τ, by have := hs τ; positivity, fun η hη hle c hc => ?_⟩
      by_contra hcθ
      push Not at hcθ
      set r' := ρ / s τ
      have hsτ := hs τ
      have hr'0 : 0 < r' := div_pos hρ0 hsτ
      have hr'4 : r' ≤ 1 / 4 := by
        rw [div_le_iff₀ hsτ]; linarith
      have hfr : f τ r' = ν.real (closedBall (x τ) ρ) := by
        simp only [hf, r']; rw [div_mul_cancel₀ _ hsτ.ne']
      have h1 := hterm c η hc τ hτF r' hr'0 hr'4
      rw [hfr] at h1
      have h2 : θ * ν.real (closedBall (x τ) ρ) ≤ c τ * ν.real (closedBall (x τ) ρ) :=
        mul_le_mul_of_nonneg_right hcθ.le measureReal_nonneg
      have h3 : θ * (4 / (θ * s τ) * ρ) < θ * ν.real (closedBall (x τ) ρ) :=
        mul_lt_mul_of_pos_left hρM hθ0
      have h4 : θ * (4 / (θ * s τ) * ρ) = 4 * r' := by
        simp only [r']; field_simp
      have h5 : η ≤ 2 * r' := by simp only [r']; rw [mul_div_assoc] at hle; exact hle
      linarith
  -- the final configuration
  set η0 := min η1 (min (r / (2 * β)) (1 / 2)) with hη0
  have hη0pos : 0 < η0 := lt_min hη1 (lt_min (by positivity) (by norm_num))
  obtain ⟨c, hc⟩ := hcfg η0 hη0pos
  have hcf : cfg c η0 := hc
  have hlow := (hcf.2 r hr0 hr4).1
  have hsplit := Finset.sum_filter_add_sum_filter_not F bdd (fun τ => c τ * f τ r)
  have hgoodsum : ∑ τ ∈ F.filter bdd, c τ * f τ r ≤ r / (2 * β) := by
    calc ∑ τ ∈ F.filter bdd, c τ * f τ r
        ≤ ∑ τ ∈ G, Kc τ * (ε * (r * s τ)) := Finset.sum_le_sum fun τ hτ =>
          (hKbound c η0 ((min_le_right _ _).trans (min_le_right _ _)) hcf τ
            (Finset.mem_filter.mp hτ).1 r hr0 hr4).trans
            (mul_le_mul_of_nonneg_left (hrG τ hτ) (hK0 τ))
      _ = ε * r * Ss := by
          rw [hSs, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
      _ ≤ r / (2 * β) := by
          rw [hε]
          have : Ss / (Ss + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          calc 1 / (2 * β * (Ss + 1)) * r * Ss = r / (2 * β) * (Ss / (Ss + 1)) := by
                field_simp
            _ ≤ r / (2 * β) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = r / (2 * β) := mul_one _
  have hbadsum : ∑ τ ∈ F.filter (fun τ => ¬ bdd τ), c τ * f τ r ≤ F.card * θ := by
    calc ∑ τ ∈ F.filter (fun τ => ¬ bdd τ), c τ * f τ r
        ≤ ∑ τ ∈ F.filter (fun τ => ¬ bdd τ), θ := Finset.sum_le_sum fun τ hτ => by
          have hcτ := hbad τ hτ η0 hη0pos (min_le_left _ _) c hcf
          calc c τ * f τ r ≤ c τ * 1 := mul_le_mul_of_nonneg_left (hf1 τ r) (hcf.1 τ)
            _ ≤ θ := by rw [mul_one]; exact hcτ
      _ = (F.filter fun τ => ¬ bdd τ).card * θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ F.card * θ := by
          apply mul_le_mul_of_nonneg_right _ hθ0.le
          exact_mod_cast Finset.card_filter_le _ _
  have hcardθ : (F.card : ℝ) * θ < r / (2 * β) := by
    rw [hθ]
    have hc0 : (0:ℝ) ≤ F.card := Nat.cast_nonneg _
    rw [show (F.card : ℝ) * (r / (2 * β * ((F.card : ℝ) + 1))) =
      r / (2 * β) * ((F.card : ℝ) / ((F.card : ℝ) + 1)) by field_simp]
    have : (F.card : ℝ) / ((F.card : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    calc r / (2 * β) * ((F.card : ℝ) / ((F.card : ℝ) + 1)) < r / (2 * β) * 1 :=
          mul_lt_mul_of_pos_left this (by positivity)
      _ = r / (2 * β) := mul_one _
  have hη0r : η0 ≤ r / (2 * β) := (min_le_right _ _).trans (min_le_left _ _)
  have heq : 2 * r / β = 4 * (r / (2 * β)) := by field_simp; ring
  have hpos : 0 < r / (2 * β) := by positivity
  linarith

namespace Info.AffSys.PData
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : AffSys ι}
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {K : Type*} [Field K] [NumberField K] (D : PData S K)

lemma int_four_xpt (i : ℤ) {τ : K × ℕ × Bool} (hτ : τ ∈ D.Fidx) :
    IsIntegral ℤ (((4 : ℕ) : K) * D.xpt i τ) := by
  have h4 : ((4 : ℕ) : K) * D.xpt i τ = ((i : K) - 4 * τ.1) * (sgnK τ.2.2 * D.β ^ τ.2.1) := by
    simp only [xpt]
    have : (4 : K) ≠ 0 := by exact_mod_cast (show (4:ℕ) ≠ 0 by norm_num)
    push_cast
    field_simp
  rw [h4]
  have hξ : IsIntegral ℤ τ.1 := by
    simp only [Fidx, Finset.mem_product, Set.Finite.mem_toFinset] at hτ
    exact hτ.1.1
  have hs : IsIntegral ℤ (sgnK τ.2.2 : K) := by
    cases τ.2.2 <;> simp [sgnK, isIntegral_one]
  refine ((isIntegral_algebraMap (x := i)).sub ?_).mul (hs.mul (D.int_βpow _))
  · have : (4 : K) * τ.1 = ((4 : ℤ) : K) * τ.1 := by push_cast; rfl
    rw [this]; exact (isIntegral_algebraMap (x := (4:ℤ))).mul hξ

include D in
/-- **The stationary measure of a Pisot system is not of full local dimension.** -/
theorem not_full_dim :
    ¬ ∀ᵐ x ∂S.nu, Tendsto (fun r => log (S.nu.real (closedBall x r)) / log r) (𝓝[>] 0)
      (𝓝 1) := by
  intro hloc
  set f : ℤ → (K × ℕ × Bool) → ℝ → ℝ := fun i τ r =>
    S.nu.real (closedBall (D.ι0 (D.xpt i τ)) (r * D.scl τ)) with hf
  set P : ℤ → ℝ → Prop := fun i η => ∃ c : K × ℕ × Bool → ℝ, (∀ τ, 0 ≤ c τ) ∧
    ∀ r, 0 < r → r ≤ 1 / 4 → 2 * r / D.bR - η ≤ ∑ τ ∈ D.Fidx, c τ * f i τ r ∧
      ∑ τ ∈ D.Fidx, c τ * f i τ r ≤ 2 * r + η with hP
  have hcfg0 : ∀ η > 0, ∃ i ∈ Finset.Icc (-D.Mg) D.Mg, P i η := by
    intro η hη
    obtain ⟨n, m, hPm, hflat⟩ := flat_interval S.nu S.nu_compl_Icc hloc hη
    obtain ⟨i, C, Λ, hi, hC, hΛ1, hΛb, hz⟩ := D.zoom hPm
    refine ⟨i, hi, C, hC, fun r hr hr4 => ?_⟩
    obtain ⟨a, b, hab, hsub, hlen, hid⟩ := hz r hr hr4
    have h := hflat a b hab hsub
    rw [hid, hlen, abs_le] at h
    have h1 : 2 * r / D.bR ≤ 2 * r / Λ :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hΛb.le
    have h2 : 2 * r / Λ ≤ 2 * r := div_le_self (by positivity) hΛ1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmono : ∀ i η η', η ≤ η' → P i η → P i η' := by
    rintro i η η' hle ⟨c, hc0, hc⟩
    exact ⟨c, hc0, fun r hr hr4 => ⟨by linarith [(hc r hr hr4).1], by linarith [(hc r hr hr4).2]⟩⟩
  obtain ⟨i, -, hall⟩ := pigeon_eta _ P hmono hcfg0
  refine no_flat_combination S.nu D.Fidx (fun τ => D.ι0 (D.xpt i τ)) D.scl D.scl_pos D.b_pos
    ?_ hall
  intro τ hτ ⟨C, r0, hr0, hbd⟩ ε hε
  have hbd' : ∀ r, 0 < r → r < r0 →
      S.nu (closedBall (D.ι0 (D.xpt i τ)) r) ≤ ENNReal.ofReal (C * r) := by
    intro r hr hrr
    have h := hbd r hr hrr
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (measureReal_nonneg.trans h)]
    exact h
  have hz := D.density_zero (by norm_num : 0 < 4) (D.int_four_xpt i hτ) hr0 hbd' hε
  filter_upwards [hz, self_mem_nhdsWithin] with r hr hrpos
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hε.le (le_of_lt hrpos)) hr

end Info.AffSys.PData

end
end Okamoto
