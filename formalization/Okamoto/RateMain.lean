import Okamoto.TeleLimit

/-! # Theorem 4: the entropy rate of the coded height

For an affine system with probabilities `p_i`, the first-letter information
`f(s)` converges to `I_* = min(χ, h)`, where `χ = Σ p_i log(1/|λ_i|)` and `h` is the
entropy rate of the exact maps `G_n`, and `𝓗_s(T)/log(1/s) → min(χ, h)/χ`.

The proof of `I_* ≥ min(χ, h)` assumes the contrary and applies the telescoping
inequality to words of length `n = bN`: the left side grows like `n`, while the
right side is `o(n)` by the cancellation and Chebyshev's bound. -/

namespace Okamoto.Info
noncomputable section
open Real Finset Filter Topology

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

/-- A depth at which the stage width is below every nonzero spacing of heights. -/
lemma exists_J (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ J : ℕ, ∀ w w' : Fin n → ι,
    S.Tvar n w ≠ S.Tvar n w' → scl ρ J ≤ |S.Tvar n w - S.Tvar n w'| := by
  have ht : Tendsto (fun J : ℕ => scl ρ J) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1:ℝ) / 2 < 1)).const_mul ρ
    rw [mul_zero] at this
    refine this.congr fun J => ?_
    simp [scl, div_eq_mul_inv]
  have hev : ∀ᶠ J : ℕ in atTop, ∀ q : (Fin n → ι) × (Fin n → ι),
      S.Tvar n q.1 ≠ S.Tvar n q.2 → scl ρ J ≤ |S.Tvar n q.1 - S.Tvar n q.2| := by
    rw [eventually_all]
    intro q
    by_cases h : S.Tvar n q.1 = S.Tvar n q.2
    · exact Eventually.of_forall fun J h' => absurd h h'
    · exact (ht.eventually (ge_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr h)))).mono
        fun J hJ _ => hJ
  obtain ⟨J, hJ⟩ := hev.exists
  exact ⟨J, fun w w' h => hJ (w, w') h⟩

/-- The variance of the letter contributions to `S_n`. -/
def sig2 : ℝ := ∑ i, S.p i * (log (1 / |S.l i|) - S.chi) ^ 2

lemma sig2_nonneg : 0 ≤ S.sig2 := sum_nonneg fun i _ => mul_nonneg (S.p_nonneg i) (sq_nonneg _)

/-- Chebyshev's bound for the paths where `2^l ρ e^{S_i}` is not small. -/
lemma bad_le {n i l : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) {τ s0 : ℝ} (hτ : S.chi < τ) (hs0 : 0 < s0)
    (hth : -log (s0 / 2 ^ l) ≤ n * (τ - S.chi) / 2) :
    ∑ v : Fin i → ι, iidP S.p i v *
        (if s0 < 2 ^ l * exp (-(n * τ)) / |S.slp (List.ofFn v)| then 1 else 0) ≤
      4 * S.sig2 / (n * (τ - S.chi) ^ 2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set x := n * (τ - S.chi) / 2
  have hx : 0 < x := by have : 0 < τ - S.chi := by linarith
                        positivity
  have hcheb := iid_chebyshev S.p_nonneg S.p_sum (fun a => log (1 / |S.l a|)) i hx
  have hind : ∀ v : Fin i → ι,
      (if s0 < 2 ^ l * exp (-(n * τ)) / |S.slp (List.ofFn v)| then (1:ℝ) else 0) ≤
      (if x ≤ ∑ t, log (1 / |S.l (v t)|) - i * ∑ a, S.p a * log (1 / |S.l a|) then 1 else 0) := by
    intro v
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hsl : 0 < |S.slp (List.ofFn v)| := abs_pos.mpr (S.slp_ne _)
      have hlog := log_lt_log hs0 h1
      rw [mul_div_assoc, log_mul (by positivity) (by positivity), log_div (by positivity) hsl.ne',
        log_exp, log_pow] at hlog
      have hS := S.log_inv_slp v
      rw [one_div, log_inv] at hS
      have hth' : -log (s0 / 2 ^ l) = -log s0 + l * log 2 := by
        rw [log_div hs0.ne' (by positivity), log_pow]; ring
      have hchi : (i:ℝ) * ∑ a, S.p a * log (1 / |S.l a|) ≤ n * S.chi := by
        have : (i:ℝ) ≤ n := by exact_mod_cast hi
        exact mul_le_mul_of_nonneg_right this S.chi_pos.le
      have : ∑ a, S.p a * log (1 / |S.l a|) = S.chi := rfl
      simp only [x] at hth ⊢
      rw [hth'] at hth
      linarith
    · positivity
    · exact le_rfl
  have hW : ∀ v : Fin i → ι, 0 ≤ iidP S.p i v := iidP_nonneg S.p_nonneg i
  calc _ ≤ ∑ v : Fin i → ι, iidP S.p i v *
        (if x ≤ ∑ t, log (1 / |S.l (v t)|) - i * ∑ a, S.p a * log (1 / |S.l a|) then 1 else 0) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hind v) (hW v)
    _ ≤ i * S.sig2 / x ^ 2 := hcheb
    _ ≤ n * S.sig2 / x ^ 2 := by
        have hin : (i:ℝ) ≤ n := by exact_mod_cast hi
        have := S.sig2_nonneg
        gcongr
    _ = 4 * S.sig2 / (n * (τ - S.chi) ^ 2) := by
        have hτc : τ - S.chi ≠ 0 := by linarith
        simp only [x]; field_simp; ring

lemma tendsto_log_succ_div : Tendsto (fun x : ℕ => log ((x:ℝ) + 1) / (x:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  refine h.congr' ?_
  filter_upwards with x
  simp only [Function.comp, pow_one, one_mul, add_neg_cancel_right]

/-- **Theorem 4.** `I_* = min(χ, h)`. -/
theorem Istar_eq_min : S.Istar = min S.chi S.hrate := by
  refine le_antisymm (le_min S.Istar_le_chi S.Istar_le_hrate) ?_
  by_contra hlt
  push Not at hlt
  have hIc : S.Istar < S.chi := lt_of_lt_of_le hlt (min_le_left _ _)
  have hIh : S.Istar < S.hrate := lt_of_lt_of_le hlt (min_le_right _ _)
  have hχ := S.chi_pos
  have hdχ : S.dim * S.chi = S.Istar := S.dim_mul_chi
  have hd0 : 0 ≤ S.dim := S.dim_nonneg
  have hd1 : S.dim < 1 := by
    unfold dim; rw [div_lt_one hχ]; exact hIc
  have hI0 := S.Istar_nonneg
  obtain ⟨δ, hδ, hdef⟩ := S.deficit hd1
  -- the exponent `τ`
  set g0 := S.hrate - S.Istar with hg0
  have hg0p : 0 < g0 := by linarith
  set τ := S.chi + g0 / (2 * (S.dim + 1)) with hτ
  have hτχ : S.chi < τ := by have : 0 < g0 / (2 * (S.dim + 1)) := by positivity
                             linarith
  have hτ0 : 0 < τ := by linarith
  have hdτ : S.dim * τ < S.hrate := by
    have : S.dim * (g0 / (2 * (S.dim + 1))) ≤ g0 / 2 := by
      have h2 : 0 < 2 * (S.dim + 1) := by positivity
      calc S.dim * (g0 / (2 * (S.dim + 1))) = (S.dim * g0) / (2 * (S.dim + 1)) := by ring
        _ ≤ ((S.dim + 1) * g0) / (2 * (S.dim + 1)) :=
            div_le_div_of_nonneg_right (by nlinarith) h2.le
        _ = g0 / 2 := by
            rw [mul_comm 2 (S.dim + 1), mul_div_mul_left _ _ (by positivity : (S.dim + 1) ≠ 0)]
    have e : S.dim * τ = S.Istar + S.dim * (g0 / (2 * (S.dim + 1))) := by rw [hτ, mul_add, hdχ]
    linarith
  -- the block length
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨b, hb1, hb⟩ : ∃ b : ℕ, 1 ≤ b ∧ m * (log ((b:ℝ) + 1) / b) < (S.hrate - S.dim * τ) / 2 := by
    have := (tendsto_log_succ_div.const_mul m).eventually
      (gt_mem_nhds (by rw [mul_zero]; linarith : m * 0 < (S.hrate - S.dim * τ) / 2))
    obtain ⟨b, hb⟩ := (this.and (eventually_ge_atTop 1)).exists
    exact ⟨b, hb.2, hb.1⟩
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb1
  set Δ := S.hrate - S.dim * τ - m * (log ((b:ℝ) + 1) / b) with hΔ
  have hΔ0 : 0 < Δ := by linarith
  -- the number of copies
  set mb : ℝ := (Fintype.card (Fin b → ι) : ℝ)
  have hmb0 : 0 ≤ mb := Nat.cast_nonneg _
  obtain ⟨k, hk1, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ mb / b * log ((k:ℝ) + 1) ≤ k * Δ / 4 := by
    have := (tendsto_log_succ_div.const_mul (mb / b)).eventually
      (gt_mem_nhds (by rw [mul_zero]; positivity : mb / b * 0 < Δ / 4))
    obtain ⟨k, hk⟩ := (this.and (eventually_ge_atTop 1)).exists
    refine ⟨k, hk.2, ?_⟩
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.2
    have h1 := hk.1
    rw [← mul_div_assoc, div_lt_iff₀ hk0] at h1
    linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
  -- the scale ratio `M = 2^l`
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, 16 * k < 2 ^ l ∧ (16 * k + 1) * log 2 / (2 ^ l : ℕ) ≤ δ / 4 := by
    set A : ℝ := 4 * (16 * (k:ℝ) + 1) * log 2 / δ
    set L := 16 * k + 1 + ⌈A⌉₊
    have hL := Nat.lt_two_pow_self (n := L)
    refine ⟨L, by omega, ?_⟩
    have hc : A ≤ ((2 ^ L : ℕ) : ℝ) := by
      have h1 : ⌈A⌉₊ ≤ L := Nat.le_add_left _ _
      calc A ≤ ⌈A⌉₊ := Nat.le_ceil _
        _ ≤ (L : ℝ) := by exact_mod_cast h1
        _ ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hL.le
    have h2L : (0:ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h2L]
    rw [div_le_iff₀ hδ] at hc
    linarith
  set M := 2 ^ l
  set Ck := k * (3 + k * log 5) / (δ / 2)
  have hCk : 0 ≤ Ck := by have := log_pos (by norm_num : (1:ℝ) < 5); positivity
  set ε := k * Δ / (4 * (2 * l * Ck + 1))
  have hε : 0 < ε := by positivity
  have hεC : 2 * l * Ck * ε ≤ k * Δ / 4 := by
    have hA : 0 ≤ 2 * (l:ℝ) * Ck := by positivity
    rw [show 2 * l * Ck * ε = (2 * l * Ck / (2 * l * Ck + 1)) * (k * Δ / 4) by
      simp only [ε]; field_simp]
    have : 2 * (l:ℝ) * Ck / (2 * l * Ck + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact mul_le_of_le_one_left (by positivity) this
  -- scales where `f` is close to `I_*`
  obtain ⟨s0, hs0, hgood⟩ : ∃ s0 > 0, ∀ s, 0 < s → s ≤ s0 → S.Istar - ε ≤ S.frate s := by
    have h := S.tendsto_frate.eventually (lt_mem_nhds (by linarith : S.Istar - ε < S.Istar))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    have hu' : 0 < u := hu
    exact ⟨u / 2, by linarith, fun s hs hs' => (hsub ⟨hs, by linarith⟩).le⟩
  set K0 := 2 * l * S.Istar * (4 * S.sig2 / (τ - S.chi) ^ 2)
  -- asymptotics in `N`
  have hexp : Tendsto (fun N : ℕ => exp (-((b * N : ℕ) * τ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N => exp_pos _⟩
    have : Tendsto (fun N : ℕ => ((b * N : ℕ) : ℝ) * τ) atTop atTop := by
      refine Tendsto.atTop_mul_const hτ0 ?_
      exact tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hb1)
    exact tendsto_exp_neg_atTop_nhds_zero.comp this
  have hHT : ∀ᶠ N : ℕ in atTop, S.HT (exp (-((b * N : ℕ) * τ))) ≤
      (S.dim + Δ / (4 * τ)) * ((b * N : ℕ) * τ) := by
    have h := (S.tendsto_HT_div.comp hexp).eventually
      (gt_mem_nhds (by linarith [(by positivity : 0 < Δ / (4 * τ))] : S.dim < S.dim + Δ / (4 * τ)))
    filter_upwards [h, eventually_ge_atTop 1] with N hN hN1
    simp only [Function.comp] at hN
    have hpos : (0:ℝ) < (b * N : ℕ) * τ := by
      have : (1:ℝ) ≤ (b * N : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
      positivity
    rw [one_div, ← exp_neg, neg_neg, log_exp, div_lt_iff₀ hpos] at hN
    exact hN.le
  have hth : ∀ᶠ N : ℕ in atTop, -log (s0 / 2 ^ l) ≤ (b * N : ℕ) * (τ - S.chi) / 2 := by
    have : Tendsto (fun N : ℕ => ((b * N : ℕ) : ℝ) * (τ - S.chi) / 2) atTop atTop :=
      (Tendsto.atTop_mul_const (by linarith)
        (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hb1))).atTop_div_const
        two_pos
    exact this.eventually_ge_atTop _
  have hbig : ∀ᶠ N : ℕ in atTop, k * log 2 + Ck * K0 < k * Δ * (b * N : ℕ) / 4 := by
    have : Tendsto (fun N : ℕ => k * Δ * ((b * N : ℕ) : ℝ) / 4) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hb1)).const_mul_atTop
        (by positivity)).atTop_div_const (by norm_num)
    exact this.eventually_gt_atTop _
  obtain ⟨N, ⟨⟨hN1, hN2⟩, hN3⟩, hN4⟩ := (((hHT.and hth).and hbig).and (eventually_ge_atTop 1)).exists
  set n := b * N
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  set ρ := exp (-((n : ℝ) * τ))
  have hρ : 0 < ρ := exp_pos _
  obtain ⟨J, hJ⟩ := S.exists_J n hρ
  have hT : (k:ℝ) * ((ent (iidP S.p n) (pr (blockC b N) (S.Tvar n)) -
      ent (iidP S.p n) (blockC b N)) - (S.HT ρ + log 2)) ≤
      ((Fintype.card (Fin b → ι) * N : ℕ) : ℝ) * log (k + 1) + Ck * ∑ j ∈ range J,
        (S.GT M (scl ρ j) - ∑ w : Fin n → ι, iidP S.p n w *
          S.GT M (scl ρ j / |S.slp (List.ofFn w)|)) :=
    S.tele_limit hδ hdef hk1 hl1 hl2 hρ hJ
  -- the left side
  have E1 := S.hS_le_ent_blockC b N
  have E2 := S.ent_blockC_le b N
  have E3 : (n : ℝ) * S.hrate ≤ S.hS n := by
    have := S.hrate_le hn1; rwa [le_div_iff₀ hn0, mul_comm] at this
  -- the right side
  have R1 : ∑ j ∈ range J, (S.GT M (scl ρ j) - ∑ w : Fin n → ι, iidP S.p n w *
      S.GT M (scl ρ j / |S.slp (List.ofFn w)|)) ≤ n * (2 * l * ε) + K0 := by
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    rw [sum_congr rfl fun j _ => S.GT_expand hM1 (scl_pos hρ j) n]
    refine (S.En_tele_le l J n hρ hε.le hgood).trans ?_
    have hper : ∀ i ∈ range n, ∑ v : Fin i → ι, iidP S.p i v * (2 * l * ε + 2 * l * S.Istar *
        (if s0 < 2 ^ l * ρ / |S.slp (List.ofFn v)| then 1 else 0)) ≤
        2 * l * ε + 2 * l * S.Istar * (4 * S.sig2 / (n * (τ - S.chi) ^ 2)) := by
      intro i hi
      have hb := S.bad_le hn1 (mem_range.mp hi).le hτχ hs0 hN2 (l := l)
      simp only [mul_add, sum_add_distrib, ← sum_mul, iidP_sum S.p_sum, one_mul]
      rw [show (∑ v : Fin i → ι, iidP S.p i v * (2 * l * S.Istar *
        (if s0 < 2 ^ l * ρ / |S.slp (List.ofFn v)| then 1 else 0))) =
        2 * l * S.Istar * ∑ v : Fin i → ι, iidP S.p i v *
          (if s0 < 2 ^ l * ρ / |S.slp (List.ofFn v)| then 1 else 0) by
        rw [mul_sum]; exact sum_congr rfl fun v _ => by ring]
      have h2l : 0 ≤ 2 * (l:ℝ) * S.Istar := by positivity
      have := mul_le_mul_of_nonneg_left hb h2l
      linarith
    calc _ ≤ ∑ _i ∈ range n, (2 * l * ε + 2 * l * S.Istar * (4 * S.sig2 / (n * (τ - S.chi) ^ 2))) :=
          sum_le_sum hper
      _ = n * (2 * l * ε) + K0 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          simp only [K0]; field_simp
  -- combine
  have hcards : ((Fintype.card (Fin b → ι) * N : ℕ) : ℝ) * log (k + 1) =
      n * (mb / b * log (k + 1)) := by
    simp only [n, mb]; push_cast; field_simp
  have hlogC : (N : ℝ) * (m * log (b + 1)) = n * (m * (log (b + 1) / b)) := by
    simp only [n]; push_cast; field_simp
  rw [hcards] at hT
  have hNb : ((b * N : ℕ) : ℝ) = n := rfl
  rw [hNb] at hN1 hN3
  have hHTn : S.HT ρ ≤ (S.dim + Δ / (4 * τ)) * (n * τ) := hN1
  have hk_n : (n:ℝ) * (mb / b * log (k + 1)) ≤ n * (k * Δ / 4) :=
    mul_le_mul_of_nonneg_left hk hn0.le
  have hR1 := mul_le_mul_of_nonneg_left R1 hCk
  have hlhs : (k:ℝ) * ((n * S.hrate - N * (m * log (b + 1))) - (S.HT ρ + log 2)) ≤
      k * ((ent (iidP S.p n) (pr (blockC b N) (S.Tvar n)) - ent (iidP S.p n) (blockC b N)) -
        (S.HT ρ + log 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hk0.le
    linarith
  rw [hlogC] at hlhs
  have hexpand : (S.dim + Δ / (4 * τ)) * (n * τ) = S.dim * (n * τ) + n * Δ / 4 := by
    field_simp
  have hA1 : (k:ℝ) * S.HT ρ ≤ k * (S.dim * (n * τ)) + k * (n * Δ / 4) := by
    have := mul_le_mul_of_nonneg_left hHTn hk0.le
    rw [hexpand, mul_add] at this; exact this
  have hεn : Ck * (n * (2 * l * ε)) ≤ n * (k * Δ / 4) := by
    have := mul_le_mul_of_nonneg_left hεC hn0.le
    linarith
  have hΔkn : (k:ℝ) * n * Δ = k * n * S.hrate - k * n * (S.dim * τ) -
      k * n * (m * (log (b + 1) / b)) := by rw [hΔ]; ring
  linarith

/-- **Theorem 4.** `𝓗_s(T)/log(1/s) → min(χ, h)/χ`. -/
theorem tendsto_HT_div_min :
    Tendsto (fun s => S.HT s / log (1 / s)) (𝓝[>] 0) (𝓝 (min S.chi S.hrate / S.chi)) := by
  have := S.tendsto_HT_div
  rwa [dim, S.Istar_eq_min] at this

/-- **Theorem 4.** `f(s) → min(χ, h)` as `s → 0`, and `sup f = min(χ, h)`. -/
theorem tendsto_frate_min : Tendsto S.frate (𝓝[>] 0) (𝓝 (min S.chi S.hrate)) := by
  rw [← S.Istar_eq_min]; exact S.tendsto_frate

end AffSys
end
end Okamoto.Info
