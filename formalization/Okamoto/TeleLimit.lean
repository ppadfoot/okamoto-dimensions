import Okamoto.TeleIneq

/-! # The telescoping sum, after the depth limit (Section 3)

Let the depth `dp → ∞` in the telescoping inequality. Expanding one symbol at a
time with `f`, the right side becomes `Σ_{i<n} E Σ_j [f(2^{-j-l} ρ e^{S_i}) - f(2^{-j+l} ρ e^{S_i})]`;
for each path the inner sum cancels except for `2l` pairs of terms. -/

namespace Okamoto.Info
noncomputable section
open Real Finset Filter Topology

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

/-- `G(s) = 𝓗_{s/M}(T) - 𝓗_{Ms}(T)`. -/
def GT (M : ℕ) (s : ℝ) : ℝ := S.HT (s / M) - S.HT (M * s)

lemma tendsto_Gm {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun dp => Gm (iidP S.p dp) (S.Tvar dp) M s) atTop (𝓝 (S.GT M s)) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  exact (S.tendsto_HT (by positivity)).sub (S.tendsto_HT (by positivity))

lemma tendsto_shift (n : ℕ) : Tendsto (fun dp : ℕ => n + dp) atTop atTop :=
  tendsto_atTop_atTop.mpr fun a => ⟨a, fun b hb => by omega⟩

/-- The telescoping inequality after letting the depth tend to infinity. -/
theorem tele_limit {δ : ℝ} (hδ : 0 < δ) (hdef : ∀ v > 0, δ ≤ S.gdef v)
    {b N k M : ℕ} (hk : 1 ≤ k) (hM : 16 * k < M) (hMδ : (16 * k + 1) * log 2 / M ≤ δ / 4)
    {ρ : ℝ} (hρ : 0 < ρ) {J : ℕ}
    (hJ : ∀ w w' : Fin (b * N) → ι, S.Tvar (b * N) w ≠ S.Tvar (b * N) w' →
      scl ρ J ≤ |S.Tvar (b * N) w - S.Tvar (b * N) w'|) :
    k * ((ent (iidP S.p (b * N)) (pr (blockC b N) (S.Tvar (b * N))) -
        ent (iidP S.p (b * N)) (blockC b N)) - (S.HT ρ + log 2)) ≤
      (Fintype.card (Fin b → ι) * N : ℕ) * log (k + 1) +
        k * (3 + k * log 5) / (δ / 2) * ∑ j ∈ range J,
          (S.GT M (scl ρ j) - ∑ w : Fin (b * N) → ι, iidP S.p (b * N) w *
              S.GT M (scl ρ j / |S.slp (List.ofFn w)|)) := by
  have hM1 : 1 ≤ M := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hw0 : 0 < scl ρ J / (16 * k) := by have := scl_pos hρ J; positivity
  have hev := S.deficit_finite hw0 (by positivity : (0:ℝ) < δ / 4)
  set n := b * N
  have hL : Tendsto (fun dp => (k:ℝ) * ((ent (iidP S.p n) (pr (blockC b N) (S.Tvar n)) -
      ent (iidP S.p n) (blockC b N)) - (avgEnt (iidP S.p (n + dp)) (S.Tvar (n + dp)) ρ + log 2)))
      atTop (𝓝 (k * ((ent (iidP S.p n) (pr (blockC b N) (S.Tvar n)) -
        ent (iidP S.p n) (blockC b N)) - (S.HT ρ + log 2)))) := by
    have h := (S.tendsto_HT hρ).comp (tendsto_shift n)
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (h.add tendsto_const_nhds))
  have hR : Tendsto (fun dp => ((Fintype.card (Fin b → ι) * N : ℕ) : ℝ) * log (k + 1) +
      k * (3 + k * log 5) / (δ / 2) * ∑ j ∈ range J,
        (Gm (iidP S.p (n + dp)) (S.Tvar (n + dp)) M (scl ρ j) -
          ∑ w : Fin n → ι, iidP S.p n w *
            Gm (iidP S.p dp) (S.Tvar dp) M (scl ρ j / |S.slp (List.ofFn w)|))) atTop
      (𝓝 (((Fintype.card (Fin b → ι) * N : ℕ) : ℝ) * log (k + 1) +
        k * (3 + k * log 5) / (δ / 2) * ∑ j ∈ range J,
          (S.GT M (scl ρ j) - ∑ w : Fin n → ι, iidP S.p n w *
              S.GT M (scl ρ j / |S.slp (List.ofFn w)|)))) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ?_))
    have hsj := scl_pos hρ j
    refine ((S.tendsto_Gm hM1 hsj).comp (tendsto_shift n)).sub
      (tendsto_finsetSum _ fun w _ => tendsto_const_nhds.mul (S.tendsto_Gm hM1 ?_))
    exact div_pos hsj (abs_pos.mpr (S.slp_ne _))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [hev] with dp hdp
  exact S.tele_finite hδ hdef hk hM hMδ hρ hJ hdp

/-- Expanding one symbol at a time: `G(s) - E G(s e^{S_n}) = E_n(s/M) - E_n(Ms)`. -/
lemma GT_expand {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    S.GT M s - ∑ w : Fin n → ι, iidP S.p n w * S.GT M (s / |S.slp (List.ofFn w)|) =
      S.En n (s / M) - S.En n (M * s) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have e1 := S.HT_expand (by positivity : 0 < s / M) n
  have e2 := S.HT_expand (by positivity : 0 < M * s) n
  unfold GT
  rw [e1, e2]
  unfold An
  have : ∀ w : Fin n → ι, S.GT M (s / |S.slp (List.ofFn w)|) =
      S.HT (s / M / |S.slp (List.ofFn w)|) - S.HT (M * s / |S.slp (List.ofFn w)|) := by
    intro w; unfold GT; congr 2 <;> ring
  simp only [this, mul_sub, sum_sub_distrib]
  ring

/-- The exact map is a function of the block counts and the height, so
`H(C, T_n) ≥ h_n ≥ n h`. -/
lemma hS_le_ent_blockC (b N : ℕ) :
    S.hS (b * N) ≤ ent (iidP S.p (b * N)) (pr (blockC b N) (S.Tvar (b * N))) := by
  classical
  set g : List (ι → ℕ) → ℝ := fun c =>
    if h : ∃ w : Fin (b * N) → ι, blockC b N w = c then S.slp (List.ofFn (Classical.choose h)) else 0
  have hg : ∀ w, S.slp (List.ofFn w) = g (blockC b N w) := by
    intro w
    have hex : ∃ w', blockC b N w' = blockC b N w := ⟨w, rfl⟩
    simp only [g, dif_pos hex]
    exact S.slp_of_blockC b N (Classical.choose_spec hex).symm
  have h := ent_comp_le (X := pr (blockC b N) (S.Tvar (b * N))) (iidP_nonneg S.p_nonneg (b * N))
    (fun x => (g x.1, x.2))
  refine le_trans (le_of_eq ?_) h
  unfold hS
  congr 1
  funext w
  simp only [Function.comp, pr, emapS, hg w, Tvar]

/-- The slope of a word is the product of the letter slopes. -/
lemma slp_ofFn {j : ℕ} (v : Fin j → ι) : S.slp (List.ofFn v) = ∏ t, S.l (v t) := by
  induction j with
  | zero => simp [slp]
  | succ j ih =>
    rw [List.ofFn_succ, slp, ih, Fin.prod_univ_succ]

lemma log_inv_slp {j : ℕ} (v : Fin j → ι) :
    log (1 / |S.slp (List.ofFn v)|) = ∑ t, log (1 / |S.l (v t)|) := by
  rw [S.slp_ofFn, abs_prod, one_div, log_inv, log_prod (fun t _ => abs_ne_zero.mpr (S.l_ne _)),
    ← sum_neg_distrib]
  exact sum_congr rfl fun t _ => by rw [one_div, log_inv]

/-- The telescoping sum, path by path: `2l` pairs of values of `f`. -/
theorem En_tele_le (l J n : ℕ) {ρ ε s0 : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hgood : ∀ s, 0 < s → s ≤ s0 → S.Istar - ε ≤ S.frate s) :
    ∑ j ∈ range J, (S.En n (scl ρ j / (2 ^ l : ℕ)) - S.En n ((2 ^ l : ℕ) * scl ρ j)) ≤
      ∑ i ∈ range n, ∑ v : Fin i → ι, iidP S.p i v *
        (2 * l * ε + 2 * l * S.Istar *
          (if s0 < 2 ^ l * ρ / |S.slp (List.ofFn v)| then 1 else 0)) := by
  unfold En
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp only [← mul_sub]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (iidP_nonneg S.p_nonneg i v)
  set x := ρ / |S.slp (List.ofFn v)|
  have hsl : 0 < |S.slp (List.ofFn v)| := abs_pos.mpr (S.slp_ne _)
  have hx : 0 < x := div_pos hρ hsl
  set a : ℤ → ℝ := fun t => S.frate (x / (2:ℝ) ^ t)
  have e1 : ∀ j : ℕ, S.frate (scl ρ j / ((2 ^ l : ℕ) : ℝ) / |S.slp (List.ofFn v)|) =
      a ((j:ℤ) + l) := by
    intro j; simp only [a, x, scl]; congr 1
    rw [zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]; push_cast; field_simp
  have e2 : ∀ j : ℕ, S.frate (((2 ^ l : ℕ) : ℝ) * scl ρ j / |S.slp (List.ofFn v)|) =
      a ((j:ℤ) - l) := by
    intro j; simp only [a, x, scl]; congr 1
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]; push_cast; field_simp
  simp only [e1, e2]
  have hpos : ∀ t : ℤ, 0 < x / (2:ℝ) ^ t := fun t => div_pos hx (zpow_pos two_pos t)
  have hI := S.Istar_nonneg
  split_ifs with hbad
  · have := telescope_bound a l J (lo := 0) (hi := S.Istar) fun t _ _ =>
      ⟨S.frate_nonneg (hpos t), S.frate_le_Istar (hpos t)⟩
    nlinarith
  · push Not at hbad
    have := telescope_bound a l J (lo := S.Istar - ε) (hi := S.Istar) fun t ht _ => by
      refine ⟨hgood _ (hpos t) ?_, S.frate_le_Istar (hpos t)⟩
      have h1 : x / (2:ℝ) ^ t ≤ x * 2 ^ l := by
        rw [div_le_iff₀ (zpow_pos two_pos t)]
        have : (1:ℝ) ≤ 2 ^ l * 2 ^ t := by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
          exact one_le_zpow₀ one_le_two (by omega)
        nlinarith
      calc x / (2:ℝ) ^ t ≤ x * 2 ^ l := h1
        _ = 2 ^ l * ρ / |S.slp (List.ofFn v)| := by simp only [x]; ring
        _ ≤ s0 := hbad
    nlinarith

end AffSys
end
end Okamoto.Info
