import Okamoto.Carpet10
/-!
# Theorem 2: the finite exponents persist

For `N = h n' + b`, the concatenations of `h` selected blocks with a fixed suffix of length `b`
lie in one type at length `N` and occupy distinct cells.  Hence
`P_N ≥ h log(BL) / X_N`, and, when the final fast axis is that of the blocks,
`P_N ≥ h log B / Y_N + h log L / X_N`.  Letting `h → ∞` gives
`liminf_N P_N ≥ P_n − E_n`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

lemma tendsto_lin_div (a : ℝ) {X : ℝ} (C : ℝ) (hX : 0 < X) :
    Tendsto (fun h : ℕ => (h:ℝ) * a / ((h:ℝ) * X + C)) atTop (𝓝 (a / X)) := by
  have h1 : Tendsto (fun h : ℕ => a / (X + C / (h:ℝ))) atTop (𝓝 (a / (X + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C))
      (by rw [add_zero]; exact hX.ne')
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  field_simp

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)
variable {B L : ℕ} [NeZero B] [NeZero L]

lemma fastX_of_lt {c : ι × Bool → ℕ} {e : Bool} (h : S.sideAlong e c < S.sideAlong (!e) c) :
    S.fastX c = e := by
  unfold fastX; unfold sideAlong at h
  cases e
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true] at h
    simp [not_le.mpr h]
  · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp [h.le]

lemma rs_eq_side (c : ι × Bool → ℕ) :
    S.rs c = S.sideAlong (S.fastX c) c ∧ S.Rs c = S.sideAlong (!S.fastX c) c := by
  obtain ⟨h1, h2⟩ := S.rs_Rs_eq c
  rcases Bool.eq_false_or_eq_true (S.fastX c) with hf | hf <;> simp [sideAlong, h1, h2, hf]

lemma neg_log_side_le {σ a : ℝ} {h b n' : ℕ} (ha0 : 0 < a) (hσ : S.rmin ^ b ≤ σ) (hb : b ≤ n') :
    -log (a ^ h * σ) ≤ h * (-log a) + n' * S.bet := by
  have hr := S.rmin_pos
  have hσ0 : 0 < σ := (pow_pos hr b).trans_le hσ
  rw [log_mul (pow_pos ha0 h).ne' hσ0.ne', log_pow]
  have h1 := log_le_log (pow_pos hr b) hσ
  rw [log_pow] at h1
  have h2 : (b:ℝ) * S.bet ≤ n' * S.bet :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (S.alp_pos.le.trans S.alp_le_bet)
  unfold bet at h2 ⊢
  linarith

section persist

variable (T : DSys B L) (ws : Fin B × Fin L → List ι) (hF : ∀ v, T.F v = S.wmap (ws v))
  {n' : ℕ} (hlen : ∀ v, (ws v).length = n') (hty : ∀ v v', S.tvec (ws v) = S.tvec (ws v'))
include hF hlen hty

/-- **Exponents of concatenations.** -/
theorem Pn_concat (h : ℕ) (s : List ι) (hs : s.length ≤ n') (hN : 1 ≤ h * n' + s.length) :
    (h:ℝ) * log ((B:ℝ) * L) / ((h:ℝ) * max (-log T.a1) (-log T.a2) + n' * S.bet) ≤
      S.Pn (h * n' + s.length) ∧
    (T.a1 ^ h < T.a2 ^ h * S.rmin ^ n' →
      (h:ℝ) * log B / ((h:ℝ) * (-log T.a2) + n' * S.bet) +
        (h:ℝ) * log L / ((h:ℝ) * (-log T.a1) + n' * S.bet) ≤ S.Pn (h * n' + s.length)) := by
  classical
  set N := h * n' + s.length
  set x0 : Fin h → Fin B × Fin L := fun _ => default
  set cN := S.tvec (Wd ws x0 s)
  have hlen' : ∀ y : Fin h → Fin B × Fin L, (Wd ws y s).length = N := by
    intro y; rw [Wd, List.length_append, S.len_blk T ws hF hlen, List.length_ofFn]
  have hty' : ∀ x : Fin h → Fin B × Fin L, S.tvec (Wd ws x s) = cN := by
    intro x
    show S.tvec (Wd ws x s) = S.tvec (Wd ws x0 s)
    rw [Wd, Wd, tvec_append, tvec_append, S.wmap_blk T ws hF, S.wmap_blk T ws hF,
      S.tvec_blk T ws hF hty default, S.tvec_blk T ws hF hty default, List.length_ofFn,
      List.length_ofFn, (T.wmap_diag _).1, (T.wmap_diag _).1]
  have hcN : cN ∈ S.tys N := (S.mem_tys).mpr ⟨_, hlen' x0, rfl⟩
  have hW : ∀ x ∈ (Finset.univ : Finset (Fin h → Fin B × Fin L)), Wd ws x s ∈ S.Wt cN N := fun x _ =>
    Finset.mem_filter.mpr ⟨mem_iwords.mpr (hlen' x), hty' x⟩
  have hinj : ∀ x ∈ (Finset.univ : Finset (Fin h → Fin B × Fin L)), ∀ y ∈ (Finset.univ : Finset (Fin h → Fin B × Fin L)),
      S.icell (Wd ws x s) = S.icell (Wd ws y s) → S.jcell (Wd ws x s) = S.jcell (Wd ws y s) →
      x = y := fun x _ y _ h1 h2 => S.Wd_cells T ws hF hty hlen x y s h1 h2
  obtain ⟨hθ0, hθ1⟩ := S.theta_mem hN hcN
  have hcard : ((Finset.univ : Finset (Fin h → Fin B × Fin L)).card : ℝ) = ((B:ℝ) * L) ^ h := by
    simp [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  have hBL : (0:ℝ) < (B:ℝ) * L := by
    have : (0:ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
    have : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hB0 : (0:ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have hL0 : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hY := S.Ye_pos hN hcN
  have hX := S.Xe_pos hN hcN
  have hPt : S.Pt cN N ≤ S.Pn N := S.Pt_le_Pn hcN
  -- sides of the final type
  have hsd := S.side_Wd T ws hF x0 s
  have hσ : ∀ e, S.rmin ^ s.length ≤ |scl e (S.wmap s)| := by
    intro e; have := S.sides_ge s; unfold scl; cases e <;> simp [this.1, this.2]
  have hE1 : -log (S.sideAlong T.b cN) ≤ h * (-log T.a1) + n' * S.bet := by
    rw [hsd.1]; exact S.neg_log_side_le T.a1_pos (hσ _) hs
  have hE2 : -log (S.sideAlong (!T.b) cN) ≤ h * (-log T.a2) + n' * S.bet := by
    rw [hsd.2]; exact S.neg_log_side_le T.a2_pos (hσ _) hs
  have hXe : S.Xe cN ≤ h * max (-log T.a1) (-log T.a2) + n' * S.bet := by
    unfold Xe; rw [(S.rs_eq_side cN).1]
    have hm1 : (h:ℝ) * (-log T.a1) ≤ h * max (-log T.a1) (-log T.a2) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    have hm2 : (h:ℝ) * (-log T.a2) ≤ h * max (-log T.a1) (-log T.a2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
    have hcase : S.fastX cN = T.b ∨ S.fastX cN = !T.b := by
      cases S.fastX cN <;> cases T.b <;> simp
    rcases hcase with hf | hf <;> rw [hf] <;> linarith [hE1, hE2]
  refine ⟨?_, fun hlt => ?_⟩
  · -- the general bound
    have hZ := S.Zt_ge hN hcN Finset.univ (fun x => Wd ws x s) hW hinj
      (K := ((B:ℝ) * L) ^ h) (fun j => by
        rw [← hcard]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
    rw [hcard, ← rpow_natCast, ← rpow_one_add' (by positivity) (by linarith)] at hZ
    have hZ' : (h:ℝ) * log ((B:ℝ) * L) * (S.Ye cN / S.Xe cN) ≤ log (S.Zt cN N) := by
      have := log_le_log (by positivity) hZ
      rw [log_rpow (by positivity), log_rpow hBL] at this
      have e : (1 + (S.Ye cN / S.Xe cN - 1)) = S.Ye cN / S.Xe cN := by ring
      rw [e] at this; linarith
    have hl : 0 ≤ (h:ℝ) * log ((B:ℝ) * L) :=
      mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by
        have : (1:ℝ) ≤ B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
        have : (1:ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
        nlinarith))
    calc (h:ℝ) * log ((B:ℝ) * L) / ((h:ℝ) * max (-log T.a1) (-log T.a2) + n' * S.bet)
        ≤ (h:ℝ) * log ((B:ℝ) * L) / S.Xe cN := div_le_div_of_nonneg_left hl hX hXe
      _ = (h:ℝ) * log ((B:ℝ) * L) * (S.Ye cN / S.Xe cN) / S.Ye cN := by
          field_simp
      _ ≤ log (S.Zt cN N) / S.Ye cN := div_le_div_of_nonneg_right hZ' hY.le
      _ ≤ S.Pn N := hPt
  · -- the fast axis of the blocks is the final fast axis
    have hfast : ∀ x : Fin h → Fin B × Fin L, S.fastX (S.tvec (Wd ws x s)) = T.b := by
      intro x; rw [hty' x]
      refine S.fastX_of_lt ?_
      rw [hsd.1, hsd.2]
      have h1 := S.abs_scl_le_one s T.b
      have h2 := hσ (!T.b)
      have h3 : S.rmin ^ n' ≤ S.rmin ^ s.length :=
        pow_le_pow_of_le_one S.rmin_pos.le S.rmin_le_one hs
      have ha := pow_pos T.a1_pos h
      have hb := pow_pos T.a2_pos h
      nlinarith [abs_nonneg (scl T.b (S.wmap s))]
    have hZ := S.Zt_ge hN hcN Finset.univ (fun x => Wd ws x s) hW hinj
      (K := ((L:ℝ)) ^ h) (fun j => by
        exact_mod_cast S.Wd_row T ws hF hty hlen s hfast j)
    rw [hcard] at hZ
    have hZ' : (h:ℝ) * log B + (h:ℝ) * log L * (S.Ye cN / S.Xe cN) ≤ log (S.Zt cN N) := by
      have := log_le_log (by positivity) hZ
      rw [log_mul (by positivity) (by positivity), log_rpow (by positivity), log_pow, log_pow,
        log_mul hB0.ne' hL0.ne'] at this
      nlinarith
    have hf0 : S.fastX cN = T.b := hty' x0 ▸ hfast x0
    have hXe' : S.Xe cN ≤ h * (-log T.a1) + n' * S.bet := by
      unfold Xe; rw [(S.rs_eq_side cN).1, hf0]; exact hE1
    have hYe' : S.Ye cN ≤ h * (-log T.a2) + n' * S.bet := by
      unfold Ye; rw [(S.rs_eq_side cN).2, hf0]; exact hE2
    have hlB : 0 ≤ (h:ℝ) * log B := mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)))
    have hlL : 0 ≤ (h:ℝ) * log L := mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)))
    calc (h:ℝ) * log B / ((h:ℝ) * (-log T.a2) + n' * S.bet) +
          (h:ℝ) * log L / ((h:ℝ) * (-log T.a1) + n' * S.bet)
        ≤ (h:ℝ) * log B / S.Ye cN + (h:ℝ) * log L / S.Xe cN :=
          add_le_add (div_le_div_of_nonneg_left hlB hY hYe') (div_le_div_of_nonneg_left hlL hX hXe')
      _ = ((h:ℝ) * log B + (h:ℝ) * log L * (S.Ye cN / S.Xe cN)) / S.Ye cN := by
          field_simp
      _ ≤ log (S.Zt cN N) / S.Ye cN := div_le_div_of_nonneg_right hZ' hY.le
      _ ≤ S.Pn N := hPt

end persist

/-- **Persistence.** `liminf_N P_N ≥ P_n − E_n`. -/
theorem persist {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, S.Pn n - S.Er n - ε ≤ S.Pn N := by
  classical
  obtain ⟨c, hc, he⟩ := S.exists_Pn n
  obtain ⟨B, L, _, _, T, ws, n', hF, hlen, hn1, -, hty, f1, f2⟩ := S.exists_dsys hn hc
  have hn' : n' ≠ 0 := by omega
  set i0 : ι := Classical.arbitrary ι
  set C := (n':ℝ) * S.bet
  have hX1 : 0 < -log T.a1 := neg_pos.mpr (log_neg T.a1_pos T.a1_lt)
  have hX2 : 0 < -log T.a2 := neg_pos.mpr (log_neg T.a2_pos T.a2_lt)
  -- a bound in terms of `h = N / n'` valid eventually in `h`
  suffices key : ∀ᶠ h in atTop, ∀ s : List ι, s.length ≤ n' → 1 ≤ h * n' + s.length →
      S.Pn n - S.Er n - ε ≤ S.Pn (h * n' + s.length) by
    filter_upwards [(Nat.tendsto_div_const_atTop hn').eventually key, eventually_ge_atTop 1]
      with N hN hN1
    have hs : (List.replicate (N % n') i0).length ≤ n' := by
      rw [List.length_replicate]; exact (Nat.mod_lt _ (by omega)).le
    have e : N / n' * n' + (List.replicate (N % n') i0).length = N := by
      rw [List.length_replicate]; exact Nat.div_add_mod' N n'
    have := hN _ hs (by rw [e]; exact hN1)
    rwa [e] at this
  rcases lt_or_ge T.a1 T.a2 with hlt | hge
  · -- the fast axis of the blocks persists
    have hg : Tendsto (fun h : ℕ => (h:ℝ) * log B / ((h:ℝ) * (-log T.a2) + C) +
        (h:ℝ) * log L / ((h:ℝ) * (-log T.a1) + C)) atTop
        (𝓝 (log B / (-log T.a2) + log L / (-log T.a1))) :=
      (tendsto_lin_div _ C hX2).add (tendsto_lin_div _ C hX1)
    have hlim : T.sdim - ε < log B / (-log T.a2) + log L / (-log T.a1) := by
      unfold DSys.sdim; linarith
    have hq : Tendsto (fun h : ℕ => (T.a1 / T.a2) ^ h) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg T.a1_pos.le T.a2_pos.le)
        ((div_lt_one T.a2_pos).mpr hlt)
    filter_upwards [hg.eventually (lt_mem_nhds hlim),
      hq.eventually (gt_mem_nhds (pow_pos S.rmin_pos n'))] with h h1 h2 s hs hN
    have hcmp : T.a1 ^ h < T.a2 ^ h * S.rmin ^ n' := by
      have : T.a1 ^ h = (T.a1 / T.a2) ^ h * T.a2 ^ h := by
        rw [div_pow, div_mul_cancel₀ _ (pow_pos T.a2_pos h).ne']
      rw [this, mul_comm (T.a2 ^ h)]
      exact mul_lt_mul_of_pos_right h2 (pow_pos T.a2_pos h)
    have := (S.Pn_concat T ws hF hlen hty h s hs hN).2 hcmp
    rw [he]; linarith
  · -- otherwise compare with the slow exponent
    have hmax : max (-log T.a1) (-log T.a2) = -log T.a2 :=
      max_eq_right (neg_le_neg (log_le_log T.a2_pos hge))
    have hg : Tendsto (fun h : ℕ => (h:ℝ) * log ((B:ℝ) * L) /
        ((h:ℝ) * max (-log T.a1) (-log T.a2) + C)) atTop
        (𝓝 (log ((B:ℝ) * L) / max (-log T.a1) (-log T.a2))) :=
      tendsto_lin_div _ C (lt_max_of_lt_right hX2)
    have hlim : log ((B:ℝ) * L) / (-log T.a2) - ε <
        log ((B:ℝ) * L) / max (-log T.a1) (-log T.a2) := by rw [hmax]; linarith
    filter_upwards [hg.eventually (lt_mem_nhds hlim)] with h h1 s hs hN
    have := (S.Pn_concat T ws hF hlen hty h s hs hN).1
    rw [he]; linarith


end PSys
end Carpet
end
end Okamoto
