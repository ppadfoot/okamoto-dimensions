import Okamoto.Carpet8
/-!
# Theorem 2: the lower bound `dim_H K ≥ P_n − O(log(n+1)/n)`

The selected subsystem of a type is a homogeneous diagonal system whose sides along the fast and
slow axes are `e^{-X}` and `e^{-Y}` up to one bounded factor.  Its Bernoulli dimension
`log L / X₁ + log B / X₂` is at least `log Z / Y` up to `O(log(n+1)/n)`.
-/
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Carpet
open PMap

/-! ### Real inequalities -/

lemma inv_diff {l X Y m β : ℝ} (hl0 : 0 ≤ l) (hm : 0 < m) (hX : m ≤ X) (hXY : X ≤ Y)
    (hY : Y ≤ X + β) : l / X ≤ l / Y + l * β / m ^ 2 := by
  have hX0 : 0 < X := hm.trans_le hX
  have hY0 : 0 < Y := hX0.trans_le hXY
  have e : l / X - l / Y = l * (Y - X) / (X * Y) := by field_simp
  have h1 : l * (Y - X) ≤ l * β := mul_le_mul_of_nonneg_left (by linarith) hl0
  have h2 : m ^ 2 ≤ X * Y := by nlinarith
  have h3 : l * (Y - X) / (X * Y) ≤ l * β / m ^ 2 := by
    rcases (mul_nonneg hl0 (sub_nonneg.mpr hXY)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_div]
      exact div_nonneg (le_trans (le_of_eq h0) h1) (by positivity)
    · calc l * (Y - X) / (X * Y) ≤ l * β / (X * Y) := by gcongr
        _ ≤ l * β / m ^ 2 := div_le_div_of_nonneg_left (hpos.le.trans h1) (by positivity) h2
  linarith

lemma exp_compare {lZ lB lL Ye Xe X1 X2 K0 α β ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hα : 0 < α)
    (hβ : 0 ≤ β) (hK0 : 0 ≤ K0) (hlB0 : 0 ≤ lB) (hlL0 : 0 ≤ lL) (hlB : lB ≤ n * ℓ)
    (hlL : lL ≤ n * ℓ) (hYe : n * α ≤ Ye) (hYX : Ye ≤ Xe) (hX1 : Xe ≤ X1) (hX1' : X1 ≤ Xe + β)
    (hX2 : Ye ≤ X2) (hX2' : X2 ≤ Ye + β) (hZ : lZ ≤ K0 + lB + Ye / Xe * lL) :
    lZ / Ye ≤ lL / X1 + lB / X2 + (K0 / α + 2 * ℓ * β / α ^ 2) / n ∧
    lZ / Ye ≤ (lB + lL) / X2 + (K0 / α + 2 * ℓ * β / α ^ 2) / n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < n * α := mul_pos hn0 hα
  have hY0 : 0 < Ye := hm.trans_le hYe
  have hX0 : 0 < Xe := hY0.trans_le hYX
  have s1 : lZ / Ye ≤ K0 / Ye + lB / Ye + lL / Xe := by
    have : (K0 + lB + Ye / Xe * lL) / Ye = K0 / Ye + lB / Ye + lL / Xe := by
      field_simp
    rw [← this]; exact div_le_div_of_nonneg_right hZ hY0.le
  have s2 : K0 / Ye ≤ (K0 / α) / n := by
    rw [div_div, mul_comm α]; exact div_le_div_of_nonneg_left hK0 hm hYe
  have hℓ : 0 ≤ ℓ := by
    by_contra h; push Not at h; nlinarith
  have hq : ∀ l, 0 ≤ l → l ≤ n * ℓ → l * β / (n * α) ^ 2 ≤ ℓ * β / α ^ 2 / n := by
    intro l hl0 hl
    rw [div_div, mul_pow]
    have : l * β ≤ n * ℓ * β := mul_le_mul_of_nonneg_right hl hβ
    calc l * β / ((n:ℝ) ^ 2 * α ^ 2) ≤ n * ℓ * β / ((n:ℝ) ^ 2 * α ^ 2) := by gcongr
      _ = ℓ * β / (α ^ 2 * n) := by field_simp
  have s3 : lL / Xe ≤ lL / X1 + ℓ * β / α ^ 2 / n :=
    (inv_diff hlL0 hm (hYe.trans hYX) hX1 hX1').trans (by linarith [hq lL hlL0 hlL])
  have s4 : lB / Ye ≤ lB / X2 + ℓ * β / α ^ 2 / n :=
    (inv_diff hlB0 hm hYe hX2 hX2').trans (by linarith [hq lB hlB0 hlB])
  have e2 : (K0 / α + 2 * ℓ * β / α ^ 2) / n = K0 / α / n + 2 * (ℓ * β / α ^ 2 / n) := by ring
  constructor
  · rw [e2]; linarith
  · have s5 : lL / Xe ≤ lL / Ye := div_le_div_of_nonneg_left hlL0 hY0 hYX
    have s6 : (lB + lL) / Ye ≤ (lB + lL) / X2 + 2 * (ℓ * β / α ^ 2 / n) := by
      refine (inv_diff (add_nonneg hlB0 hlL0) hm hYe hX2 hX2').trans ?_
      have h2 : (lB + lL) * β / (n * α) ^ 2 ≤ 2 * (ℓ * β / α ^ 2 / n) := by
        have h' := hq lB hlB0 hlB; have h'' := hq lL hlL0 hlL
        have : (lB + lL) * β / (n * α) ^ 2 = lB * β / (n * α) ^ 2 + lL * β / (n * α) ^ 2 := by
          ring
        linarith
      linarith
    rw [e2]
    have : lB / Ye + lL / Ye = (lB + lL) / Ye := by ring
    linarith

namespace PSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : PSys ι)

/-- The error term of the lower bound. -/
def Er (n : ℕ) : ℝ :=
  (log (32 * ((n * Fintype.card ι : ℕ) + 1 : ℝ)) / S.alp +
    2 * log (Fintype.card ι) * S.bet / S.alp ^ 2) / n

lemma card_iwords_le (n : ℕ) : (iwords (ι := ι) n).card ≤ Fintype.card ι ^ n := by
  unfold iwords
  exact (Finset.card_image_le).trans (by simp)

lemma lin_eq_of_tvec {w w' : List ι} (h : S.tvec w = S.tvec w') :
    (S.wmap w).cx = (S.wmap w').cx ∧ (S.wmap w).cy = (S.wmap w').cy ∧
      (S.wmap w).sw = (S.wmap w').sw := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(S.wmap_lin w).1, (S.wmap_lin w').1, h]
  · rw [(S.wmap_lin w).2, (S.wmap_lin w').2, h]
  · rw [S.wmap_sw, S.wmap_sw, h]

lemma rmin_le_one : S.rmin ≤ 1 := S.rmin_le_rmax.trans (S.rmax_lt_one.le)

lemma sides_sfx (w sfx : List ι) (hs : sfx.length ≤ 1) :
    (S.rmin * |(S.wmap w).cx| ≤ |(S.wmap (w ++ sfx)).cx| ∧
      |(S.wmap (w ++ sfx)).cx| ≤ |(S.wmap w).cx|) ∧
    (S.rmin * |(S.wmap w).cy| ≤ |(S.wmap (w ++ sfx)).cy| ∧
      |(S.wmap (w ++ sfx)).cy| ≤ |(S.wmap w).cy|) := by
  have g1 := S.sides_ge sfx
  have g2 := S.sides_le sfx
  have hr0 := S.rmin_pos.le
  have hr1 := S.rmin_le_one
  have hlo : S.rmin ≤ S.rmin ^ sfx.length := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h | h <;> rw [h] <;> simp [hr1]
  have hhi : S.rmax ^ sfx.length ≤ 1 := pow_le_one₀ S.rmax_nonneg S.rmax_lt_one.le
  rw [wmap_append, comp_cx_abs, comp_cy_abs]
  have ax := abs_nonneg (S.wmap w).cx
  have ay := abs_nonneg (S.wmap w).cy
  have b1 := abs_nonneg (S.wmap sfx).cx
  have b2 := abs_nonneg (S.wmap sfx).cy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> split_ifs <;>
    nlinarith [g1.1, g1.2, g2.1, g2.2]

lemma flipc_add (a b : ι × Bool → ℕ) : flipc (a + b) = flipc a + flipc b := rfl

lemma flipc_flipc (a : ι × Bool → ℕ) : flipc (flipc a) = a := by
  funext q; simp [flipc]

lemma tvec_append (u w : List ι) : S.tvec (u ++ w) =
    S.tvec u + (if (S.wmap u).sw then flipc (S.tvec w) else S.tvec w) := by
  induction u with
  | nil => simp [tvec, idm]
  | cons i u ih =>
    rw [List.cons_append]
    simp only [tvec, ih, wmap_cons, comp]
    rcases Bool.eq_false_or_eq_true (S.F i).sw with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (S.wmap u).sw with h2 | h2 <;>
      simp [h1, h2, flipc_add, flipc_flipc, add_assoc]

lemma tvec_append_congr {u u' : List ι} (h : S.tvec u = S.tvec u') (w : List ι) :
    S.tvec (u ++ w) = S.tvec (u' ++ w) := by
  rw [S.tvec_append, S.tvec_append, h, (S.lin_eq_of_tvec h).2.2]

lemma slowP_eq (c : ι × Bool → ℕ) (p : Plane) : crd (!S.fastX c) p = S.slowP c p := by
  unfold crd slowP; cases S.fastX c <;> rfl

lemma fastP_eq (c : ι × Bool → ℕ) (p : Plane) : crd (S.fastX c) p = S.fastP c p := by
  unfold crd fastP; cases S.fastX c <;> rfl

lemma rs_Rs_eq (c : ι × Bool → ℕ) :
    S.rs c = (if S.fastX c then S.lx c else S.ly c) ∧
      S.Rs c = (if S.fastX c then S.ly c else S.lx c) := by
  unfold rs Rs fastX
  by_cases h : S.lx c ≤ S.ly c
  · simp [h, min_eq_left h, max_eq_right h]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    push Not at h
    exact ⟨min_eq_right h.le, max_eq_left h.le⟩

/-- **The selected subsystem.** -/
theorem exists_dsys {n : ℕ} (hn : 1 ≤ n) {c : ι × Bool → ℕ} (hc : c ∈ S.tys n) :
    ∃ (B L : ℕ) (_ : NeZero B) (_ : NeZero L) (T : DSys B L) (ws : Fin B × Fin L → List ι)
      (n' : ℕ), (∀ v, T.F v = S.wmap (ws v)) ∧ (∀ v, (ws v).length = n') ∧ n ≤ n' ∧
      n' ≤ n + 1 ∧ (∀ v v', S.tvec (ws v) = S.tvec (ws v')) ∧
      S.Pt c n ≤ T.sdim + S.Er n ∧ S.Pt c n ≤ log ((B:ℝ) * L) / (-log T.a2) + S.Er n := by
  classical
  obtain ⟨hθ0, hθ1⟩ := S.theta_mem hn hc
  set Hm := n * Fintype.card ι
  have hWt : (S.Wt c n).card ≤ Fintype.card ι ^ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_iwords_le n)
  have hcols : ∀ j, (S.colsT c n j).card ≤ Fintype.card ι ^ n := fun j =>
    Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hWt)
  have hrows : (S.rowsT c n).card ≤ Fintype.card ι ^ n := Finset.card_image_le.trans hWt
  have hpow : Fintype.card ι ^ n < 2 ^ (Hm + 1) := by
    calc Fintype.card ι ^ n ≤ (2 ^ Fintype.card ι) ^ n :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ Hm := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (Hm + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨L, Rsel, Csel, hL1, hRsub, hC, hrowmod, hcolmod, hZ⟩ :=
    select (S.rowsT c n) (S.colsT c n) hθ0 hθ1 Hm (fun j _ => (hcols j).trans_lt hpow)
      (fun j hj => S.colsT_nonempty hj)
  set B := Rsel.card with hBdef
  have hZ1 := S.one_le_Zt hn hc
  have hB1 : 1 ≤ B := by
    by_contra h
    have hB0 : B = 0 := by omega
    have : S.Zt c n ≤ 0 := by
      have := hZ; rw [hB0] at this; simp only [Nat.cast_zero, zero_mul, mul_zero] at this
      exact this
    linarith
  haveI : NeZero B := ⟨by omega⟩
  haveI : NeZero L := ⟨by omega⟩
  -- enumerations
  set eR : Fin B ≃ Rsel := Rsel.equivFin.symm
  set row : Fin B → ℕ := fun a => (eR a).1
  have hrow_mem : ∀ a, row a ∈ Rsel := fun a => (eR a).2
  have hrow_inj : ∀ a a', row a = row a' → a = a' := fun a a' h => eR.injective (Subtype.ext h)
  set col : Fin B → Fin L → ℕ := fun a b =>
    ((Csel (row a)).equivFin.symm (Fin.cast (hC (row a) (hrow_mem a)).2.symm b)).1
  have hcol_mem : ∀ a b, col a b ∈ Csel (row a) := fun a b => Subtype.prop _
  have hcol_inj : ∀ a b b', col a b = col a b' → b = b' := by
    intro a b b' h
    have := (Csel (row a)).equivFin.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  -- words
  have hexw : ∀ a b, ∃ w, w ∈ S.Wt c n ∧ S.jcell w = row a ∧ S.icell w = col a b := by
    intro a b
    have hm : col a b ∈ S.colsT c n (row a) := (hC _ (hrow_mem a)).1 (hcol_mem a b)
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hm
    exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2, he⟩
  choose wd hwd using hexw
  have hwd_len : ∀ a b, (wd a b).length = n := fun a b =>
    mem_iwords.mp (Finset.mem_filter.mp (hwd a b).1).1
  have hwd_ty : ∀ a b, S.tvec (wd a b) = c := fun a b => (Finset.mem_filter.mp (hwd a b).1).2
  -- the swapping suffix
  obtain ⟨w0, hw0, hw0c⟩ := (S.mem_tys).mp hc
  obtain ⟨sfx, hsfx_len, hsfx_sw⟩ : ∃ sfx : List ι, sfx.length ≤ 1 ∧
      (S.wmap sfx).sw = (S.wmap w0).sw := by
    cases h : (S.wmap w0).sw
    · exact ⟨[], by simp, by simp [idm]⟩
    · obtain ⟨σ, hσ⟩ := S.exists_sw_letter h
      exact ⟨[σ], by simp, by simp [comp, idm, hσ]⟩
  set ws : Fin B × Fin L → List ι := fun v => wd v.1 v.2 ++ sfx
  set n' := n + sfx.length
  have hws_len : ∀ v, (ws v).length = n' := fun v => by simp [ws, hwd_len, n']
  have hws_ty : ∀ v v', S.tvec (ws v) = S.tvec (ws v') := by
    intro v v'
    exact S.tvec_append_congr ((hwd_ty v.1 v.2).trans (hwd_ty v'.1 v'.2).symm) sfx
  have hn' : 1 ≤ n' := by omega
  -- the maps
  set F : Fin B × Fin L → PMap := fun v => S.wmap (ws v)
  set v0 : Fin B × Fin L := (⟨0, Nat.pos_of_ne_zero (NeZero.ne B)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩)
  have hlin : ∀ v, (F v).cx = (F v0).cx ∧ (F v).cy = (F v0).cy ∧ (F v).sw = false := by
    intro v
    have h := S.lin_eq_of_tvec ((hwd_ty v.1 v.2).trans (hwd_ty v0.1 v0.2).symm)
    have hs := S.lin_eq_of_tvec ((hwd_ty v.1 v.2).trans hw0c.symm)
    simp only [F, ws, wmap_append, comp, h.1, h.2.1, h.2.2, true_and]
    rw [hsfx_sw, ← h.2.2, hs.2.2]; simp
  have hpos : ∀ v, 0 < |(F v).cx| ∧ |(F v).cx| < 1 ∧ 0 < |(F v).cy| ∧ |(F v).cy| < 1 := by
    intro v
    have g := S.sides_ge (ws v)
    have l := S.sides_le (ws v)
    have h0 := pow_pos S.rmin_pos (ws v).length
    have h1 : S.rmax ^ (ws v).length < 1 :=
      pow_lt_one₀ S.rmax_nonneg S.rmax_lt_one (by rw [hws_len]; omega)
    exact ⟨h0.trans_le g.1, l.1.trans_lt h1, h0.trans_le g.2, l.2.trans_lt h1⟩
  -- sides along the fast and slow axes
  have hside : ∀ v, (S.rmin * S.lx c ≤ |(F v).cx| ∧ |(F v).cx| ≤ S.lx c) ∧
      (S.rmin * S.ly c ≤ |(F v).cy| ∧ |(F v).cy| ≤ S.ly c) := by
    intro v
    have := S.sides_sfx (wd v.1 v.2) sfx hsfx_len
    rw [← S.lx_tvec, ← S.ly_tvec, hwd_ty] at this
    exact this
  set c0 := (F v0).cx
  set d0 := (F v0).cy
  have ha1 : S.rmin * S.rs c ≤ |if S.fastX c then c0 else d0| ∧
      |if S.fastX c then c0 else d0| ≤ S.rs c := by
    rw [(S.rs_Rs_eq c).1]; have := hside v0; split_ifs <;> simp_all
  have ha2 : S.rmin * S.Rs c ≤ |if S.fastX c then d0 else c0| ∧
      |if S.fastX c then d0 else c0| ≤ S.Rs c := by
    rw [(S.rs_Rs_eq c).2]; have := hside v0; split_ifs <;> simp_all
  -- exponents
  have hrs := S.rs_pos hc
  have hRs := hrs.trans_le (S.rs_le_Rs c)
  have hrmin := S.rmin_pos
  set A1 := |if S.fastX c then c0 else d0| with hA1
  set A2 := |if S.fastX c then d0 else c0| with hA2
  have hX1 : S.Xe c ≤ -log A1 ∧ -log A1 ≤ S.Xe c + S.bet := by
    have h0 : 0 < S.rmin * S.rs c := mul_pos hrmin hrs
    constructor
    · exact neg_le_neg (log_le_log (h0.trans_le ha1.1) ha1.2)
    · have := log_le_log h0 ha1.1
      rw [log_mul hrmin.ne' hrs.ne'] at this
      unfold Xe bet; linarith
  have hX2 : S.Ye c ≤ -log A2 ∧ -log A2 ≤ S.Ye c + S.bet := by
    have h0 : 0 < S.rmin * S.Rs c := mul_pos hrmin hRs
    constructor
    · exact neg_le_neg (log_le_log (h0.trans_le ha2.1) ha2.2)
    · have := log_le_log h0 ha2.1
      rw [log_mul hrmin.ne' hRs.ne'] at this
      unfold Ye bet; linarith
  have hB0 : (0:ℝ) < B := by exact_mod_cast hB1
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL1
  have hcard : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hBle : (B:ℝ) ≤ (Fintype.card ι : ℝ) ^ n := by
    have : B ≤ Fintype.card ι ^ n := (Finset.card_le_card hRsub).trans hrows
    exact_mod_cast this
  have hLle : (L:ℝ) ≤ (Fintype.card ι : ℝ) ^ n := by
    obtain ⟨j, hj⟩ : Rsel.Nonempty := Finset.card_pos.mp (by omega)
    have : L ≤ Fintype.card ι ^ n := by
      rw [← (hC j hj).2]; exact (Finset.card_le_card (hC j hj).1).trans (hcols j)
    exact_mod_cast this
  have hZpos : 0 < S.Zt c n := by linarith
  have hlZ : log (S.Zt c n) ≤ log (32 * ((Hm:ℝ) + 1)) + log B + S.Ye c / S.Xe c * log L := by
    have := log_le_log hZpos hZ
    have hH : (0:ℝ) < 32 * ((Hm:ℝ) + 1) := by
      have : (0:ℝ) ≤ Hm := Nat.cast_nonneg Hm
      linarith
    have hr : (0:ℝ) < (L:ℝ) ^ (S.Ye c / S.Xe c) := rpow_pos_of_pos hL0 _
    rw [log_mul hH.ne' (mul_pos hB0 hr).ne', log_mul hB0.ne' hr.ne', log_rpow hL0] at this
    linarith
  obtain ⟨e1, e2⟩ := exp_compare (lZ := log (S.Zt c n)) (lB := log B) (lL := log L)
    (K0 := log (32 * ((Hm:ℝ) + 1))) (ℓ := log (Fintype.card ι)) hn S.alp_pos
    (S.alp_pos.le.trans S.alp_le_bet) (log_nonneg (by linarith [(Nat.cast_nonneg Hm : (0:ℝ) ≤ Hm)]))
    (log_nonneg (by exact_mod_cast hB1)) (log_nonneg (by exact_mod_cast hL1))
    (by rw [← log_pow]; exact log_le_log hB0 hBle)
    (by rw [← log_pow]; exact log_le_log hL0 hLle)
    (S.Ye_ge hc) (S.Ye_le_Xe hc) hX1.1 hX1.2 hX2.1 hX2.2 hlZ
  have f1 : S.Pt c n ≤ log L / (-log A1) + log B / (-log A2) + S.Er n := by
    unfold Pt Er; exact e1
  have f2 : S.Pt c n ≤ log ((B:ℝ) * L) / (-log A2) + S.Er n := by
    unfold Pt Er; rw [log_mul hB0.ne' hL0.ne']; exact e2
  let T : DSys B L :=
    { F := F
      cx_pos := fun v => (hpos v).1
      cx_lt := fun v => (hpos v).2.1
      cy_pos := fun v => (hpos v).2.2.1
      cy_lt := fun v => (hpos v).2.2.2
      maps := fun v => S.rect_wmap_sub (ws v)
      c := c0
      d := d0
      sw0 := fun v => (hlin v).2.2
      cx_eq := fun v => (hlin v).1
      cy_eq := fun v => (hlin v).2.1
      b := S.fastX c
      row_sep := by
        intro v v' hne p hp p' hp'
        have hp1 := S.rect_append_sub _ _ hp
        have hp1' := S.rect_append_sub _ _ hp'
        have hj : S.jcell (wd v.1 v.2) ≠ S.jcell (wd v'.1 v'.2) := by
          rw [(hwd v.1 v.2).2.1, (hwd v'.1 v'.2).2.1]; exact fun h => hne (hrow_inj _ _ h)
        have hm : S.jcell (wd v.1 v.2) % 4 = S.jcell (wd v'.1 v'.2) % 4 := by
          rw [(hwd v.1 v.2).2.1, (hwd v'.1 v'.2).2.1]
          exact hrowmod _ (hrow_mem _) _ (hrow_mem _)
        have g := S.row_gap' (hwd_len _ _) (hwd_len _ _)
          ((hwd_ty _ _).trans (hwd_ty _ _).symm) hm hj hp1 hp1'
        rw [hwd_ty] at g
        rw [S.slowP_eq, S.slowP_eq]
        linarith [ha2.2]
      col_sep := by
        intro v v' heq hne p hp p' hp'
        have hp1 := S.rect_append_sub _ _ hp
        have hp1' := S.rect_append_sub _ _ hp'
        have h2 : v.2 ≠ v'.2 := fun h => hne (Prod.ext heq h)
        have hi : S.icell (wd v.1 v.2) ≠ S.icell (wd v'.1 v'.2) := by
          rw [(hwd v.1 v.2).2.2, (hwd v'.1 v'.2).2.2, heq]
          exact fun h => h2 (hcol_inj _ _ _ h)
        have hm : S.icell (wd v.1 v.2) % 4 = S.icell (wd v'.1 v'.2) % 4 := by
          rw [(hwd v.1 v.2).2.2, (hwd v'.1 v'.2).2.2, heq]
          exact hcolmod _ (hrow_mem _) _ (hcol_mem _ _) _ (hcol_mem _ _)
        have g := S.col_gap' (hwd_len _ _) (hwd_len _ _)
          ((hwd_ty _ _).trans (hwd_ty _ _).symm) hm hi hp1 hp1'
        rw [hwd_ty] at g
        rw [S.fastP_eq, S.fastP_eq]
        linarith [ha1.2] }
  refine ⟨B, L, inferInstance, inferInstance, T, ws, n', fun v => rfl, hws_len, by omega,
    by omega, hws_ty, f1, f2⟩

lemma isClosed_K : IsClosed S.K := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  exact S.isCompact_K.isClosed

lemma dsys_K_sub {B L : ℕ} [NeZero B] [NeZero L] (T : DSys B L) (ws : Fin B × Fin L → List ι)
    (hF : ∀ v, T.F v = S.wmap (ws v)) : T.K ⊆ S.K :=
  PSys.K_sub_of_maps S T.toPSys S.isClosed_K fun v p hp => by
    rw [show T.toPSys.F v = T.F v from rfl, hF]; exact S.app_mem_K _ hp

/-- **The lower bound.** `P_n − E_n ≤ dim_H K`. -/
theorem Pn_sub_Er_le {n : ℕ} (hn : 1 ≤ n) : ENNReal.ofReal (S.Pn n - S.Er n) ≤ dimH S.K := by
  obtain ⟨c, hc, he⟩ := S.exists_Pn n
  obtain ⟨B, L, _, _, T, ws, n', hF, -, -, -, -, h1, -⟩ := S.exists_dsys hn hc
  calc ENNReal.ofReal (S.Pn n - S.Er n) ≤ ENNReal.ofReal T.sdim :=
        ENNReal.ofReal_le_ofReal (by rw [he]; linarith)
    _ ≤ dimH T.K := T.dimH_K
    _ ≤ dimH S.K := dimH_mono (S.dsys_K_sub T ws hF)

end PSys
end Carpet
end
end Okamoto
