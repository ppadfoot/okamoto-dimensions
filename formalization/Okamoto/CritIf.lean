import Okamoto.InfoLemma5

/-! # Theorem 6, the converse direction

If the exact map entropies satisfy `h_N ≥ Nχ` for every `N`, then Theorem 4
gives `I_* = χ` for the three letters with law `p = (a, c, a)/Z`, and Lemma 5 with
`N = 1` gives `dim_H G_a ≥ F(p, χ) = D_B(a)`. -/

namespace Okamoto
noncomputable section
open Real Finset Filter Info
open scoped Topology

variable {a : ℝ}

lemma pvec_pos (ha12 : 1/2 < a) (i : Digit) : 0 < pvec a i := by
  unfold pvec; split_ifs <;> apply div_pos <;> linarith

/-- The single-letter law as a law on words of length one. -/
def P1 (a : ℝ) (ω : Fin 1 → Digit) : ℝ := pvec a (ω 0)

variable (ha12 : 1/2 < a) (ha1 : a < 1)
include ha12

lemma P1_nonneg : ∀ ω, 0 ≤ P1 a ω := fun ω => pvec_nonneg ha12 _

lemma P1_sum : ∑ ω, P1 a ω = 1 := by
  rw [← pvec_sum ha12]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Digit) _ _ fun ω => rfl

lemma P1_pos (ω : Fin 1 → Digit) : 0 < P1 a ω := pvec_pos ha12 _

lemma nonempty_BAlph_P1 : Nonempty (BAlph (P1 a)) :=
  ⟨⟨fun _ => 0, mem_bsupp.mpr (P1_pos ha12 _)⟩⟩

/-- The blocks of length one are the letters. -/
def letterEquiv : BAlph (P1 a) ≃ Digit where
  toFun ω := ω.1 0
  invFun i := ⟨fun _ => i, mem_bsupp.mpr (P1_pos ha12 _)⟩
  left_inv ω := by
    apply Subtype.ext; funext t
    rw [Subsingleton.elim t 0]
  right_inv i := rfl

include ha1

lemma bflat_letters {n : ℕ} (v : Fin n → BAlph (P1 a)) :
    bflat (List.ofFn v) = List.ofFn fun t => (v t).1 0 := by
  induction n with
  | zero => simp [bflat]
  | succ n ih =>
    rw [List.ofFn_succ, bflat_cons, ih (fun t => v t.succ), List.ofFn_succ]
    simp only [List.cons_append, List.nil_append]
    congr 1
    rw [List.ofFn_succ]; simp

lemma hS_P1 (n : ℕ) :
    (blockSys ha12 ha1 le_rfl (P1 a) (P1_nonneg ha12) (P1_sum ha12)).hS n = hN a n := by
  set S := blockSys ha12 ha1 le_rfl (P1 a) (P1_nonneg ha12) (P1_sum ha12)
  set e : (Fin n → BAlph (P1 a)) ≃ (Fin n → Digit) :=
    Equiv.arrowCongr (Equiv.refl _) (letterEquiv ha12)
  unfold AffSys.hS hN
  rw [← ent_equiv e (iidP (pvec a) n) (emap a)]
  congr 1
  funext v
  show (S.slp (List.ofFn v), S.trn (List.ofFn v)) = emap a (e v)
  rw [slp_blockSys, trn_blockSys, bflat_letters ha12 ha1]
  rfl

lemma chi_P1 :
    (blockSys ha12 ha1 le_rfl (P1 a) (P1_nonneg ha12) (P1_sum ha12)).chi = chiA a := by
  rw [chi_blockSys]
  have hZ : 0 < 4*a-1 := by linarith
  have ha : 0 < a := by linarith
  have hc : 0 < 2*a-1 := by linarith
  rw [show (∑ ω : Fin 1 → Digit, P1 a ω * log (1 / scale a (List.ofFn ω))) =
    ∑ i : Digit, pvec a i * log (1 / scale a [i]) from
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Digit) _ _ fun ω => by
      simp only [P1, Equiv.funUnique_apply]
      congr 3]
  rw [Fin.sum_univ_three]
  simp only [pvec, scale, coeff, show (0:Digit) ≠ 1 by decide, show (2:Digit) ≠ 1 by decide,
    if_true, if_false, mul_one, chiA]
  rw [abs_of_pos ha, abs_of_neg (by linarith : 1 - 2*a < 0), one_div, one_div, log_inv, log_inv,
    show -(1 - 2*a) = 2*a-1 by ring]
  field_simp
  ring

lemma ent_P1 : ent (P1 a) id = Hp a := by
  rw [ent_id_eq, Hp]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Digit) _ _ fun ω => rfl

lemma chiA_lt_log3 : chiA a < log 3 := by
  have hH : Hp a ≤ log 3 := by
    have := ent_le_log_card (P := pvec a) (X := id) (pvec_nonneg ha12) (pvec_sum ha12)
      (univ : Finset Digit) fun _ _ => mem_univ _
    rw [ent_id_eq] at this
    simpa [Hp, Digit] using this
  have := Hp_eq ha12
  have : 0 < log (4*a-1) := log_pos (by linarith)
  linarith

/-- **Theorem 6**, the converse direction: if `h_N ≥ Nχ` for every `N ≥ 1` then
`dim_H G_a = D_B(a)`. -/
theorem box_of_exact (h : ∀ n : ℕ, 1 ≤ n → n * chiA a ≤ hN a n) : hdim a = boxD a := by
  haveI := nonempty_BAlph_P1 ha12
  set S := blockSys ha12 ha1 le_rfl (P1 a) (P1_nonneg ha12) (P1_sum ha12)
  have hχ : S.chi = chiA a := chi_P1 ha12 ha1
  have hrate : chiA a ≤ S.hrate := by
    unfold AffSys.hrate
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 1 ≤ n from hn)
    rw [le_div_iff₀ hn0, hS_P1 ha12 ha1, mul_comm]
    exact h n hn
  have hI : S.Istar = chiA a := by
    rw [S.Istar_eq_min, hχ, min_eq_left hrate]
  have hlow := (lemma5_lower ha12 ha1 le_rfl (P1_nonneg ha12) (P1_sum ha12)).2
  rw [hI, hχ, ent_P1 ha12 ha1] at hlow
  have hX1 : X 1 = log 3 := by simp [X]
  have hlt := chiA_lt_log3 ha12 ha1
  have hc0 : 0 < chiA a := by rw [← hχ]; exact S.chi_pos
  unfold Ffun at hlow
  rw [hX1, min_self, max_eq_right (by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hc0 hlt.le)] at hlow
  have hbox : Hp a / log 3 + (1 / chiA a - 1 / log 3) * chiA a = boxD a := by
    rw [Hp_eq ha12, boxD]
    have : log 3 ≠ 0 := (log_pos (by norm_num)).ne'
    field_simp; ring
  rw [hbox] at hlow
  have hup := hdim_le_box (by linarith) ha1
  rw [fullBox_high ha12] at hup
  exact le_antisymm hup hlow

/-- **Theorem 16**: a strict drop `dim_H G_a < D_B(a)` forces `dim_A G_a > D_B(a)`. -/
theorem assouad_gt_of_drop (hdrop : hdim a < boxD a) : boxD a < assouadDim (graph a) := by
  by_contra hcon
  push Not at hcon
  have : ∀ n : ℕ, 1 ≤ n → n * chiA a ≤ hN a n := by
    intro n hn
    by_contra hlt
    push Not at hlt
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h := assouad_ge_entropy ha12 ha1 (N := n) (by omega)
    have hpos : 0 < (chiA a - hN a n / n) / log 3 := by
      apply div_pos _ (log_pos (by norm_num))
      rw [sub_pos, div_lt_iff₀ hn0, mul_comm]; exact hlt
    linarith
  rw [box_of_exact ha12 ha1 this] at hdrop
  exact lt_irrefl _ hdrop

end
end Okamoto
