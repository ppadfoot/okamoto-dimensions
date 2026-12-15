import Okamoto.Cert2
import Okamoto.LogNum
/-!
# Theorem 10: the certified upper bound at the golden parameter

At `g = (√5-1)/2` we have `p = (7+√5)/22` and `q = (4-√5)/11`.  Bounds of `√5` on the grid
`2^{-80}` give the enclosures used by the integer computation, so the stopping certificate
`C_i ≤ 0.9612` holds at cost `18` with the weights `u = 10^{-5}(56472,327,20359,15360,0,7482,0)`.
With `θ₀ = 0.61` this gives `dim_H G_g ≤ max(U₁, U₂) < 1.3487`, and `D_B(g) > 1.3520`.
-/
namespace Okamoto.Golden.Cert
noncomputable section
open Real

/-- The golden parameter. -/
abbrev gg : ℝ := (√5 - 1) / 2

lemma sq5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)

lemma sqrt5_gt : (2:ℝ) < √5 := by rw [lt_sqrt (by norm_num)]; norm_num

lemma gg_pos : 0 < gg := by have := sqrt5_gt; simp only [gg]; linarith

lemma gg_eq : gg ^ 2 + gg = 1 := by simp only [gg]; nlinarith [sq5]

lemma p_eq : gg / (4 * gg - 1) = (7 + √5) / 22 := by
  have h := sqrt5_gt
  have h1 : 4 * gg - 1 ≠ 0 := by simp only [gg]; linarith
  rw [div_eq_div_iff h1 (by norm_num)]
  simp only [gg]; nlinarith [sq5]

lemma q_eq : 1 - 2 * (gg / (4 * gg - 1)) = (4 - √5) / 11 := by rw [p_eq]; ring

/-- `√5` on the grid. -/
def s5l : ℕ := 2703240312412959446656825

lemma s5_lo : (s5l : ℝ) / S ≤ √5 := by
  have h : ((s5l : ℝ) / S) ^ 2 ≤ 5 := by
    rw [div_pow, div_le_iff₀ (pow_pos S_pos 2)]
    have : s5l ^ 2 ≤ 5 * S ^ 2 := by decide
    exact_mod_cast this
  have := sqrt_le_sqrt h
  rwa [sqrt_sq (div_nonneg (Nat.cast_nonneg _) S_pos.le)] at this

lemma s5_hi : √5 ≤ ((s5l + 1 : ℕ) : ℝ) / S := by
  have h : 5 ≤ (((s5l + 1 : ℕ) : ℝ) / S) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos S_pos 2)]
    have : 5 * S ^ 2 ≤ (s5l + 1) ^ 2 := by decide
    exact_mod_cast this
  have := sqrt_le_sqrt h
  rwa [sqrt_sq (div_nonneg (Nat.cast_nonneg _) S_pos.le)] at this

lemma hpl : (Pl : ℝ) / S ≤ gg / (4 * gg - 1) := by
  rw [p_eq]
  have h := s5_lo
  have hS := S_pos
  have hn : 22 * Pl ≤ 7 * S + s5l := by decide
  have hn' : (22:ℝ) * Pl ≤ 7 * S + s5l := by exact_mod_cast hn
  rw [div_le_iff₀ hS] at h
  rw [div_le_div_iff₀ hS (by norm_num)]
  nlinarith

lemma hph : gg / (4 * gg - 1) ≤ (Ph : ℝ) / S := by
  rw [p_eq]
  have h := s5_hi
  have hS := S_pos
  have hn : 7 * S + (s5l + 1) ≤ 22 * Ph := by decide
  have hn' : (7:ℝ) * S + ((s5l + 1 : ℕ) : ℝ) ≤ 22 * Ph := by exact_mod_cast hn
  rw [le_div_iff₀ hS] at h
  rw [div_le_div_iff₀ (by norm_num) hS]
  nlinarith

lemma hql : (Ql : ℝ) / S ≤ 1 - 2 * (gg / (4 * gg - 1)) := by
  rw [q_eq]
  have h := s5_hi
  have hS := S_pos
  have hn : 11 * Ql + (s5l + 1) ≤ 4 * S := by decide
  have hn' : (11:ℝ) * Ql + ((s5l + 1 : ℕ) : ℝ) ≤ 4 * S := by exact_mod_cast hn
  rw [le_div_iff₀ hS] at h
  rw [div_le_div_iff₀ hS (by norm_num)]
  nlinarith

lemma hqh : 1 - 2 * (gg / (4 * gg - 1)) ≤ (Qh : ℝ) / S := by
  rw [q_eq]
  have h := s5_lo
  have hS := S_pos
  have hn : 4 * S ≤ 11 * Qh + s5l := by decide
  have hn' : (4:ℝ) * S ≤ 11 * Qh + s5l := by exact_mod_cast hn
  rw [div_le_iff₀ hS] at h
  rw [div_le_div_iff₀ (by norm_num) hS]
  nlinarith

lemma hgh : gg ≤ (Gh : ℝ) / S := by
  have h := s5_hi
  have hS := S_pos
  have hn : s5l + 1 ≤ 2 * Gh + S := by decide
  have hn' : ((s5l + 1 : ℕ) : ℝ) ≤ 2 * Gh + S := by exact_mod_cast hn
  rw [le_div_iff₀ hS] at h
  simp only [gg]
  rw [div_le_div_iff₀ (by norm_num) hS]
  nlinarith

lemma hg2 : gg ^ 2 ≤ (G2h : ℝ) / S := by
  have h := s5_lo
  have hS := S_pos
  have hn : 3 * S ≤ 2 * G2h + s5l := by decide
  have hn' : (3:ℝ) * S ≤ 2 * G2h + s5l := by exact_mod_cast hn
  rw [div_le_iff₀ hS] at h
  have e : gg ^ 2 = (3 - √5) / 2 := by have := gg_eq; simp only [gg] at this ⊢; linarith
  rw [e, div_le_div_iff₀ (by norm_num) hS]
  nlinarith

lemma col_eq : column (gg / (4 * gg - 1)) =
    (1, 1, (7 + √5) / (29 + √5), (7 + √5) / (29 + √5), 1, 22 / (29 + √5), 1) := by
  have h := sqrt5_gt
  rw [p_eq]; simp only [column]
  have h29 : (29 + √5) ≠ 0 := by linarith
  ext <;> simp <;> field_simp <;> ring

lemma c2_lo : (C2l : ℝ) / S ≤ (7 + √5) / (29 + √5) := by
  have h := s5_lo
  have hS := S_pos
  have h5 := sqrt5_gt
  have hn : C2l * (29 * S + s5l) ≤ S * (7 * S + s5l) := by decide
  have hn' : (C2l : ℝ) * (29 * S + s5l) ≤ S * (7 * S + s5l) := by exact_mod_cast hn
  rw [div_le_iff₀ hS] at h
  rw [div_le_div_iff₀ hS (by linarith)]
  have hC : (0:ℝ) ≤ C2l := Nat.cast_nonneg _
  nlinarith

lemma c2_hi : (7 + √5) / (29 + √5) ≤ (C2h : ℝ) / S := by
  have h := s5_hi
  have hS := S_pos
  have h5 := sqrt5_gt
  have hn : S * (7 * S + (s5l + 1)) ≤ C2h * (29 * S + (s5l + 1)) := by decide
  have hn' : (S : ℝ) * (7 * S + ((s5l + 1 : ℕ) : ℝ)) ≤ C2h * (29 * S + ((s5l + 1 : ℕ) : ℝ)) := by
    exact_mod_cast hn
  rw [le_div_iff₀ hS] at h
  rw [div_le_div_iff₀ (by linarith) hS]
  have hC : (0:ℝ) ≤ C2h := Nat.cast_nonneg _
  nlinarith

lemma c5_lo : (C5l : ℝ) / S ≤ 22 / (29 + √5) := by
  have h := s5_hi
  have hS := S_pos
  have h5 := sqrt5_gt
  have hn : C5l * (29 * S + (s5l + 1)) ≤ 22 * S * S := by decide
  have hn' : (C5l : ℝ) * (29 * S + ((s5l + 1 : ℕ) : ℝ)) ≤ 22 * S * S := by exact_mod_cast hn
  rw [le_div_iff₀ hS] at h
  rw [div_le_div_iff₀ hS (by linarith)]
  have hC : (0:ℝ) ≤ C5l := Nat.cast_nonneg _
  nlinarith

lemma c5_hi : 22 / (29 + √5) ≤ (C5h : ℝ) / S := by
  have h := s5_lo
  have hS := S_pos
  have h5 := sqrt5_gt
  have hn : 22 * S * S ≤ C5h * (29 * S + s5l) := by decide
  have hn' : (22:ℝ) * S * S ≤ C5h * (29 * S + s5l) := by exact_mod_cast hn
  rw [div_le_iff₀ hS] at h
  rw [div_le_div_iff₀ (by linarith) hS]
  have hC : (0:ℝ) ≤ C5h := Nat.cast_nonneg _
  nlinarith

lemma hcl : ∀ i, (v7get colLo i : ℝ) / S ≤ cd (column (gg / (4 * gg - 1))) i := by
  intro i
  rw [col_eq]
  have hS := S_pos
  fin_cases i <;> simp [v7get, colLo, cd, div_self hS.ne', c2_lo, c5_lo]

lemma hch : ∀ i, cd (column (gg / (4 * gg - 1))) i ≤ (v7get colHi i : ℝ) / S := by
  intro i
  rw [col_eq]
  have hS := S_pos
  fin_cases i <;> simp [v7get, colHi, cd, div_self hS.ne', c2_hi, c5_hi]

/-- **The stopping certificate at the golden parameter.** -/
theorem golden_cert :
    StopCert (gg / (4 * gg - 1)) (1 - 2 * (gg / (4 * gg - 1))) gg 18 uR (9612 / 10000) := by
  have hsound := sumT_sound hpl hph hql hqh hgh hg2 gg_pos.le hcl hch 18 [] (fun l => l)
    (fun v L hB => by simpa using hB)
  have hok : (sumT 18 (fun l => l)).ok = true := by rw [sumT_total]
  obtain ⟨hR, hC⟩ := hsound hok
  refine ⟨uR_nonneg, uR_sum, col_pos hcl, fun v hv => by simpa [Racc] using hR v hv, fun i => ?_⟩
  have h := hC i
  simp only [List.nil_append] at h
  refine h.trans ?_
  have hb : ∀ c ∈ [1161938360486756966923168, 1161945589154104319831146, 1161946221642000638737113,
      1161933108261277980495673, 1148664331369243627481724, 1161932765344101159077909,
      1160864418168700325674557], c ≤ bound := total_le
  have hget : (sumT 18 (fun l => l)).get i ≤ bound := by
    rw [sumT_total]
    fin_cases i <;> simp only [Acc.get] <;> exact hb _ (by simp)
  have hbd : (bound : ℝ) ≤ 9612 / 10000 * S := by
    have : bound * 10000 ≤ 9612 * S := Nat.div_mul_le_self _ _
    have h' : (bound : ℝ) * 10000 ≤ 9612 * S := by exact_mod_cast this
    linarith
  rw [div_le_iff₀ S_pos]
  exact (Nat.cast_le.mpr hget).trans hbd

/-! ### Numerics -/

lemma log3_ne : log 3 ≠ 0 := (log_pos (by norm_num)).ne'

lemma loggg_ne : log gg ≠ 0 := (log_neg gg_pos (by have := sq5; simp only [gg]; nlinarith [sqrt5_gt, sqrt_nonneg 5])).ne

lemma U1_eq : U1 gg (61 / 100) = 1 - 61 / 100 + log (5 / 2) / log 3 +
    61 / 100 * (log 2 / (2 * -log gg)) - log 2 / (2 * log 3) := by
  have h1 := log3_ne; have h2 := loggg_ne
  unfold U1; field_simp; ring

lemma U2_eq : U2 gg (9612 / 10000) (61 / 100) 18 =
    1 + log (4 * gg - 1) / log 3 + 78 / 100 * (log 0.9612 / (19 * -log gg)) := by
  have h1 := log3_ne; have h2 := loggg_ne
  have he : log (9612 / 10000 : ℝ) = log 0.9612 := by norm_num
  unfold U2 boxD; rw [he]; push_cast; field_simp; ring

lemma U1_bounds : 1 ≤ U1 gg (61 / 100) ∧ U1 gg (61 / 100) < 1.3487 := by
  rw [U1_eq]
  obtain ⟨a1, a2⟩ := LogNum.log2_bounds
  obtain ⟨b1, b2⟩ := LogNum.log3_bounds
  obtain ⟨c1, c2⟩ := LogNum.log52_bounds
  obtain ⟨l1, l2⟩ := LogNum.lam_bounds
  set a := log 2; set b := log 3; set c := log (5 / 2); set l := -log gg
  have hb : 0 < b := by linarith
  have hl : 0 < l := by linarith
  have r1 : c / b ≤ 0.916290732 / 1.0986122886 := div_le_div₀ (by norm_num) c2.le (by norm_num) b1.le
  have r1' : 0.9162907318 / 1.0986122888 ≤ c / b := div_le_div₀ (by linarith) c1.le hb b2.le
  have r2 : a / (2 * l) ≤ 0.69314718057 / (2 * 0.481211825) :=
    div_le_div₀ (by norm_num) a2.le (by norm_num) (by linarith)
  have r2' : 0.69314718055 / (2 * 0.4812118251) ≤ a / (2 * l) :=
    div_le_div₀ (by linarith) a1.le (by linarith) (by linarith)
  have r3 : 0.69314718055 / (2 * 1.0986122888) ≤ a / (2 * b) :=
    div_le_div₀ (by linarith) a1.le (by linarith) (by linarith)
  have r3' : a / (2 * b) ≤ 0.69314718057 / (2 * 1.0986122886) :=
    div_le_div₀ (by norm_num) a2.le (by norm_num) (by linarith)
  constructor
  · norm_num at r1' r2' r3' ⊢; linarith
  · norm_num at r1 r2 r3 ⊢; linarith

lemma U2_lt : U2 gg (9612 / 10000) (61 / 100) 18 < 1.3487 := by
  rw [U2_eq]
  obtain ⟨b1, b2⟩ := LogNum.log3_bounds
  obtain ⟨l1, l2⟩ := LogNum.lam_bounds
  obtain ⟨z1, z2⟩ := LogNum.logZ_bounds
  obtain ⟨e1, e2⟩ := LogNum.logeta_bounds
  set b := log 3; set l := -log gg; set z := log (4 * gg - 1); set η := log 0.9612
  have hb : 0 < b := by linarith
  have hl : 0 < l := by linarith
  have r1 : z / b ≤ 0.3867143769 / 1.0986122886 := div_le_div₀ (by norm_num) z2.le (by norm_num) b1.le
  have r2 : η / (19 * l) ≤ -0.039572775 / (19 * 0.4812118251) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  norm_num at r1 r2 ⊢
  linarith

lemma boxD_gt : 1.352 < boxD gg := by
  obtain ⟨b1, b2⟩ := LogNum.log3_bounds
  obtain ⟨z1, z2⟩ := LogNum.logZ_bounds
  have hb : 0 < log 3 := by linarith
  simp only [boxD]
  have : 0.352 < log (4 * gg - 1) / log 3 := by
    rw [lt_div_iff₀ hb]; nlinarith
  linarith

/-- **Theorem 10**, upper bounds: `dim_H G_g < 1.3487 < 1.3520 < D_B(g)`. -/
theorem golden_upper_bounds : hdim gg < 1.3487 ∧ (1.3487 : ℝ) < 1.3520 ∧ 1.3520 < boxD gg := by
  have hU := U1_bounds
  have hm : 1 - 61 / 100 ≤ -log gg / log 3 := by
    obtain ⟨b1, b2⟩ := LogNum.log3_bounds
    obtain ⟨l1, l2⟩ := LogNum.lam_bounds
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hsl : log 2 ≤ 2 * -log gg := by
    obtain ⟨a1, a2⟩ := LogNum.log2_bounds
    obtain ⟨l1, l2⟩ := LogNum.lam_bounds
    linarith
  have h := hdim_le_cert gg_pos gg_eq (by norm_num) (by norm_num) golden_cert (by norm_num) hm hsl
    hU.1
  refine ⟨lt_of_le_of_lt h (max_lt hU.2 U2_lt), by norm_num, ?_⟩
  have := boxD_gt; norm_num at this ⊢; linarith

end
end Okamoto.Golden.Cert
