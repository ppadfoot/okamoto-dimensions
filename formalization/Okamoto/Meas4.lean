import Okamoto.Meas3
/-!
# Prediction of the first letter from a grid label

For the lower bound on the local exponent we predict each letter from the grid
label of the output that follows it.  From the definition of `I_*` we choose a
mesh `s`, a depth `m + 1` and a shift `b` such that the first letter of a word of
length `m + 1` is predicted from the label of its output at expected cost at most
`H(p) - I_* + ε`.  Outputs within twice the length of their interval of a grid
point are charged the maximal cost; averaging over the shift makes them rare.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

/-- Prediction vectors from the joint law of the first letter and the label. -/
def qvec (m : ℕ) (s b θ : ℝ) (z : ℤ) (i : ι) : ℝ :=
  (1 - θ) * (if 0 < mass (prodW S.p (iidP S.p m)) (lab (fun q : ι × (Fin m → ι) =>
      S.u q.1 + S.l q.1 * S.Tvar m q.2) s b) z
    then mass (prodW S.p (iidP S.p m)) (pr (fun q : ι × (Fin m → ι) => q.1)
      (lab (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b)) (i, z) /
      mass (prodW S.p (iidP S.p m)) (lab (fun q : ι × (Fin m → ι) =>
        S.u q.1 + S.l q.1 * S.Tvar m q.2) s b) z
    else 1 / Fintype.card ι) + θ / Fintype.card ι

/-- Cost of predicting the first letter of a window of length `m + 1`. -/
def Fpred (m : ℕ) (s b θ : ℝ) (v : Fin (m + 1) → ι) : ℝ :=
  if ⌊(S.trn (List.ofFn v) - 2 * S.rmax ^ (m + 1) + b) / s⌋ =
      ⌊(S.trn (List.ofFn v) + 2 * S.rmax ^ (m + 1) + b) / s⌋
  then -log (S.qvec m s b θ ⌊(S.trn (List.ofFn v) + b) / s⌋ (v 0))
  else log (Fintype.card ι / θ)

section
variable {m : ℕ} {s b θ : ℝ}

lemma card_pos' : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

lemma qvec_ge (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (z : ℤ) (i : ι) :
    θ / Fintype.card ι ≤ S.qvec m s b θ z i := by
  unfold qvec
  have hc := card_pos' (ι := ι)
  have : 0 ≤ (1 - θ) * (if 0 < mass (prodW S.p (iidP S.p m)) (lab (fun q : ι × (Fin m → ι) =>
      S.u q.1 + S.l q.1 * S.Tvar m q.2) s b) z
    then mass (prodW S.p (iidP S.p m)) (pr (fun q : ι × (Fin m → ι) => q.1)
      (lab (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b)) (i, z) /
      mass (prodW S.p (iidP S.p m)) (lab (fun q : ι × (Fin m → ι) =>
        S.u q.1 + S.l q.1 * S.Tvar m q.2) s b) z
    else 1 / Fintype.card ι) := by
    refine mul_nonneg (by linarith) ?_
    split_ifs
    · exact div_nonneg (mass_nonneg (S.prodW_cons_nonneg m) _) (le_of_lt ‹_›)
    · positivity
  linarith

lemma qvec_pos (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (z : ℤ) (i : ι) : 0 < S.qvec m s b θ z i :=
  (div_pos hθ card_pos').trans_le (S.qvec_ge hθ hθ1 z i)

lemma qvec_sum (z : ℤ) : ∑ i, S.qvec m s b θ z i = 1 := by
  classical
  set P := prodW S.p (iidP S.p m)
  set Lb := lab (fun q : ι × (Fin m → ι) => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b
  have hc := card_pos' (ι := ι)
  unfold qvec
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  split_ifs with hz
  · have hsum : ∑ i, mass P (pr (fun q => q.1) Lb) (i, z) = mass P Lb z := by
      simp only [mass, pr, Prod.mk.injEq]
      rw [← Finset.sum_biUnion]
      · congr 1; ext q; simp
      · intro i _ j _ hij
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq hq'
        exact hij ((Finset.mem_filter.mp hq).2.1.symm.trans (Finset.mem_filter.mp hq').2.1)
    rw [← Finset.sum_div, hsum, div_self hz.ne']
    field_simp; ring
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring

lemma qvec_le_one (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (z : ℤ) (i : ι) : S.qvec m s b θ z i ≤ 1 := by
  rw [← S.qvec_sum (m := m) (s := s) (b := b) (θ := θ) z]
  exact Finset.single_le_sum (fun j _ => (S.qvec_pos hθ hθ1 z j).le) (Finset.mem_univ i)

/-- Cross-entropy bound at finite depth. -/
theorem cost_le (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∑ q, prodW S.p (iidP S.p m) q *
        -log (S.qvec m s b θ (lab (fun q : ι × (Fin m → ι) => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b q) q.1)
      ≤ S.Hp - minfo (prodW S.p (iidP S.p m)) (fun q : ι × (Fin m → ι) => q.1)
          (lab (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b) - log (1 - θ) := by
  classical
  set P := prodW S.p (iidP S.p m)
  set C : ι × (Fin m → ι) → ι := fun q => q.1
  set Lb := lab (fun q : ι × (Fin m → ι) => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b
  have hPpos : ∀ q, 0 < P q := fun q => mul_pos (S.p_pos _) (Finset.prod_pos fun i _ => S.p_pos _)
  have hP0 : ∀ q, 0 ≤ P q := fun q => (hPpos q).le
  have hθ' : 0 < 1 - θ := by linarith
  have hpt : ∀ q, -log (S.qvec m s b θ (Lb q) q.1) ≤
      -log (1 - θ) - log (mass P (pr C Lb) (pr C Lb q)) + log (mass P Lb (Lb q)) := by
    intro q
    have hmz : 0 < mass P Lb (Lb q) := mass_pos hP0 (hPpos q)
    have hmj : 0 < mass P (pr C Lb) (pr C Lb q) := mass_pos hP0 (hPpos q)
    have hge : (1 - θ) * (mass P (pr C Lb) (pr C Lb q) / mass P Lb (Lb q)) ≤
        S.qvec m s b θ (Lb q) q.1 := by
      unfold qvec
      rw [if_pos hmz]
      have : 0 ≤ θ / Fintype.card ι := div_nonneg hθ.le card_pos'.le
      simp only [pr, C] at hmj ⊢
      linarith
    have := Real.log_le_log (mul_pos hθ' (div_pos hmj hmz)) hge
    rw [log_mul hθ'.ne' (div_pos hmj hmz).ne', log_div hmj.ne' hmz.ne'] at this
    linarith
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpt q) (hP0 q)
  refine hsum.trans (le_of_eq ?_)
  have e1 : ∑ q, P q * -log (mass P (pr C Lb) (pr C Lb q)) = ent P (pr C Lb) := (ent_eq P _).symm
  have e2 : ∑ q, P q * -log (mass P Lb (Lb q)) = ent P Lb := (ent_eq P _).symm
  have e3 : ent P C = S.Hp := by
    have e := ent_prodW_fst (P₁ := S.p) (iidP_sum S.p_sum m) (id : ι → ι)
    simp only [id] at e
    show ent (prodW S.p (iidP S.p m)) (fun q : ι × (Fin m → ι) => q.1) = S.Hp
    rw [e, ent_id_eq]; rfl
  have hsP : ∑ q, P q = 1 := S.prodW_cons_sum m
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hsP, one_mul]
  have e1' : ∑ q, P q * -log (mass P (pr C Lb) (pr C Lb q)) =
      -∑ q, P q * log (mass P (pr C Lb) (pr C Lb q)) := by
    rw [← Finset.sum_neg_distrib]; simp
  have e2' : ∑ q, P q * log (mass P Lb (Lb q)) = -ent P Lb := by
    rw [← e2, ← Finset.sum_neg_distrib]; simp
  unfold minfo
  rw [e3, e2', ← neg_neg (∑ q, P q * log (mass P (pr C Lb) (pr C Lb q))), ← e1', e1]
  ring

end

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma ii_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ b, |f b| ≤ C) (a d : ℝ) :
    IntervalIntegrable f volume a d := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact hC b

/-- Existence of prediction data with cost close to `H(p) - I_*`. -/
theorem exists_pred {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (s b θ : ℝ), 0 < s ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
    ∑ v, iidP S.p (m + 1) v * S.Fpred m s b θ v ≤ S.Hp - S.Istar + ε := by
  classical
  set θ : ℝ := min (1 / 2) (ε / 16)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθlog : -log (1 - θ) ≤ ε / 8 := by
    have h1 : exp (-(2 * θ)) ≤ 1 - θ := by
      have ha := Real.add_one_le_exp (2 * θ)
      calc exp (-(2 * θ)) = (exp (2 * θ))⁻¹ := exp_neg _
        _ ≤ (1 + 2 * θ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ ≤ 1 - θ := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            nlinarith
    have h2 := Real.log_le_log (exp_pos _) h1
    rw [log_exp] at h2
    have h3 : θ ≤ ε / 16 := min_le_right _ _
    linarith
  set M := log (Fintype.card ι / θ)
  have hM : 0 ≤ M := by
    refine log_nonneg ?_
    rw [le_div_iff₀ hθ, one_mul]
    have : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith
  -- a mesh with information close to `I_*`
  obtain ⟨⟨s, hs⟩, hfs⟩ : ∃ t : Set.Ioi (0:ℝ), S.Istar - ε / 8 < S.frate t :=
    exists_lt_of_lt_ciSup (f := fun t : Set.Ioi (0:ℝ) => S.frate t)
      (show S.Istar - ε / 8 < S.Istar by linarith)
  have hs' : 0 < s := hs
  -- a depth with information close to `f(s)` and small boundary cost
  have hr : Tendsto (fun m : ℕ => S.rmax ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one).comp (tendsto_add_atTop_nat 1)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (((S.tendsto_J1 hs').eventually
    (lt_mem_nhds (show S.frate s - ε / 8 < S.frate s by linarith))).and
    (hr.eventually (gt_mem_nhds (show 0 < min (s / 4) (ε * s / (32 * (M + 1))) by positivity))))
  obtain ⟨hJ, hrm⟩ := hm m le_rfl
  set r := S.rmax ^ (m + 1)
  have hr0 : 0 ≤ r := pow_nonneg S.rmax_nonneg _
  have hr1 : 4 * r ≤ s := by have := hrm.trans_le (min_le_left _ _); linarith
  have hr2 : M * (4 * r) / s ≤ ε / 8 := by
    have := hrm.trans_le (min_le_right _ _)
    rw [div_le_iff₀ hs']
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  -- outputs and boundary indicator on the finite space
  set P := prodW S.p (iidP S.p m)
  set U : ι × (Fin m → ι) → ℝ := fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2
  set bad : ℝ → ℝ := fun b => ∑ q, P q * (if ⌊(U q - 2 * r + 4 * r + b) / s⌋ = ⌊(U q - 2 * r + b) / s⌋
    then (0:ℝ) else 1)
  have hite : ∀ q, Measurable fun b : ℝ => (if ⌊(U q - 2 * r + 4 * r + b) / s⌋ = ⌊(U q - 2 * r + b) / s⌋
      then (0:ℝ) else 1) := fun q =>
    Measurable.ite (measurableSet_floor_eq _ _ s) measurable_const measurable_const
  have hiteI : ∀ q, IntervalIntegrable (fun b : ℝ => P q * (if ⌊(U q - 2 * r + 4 * r + b) / s⌋ =
      ⌊(U q - 2 * r + b) / s⌋ then (0:ℝ) else 1)) volume 0 s := fun q =>
    ii_of_bdd ((hite q).const_mul _) (P q) (fun b => by
      have hq : 0 ≤ P q := S.prodW_cons_nonneg m q
      rw [abs_mul, abs_of_nonneg hq]
      split_ifs <;> simp [hq]) 0 s
  have hbadI : IntervalIntegrable bad volume 0 s :=
    ii_of_bdd (Finset.measurable_sum _ fun q _ => (hite q).const_mul _) 1 (fun b => by
      have h0 : 0 ≤ bad b := Finset.sum_nonneg fun q _ => mul_nonneg (S.prodW_cons_nonneg m q)
        (by split_ifs <;> norm_num)
      have h1 : bad b ≤ 1 := by
        rw [← S.prodW_cons_sum m]
        exact Finset.sum_le_sum fun q _ => by
          have := S.prodW_cons_nonneg m q
          split_ifs <;> nlinarith
      rw [abs_of_nonneg h0]; exact h1) 0 s
  have hbadInt : ∫ b in (0:ℝ)..s, bad b = 4 * r := by
    simp only [bad]
    rw [intervalIntegral.integral_finsetSum fun q _ => hiteI q]
    simp_rw [intervalIntegral.integral_const_mul, integral_cut hs' (by linarith) hr1]
    rw [← Finset.sum_mul, S.prodW_cons_sum m, one_mul]
  have hmI := intervalIntegrable_minfo_lab (C := fun q : ι × (Fin m → ι) => q.1) (U := U)
    (S.prodW_cons_nonneg m) (S.prodW_cons_sum m) s 0 s
  set gfun : ℝ → ℝ := fun b => minfo P (fun q => q.1) (lab U s b) - M * bad b
  have hgInt : IntervalIntegrable gfun volume 0 s := hmI.sub (hbadI.const_mul M)
  have hgavg : (∫ b in (0:ℝ)..s, gfun b) / s > S.Istar - 3 * ε / 8 := by
    have e : ∫ b in (0:ℝ)..s, gfun b = (∫ b in (0:ℝ)..s, minfo P (fun q => q.1) (lab U s b)) -
        M * (4 * r) := by
      simp only [gfun]
      rw [intervalIntegral.integral_sub hmI (hbadI.const_mul M), intervalIntegral.integral_const_mul,
        hbadInt]
    rw [e, sub_div]
    have hJ' : S.J1 m s = (∫ b in (0:ℝ)..s, minfo P (fun q => q.1) (lab U s b)) / s := rfl
    rw [← hJ']
    linarith
  -- a good shift
  obtain ⟨b, hb⟩ : ∃ b, gfun b > S.Istar - 3 * ε / 8 := by
    by_contra! h
    have : (∫ b in (0:ℝ)..s, gfun b) ≤ ∫ b in (0:ℝ)..s, (S.Istar - 3 * ε / 8) :=
      intervalIntegral.integral_mono_on hs'.le hgInt intervalIntegrable_const fun b _ => h b
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    have := (div_le_iff₀ hs').mpr (by linarith : (∫ b in (0:ℝ)..s, gfun b) ≤ (S.Istar - 3 * ε / 8) * s)
    linarith
  refine ⟨m, s, b, θ, hs', hθ, hθ1, ?_⟩
  -- transfer to windows of length `m + 1`
  have htr : ∀ q : ι × (Fin m → ι), S.trn (List.ofFn (consEquiv m q)) = U q := by
    intro q
    simp only [U, consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, trn, Tvar]
  rw [← (consEquiv m).sum_comp]
  simp only [show ∀ q, iidP S.p (m + 1) (consEquiv m q) = P q from fun q =>
    congrFun (S.iidP_comp_cons m) q]
  have hFle : ∀ q, S.Fpred m s b θ (consEquiv m q) ≤
      -log (S.qvec m s b θ (lab U s b q) q.1) + M * (if ⌊(U q - 2 * r + 4 * r + b) / s⌋ =
        ⌊(U q - 2 * r + b) / s⌋ then (0:ℝ) else 1) := by
    intro q
    have hq1 : (consEquiv m q) 0 = q.1 := rfl
    have hc0 : 0 ≤ -log (S.qvec m s b θ (lab U s b q) q.1) :=
      neg_nonneg.mpr (log_nonpos (S.qvec_pos hθ hθ1 _ _).le (S.qvec_le_one hθ hθ1 _ _))
    unfold Fpred
    rw [htr, hq1]
    simp only [show U q - 2 * r + 4 * r + b = U q + 2 * S.rmax ^ (m + 1) + b by simp only [r]; ring,
      show U q - 2 * r + b = U q - 2 * S.rmax ^ (m + 1) + b by simp only [r]]
    split_ifs with h1 h2 h2
    · simp [lab]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · linarith
  calc ∑ q, P q * S.Fpred m s b θ (consEquiv m q)
      ≤ ∑ q, P q * (-log (S.qvec m s b θ (lab U s b q) q.1) + M * (if ⌊(U q - 2 * r + 4 * r + b) / s⌋ =
        ⌊(U q - 2 * r + b) / s⌋ then (0:ℝ) else 1)) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hFle q) (S.prodW_cons_nonneg m q)
    _ = ∑ q, P q * -log (S.qvec m s b θ (lab U s b q) q.1) + M * bad b := by
        simp only [bad, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun q _ => by ring
    _ ≤ S.Hp - minfo P (fun q => q.1) (lab U s b) - log (1 - θ) + M * bad b := by
        gcongr; exact S.cost_le hθ hθ1
    _ ≤ S.Hp - S.Istar + ε := by simp only [gfun] at hb; linarith

end AffSys
end
end Okamoto.Info
