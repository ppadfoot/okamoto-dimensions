import Okamoto.Cont1
/-!
# Intermediate dimensions of block laws

Relabelling the alphabet does not change `Y`, `H` or `I_*`. Interpolating a block law `P`
linearly towards the point mass at one of its own blocks keeps the support fixed, so the
dimension `F(P_t, I_*(P_t))` is continuous in `t ∈ (0,1]`; it tends to `0` as `t → 0` since
`F ≤ H (1/X + 1/Y)`. Hence every value in `(0, F(P, I_*))` is the dimension of a block law.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Info Info.AffSys

namespace Info.AffSys
variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ι'] [DecidableEq ι']
  [Nonempty ι'] (S : AffSys ι) (S' : AffSys ι') (e : ι ≃ ι')
  (hu : ∀ i, S'.u (e i) = S.u i) (hl : ∀ i, S'.l (e i) = S.l i) (hp : ∀ i, S'.p (e i) = S.p i)

include hu hl in
lemma trn_map (L : List ι) : S'.trn (L.map e) = S.trn L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons, trn, ih, hu, hl]

include hu hl hp in
lemma HT_equiv (s : ℝ) : S'.HT s = S.HT s := by
  unfold HT
  congr 1
  funext m
  set E : (Fin m → ι) ≃ (Fin m → ι') := Equiv.arrowCongr (Equiv.refl _) e
  rw [← avgEnt_equiv E]
  congr 1
  · funext ω
    simp only [Function.comp, iidP, E, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_id]
    exact Finset.prod_congr rfl fun i _ => hp (ω i)
  · funext ω
    show S'.trn (List.ofFn (e ∘ ω)) = S.trn (List.ofFn ω)
    rw [← List.map_ofFn, trn_map S S' e hu hl]

include hu hl hp in
lemma frate_equiv (s : ℝ) : S'.frate s = S.frate s := by
  unfold frate
  rw [HT_equiv S S' e hu hl hp, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp, hl, HT_equiv S S' e hu hl hp]

include hu hl hp in
lemma Istar_equiv : S'.Istar = S.Istar := by
  unfold Istar
  simp_rw [frate_equiv S S' e hu hl hp]

include hl hp in
lemma chi_equiv : S'.chi = S.chi := by
  unfold chi
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => by rw [hp, hl]

include hp in
lemma Hp_equiv : S'.Hp = S.Hp := by
  unfold Hp
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => by rw [hp]

end Info.AffSys

variable {a : ℝ} {N : ℕ}

/-- Interpolation towards the point mass at `w₀`. -/
def Pint (P : (Fin N → Digit) → ℝ) (w0 : Fin N → Digit) (t : ℝ) : (Fin N → Digit) → ℝ :=
  fun ω => (1 - t) * (if ω = w0 then 1 else 0) + t * P ω

variable {P : (Fin N → Digit) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
  {w0 : Fin N → Digit} (hw0 : 0 < P w0)

include hP in
lemma Pint_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ω : Fin N → Digit) : 0 ≤ Pint P w0 t ω := by
  unfold Pint
  have := hP ω
  have : (0:ℝ) ≤ if ω = w0 then 1 else 0 := by split_ifs <;> norm_num
  have : 0 ≤ 1 - t := by linarith
  positivity

include h1 in
lemma Pint_sum (t : ℝ) : ∑ ω, Pint P w0 t ω = 1 := by
  unfold Pint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, Finset.sum_ite_eq']
  simp

include hP hw0 in
lemma mem_bsupp_Pint {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (ω : Fin N → Digit) :
    ω ∈ bsupp (Pint P w0 t) ↔ ω ∈ bsupp P := by
  rw [mem_bsupp, mem_bsupp]
  unfold Pint
  have h1t : 0 ≤ 1 - t := by linarith
  constructor
  · intro h
    by_contra hc
    have h0 : P ω = 0 := le_antisymm (not_lt.mp hc) (hP ω)
    have hne : ω ≠ w0 := by rintro rfl; linarith
    rw [if_neg hne, h0] at h; simp at h
  · intro h
    have : (0:ℝ) ≤ (1 - t) * (if ω = w0 then 1 else 0) := mul_nonneg h1t (by split_ifs <;> norm_num)
    have : 0 < t * P ω := mul_pos ht0 h
    linarith

variable (ha0 : 0 < a) (ha1 : a < 1) (hh : a ≠ 1/2) (hN : 1 ≤ N)

/-- The interpolated systems over the fixed alphabet of `P`. -/
def famS (t : Set.Ioc (0:ℝ) 1) : AffSys (BAlph P) where
  u := (vsys ha0 ha1 hh hN P hP h1).u
  l := (vsys ha0 ha1 hh hN P hP h1).l
  p ω := Pint P w0 t ω.1
  l_ne := (vsys ha0 ha1 hh hN P hP h1).l_ne
  l_lt := (vsys ha0 ha1 hh hN P hP h1).l_lt
  maps := (vsys ha0 ha1 hh hN P hP h1).maps
  p_pos ω := by
    have := (mem_bsupp_Pint hP hw0 t.2.1 t.2.2 ω.1).mpr ω.2
    exact mem_bsupp.mp this
  p_sum := by
    rw [Finset.sum_coe_sort (bsupp P) (fun ω => Pint P w0 t ω)]
    refine Eq.trans ?_ (Pint_sum h1 (w0 := w0) (t := (t:ℝ)))
    refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
    have := (mem_bsupp_Pint hP hw0 t.2.1 t.2.2 ω).not.mpr hω
    rw [mem_bsupp, not_lt] at this
    exact le_antisymm this (Pint_nonneg hP t.2.1.le t.2.2 ω)

/-- The relabelling between the fixed alphabet and the support of the interpolated law. -/
def famEquiv (t : Set.Ioc (0:ℝ) 1) : BAlph P ≃ BAlph (Pint P w0 t) :=
  Equiv.subtypeEquivRight fun ω => (mem_bsupp_Pint hP hw0 t.2.1 t.2.2 ω).symm

/-- The dimension of the interpolated law, read on the fixed alphabet. -/
lemma Ffun_Pint (t : Set.Ioc (0:ℝ) 1) [Nonempty (BAlph P)] [Nonempty (BAlph (Pint P w0 t))] :
    Ffun N (ent (Pint P w0 t) id)
        (vsys ha0 ha1 hh hN (Pint P w0 t) (Pint_nonneg hP t.2.1.le t.2.2) (Pint_sum h1 t)).chi
        (vsys ha0 ha1 hh hN (Pint P w0 t) (Pint_nonneg hP t.2.1.le t.2.2) (Pint_sum h1 t)).Istar =
      Ffun N (famS hP h1 hw0 ha0 ha1 hh hN t).Hp (famS hP h1 hw0 ha0 ha1 hh hN t).chi
        (famS hP h1 hw0 ha0 ha1 hh hN t).Istar := by
  set S := famS hP h1 hw0 ha0 ha1 hh hN t
  set S' := vsys ha0 ha1 hh hN (Pint P w0 t) (Pint_nonneg hP t.2.1.le t.2.2) (Pint_sum h1 t)
  set e := famEquiv hP hw0 t
  have hu : ∀ i, S'.u (e i) = S.u i := fun i => rfl
  have hl : ∀ i, S'.l (e i) = S.l i := fun i => rfl
  have hp : ∀ i, S'.p (e i) = S.p i := fun i => rfl
  rw [← Hp_vsys ha0 ha1 hh hN (Pint_nonneg hP t.2.1.le t.2.2) (Pint_sum h1 t), Hp_equiv S S' e hp, chi_equiv S S' e hl hp,
    Istar_equiv S S' e hu hl hp]

/-- The dimension along the interpolation, on the fixed alphabet. -/
def famF (t : Set.Ioc (0:ℝ) 1) [Nonempty (BAlph P)] : ℝ :=
  Ffun N (famS hP h1 hw0 ha0 ha1 hh hN t).Hp (famS hP h1 hw0 ha0 ha1 hh hN t).chi
    (famS hP h1 hw0 ha0 ha1 hh hN t).Istar

lemma continuous_famF [Nonempty (BAlph P)] :
    Continuous fun t => famF hP h1 hw0 ha0 ha1 hh hN t := by
  set S := famS hP h1 hw0 ha0 ha1 hh hN
  set t0 : Set.Ioc (0:ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  have hu : ∀ t, (S t).u = (S t0).u := fun t => rfl
  have hl : ∀ t, (S t).l = (S t0).l := fun t => rfl
  have hp : ∀ i, Continuous fun t => (S t).p i := fun i => by
    show Continuous fun t : Set.Ioc (0:ℝ) 1 => Pint P w0 t i.1
    unfold Pint; fun_prop
  exact continuous_Ffun (continuous_Hp S hp) (continuous_chi S t0 hp hl)
    (continuous_Istar S t0 hu hl hp) (fun t => (S t).chi_pos)

/-- At `t = 1` the interpolation is `P` itself. -/
lemma famF_one [Nonempty (BAlph P)] :
    famF hP h1 hw0 ha0 ha1 hh hN ⟨1, by norm_num, le_rfl⟩ =
      Ffun N (ent P id) (vsys ha0 ha1 hh hN P hP h1).chi (vsys ha0 ha1 hh hN P hP h1).Istar := by
  set S := vsys ha0 ha1 hh hN P hP h1
  set S' := famS hP h1 hw0 ha0 ha1 hh hN ⟨1, by norm_num, le_rfl⟩
  have hu : ∀ i, S'.u (Equiv.refl _ i) = S.u i := fun i => rfl
  have hl : ∀ i, S'.l (Equiv.refl _ i) = S.l i := fun i => rfl
  have hp : ∀ i, S'.p (Equiv.refl _ i) = S.p i := fun i => by
    show Pint P w0 1 i.1 = P i.1
    simp [Pint]
  unfold famF
  rw [Hp_equiv S S' _ hp, chi_equiv S S' _ hl hp, Istar_equiv S S' _ hu hl hp, Hp_vsys]

/-- Near `t = 0` the dimension is small. -/
lemma famF_small [Nonempty (BAlph P)] {s : ℝ} (hs : 0 < s) :
    ∃ t : Set.Ioc (0:ℝ) 1, famF hP h1 hw0 ha0 ha1 hh hN t < s := by
  set S := famS hP h1 hw0 ha0 ha1 hh hN
  set V := vsys ha0 ha1 hh hN P hP h1
  -- a uniform lower bound for `Y`
  have hr0 : 0 < V.rmax := lt_of_lt_of_le (V.abs_l_pos (Classical.arbitrary _)) (V.abs_l_le_rmax _)
  set c := log (1 / V.rmax)
  have hc : 0 < c := log_pos (by rw [one_div, one_lt_inv₀ hr0]; exact V.rmax_lt_one)
  have hchi : ∀ t, c ≤ (S t).chi := by
    intro t
    unfold AffSys.chi
    calc c = ∑ i, (S t).p i * c := by rw [← Finset.sum_mul, (S t).p_sum, one_mul]
      _ ≤ ∑ i, (S t).p i * log (1 / |(S t).l i|) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((S t).p_nonneg i)
          have hli := V.abs_l_pos i
          refine log_le_log (by positivity) ?_
          exact one_div_le_one_div_of_le hli (V.abs_l_le_rmax i)
  have hX := X_pos (show 0 < N by omega)
  set C := 1 / X N + 1 / c
  have hC : 0 < C := by positivity
  -- the entropy tends to zero
  set Hf : ℝ → ℝ := fun t => ∑ ω : BAlph P, negMulLog (Pint P w0 t ω.1)
  have hHf : Continuous Hf := by
    unfold Hf Pint
    exact continuous_finsetSum _ fun ω _ => Real.continuous_negMulLog.comp (by fun_prop)
  have hH0 : Hf 0 = 0 := by
    refine Finset.sum_eq_zero fun ω _ => ?_
    simp only [Pint, sub_zero, one_mul, zero_mul, add_zero]
    split_ifs <;> simp
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousAt_iff.mp hHf.continuousAt (s / C) (by positivity)
  set t1 : ℝ := min (δ / 2) 1
  have ht1 : 0 < t1 := lt_min (by positivity) one_pos
  refine ⟨⟨t1, ht1, min_le_right _ _⟩, ?_⟩
  have hHt : Hf t1 < s / C := by
    have := hδH (show dist t1 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht1]; linarith [min_le_left (δ / 2) 1])
    rw [hH0, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  set St := S ⟨t1, ht1, min_le_right _ _⟩
  have hHp : St.Hp = Hf t1 := rfl
  have hI0 := St.Istar_nonneg
  have hIH := St.Istar_le_Hp
  have hχ := hchi ⟨t1, ht1, min_le_right _ _⟩
  have hHp0 : 0 ≤ St.Hp := Hp_nonneg' St
  unfold famF
  unfold Ffun
  have h1' : max 0 (1 / St.chi - 1 / X N) ≤ 1 / c := by
    refine max_le (by positivity) ?_
    have : 1 / St.chi ≤ 1 / c := one_div_le_one_div_of_le hc hχ
    have : 0 < 1 / X N := by positivity
    linarith
  have h2' : min St.Istar St.chi ≤ St.Hp := (min_le_left _ _).trans hIH
  calc St.Hp / X N + max 0 (1 / St.chi - 1 / X N) * min St.Istar St.chi
      ≤ St.Hp / X N + 1 / c * St.Hp := by
        have := mul_le_mul h1' h2' (le_min hI0 St.chi_pos.le) (by positivity : (0:ℝ) ≤ 1 / c)
        linarith
    _ = C * St.Hp := by simp only [C]; ring
    _ < C * (s / C) := mul_lt_mul_of_pos_left (hHp ▸ hHt) hC
    _ = s := by field_simp

/-- **Every value below `F(P, I_*)` is the dimension of an interpolated law.** -/
theorem exists_famF_eq [Nonempty (BAlph P)] {s : ℝ} (hs : 0 < s)
    (hsF : s < Ffun N (ent P id) (vsys ha0 ha1 hh hN P hP h1).chi
      (vsys ha0 ha1 hh hN P hP h1).Istar) :
    ∃ t : Set.Ioc (0:ℝ) 1, famF hP h1 hw0 ha0 ha1 hh hN t = s := by
  obtain ⟨t1, ht1⟩ := famF_small hP h1 hw0 ha0 ha1 hh hN hs
  set f : ℝ → ℝ := fun x => if hx : x ∈ Set.Ioc (0:ℝ) 1 then famF hP h1 hw0 ha0 ha1 hh hN ⟨x, hx⟩
    else 0
  have hf : ContinuousOn f (Set.Ioc 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    refine (continuous_famF hP h1 hw0 ha0 ha1 hh hN).congr fun t => ?_
    simp only [Set.restrict_apply, f, dif_pos t.2]
  have hsub : Set.Icc (t1:ℝ) 1 ⊆ Set.Ioc 0 1 := fun x hx => ⟨lt_of_lt_of_le t1.2.1 hx.1, hx.2⟩
  have hft1 : f t1 = famF hP h1 hw0 ha0 ha1 hh hN t1 := by simp only [f, dif_pos t1.2]
  have hf1 : f 1 = famF hP h1 hw0 ha0 ha1 hh hN ⟨1, by norm_num, le_rfl⟩ := by
    simp only [f, dif_pos (show (1:ℝ) ∈ Set.Ioc 0 1 by norm_num)]
  have hmem : s ∈ Set.Icc (f t1) (f 1) := by
    constructor
    · rw [hft1]; exact ht1.le
    · rw [hf1, famF_one]; exact hsF.le
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc t1.2.2 (hf.mono hsub) hmem
  have hx' : x ∈ Set.Ioc (0:ℝ) 1 := hsub hx
  refine ⟨⟨x, hx'⟩, ?_⟩
  rw [← hfx]; simp only [f, dif_pos hx']

end
end Okamoto
