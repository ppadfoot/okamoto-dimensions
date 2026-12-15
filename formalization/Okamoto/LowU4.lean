import Okamoto.LowU3
/-!
# Corollary 15: the upper bound for the information of a symmetric law

The joint masses of the first letter and a grid label split over the stopping cells and the
seven states, and the weights of a state over the grid labels sum to its column entry.  Hence
the conditional entropy given the grid label is at least the conditional entropy given the
cell and the state, and `I_* ≤ H - Σ_{v,ℓ} E(p m_ℓ (A_v e_ℓ)_0, q m_ℓ (A_v e_ℓ)_1,
p m_ℓ (A_v e_ℓ)_2)`.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys Golden
open scoped ENNReal

/-- Measure of a set split by a finite label. -/
lemma real_split {κ : Type*} [Fintype κ] (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → κ)
    (hf : ∀ c, MeasurableSet {x | f x = c}) {E : Set ℝ} (hE : MeasurableSet E) :
    μ.real E = ∑ c, μ.real ({x | f x = c} ∩ E) := by
  classical
  have hU : (⋃ c ∈ (Finset.univ : Finset κ), ({x | f x = c} ∩ E)) = E := by
    ext x; simp
  have h := measure_biUnion_finset (μ := μ) (s := Finset.univ)
    (f := fun c => {x | f x = c} ∩ E)
    (fun c _ c' _ hne => Set.disjoint_left.mpr fun x h1 h2 => hne (h1.1.symm.trans h2.1))
    (fun c _ => (hf c).inter hE)
  rw [hU] at h
  rw [Measure.real, h, ENNReal.toReal_sum fun c _ => measure_ne_top _ _]
  rfl

lemma col_zero_zero (g : ℝ) (F : ℝ → ℝ) (j : Fin 7) : cd (col g F 0 0) j = 0 := by
  fin_cases j <;> simp [col, cd]

section decomp
variable {g p : ℝ} (hg : 0 < g) (hgg : g ^ 2 + g = 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
variable {s b : ℝ} (hs : 0 < s) (hb : b ∈ Icc 0 s) (m : ℕ)

/-- Masses of the cell `B[0,1]` and a grid label. -/
def Wn (ω : BAlph (Pg p)) (n : Fin (gK s + 1)) : ℝ :=
  (gsys hg hgg hp0 hp1).p ω * (gsys hg hgg hp0 hp1).nu.real
    ({x | cellO g m ((gsys hg hgg hp0 hp1).u ω + (gsys hg hgg hp0 hp1).l ω * x) = none} ∩
      {x | clab s b ((gsys hg hgg hp0 hp1).u ω + (gsys hg hgg hp0 hp1).l ω * x) = n})

/-- Masses of a cell, a state and a grid label. -/
def Wv (v : ↥((leavesL m).toFinset)) (ℓ : Fin 7) (ω : BAlph (Pg p)) (n : Fin (gK s + 1)) : ℝ :=
  (gsys hg hgg hp0 hp1).p ω * (cd (col g (Gcdf hg hgg hp0 hp1) (alv g s b v.1 n)
    (alv g s b v.1 (n + 1))) ℓ * cd (act p (1 - 2 * p) v.1 (unitC ℓ)) (dig (ω.1 0)))

include hs hb in
/-- **Decomposition of the grid masses.** -/
lemma glim_decomp (ω : BAlph (Pg p)) (n : Fin (gK s + 1)) :
    (gsys hg hgg hp0 hp1).glim s b ω n = Wn hg hgg hp0 hp1 (s := s) (b := b) m ω n +
      ∑ v, ∑ ℓ, Wv hg hgg hp0 hp1 (s := s) (b := b) m v ℓ ω n := by
  set S := gsys hg hgg hp0 hp1
  obtain ⟨d, rfl⟩ := exists_dl hp0 hp1 ω
  have hy : Measurable fun x : ℝ => S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x := by fun_prop
  have hsplit : S.nu.real {x | clab s b (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x) = n} =
      ∑ c, S.nu.real ({x | cellO g m (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x) = c} ∩
        {x | clab s b (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x) = n}) :=
    real_split S.nu (fun x => cellO g m (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x))
      (fun c => (meas_cellO m c).preimage hy)
      ((measurable_clab s b) (measurableSet_singleton n) |>.preimage hy)
  unfold glim
  rw [hsplit, Fintype.sum_option, mul_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨v, hv⟩ _ => ?_
  have hv' := List.mem_toFinset.mp hv
  have hL := len_pos hg v
  have ha0 := alv_mem (g := g) (s := s) (b := b) v n
  have ha1 := alv_mem (g := g) (s := s) (b := b) v (n + 1)
  have hpa := point_U hg hgg v ha0.1 ha0.2
  have hpc := point_U hg hgg v ha1.1 ha1.2
  have hac : point g v (alv g s b v n) ≤ point g v (alv g s b v (n + 1)) := by
    rw [point_eq, point_eq (v := v) (alv g s b v (n + 1))]
    nlinarith [alv_mono hg hs (b := b) v n]
  have hset : S.nu.real ({x | cellO g m (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x) =
      some ⟨v, hv⟩} ∩ {x | clab s b (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x) = n}) =
      S.nu.real {x | g * point g v (alv g s b v n) ≤ S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x ∧
        S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x < g * point g v (alv g s b v (n + 1))} := by
    refine gsys_real_congr hg hgg hp0 hp1
      (((meas_cellO m _).preimage hy).inter (((measurable_clab s b) (measurableSet_singleton n)).preimage hy))
      ((measurableSet_le measurable_const hy).inter (measurableSet_lt hy measurable_const)) ?_
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hy01 := S.maps (dl hp0 hp1 d) x ⟨h3, h4⟩
      exact ⟨(cell_grid_iff hg hgg hs hb m v hv hy01.1 hy01.2 n).mp ⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      have hy01 := S.maps (dl hp0 hp1 d) x ⟨h3, h4⟩
      exact ⟨(cell_grid_iff hg hgg hs hb m v hv hy01.1 hy01.2 n).mpr h1, h3, h4⟩
  rw [hset, letter_mass hg hgg hp0 hp1 hpa.1 hac hpc.2 d,
    col_wordI (gpar hg hgg hp0 hp1) (Gcdf_fixed hg hgg hp0 hp1) v ⟨ha0.1, ha0.2⟩ ⟨ha1.1, ha1.2⟩,
    act_cd_linear, Finset.mul_sum]
  rfl

lemma Wn_zero01 (n : Fin (gK s + 1)) :
    Wn hg hgg hp0 hp1 (s := s) (b := b) m (dl hp0 hp1 0) n = 0 ∧
      Wn hg hgg hp0 hp1 (s := s) (b := b) m (dl hp0 hp1 1) n = 0 := by
  set S := gsys hg hgg hp0 hp1
  have z : ∀ d : Digit, S.p (dl hp0 hp1 d) * S.nu.real {x | cellO g m (S.u (dl hp0 hp1 d) +
      S.l (dl hp0 hp1 d) * x) = none} = 0 →
        Wn hg hgg hp0 hp1 (s := s) (b := b) m (dl hp0 hp1 d) n = 0 := by
    intro d h
    have hp := Pg_pos hp0 hp1 (fun _ => d)
    have h0 : S.nu.real {x | cellO g m (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x) = none} = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hp.ne'
      · exact h
    unfold Wn
    have : S.nu.real ({x | cellO g m (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x) = none} ∩
        {x | clab s b (S.u (dl hp0 hp1 d) + S.l (dl hp0 hp1 d) * x) = n}) = 0 :=
      le_antisymm (h0 ▸ measureReal_mono Set.inter_subset_left) measureReal_nonneg
    rw [this, mul_zero]
  exact ⟨z 0 (tl_none0 hg hgg hp0 hp1 m), z 1 (tl_none1 hg hgg hp0 hp1 m)⟩

/-- The state weights over the grid labels sum to the column entry. -/
lemma sum_col_grid (v : Word) (ℓ : Fin 7) :
    ∑ n : Fin (gK s + 1), cd (col g (Gcdf hg hgg hp0 hp1) (alv g s b v n) (alv g s b v (n + 1))) ℓ =
      cd (column p) ℓ := by
  rw [← col_rootG (gpar hg hgg hp0 hp1) (Gcdf_fixed hg hgg hp0 hp1)]
  have h := Fin.sum_univ_eq_sum_range (fun n => cd (col g (Gcdf hg hgg hp0 hp1)
    (alv g s b v n) (alv g s b v (n + 1))) ℓ) (gK s + 1)
  rw [h]
  simp only [col_sub g (Gcdf hg hgg hp0 hp1) (alv g s b v _)]
  rw [Finset.sum_range_sub (fun n => cd (col g (Gcdf hg hgg hp0 hp1) 0 (alv g s b v n)) ℓ)]
  have e0 : alv g s b v 0 = 0 := by simp [alv]
  have e1 : alv g s b v (gK s + 1) = 1 := by simp [alv]
  rw [e0, e1, col_zero_zero, sub_zero]

include hs hb in
/-- **The conditional entropy of the grid masses.** -/
theorem glim_Φc_ge :
    ((leavesL m).map fun v => ∑ ℓ : Fin 7, Φ3 (p * cd (column p) ℓ * (act p (1 - 2 * p) v (unitC ℓ)).1)
      ((1 - 2 * p) * cd (column p) ℓ * (act p (1 - 2 * p) v (unitC ℓ)).2.1)
      (p * cd (column p) ℓ * (act p (1 - 2 * p) v (unitC ℓ)).2.2.1)).sum ≤
      Φc ((gsys hg hgg hp0 hp1).glim s b) := by
  set S := gsys hg hgg hp0 hp1
  have hq0 : 0 ≤ 1 - 2 * p := by linarith
  have hcol : ∀ ℓ, 0 < cd (column p) ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [cd, column] <;> positivity
  set W : Option (↥((leavesL m).toFinset) × Fin 7) → BAlph (Pg p) → Fin (gK s + 1) → ℝ :=
    fun z ω n => match z with
      | none => Wn hg hgg hp0 hp1 (s := s) (b := b) m ω n
      | some (v, ℓ) => Wv hg hgg hp0 hp1 (s := s) (b := b) m v ℓ ω n with hWdef
  have hW : ∀ z ω n, 0 ≤ W z ω n := by
    rintro (_ | ⟨v, ℓ⟩) ω n
    · exact mul_nonneg (S.p_nonneg ω) measureReal_nonneg
    · refine mul_nonneg (S.p_nonneg ω) (mul_nonneg ?_ ?_)
      · exact col_nonneg hg (Gcdf_fixed hg hgg hp0 hp1) (alv_mono hg hs v.1 n) ℓ
      · exact cd_nonneg (act_nonneg hp0.le hq0 v.1 (unitC_nonneg ℓ)) _
  have hmix := Φc_mix W hW
  have hsumW : (fun ω n => ∑ z, W z ω n) = S.glim s b := by
    funext ω n
    rw [glim_decomp hg hgg hp0 hp1 hs hb m ω n, Fintype.sum_option, Fintype.sum_prod_type]
  rw [hsumW] at hmix
  refine le_trans (le_of_eq ?_) hmix
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have hnone : ∑ n, φc (fun ω => W none ω n) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    obtain ⟨z0, z1⟩ := Wn_zero01 hg hgg hp0 hp1 (s := s) (b := b) m n
    unfold φc
    rw [sum_letters hp0 hp1, sum_letters hp0 hp1]
    simp only [W, z0, z1, negMulLog_zero, zero_add, add_zero, sub_self]
  rw [hnone, zero_add, ← List.sum_toFinset _ (leavesL_nodup m),
    ← Finset.sum_coe_sort (leavesL m).toFinset]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => ?_
  set T : BAlph (Pg p) → ℝ := fun ω =>
    S.p ω * cd (column p) ℓ * cd (act p (1 - 2 * p) v.1 (unitC ℓ)) (dig (ω.1 0)) with hT
  set R : Fin (gK s + 1) → ℝ := fun n =>
    cd (col g (Gcdf hg hgg hp0 hp1) (alv g s b v.1 n) (alv g s b v.1 (n + 1))) ℓ / cd (column p) ℓ
  have hWRT : ∀ n, (fun ω => W (some (v, ℓ)) ω n) = fun ω => R n * T ω := by
    intro n; funext ω
    simp only [W, Wv, R, T]
    field_simp [(hcol ℓ).ne']
    ring
  have hR : ∑ n, R n = 1 := by
    simp only [R]
    rw [← Finset.sum_div, sum_col_grid hg hgg hp0 hp1 v.1 ℓ, div_self (hcol ℓ).ne']
  simp only [hWRT]
  rw [sum_φc_prod R T hR]
  unfold φc Φ3
  rw [sum_letters hp0 hp1, sum_letters hp0 hp1]
  simp only [T, p0, p1, p2]
  rfl

include hs hb in
omit hs hb in
/-- **Corollary 15, the upper bound for the information.** -/
theorem gsys_Istar_le :
    (gsys hg hgg hp0 hp1).Istar ≤ negMulLog p + negMulLog (1 - 2 * p) + negMulLog p -
      ((leavesL m).map fun v => ∑ ℓ : Fin 7, Φ3 (p * cd (column p) ℓ * (act p (1 - 2 * p) v (unitC ℓ)).1)
        ((1 - 2 * p) * cd (column p) ℓ * (act p (1 - 2 * p) v (unitC ℓ)).2.1)
        (p * cd (column p) ℓ * (act p (1 - 2 * p) v (unitC ℓ)).2.2.1)).sum := by
  set S := gsys hg hgg hp0 hp1
  have hHp : S.Hp = negMulLog p + negMulLog (1 - 2 * p) + negMulLog p := by
    rw [AffSys.Hp, sum_letters hp0 hp1, p0, p1, p2]
  rw [← hHp]
  exact S.Istar_le_grid (gsys_noatom hg hgg hp0 hp1) _ fun s hs b hb =>
    glim_Φc_ge hg hgg hp0 hp1 hs hb m

end decomp
end
end Okamoto
