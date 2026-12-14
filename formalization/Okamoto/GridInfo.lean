import Okamoto.GridMesh

/-! # Averaged information and comparison of meshes (Section 3, (3.3))

`Jinfo P C U s` is the shift average of the mutual information between a label
`C` and the grid label of `U` at mesh `s`. We prove `J_t ≤ J_s + (s/t) log 2`
for `s ≤ t`, `J_{Ms} ≤ J_s`, and the corresponding bounds for `𝓗`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral

variable {Ω γ : Type*} [Fintype Ω] [DecidableEq γ]

/-- Averaged information between a label and the grid label. -/
def Jinfo (P : Ω → ℝ) (C : Ω → γ) (U : Ω → ℝ) (s : ℝ) : ℝ :=
  (∫ b in (0:ℝ)..s, minfo P C (lab U s b)) / s

variable {P : Ω → ℝ} {C : Ω → γ} {U : Ω → ℝ}

lemma measurableSet_pr_lab (C : Ω → γ) (U : Ω → ℝ) (s : ℝ) (ω ω' : Ω) :
    MeasurableSet {b | pr C (lab U s b) ω' = pr C (lab U s b) ω} := by
  simp only [pr, Prod.mk.injEq, Set.setOf_and]
  exact (MeasurableSet.const _).inter (measurableSet_lab U s ω ω')

lemma intervalIntegrable_minfo_lab (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (s c d : ℝ) :
    IntervalIntegrable (fun b => minfo P C (lab U s b)) volume c d := by
  unfold minfo
  exact (intervalIntegrable_const.add (intervalIntegrable_ent_of hP h1
    (measurableSet_lab U s) c d)).sub (intervalIntegrable_ent_of hP h1
    (measurableSet_pr_lab C U s) c d)

lemma lab_add_period {s : ℝ} (hs : 0 < s) (b : ℝ) (ω : Ω) :
    lab U s (b + s) ω = lab U s b ω + 1 := by
  unfold lab
  rw [show (U ω + (b + s)) / s = (U ω + b) / s + 1 by field_simp; ring, Int.floor_add_one]

lemma minfo_lab_periodic {s : ℝ} (hs : 0 < s) :
    Function.Periodic (fun b => minfo P C (lab U s b)) s := by
  intro b
  simp only [minfo]
  have e1 : ent P (lab U s (b + s)) = ent P (lab U s b) :=
    ent_congr fun ω ω' => by rw [lab_add_period hs, lab_add_period hs]; omega
  have e2 : ent P (pr C (lab U s (b + s))) = ent P (pr C (lab U s b)) :=
    ent_congr fun ω ω' => by
      simp only [pr, Prod.mk.injEq, lab_add_period hs]; constructor <;>
        rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [e1, e2]

lemma Jinfo_nonneg (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 < s) :
    0 ≤ Jinfo P C U s :=
  div_nonneg (integral_nonneg hs.le fun b _ => minfo_nonneg hP h1) hs.le

lemma Jinfo_le_ent (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 < s) :
    Jinfo P C U s ≤ ent P C := by
  rw [Jinfo, div_le_iff₀ hs]
  calc ∫ b in (0:ℝ)..s, minfo P C (lab U s b) ≤ ∫ b in (0:ℝ)..s, ent P C :=
        integral_mono_on hs.le (intervalIntegrable_minfo_lab hP h1 s 0 s) intervalIntegrable_const
          fun b _ => minfo_le_left hP
    _ = ent P C * s := by rw [intervalIntegral.integral_const]; simp; ring

omit [DecidableEq γ] in
lemma minfo_pair_le {α β : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (hP : ∀ ω, 0 ≤ P ω) (A : Ω → α) (B : Ω → β) :
    minfo P C (pr A B) ≤ minfo P C B + (ent P (pr A B) - ent P B) := by
  have h : ent P (pr C B) ≤ ent P (pr C (pr A B)) := by
    have := ent_comp_le (X := pr C (pr A B)) hP (fun q : γ × α × β => (q.1, q.2.2))
    exact this
  unfold minfo; linarith

/-- Comparison of meshes: `J_t ≤ J_s + (s/t) log 2` for `0 < s ≤ t`. -/
theorem Jinfo_le_of_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) : Jinfo P C U t ≤ Jinfo P C U s + s / t * log 2 := by
  have ht : 0 < t := hs.trans_le hst
  have hmeas : ∀ b, ∀ ω ω', MeasurableSet {b' | pr (lab U t b') (lab U s b) ω' =
      pr (lab U t b') (lab U s b) ω} := by
    intro b ω ω'
    simp only [pr, Prod.mk.injEq, Set.setOf_and]
    exact (measurableSet_lab U t ω ω').inter (MeasurableSet.const _)
  have key : ∀ b, Jinfo P C U t ≤ minfo P C (lab U s b) + s / t * log 2 := by
    intro b
    have hpt : ∀ b', minfo P C (lab U t b') ≤ minfo P C (lab U s b) +
        (ent P (pr (lab U t b') (lab U s b)) - ent P (lab U s b)) := by
      intro b'
      refine le_trans ?_ (minfo_pair_le hP (lab U t b') (lab U s b))
      exact minfo_comp_le (X := C) (Y := pr (lab U t b') (lab U s b)) hP h1 Prod.fst
    have hI := integral_mono_on ht.le (intervalIntegrable_minfo_lab hP h1 t 0 t)
      (intervalIntegrable_const.add ((intervalIntegrable_ent_of hP h1 (hmeas b) 0 t).sub
        intervalIntegrable_const)) fun b' _ => hpt b'
    rw [integral_add intervalIntegrable_const ((intervalIntegrable_ent_of hP h1 (hmeas b) 0 t).sub
      intervalIntegrable_const), intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hI
    have hc := integral_coarse_fine_le (U := U) hP h1 hs hst b
    rw [Jinfo, div_le_iff₀ ht]
    have : s / t * log 2 * t = s * log 2 := by field_simp
    nlinarith
  have hint : Jinfo P C U t * s ≤ (∫ b in (0:ℝ)..s, minfo P C (lab U s b)) + s / t * log 2 * s := by
    calc Jinfo P C U t * s = ∫ b in (0:ℝ)..s, Jinfo P C U t := by
          rw [intervalIntegral.integral_const]; simp; ring
      _ ≤ ∫ b in (0:ℝ)..s, (minfo P C (lab U s b) + s / t * log 2) :=
          integral_mono_on hs.le intervalIntegrable_const
            ((intervalIntegrable_minfo_lab hP h1 s 0 s).add intervalIntegrable_const) fun b _ => key b
      _ = (∫ b in (0:ℝ)..s, minfo P C (lab U s b)) + s / t * log 2 * s := by
          rw [integral_add (intervalIntegrable_minfo_lab hP h1 s 0 s) intervalIntegrable_const,
            intervalIntegral.integral_const]; simp; ring
  have hJs : Jinfo P C U s = (∫ b in (0:ℝ)..s, minfo P C (lab U s b)) / s := rfl
  rw [hJs, ← sub_le_iff_le_add, le_div_iff₀ hs]
  linarith

lemma lab_mul {s : ℝ} (hs : 0 < s) {M : ℕ} (b : ℝ) (ω : Ω) :
    lab U (M * s) b ω = lab U s b ω / M := by
  unfold lab
  rw [← Int.floor_div_natCast, div_div, mul_comm s]

/-- Nested grids: `J_{Ms} ≤ J_s`. -/
theorem Jinfo_mul_le (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 < s) {M : ℕ}
    (hM : 1 ≤ M) : Jinfo P C U (M * s) ≤ Jinfo P C U s := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hMs : 0 < M * s := mul_pos hM' hs
  have hpt : ∀ b, minfo P C (lab U (M * s) b) ≤ minfo P C (lab U s b) := by
    intro b
    have : lab U (M * s) b = (fun k : ℤ => k / M) ∘ lab U s b := funext fun ω => lab_mul hs b ω
    rw [this]; exact minfo_comp_le hP h1 _
  have hper := (minfo_lab_periodic (P := P) (C := C) (U := U) hs).intervalIntegral_add_zsmul_eq
    (M : ℤ) 0 (fun c d => intervalIntegrable_minfo_lab hP h1 s c d)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hper
  rw [Jinfo, Jinfo, div_le_div_iff₀ hMs hs]
  calc (∫ b in (0:ℝ)..(M * s), minfo P C (lab U (M * s) b)) * s
      ≤ (∫ b in (0:ℝ)..(M * s), minfo P C (lab U s b)) * s := by
        refine mul_le_mul_of_nonneg_right ?_ hs.le
        exact integral_mono_on hMs.le (intervalIntegrable_minfo_lab hP h1 _ 0 _)
          (intervalIntegrable_minfo_lab hP h1 _ 0 _) fun b _ => hpt b
    _ = (∫ b in (0:ℝ)..s, minfo P C (lab U s b)) * (M * s) := by
        rw [hper]; ring

/-! ## Mesh bounds for the averaged grid entropy -/

lemma intervalAvg_le {f : ℝ → ℝ} {t K : ℝ} (ht : 0 < t) (hf : IntervalIntegrable f volume 0 t)
    (h : ∀ b, f b ≤ K) : (∫ b in (0:ℝ)..t, f b) / t ≤ K := by
  rw [div_le_iff₀ ht]
  calc ∫ b in (0:ℝ)..t, f b ≤ ∫ b in (0:ℝ)..t, K :=
        integral_mono_on ht.le hf intervalIntegrable_const fun b _ => h b
    _ = K * t := by rw [intervalIntegral.integral_const]; simp; ring

lemma le_intervalAvg {f : ℝ → ℝ} {t K : ℝ} (ht : 0 < t) (hf : IntervalIntegrable f volume 0 t)
    (h : ∀ b, K ≤ f b) : K ≤ (∫ b in (0:ℝ)..t, f b) / t := by
  rw [le_div_iff₀ ht]
  calc K * t = ∫ b in (0:ℝ)..t, K := by rw [intervalIntegral.integral_const]; simp; ring
    _ ≤ ∫ b in (0:ℝ)..t, f b := integral_mono_on ht.le intervalIntegrable_const hf fun b _ => h b

omit [DecidableEq γ] in
lemma gridEnt_le_coarse (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (b b' : ℝ) : gridEnt P U t b' ≤ gridEnt P U s b + log 2 := by
  have h := ent_coarse_fine_le (U := U) hP h1 hs hst b b'
  have hsum : ∑ ω, P ω * cutI s t b b' (lab U s b ω) ≤ 1 := by
    calc ∑ ω, P ω * cutI s t b b' (lab U s b ω) ≤ ∑ ω, P ω * 1 :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (cutI_le_one _ _ _ _ _) (hP ω)
      _ = 1 := by simp [h1]
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h2 := ent_le_pr (X := lab U t b') (Y := lab U s b) hP
  rw [gridEnt_eq_lab, gridEnt_eq_lab]
  nlinarith

omit [DecidableEq γ] in
/-- `𝓗_t ≤ 𝓗_s + log 2` for `0 < s ≤ t`. -/
theorem avgEnt_le_coarse (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) : avgEnt P U t ≤ avgEnt P U s + log 2 := by
  have ht : 0 < t := hs.trans_le hst
  have key : ∀ b, avgEnt P U t ≤ gridEnt P U s b + log 2 := fun b =>
    intervalAvg_le ht (intervalIntegrable_gridEnt hP h1 t 0 t) fun b' =>
      gridEnt_le_coarse hP h1 hs hst b b'
  have := le_intervalAvg hs ((intervalIntegrable_gridEnt hP h1 s 0 s).add
    (intervalIntegrable_const (c := log 2))) (fun b => key b)
  rw [integral_add (intervalIntegrable_gridEnt hP h1 s 0 s) intervalIntegrable_const,
    intervalIntegral.integral_const, add_div] at this
  simp only [sub_zero, smul_eq_mul] at this
  rw [mul_div_cancel_left₀ _ hs.ne'] at this
  exact this

omit [DecidableEq γ] in
lemma gridEnt_le_fine (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (b b' : ℝ) : gridEnt P U s b ≤ gridEnt P U t b' + log (t / s + 2) := by
  classical
  have ht : 0 < t := hs.trans_le hst
  set K : ℕ := ⌊t / s⌋₊ + 2
  set S : ℤ → Finset ℤ := fun j => Finset.Icc ⌊(j * t - b' + b) / s⌋ ⌊(j * t - b' + b + t) / s⌋
  have hcard : ∀ j, (S j).card ≤ K := by
    intro j
    simp only [S, Int.card_Icc, K]
    set x0 := (j * t - b' + b) / s
    have hx1 : (j * t - b' + b + t) / s = x0 + t / s := by simp only [x0]; field_simp
    rw [hx1]
    have a1 : (⌊x0 + t / s⌋ : ℝ) ≤ x0 + t / s := Int.floor_le _
    have a2 : x0 < ⌊x0⌋ + 1 := Int.lt_floor_add_one _
    have a3 : ⌊x0 + t / s⌋ - ⌊x0⌋ - 1 ≤ ⌊t / s⌋ := by
      apply Int.le_floor.mpr; push_cast; linarith
    have a4 : (⌊t / s⌋ : ℤ) = (⌊t / s⌋₊ : ℤ) := (Int.natCast_floor_eq_floor
      (div_nonneg ht.le hs.le)).symm
    omega
  have h := ent_pr_le_add_log (X := lab U s b) (Y := lab U t b') hP h1 (K := K) (by omega) S hcard
    (fun ω _ => by
      set j := lab U t b' ω
      have hj1 : (j:ℝ) ≤ (U ω + b') / t := Int.floor_le _
      have hj2 : (U ω + b') / t < j + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ ht] at hj1; rw [div_lt_iff₀ ht] at hj2
      simp only [S, Finset.mem_Icc, lab]
      constructor
      · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le)
      · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le))
  have h2 := ent_le_pr (X := lab U s b) (Y := lab U t b') hP
  have hK : log K ≤ log (t / s + 2) := by
    apply log_le_log (by positivity)
    simp only [K]; push_cast
    linarith [Nat.floor_le (div_nonneg ht.le hs.le)]
  rw [gridEnt_eq_lab, gridEnt_eq_lab]
  linarith

omit [DecidableEq γ] in
/-- `𝓗_s ≤ 𝓗_t + log (t/s + 2)` for `0 < s ≤ t`. -/
theorem avgEnt_le_fine (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) : avgEnt P U s ≤ avgEnt P U t + log (t / s + 2) := by
  have ht : 0 < t := hs.trans_le hst
  have key : ∀ b', avgEnt P U s ≤ gridEnt P U t b' + log (t / s + 2) := fun b' =>
    intervalAvg_le hs (intervalIntegrable_gridEnt hP h1 s 0 s) fun b =>
      gridEnt_le_fine hP h1 hs hst b b'
  have := le_intervalAvg ht ((intervalIntegrable_gridEnt hP h1 t 0 t).add
    (intervalIntegrable_const (c := log (t / s + 2)))) (fun b => key b)
  rw [integral_add (intervalIntegrable_gridEnt hP h1 t 0 t) intervalIntegrable_const,
    intervalIntegral.integral_const, add_div] at this
  simp only [sub_zero, smul_eq_mul] at this
  rw [mul_div_cancel_left₀ _ ht.ne'] at this
  exact this

omit [DecidableEq γ] in
/-- `0 ≤ 𝓗_s - 𝓗_{Ms} ≤ log M`. -/
theorem avgEnt_mul_bounds (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 < s) {M : ℕ}
    (hM : 1 ≤ M) : avgEnt P U (M * s) ≤ avgEnt P U s ∧ avgEnt P U s ≤ avgEnt P U (M * s) + log M := by
  classical
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hMs : 0 < M * s := mul_pos hM' hs
  have hlo : ∀ b, gridEnt P U (M * s) b ≤ gridEnt P U s b := by
    intro b
    have : lab U (M * s) b = (fun k : ℤ => k / M) ∘ lab U s b := funext fun ω => lab_mul hs b ω
    rw [gridEnt_eq_lab, gridEnt_eq_lab, this]; exact ent_comp_le hP _
  have hhi : ∀ b, gridEnt P U s b ≤ gridEnt P U (M * s) b + log M := by
    intro b
    have hlab : lab U (M * s) b = (fun k : ℤ => k / M) ∘ lab U s b := funext fun ω => lab_mul hs b ω
    have h := ent_pr_le_add_log (X := lab U s b) (Y := lab U (M * s) b) hP h1 (K := M) (by omega)
      (fun j => Finset.Ico (j * M) (j * M + M)) (fun j => by simp)
      (fun ω _ => by
        rw [hlab]
        simp only [Function.comp, Finset.mem_Ico]
        have hMz : (0:ℤ) < M := by exact_mod_cast hM
        exact ⟨Int.ediv_mul_le _ hMz.ne', by
          have := Int.lt_ediv_add_one_mul_self (lab U s b ω) hMz; linarith⟩)
    have h2 := ent_le_pr (X := lab U s b) (Y := lab U (M * s) b) hP
    rw [gridEnt_eq_lab, gridEnt_eq_lab]; linarith
  have hper := (gridEnt_periodic (P := P) (U := U) hs).intervalIntegral_add_zsmul_eq
    (M : ℤ) 0 (fun c d => intervalIntegrable_gridEnt hP h1 s c d)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hper
  have hs_eq : avgEnt P U s = (∫ b in (0:ℝ)..(M * s), gridEnt P U s b) / (M * s) := by
    rw [hper, avgEnt]; field_simp
  constructor
  · rw [hs_eq, avgEnt]
    exact div_le_div_of_nonneg_right (integral_mono_on hMs.le
      (intervalIntegrable_gridEnt hP h1 _ 0 _) (intervalIntegrable_gridEnt hP h1 _ 0 _)
      fun b _ => hlo b) hMs.le
  · rw [hs_eq, avgEnt, div_add' _ _ _ hMs.ne', div_le_div_iff_of_pos_right hMs]
    calc ∫ b in (0:ℝ)..(M * s), gridEnt P U s b
        ≤ ∫ b in (0:ℝ)..(M * s), (gridEnt P U (M * s) b + log M) :=
          integral_mono_on hMs.le (intervalIntegrable_gridEnt hP h1 _ 0 _)
            ((intervalIntegrable_gridEnt hP h1 _ 0 _).add intervalIntegrable_const) fun b _ => hhi b
      _ = (∫ b in (0:ℝ)..(M * s), gridEnt P U (M * s) b) + log M * (M * s) := by
          rw [integral_add (intervalIntegrable_gridEnt hP h1 _ 0 _) intervalIntegrable_const,
            intervalIntegral.integral_const]; simp; ring

end
end Okamoto.Info
