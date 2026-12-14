import Okamoto.Hellinger

/-! # The deficit (Section 3, display (3.5))

The bit information is the information between the bit and the grid label,
`D_v(U,v) = log 2 - 𝓖_{v,2v}(U)`, and `D_{2v}(U,2v) ≤ 16 D_v(U,v)`. If `d < 1`,
then `D_v(T,v) ≥ δ > 0` uniformly in `v`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter Topology

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {U : Ω → ℝ}

lemma minfo_equiv {Ω' α β : Type*} [Fintype Ω'] [DecidableEq α] [DecidableEq β]
    (e : Ω' ≃ Ω) (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    minfo (P ∘ e) (X ∘ e) (Y ∘ e) = minfo P X Y := by
  unfold minfo
  rw [ent_equiv, ent_equiv, show pr (X ∘ e) (Y ∘ e) = pr X Y ∘ e from rfl, ent_equiv]

/-- Information carried by the bit (second coordinate). -/
lemma minfo_bit {β : Type*} [DecidableEq β] (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    (Y : Ω × Bool → β) :
    minfo (prodW P half) (fun q => q.2) Y =
      ent (prodW P half) Y - ∑ c, half c * ent P (fun ω => Y (ω, c)) := by
  set e : Bool × Ω ≃ Ω × Bool := Equiv.prodComm Bool Ω
  have hw : prodW P half ∘ e = prodW half P := by
    funext q; simp [e, prodW, mul_comm]
  have h := minfo_equiv e (prodW P half) (fun q => q.2) Y
  rw [hw] at h
  rw [← h]
  have h2 := minfo_prodW_first (p := half) (P' := P) half_nonneg half_sum hP h1
    (fun c ω => Y (ω, c))
  have h3 := ent_equiv e (prodW P half) Y
  rw [hw] at h3
  exact h2.trans (by rw [← h3]; rfl)

theorem bitD_eq_Jinfo (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    bitD P U s w = Jinfo (prodW P half) (fun q => q.2) (addBit U w) s := by
  have hpt : ∀ b, minfo (prodW P half) (fun q => q.2) (lab (addBit U w) s b) =
      gridEnt (prodW P half) (addBit U w) s b -
        (gridEnt P U s b + gridEnt P (fun ω => U ω + w) s b) / 2 := by
    intro b
    rw [minfo_bit hP h1, Fintype.sum_bool]
    have e1 : (fun ω => lab (addBit U w) s b (ω, true)) = fun ω => ⌊((U ω + w) + b) / s⌋ := by
      funext ω; simp [lab, addBit]
    have e0 : (fun ω => lab (addBit U w) s b (ω, false)) = fun ω => ⌊(U ω + b) / s⌋ := by
      funext ω; simp [lab, addBit]
    rw [e1, e0]
    simp only [half, gridEnt]
    have : ent (prodW P half) (lab (addBit U w) s b) =
        ent (prodW P half) fun q => ⌊(addBit U w q + b) / s⌋ := rfl
    rw [this]; ring
  have hP2 := prodW_half_nonneg hP
  have h12 := prodW_half_sum h1
  have i1 := intervalIntegrable_gridEnt (P := prodW P half) (U := addBit U w) hP2 h12 s 0 s
  have i0 := intervalIntegrable_gridEnt (P := P) (U := U) hP h1 s 0 s
  have iw := intervalIntegrable_gridEnt (P := P) (U := fun ω => U ω + w) hP h1 s 0 s
  unfold Jinfo
  rw [intervalIntegral.integral_congr (fun b _ => hpt b), intervalIntegral.integral_sub i1
    ((i0.add iw).div_const 2), intervalIntegral.integral_div, intervalIntegral.integral_add i0 iw]
  have ha := avgEnt_add_const (P := P) (U := U) hs w
  unfold avgEnt at ha
  unfold bitD avgEnt
  field_simp
  rw [div_eq_div_iff hs.ne' hs.ne'] at ha
  have hs0 : s ≠ 0 := hs.ne'
  field_simp at ha
  linarith

theorem bitD_nonneg (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    0 ≤ bitD P U s w := by
  rw [bitD_eq_Jinfo hP h1 hs]
  exact Jinfo_nonneg (prodW_half_nonneg hP) (prodW_half_sum h1) hs

theorem bitD_mesh_two (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {v : ℝ} (hv : 0 < v) (w : ℝ) :
    bitD P U (2 * v) w ≤ bitD P U v w := by
  rw [bitD_eq_Jinfo hP h1 (by positivity), bitD_eq_Jinfo hP h1 hv]
  have := Jinfo_mul_le (P := prodW P half) (C := fun q => q.2) (U := addBit U w)
    (prodW_half_nonneg hP) (prodW_half_sum h1) hv (M := 2) (by norm_num)
  simpa using this

theorem bitD_self (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {v : ℝ} (hv : 0 < v) :
    bitD P U v v = log 2 - (avgEnt P U v - avgEnt P U (2 * v)) := by
  rw [bitD, avgEnt_addBit hP h1 hv]; ring

/-- `log 2 - 𝓖_{2v,4v}(U) ≤ 16 (log 2 - 𝓖_{v,2v}(U))`. -/
theorem deficit_double (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {v : ℝ} (hv : 0 < v) :
    log 2 - (avgEnt P U (2 * v) - avgEnt P U (4 * v)) ≤
      16 * (log 2 - (avgEnt P U v - avgEnt P U (2 * v))) := by
  have a := bitD_self (U := U) hP h1 (by positivity : 0 < 2 * v)
  rw [show 2 * (2 * v) = 4 * v by ring] at a
  rw [← a, ← bitD_self hP h1 hv]
  exact (bitD_mesh_two hP h1 hv _).trans (bitD_two_le hP h1 hv)

theorem deficit_nonneg (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {v : ℝ} (hv : 0 < v) :
    0 ≤ log 2 - (avgEnt P U v - avgEnt P U (2 * v)) := by
  rw [← bitD_self hP h1 hv]; exact bitD_nonneg hP h1 hv v

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)

/-- The deficit of `T` at scale `v`. -/
def gdef (v : ℝ) : ℝ := log 2 - (S.HT v - S.HT (2 * v))

lemma tendsto_def {v : ℝ} (hv : 0 < v) : Tendsto (fun m =>
    log 2 - (avgEnt (iidP S.p m) (S.Tvar m) v - avgEnt (iidP S.p m) (S.Tvar m) (2 * v)))
    atTop (𝓝 (S.gdef v)) :=
  tendsto_const_nhds.sub ((S.tendsto_HT hv).sub (S.tendsto_HT (by positivity)))

theorem gdef_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ S.gdef v :=
  ge_of_tendsto' (S.tendsto_def hv) fun m =>
    deficit_nonneg (iidP_nonneg S.p_nonneg m) (iidP_sum S.p_sum m) hv

theorem gdef_double {v : ℝ} (hv : 0 < v) : S.gdef (2 * v) ≤ 16 * S.gdef v := by
  have h2 := S.tendsto_def (by positivity : 0 < 2 * v)
  rw [show 2 * (2 * v) = 4 * v by ring] at h2
  exact le_of_tendsto_of_tendsto' h2 ((S.tendsto_def hv).const_mul 16) fun m =>
    deficit_double (iidP_nonneg S.p_nonneg m) (iidP_sum S.p_sum m) hv

lemma gdef_pow_le {v : ℝ} (hv : 0 < v) (i : ℕ) : S.gdef (2 ^ i * v) ≤ 16 ^ i * S.gdef v := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := S.gdef_double (v := 2 ^ i * v) (by positivity)
    rw [show 2 * (2 ^ i * v) = 2 ^ (i + 1) * v by ring] at this
    calc S.gdef (2 ^ (i + 1) * v) ≤ 16 * S.gdef (2 ^ i * v) := this
      _ ≤ 16 * (16 ^ i * S.gdef v) := by linarith
      _ = 16 ^ (i + 1) * S.gdef v := by ring

lemma HT_telescope (v : ℝ) (m : ℕ) :
    S.HT v - S.HT (2 ^ m * v) = m * log 2 - ∑ i ∈ range m, S.gdef (2 ^ i * v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, gdef, show 2 * (2 ^ m * v) = 2 ^ (m + 1) * v by ring]
    push_cast
    linarith

/-- **(3.5)** If `d < 1` there is `δ > 0` with `D_v(T,v) ≥ δ` for all `v > 0`. -/
theorem deficit (hd : S.dim < 1) : ∃ δ > 0, ∀ v > 0, δ ≤ S.gdef v := by
  have hl : 0 < (1 - S.dim) * log 2 := mul_pos (by linarith) (log_pos one_lt_two)
  obtain ⟨m, hm⟩ := exists_nat_gt ((S.dim * S.Dmax + log 2 + 1) / ((1 - S.dim) * log 2))
  rw [div_lt_iff₀ hl] at hm
  have hm1 : (1:ℝ) ≤ m := by
    by_contra h
    push Not at h
    have : (m:ℝ) * ((1 - S.dim) * log 2) < 1 * ((1 - S.dim) * log 2) :=
      mul_lt_mul_of_pos_right h hl
    nlinarith [S.dim_nonneg, S.Dmax_nonneg, log_pos one_lt_two]
  refine ⟨1 / (m * 16 ^ m), by positivity, fun v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  have hg0 := S.gdef_nonneg hv
  have hsum : ∑ i ∈ range m, S.gdef (2 ^ i * v) < 1 := by
    calc ∑ i ∈ range m, S.gdef (2 ^ i * v) ≤ ∑ _i ∈ range m, (16:ℝ) ^ m * S.gdef v := by
          refine sum_le_sum fun i hi => (S.gdef_pow_le hv i).trans ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le) hg0
      _ = m * 16 ^ m * S.gdef v := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ < m * 16 ^ m * (1 / (m * 16 ^ m)) := by
          exact mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 1 := by field_simp
  have hle : v ≤ 2 ^ m * v := le_mul_of_one_le_left hv.le (one_le_pow₀ (by norm_num))
  have hstop := S.HT_stop hv hle
  rw [mul_div_assoc, div_self hv.ne', mul_one, Real.log_pow, S.HT_telescope] at hstop
  nlinarith

end AffSys
end
end Okamoto.Info
