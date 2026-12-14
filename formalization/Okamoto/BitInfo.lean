import Okamoto.RateUpper

/-! # Information carried by a fair bit (Section 3, the deficit)

For a fair bit `B` independent of `U`, translating by `v` shifts the grid
label at mesh `v` by exactly one, and `𝓗_v(U + vB) = log 2 + 𝓗_{2v}(U)`. -/

namespace Okamoto.Info
noncomputable section
open Real Finset MeasureTheory intervalIntegral

variable {Ω : Type*} [Fintype Ω]

/-- The fair bit weights. -/
def half (_β : Bool) : ℝ := 1/2

lemma half_nonneg (β : Bool) : 0 ≤ half β := by unfold half; norm_num
lemma half_sum : ∑ β, half β = 1 := by simp [half]

/-- `U + v B` on `Ω × Bool`. -/
def addBit (U : Ω → ℝ) (v : ℝ) (q : Ω × Bool) : ℝ := U q.1 + v * (if q.2 then 1 else 0)

lemma mass_add_bit (P : Ω → ℝ) (L : Ω → ℤ) (k : ℤ) :
    mass (prodW P half) (fun q => L q.1 + (if q.2 then 1 else 0)) k =
      (mass P L k + mass P L (k - 1)) / 2 := by
  simp only [mass, sum_filter, Fintype.sum_prod_type, prodW, half, Fintype.sum_bool]
  rw [add_div, sum_div, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  have e1 : (L ω + 1 = k) ↔ (L ω = k - 1) := by omega
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, e1]
  split_ifs <;> ring

lemma mass_half_up (P : Ω → ℝ) (L : Ω → ℤ) (m : ℤ) :
    mass P (fun ω => (L ω + 1) / 2) m = mass P L (2 * m - 1) + mass P L (2 * m) := by
  simp only [mass, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h1 : L ω = 2 * m - 1
  · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
  · by_cases h2 : L ω = 2 * m
    · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]

lemma mass_half_down (P : Ω → ℝ) (L : Ω → ℤ) (m : ℤ) :
    mass P (fun ω => L ω / 2) m = mass P L (2 * m) + mass P L (2 * m + 1) := by
  simp only [mass, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h1 : L ω = 2 * m
  · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
  · by_cases h2 : L ω = 2 * m + 1
    · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]

/-- The pairings of adjacent labels: `{p_{j-1}+p_j, p_j+p_{j+1}}` are the masses of
`⌊(j+1)/2⌋` and `⌊j/2⌋`. -/
lemma pair_masses (P : Ω → ℝ) (L : Ω → ℤ) (j : ℤ) :
    (mass P L j + mass P L (j - 1)) * (mass P L (j + 1) + mass P L j) =
      mass P (fun ω => (L ω + 1) / 2) ((j + 1) / 2) * mass P (fun ω => L ω / 2) (j / 2) := by
  rw [mass_half_up, mass_half_down]
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' j
  · rw [show (j + 1) / 2 = m by omega, show j / 2 = m by omega, hm,
      show 2 * m + 1 = 2 * m + 1 from rfl]
    ring
  · rw [show (j + 1) / 2 = m + 1 by omega, show j / 2 = m by omega, hm,
      show 2 * (m + 1) - 1 = 2 * m + 1 by ring, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      show 2 * m + 1 - 1 = 2 * m by ring]
    ring

/-- `H(L + B) = log 2 + (H(⌊(L+1)/2⌋) + H(⌊L/2⌋))/2`. -/
theorem ent_add_bit {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (L : Ω → ℤ) :
    ent (prodW P half) (fun q => L q.1 + (if q.2 then 1 else 0)) =
      log 2 + (ent P (fun ω => (L ω + 1) / 2) + ent P (fun ω => L ω / 2)) / 2 := by
  rw [ent_eq, ent_eq P (fun ω => (L ω + 1) / 2), ent_eq P (fun ω => L ω / 2),
    Fintype.sum_prod_type]
  simp only [mass_add_bit, prodW, half, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false, add_zero, add_sub_cancel_right]
  have hlog2 : log 2 = ∑ ω, P ω * log 2 := by rw [← sum_mul, h1, one_mul]
  rw [hlog2, ← sum_add_distrib, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hP ω).lt_or_eq with hpos | hzero
  · set j := L ω
    have hj : 0 < mass P L j := mass_pos (X := L) hP hpos
    have hjm : 0 ≤ mass P L (j - 1) := mass_nonneg hP _
    have hjp : 0 ≤ mass P L (j + 1) := mass_nonneg hP _
    have hA : 0 < mass P (fun ω => (L ω + 1) / 2) ((j + 1) / 2) :=
      mass_pos (X := fun ω => (L ω + 1) / 2) hP hpos
    have hB : 0 < mass P (fun ω => L ω / 2) (j / 2) := mass_pos (X := fun ω => L ω / 2) hP hpos
    have hpm := pair_masses P L j
    have hlog := congrArg log hpm
    rw [log_mul (by positivity) (by positivity), log_mul hA.ne' hB.ne'] at hlog
    rw [log_div (by positivity) two_ne_zero, log_div (by positivity) two_ne_zero]
    simp only [j] at hlog ⊢
    linear_combination (-(P ω) / 2) * hlog
  · rw [← hzero]; simp

lemma lab_addBit {U : Ω → ℝ} {v : ℝ} (hv : 0 < v) (b : ℝ) (q : Ω × Bool) :
    ⌊(addBit U v q + b) / v⌋ = lab U v b q.1 + (if q.2 then 1 else 0) := by
  unfold addBit lab
  by_cases h : q.2
  · simp only [h, ite_true, mul_one]
    rw [show (U q.1 + v + b) / v = (U q.1 + b) / v + 1 by field_simp; ring, Int.floor_add_one]
  · simp [h]

lemma lab_half_up {U : Ω → ℝ} {v : ℝ} (hv : 0 < v) (b : ℝ) (ω : Ω) :
    (lab U v b ω + 1) / 2 = lab U (2 * v) (b + v) ω := by
  unfold lab
  rw [← Int.floor_add_one]
  have h := Int.floor_div_natCast ((U ω + b) / v + 1) 2
  push_cast at h
  rw [← h]; congr 1; field_simp; ring

lemma lab_half_down {U : Ω → ℝ} {v : ℝ} (hv : 0 < v) (b : ℝ) (ω : Ω) :
    lab U v b ω / 2 = lab U (2 * v) b ω := by
  unfold lab
  have h := Int.floor_div_natCast ((U ω + b) / v) 2
  push_cast at h
  rw [← h]; congr 1; field_simp

variable {P : Ω → ℝ} {U : Ω → ℝ}

theorem gridEnt_addBit (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {v : ℝ} (hv : 0 < v) (b : ℝ) :
    gridEnt (prodW P half) (addBit U v) v b =
      log 2 + (gridEnt P U (2 * v) (b + v) + gridEnt P U (2 * v) b) / 2 := by
  unfold gridEnt
  have e : (fun q => ⌊(addBit U v q + b) / v⌋) =
      fun q => lab U v b q.1 + (if q.2 then 1 else 0) := funext (lab_addBit hv b)
  rw [e, ent_add_bit hP h1,
    show (fun ω => (lab U v b ω + 1) / 2) = fun ω => ⌊(U ω + (b + v)) / (2 * v)⌋ from
      funext (lab_half_up hv b),
    show (fun ω => lab U v b ω / 2) = fun ω => ⌊(U ω + b) / (2 * v)⌋ from
      funext (lab_half_down hv b)]

theorem avgEnt_addBit (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {v : ℝ} (hv : 0 < v) :
    avgEnt (prodW P half) (addBit U v) v = log 2 + avgEnt P U (2 * v) := by
  have hint := fun c d => intervalIntegrable_gridEnt (U := U) hP h1 (2 * v) c d
  have hsh : IntervalIntegrable (fun b => gridEnt P U (2 * v) (b + v)) volume 0 v := by
    have := (hint v (v + v)).comp_add_right v
    rwa [sub_self, add_sub_cancel_right] at this
  have k1 : ∫ b in (0:ℝ)..v, gridEnt (prodW P half) (addBit U v) v b =
      ∫ b in (0:ℝ)..v, (log 2 + (gridEnt P U (2 * v) (b + v) + gridEnt P U (2 * v) b) / 2) :=
    intervalIntegral.integral_congr (fun b _ => gridEnt_addBit hP h1 hv b)
  have k2 : ∫ b in (0:ℝ)..v, (log 2 + (gridEnt P U (2 * v) (b + v) + gridEnt P U (2 * v) b) / 2) =
      v * log 2 + ((∫ b in (0:ℝ)..v, gridEnt P U (2 * v) (b + v)) +
        ∫ b in (0:ℝ)..v, gridEnt P U (2 * v) b) / 2 := by
    rw [integral_add intervalIntegrable_const ((hsh.add (hint 0 v)).div_const 2),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_add hsh (hint 0 v)]
    simp
  have k3 : ∫ b in (0:ℝ)..v, gridEnt P U (2 * v) (b + v) =
      ∫ b in v..(2 * v), gridEnt P U (2 * v) b := by
    rw [intervalIntegral.integral_comp_add_right (gridEnt P U (2 * v)) v, zero_add,
      show v + v = 2 * v by ring]
  have k4 : (∫ b in v..(2 * v), gridEnt P U (2 * v) b) + ∫ b in (0:ℝ)..v, gridEnt P U (2 * v) b =
      ∫ b in (0:ℝ)..(2 * v), gridEnt P U (2 * v) b := by
    rw [add_comm, integral_add_adjacent_intervals (hint 0 v) (hint v (2 * v))]
  rw [avgEnt, k1, k2, k3, k4, avgEnt]
  field_simp

end
end Okamoto.Info
