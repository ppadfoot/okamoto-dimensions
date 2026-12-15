import Okamoto.MeasG3
/-!
# Theorem 13: upper bound for the mass of squares

For `j = ⌊bn⌋` with `b < 1`, the square of radius `e^{-nX}` at a sampled point lies,
horizontally, inside the prefix interval of the first `j` blocks unless the following
`n - j - 1` blocks are all the zero block or all the block of twos. Under `P(0), P(2) < 1`
this event is summable. Then the mass of the square is at most the probability of the
`j`-prefix times a ball mass of `ν`, which the lower tail bound controls.
-/
namespace Okamoto
noncomputable section
open Real Filter Topology MeasureTheory Set Metric Info Info.AffSys
open scoped ENNReal

variable {a : ℝ} {N : ℕ}

/-! ### Digits -/

lemma one_le_idx {w : Block} (h : ∃ d ∈ w, d ≠ 0) : 1 ≤ idx w := by
  induction w with
  | nil => obtain ⟨d, hd, _⟩ := h; simp at hd
  | cons i w ih =>
    rw [idx]
    by_cases hi : i = 0
    · obtain ⟨d, hd, hd0⟩ := h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact absurd hi hd0
      · have := ih ⟨d, hd, hd0⟩; omega
    · have h1 : 1 ≤ i.val := by
        rcases Nat.eq_zero_or_pos i.val with h0 | h0
        · exact absurd (Fin.ext h0) hi
        · exact h0
      have h2 : 1 ≤ 3 ^ w.length := Nat.one_le_pow _ _ (by norm_num)
      nlinarith

lemma idx_add_two_le {w : Block} (h : ∃ d ∈ w, d ≠ 2) : idx w + 2 ≤ 3 ^ w.length := by
  induction w with
  | nil => obtain ⟨d, hd, _⟩ := h; simp at hd
  | cons i w ih =>
    rw [idx, List.length_cons, pow_succ]
    have hlt := idx_lt w
    have hX : 1 ≤ 3 ^ w.length := Nat.one_le_pow _ _ (by norm_num)
    by_cases hi : i = 2
    · obtain ⟨d, hd, hd2⟩ := h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact absurd hi hd2
      · have := ih ⟨d, hd, hd2⟩
        subst hi
        have : ((2 : Digit) : ℕ) = 2 := rfl
        rw [this]
        linarith
    · have hi1 : i.val ≤ 1 := by
        have : i.val ≠ 2 := fun h => hi (Fin.ext h)
        omega
      have := Nat.mul_le_mul_right (3 ^ w.length) hi1
      linarith

variable {P : (Fin N → Digit) → ℝ}

lemma mem_bflat {L : List (BAlph P)} {b : BAlph P} (hb : b ∈ L) (t : Fin N) : b.1 t ∈ bflat L := by
  unfold bflat
  rw [List.mem_flatten]
  exact ⟨List.ofFn b.1, List.mem_map.mpr ⟨b, hb, rfl⟩, List.mem_ofFn.mpr ⟨t, rfl⟩⟩

/-- The run of `M` blocks equal to `c` starting at block `j`. -/
def run (c : Fin N → Digit) (j M : ℕ) : Set (ℕ → BAlph P) := {ω | ∀ t < M, (ω (j + t)).1 = c}

lemma exists_digit_of_not_run {ω : ℕ → BAlph P} {c : Fin N → Digit} {j M : ℕ}
    (h : ω ∉ run c j M) : ∃ t : Fin N, ∃ d ∈ bflat (pre (sh j ω) M), d ≠ c t := by
  simp only [run, mem_setOf_eq, not_forall] at h
  obtain ⟨s, hs, hne⟩ := h
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
  refine ⟨t, _, mem_bflat ?_ t, ht⟩
  unfold pre
  exact List.mem_ofFn.mpr ⟨⟨s, hs⟩, rfl⟩

lemma mesh_add' (m n : ℕ) : mesh (m + n) = mesh m * mesh n := by
  unfold mesh; rw [pow_add]; field_simp

lemma mesh_lt_mesh {m n : ℕ} (h : m < n) : mesh n < mesh m := by
  unfold mesh
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) h)

variable (ha12 : 1/2 < a) (ha1 : a < 1) (hN : 1 ≤ N)
  (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)

/-- The horizontal output splits into the prefix index and the tail output. -/
lemma horSys_Tout_split [Nonempty (BAlph P)] (ω : ℕ → BAlph P) (j : ℕ) :
    (horSys hN P hP h1).Tout ω =
      (idx (bflat (pre ω j)) + (horSys hN P hP h1).Tout (sh j ω)) * mesh (j * N) := by
  rw [(horSys hN P hP h1).Tout_eq ω j, horSys_map, H_eq, length_bflat, length_pre]

/-- Outside the two runs, the tail output stays away from the ends of `[0,1]`. -/
lemma tail_interior [Nonempty (BAlph P)] (ω : ℕ → BAlph P) (j M r : ℕ) (hM : M < r)
    (h0 : ω ∉ run 0 j M) (h2 : ω ∉ run (fun _ => 2) j M) :
    mesh (r * N) < (horSys hN P hP h1).Tout (sh j ω) ∧
      (horSys hN P hP h1).Tout (sh j ω) < 1 - mesh (r * N) := by
  set Hs := horSys hN P hP h1
  have hs := horSys_Tout_split hN hP h1 (sh j ω) M
  set w := bflat (pre (sh j ω) M)
  have hy := Hs.Tout_mem (sh M (sh j ω))
  have hlen : w.length = M * N := by rw [length_bflat, length_pre]
  have hlt : mesh (r * N) < mesh (M * N) := mesh_lt_mesh (Nat.mul_lt_mul_of_pos_right hM (by omega))
  have hm := mesh_pos (M * N)
  obtain ⟨t0, d0, hd0, hne0⟩ := exists_digit_of_not_run h0
  obtain ⟨t2, d2, hd2, hne2⟩ := exists_digit_of_not_run h2
  have hi1 : (1:ℝ) ≤ idx w := by exact_mod_cast one_le_idx ⟨d0, hd0, hne0⟩
  have hi2 : (idx w : ℝ) + 2 ≤ 3 ^ (M * N) := by
    have := idx_add_two_le ⟨d2, hd2, hne2⟩
    rw [hlen] at this; exact_mod_cast this
  have hme : mesh (M * N) * 3 ^ (M * N) = 1 := by unfold mesh; field_simp
  rw [hs]
  constructor
  · calc mesh (r * N) < mesh (M * N) := hlt
      _ ≤ (idx w + Hs.Tout (sh M (sh j ω))) * mesh (M * N) := by nlinarith [hy.1]
  · calc (idx w + Hs.Tout (sh M (sh j ω))) * mesh (M * N) ≤ (3 ^ (M * N) - 1) * mesh (M * N) := by
          nlinarith [hy.2]
      _ = 1 - mesh (M * N) := by linarith
      _ < 1 - mesh (r * N) := by linarith

/-- A point horizontally close to an interior point has the same prefix. -/
lemma pre_eq_of_close [Nonempty (BAlph P)] {ω ω' : ℕ → BAlph P} {j n : ℕ} (hjn : j ≤ n)
    (hin : mesh ((n - j) * N) < (horSys hN P hP h1).Tout (sh j ω) ∧
      (horSys hN P hP h1).Tout (sh j ω) < 1 - mesh ((n - j) * N))
    (hd : |(horSys hN P hP h1).Tout ω' - (horSys hN P hP h1).Tout ω| ≤ mesh (n * N)) :
    pre ω' j = pre ω j := by
  set Hs := horSys hN P hP h1
  rw [horSys_Tout_split hN hP h1 ω' j, horSys_Tout_split hN hP h1 ω j] at hd
  have hy' := Hs.Tout_mem (sh j ω')
  set I := idx (bflat (pre ω j))
  set I' := idx (bflat (pre ω' j))
  set x := Hs.Tout (sh j ω)
  set x' := Hs.Tout (sh j ω')
  set e := mesh ((n - j) * N)
  have hm := mesh_pos (j * N)
  have hsplit : mesh (n * N) = e * mesh (j * N) := by
    rw [← mesh_add', ← add_mul, Nat.sub_add_cancel hjn]
  rw [hsplit, ← sub_mul, abs_mul, abs_of_pos hm] at hd
  have hd' : |((I':ℝ) + x') - (I + x)| ≤ e := le_of_mul_le_mul_right hd hm
  rw [abs_le] at hd'
  have hge : I ≤ I' := by
    by_contra hlt
    push_neg at hlt
    have : (I':ℝ) + 1 ≤ I := by exact_mod_cast hlt
    linarith [hy'.2, hin.1]
  have hle : I' ≤ I := by
    by_contra hlt
    push_neg at hlt
    have : (I:ℝ) + 1 ≤ I' := by exact_mod_cast hlt
    linarith [hy'.1, hin.2]
  have hidx : I' = I := le_antisymm hle hge
  have hw : bflat (pre ω' j) = bflat (pre ω j) :=
    idx_inj (by rw [length_bflat, length_bflat, length_pre, length_pre]) hidx
  have := bflat_injective (m := j) (P := P) hw
  unfold pre
  rw [this]

/-- **Containment**: outside the two runs, the square lies in the `j`-prefix event. -/
lemma square_sub_cyl [Nonempty (BAlph P)] (ω : ℕ → BAlph P) {n j M : ℕ} (hjM : j + M < n)
    (h0 : ω ∉ run 0 j M) (h2 : ω ∉ run (fun _ => 2) j M) :
    gpt (a := a) ⁻¹' closedBall (gpt (a := a) ω) (exp (-(n * X N))) ⊆
      {ω' | (∀ k : Fin j, ω' k = ω k) ∧ sh j ω' ∈ (blockSys ha12 ha1 hN P hP h1).Tout ⁻¹'
        closedBall ((blockSys ha12 ha1 hN P hP h1).Tout (sh j ω))
          (exp (-(n * X N)) / |(blockSys ha12 ha1 hN P hP h1).slp (pre ω j)|)} := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  set Hs := horSys hN P hP h1
  intro ω' hω'
  rw [mem_preimage, gpt_eq ha12 ha1 hN hP h1, mem_closedBall, Prod.dist_eq, max_le_iff] at hω'
  obtain ⟨hx, hy⟩ := hω'
  simp only at hx hy
  rw [Real.dist_eq, ← mesh_exp] at hx
  have hin := tail_interior hN hP h1 ω j M (n - j) (by omega) h0 h2
  have hpre := pre_eq_of_close hN hP h1 (by omega) hin hx
  have hfun : (fun k : Fin j => ω' k) = fun k : Fin j => ω k := List.ofFn_injective hpre
  refine ⟨fun k => congrFun hfun k, ?_⟩
  rw [Real.dist_eq, Bs.Tout_eq ω' j, Bs.Tout_eq ω j, hpre, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul] at hy
  have hs : 0 < |Bs.slp (pre ω j)| := abs_pos.mpr (Bs.slp_ne _)
  rw [mem_preimage, mem_closedBall, Real.dist_eq, le_div_iff₀ hs, mul_comm]
  exact hy

/-- Probability of a run. -/
lemma seqM_run_le [Nonempty (BAlph P)] (c : Fin N → Digit) (j M : ℕ) :
    (blockSys ha12 ha1 hN P hP h1).seqM (run c j M) ≤ ENNReal.ofReal (P c) ^ M := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  by_cases hc : 0 < P c
  · set z : BAlph P := ⟨c, mem_bsupp.mpr hc⟩
    have hset : run c j M = sh j ⁻¹' {ω | (∀ k : Fin M, ω k = (fun _ => z) k) ∧ sh M ω ∈ univ} := by
      ext ω
      simp only [run, mem_setOf_eq, mem_preimage, mem_univ, and_true, sh]
      constructor
      · intro h k; exact Subtype.ext (h k k.2)
      · intro h t ht; have := h ⟨t, ht⟩; rw [this]
    have hmeas : MeasurableSet {ω : ℕ → BAlph P | (∀ k : Fin M, ω k = (fun _ => z) k) ∧ sh M ω ∈ univ} := by
      simp only [mem_univ, and_true]; exact measurableSet_cyl M _
    rw [hset, Bs.seqM_sh_preimage j hmeas, Bs.cyl_prod M _ MeasurableSet.univ, measure_univ, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  · have hc0 : P c = 0 := le_antisymm (not_lt.mp hc) (hP c)
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; rw [pow_zero]; exact prob_le_one
    · have : run c j M = (∅ : Set (ℕ → BAlph P)) := by
        ext ω
        simp only [run, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
        refine ⟨0, hM, fun h => ?_⟩
        have := pos_BAlph (ω (j + 0))
        rw [h, hc0] at this; exact lt_irrefl _ this
      rw [this, measure_empty]; exact zero_le

/-- Runs of length growing linearly are summable. -/
lemma tsum_run_ne_top [Nonempty (BAlph P)] (c : Fin N → Digit) (hq : P c < 1) {k : ℝ} (hk : 0 < k)
    (j M : ℕ → ℕ) (hM : ∀ n : ℕ, (n:ℝ) / k - 1 ≤ M n) :
    ∑' n, (blockSys ha12 ha1 hN P hP h1).seqM (run c (j n) (M n)) ≠ ⊤ := by
  set q' := max (P c) (1/2)
  have hq'0 : 0 < q' := lt_max_of_lt_right (by norm_num)
  have hq'1 : q' < 1 := max_lt hq (by norm_num)
  have hlog : log q' < 0 := log_neg hq'0 hq'1
  have hε : 0 < -log q' / k := div_pos (by linarith) hk
  refine ne_top_of_le_ne_top (summable_exp_neg hε (1 / q')) (ENNReal.tsum_le_tsum fun n => ?_)
  refine (seqM_run_le ha12 ha1 hN hP h1 c (j n) (M n)).trans ?_
  rw [← ENNReal.ofReal_pow (hP c)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc P c ^ M n ≤ q' ^ M n := pow_le_pow_left₀ (hP c) (le_max_left _ _) _
    _ = exp (M n * log q') := by rw [← exp_log (pow_pos hq'0 _), log_pow]
    _ ≤ exp (((n:ℝ) / k - 1) * log q') := exp_le_exp.mpr (by nlinarith [hM n])
    _ = 1 / q' * exp (-(n * (-log q' / k))) := by
        rw [one_div, ← exp_log hq'0, ← exp_neg, exp_log hq'0, ← exp_add]
        congr 1; field_simp; ring

/-- Nonnegativity of the block entropy. -/
lemma Hp_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι) : 0 ≤ S.Hp := by
  unfold AffSys.Hp
  refine Finset.sum_nonneg fun i _ => negMulLog_nonneg (S.p_nonneg i) ?_
  have := Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ i)
  rw [S.p_sum] at this; exact this

/-- **Upper bound for the mass of squares** (lower bound on the local exponent), when neither
the zero block nor the block of twos is certain. -/
theorem gmeas_ball_upper [Nonempty (BAlph P)] (hq0 : P 0 < 1) (hq2 : P (fun _ => 2) < 1) :
    ∀ᵐ ω ∂(blockSys ha12 ha1 hN P hP h1).seqM, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      gmeas ha12 ha1 hN hP h1 (closedBall (gpt (a := a) ω) (exp (-(n * X N)))) ≤
      ENNReal.ofReal (exp (-(n * ((blockSys ha12 ha1 hN P hP h1).Hp +
        max 0 (X N - (blockSys ha12 ha1 hN P hP h1).chi) * (blockSys ha12 ha1 hN P hP h1).Istar /
          (blockSys ha12 ha1 hN P hP h1).chi -
        ((blockSys ha12 ha1 hN P hP h1).Hp +
          (blockSys ha12 ha1 hN P hP h1).Istar / (blockSys ha12 ha1 hN P hP h1).chi + 2) /
          (m + 1))))) := by
  set Bs := blockSys ha12 ha1 hN P hP h1
  have hχ := Bs.chi_pos
  have hI0 := Bs.Istar_nonneg
  have hH0 := Hp_nonneg' Bs
  refine ae_all_iff.mpr fun m => ?_
  set ε : ℝ := 1 / (m + 1)
  have hε : 0 < ε := by positivity
  set k : ℝ := m + 2
  have hk : 0 < k := by positivity
  set b : ℝ := 1 - 1 / k
  have hb0 : 0 ≤ b := by
    simp only [b]; rw [sub_nonneg, div_le_one hk]; simp only [k]; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  have hb1 : b < 1 := by simp only [b]; linarith [one_div_pos.mpr hk]
  set jf : ℕ → ℕ := fun n => ⌊b * n⌋₊
  set Mf : ℕ → ℕ := fun n => n - jf n - 1
  have hj : ∀ n : ℕ, 0 < n → (jf n : ℝ) ≤ b * n := fun n _ => Nat.floor_le (by positivity)
  have hjK : Tendsto (fun n : ℕ => (jf n : ℝ) / n) atTop (𝓝 b) := tendsto_floor_div hb0
  have hjlt : ∀ n : ℕ, 1 ≤ n → jf n < n := by
    intro n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have : (jf n : ℝ) < n := lt_of_le_of_lt (hj n hn) (by nlinarith)
    exact_mod_cast this
  have hM : ∀ n : ℕ, (n:ℝ) / k - 1 ≤ Mf n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp only [Nat.cast_zero, zero_div, zero_sub]; linarith [(Mf 0).cast_nonneg (α := ℝ)]
    · have h1' := hjlt n hpos
      have : (Mf n : ℝ) = n - jf n - 1 := by
        simp only [Mf]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [this]
      have := hj n hpos
      have e : b * n = n - n / k := by simp only [b]; ring
      linarith
  have hbad0 := ae_eventually_notMem (tsum_run_ne_top ha12 ha1 hN hP h1 0 hq0 hk jf Mf hM)
  have hbad2 := ae_eventually_notMem (tsum_run_ne_top ha12 ha1 hN hP h1 (fun _ => 2) hq2 hk jf Mf hM)
  have hA := slln_neglog_move ha12 ha1 hN hP h1 hjK
  have hj0 : ∀ n : ℕ, 0 < n → (((fun _ : ℕ => (0:ℕ)) n : ℕ) : ℝ) ≤ 0 * n := fun n _ => by simp
  have hD := slln_slp ha12 ha1 hN hP h1 hj0 hjK
  set u : ℝ := X N - b * Bs.chi - ε
  have hV : ∀ᵐ ω ∂Bs.seqM, ∀ᶠ n : ℕ in atTop,
      Bs.nu (closedBall (Bs.Tout (sh (jf n) ω)) (exp (-(n * u)))) ≤
        ENNReal.ofReal (exp (-(n * (max 0 u * Bs.Istar / Bs.chi - ε)))) := by
    by_cases hu : 0 < u
    · rw [max_eq_right hu.le]
      exact Bs.tail_lower hu hj hε
    · refine Eventually.of_forall fun ω => Eventually.of_forall fun n => ?_
      rw [max_eq_left (not_lt.mp hu)]
      refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (one_le_exp ?_)
      simp only [zero_mul, zero_div, zero_sub, mul_neg, neg_neg]; positivity
  filter_upwards [hbad0, hbad2, hA, hD, hV] with ω h0 h2 hωA hωD hωV
  have evA := hωA.eventually (lt_mem_nhds (show b * Bs.Hp - ε < b * Bs.Hp by linarith))
  have evD := hωD.eventually (gt_mem_nhds (show b * Bs.chi < b * Bs.chi + ε by linarith))
  filter_upwards [h0, h2, evA, evD, hωV, eventually_ge_atTop 1] with n hn0 hn2 hnA hnD hnV hn1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  simp only [sh_zero] at hnD
  have hjn := hjlt n hn1
  set j := jf n
  set E := ∑ k ∈ Finset.range j, -log (Bs.p (ω k))
  set S := log (1 / |Bs.slp (pre ω j)|)
  rw [lt_div_iff₀ hn'] at hnA
  rw [div_lt_iff₀ hn'] at hnD
  have hs : 0 < |Bs.slp (pre ω j)| := abs_pos.mpr (Bs.slp_ne _)
  set ρ := exp (-(n * X N)) / |Bs.slp (pre ω j)|
  have hρ : ρ ≤ exp (-(n * u)) := by
    have e : ρ = exp (-(n * X N) + S) := by
      simp only [ρ, S]; rw [exp_add, exp_log (by positivity), div_eq_mul_one_div]
    rw [e]; refine exp_le_exp.mpr ?_
    simp only [u]; nlinarith
  have hsub := square_sub_cyl ha12 ha1 hN hP h1 ω (n := n) (j := j) (M := Mf n)
    (by simp only [Mf, j]; omega) hn0 hn2
  have hcyl := Bs.cyl_prod j (fun k => ω k)
    (A := Bs.Tout ⁻¹' closedBall (Bs.Tout (sh j ω)) ρ) (Bs.measurable_Tout measurableSet_closedBall)
  rw [gmeas_apply ha12 ha1 hN hP h1 measurableSet_closedBall]
  refine (measure_mono hsub).trans ?_
  rw [hcyl, ← Bs.nu_apply measurableSet_closedBall]
  have hprod : (∏ k : Fin j, ENNReal.ofReal (Bs.p (ω k))) = ENNReal.ofReal (exp (-E)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => Bs.p_nonneg _), prod_p_pre ha12 ha1 hN hP h1]
  rw [hprod]
  calc ENNReal.ofReal (exp (-E)) * Bs.nu (closedBall (Bs.Tout (sh j ω)) ρ)
      ≤ ENNReal.ofReal (exp (-E)) * ENNReal.ofReal (exp (-(n * (max 0 u * Bs.Istar / Bs.chi - ε)))) := by
        gcongr
        exact (measure_mono (closedBall_subset_closedBall hρ)).trans hnV
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
        -- comparison of exponents
        have hkε : 1 / k ≤ ε := by
          simp only [k, ε]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hHb : Bs.Hp - b * Bs.Hp ≤ Bs.Hp * ε := by
          have : Bs.Hp - b * Bs.Hp = Bs.Hp * (1 / k) := by simp only [b]; ring
          rw [this]; exact mul_le_mul_of_nonneg_left hkε hH0
        have hmax : max 0 (X N - Bs.chi) - ε ≤ max 0 u := by
          have hu' : X N - Bs.chi - ε ≤ u := by
            simp only [u]; nlinarith
          rcases le_total 0 (X N - Bs.chi) with hh | hh
          · rw [max_eq_right hh]; exact hu'.trans (le_max_right _ _)
          · rw [max_eq_left hh]; linarith [le_max_left 0 u]
        have hIc : 0 ≤ Bs.Istar / Bs.chi := div_nonneg hI0 hχ.le
        have hmI : (max 0 (X N - Bs.chi) - ε) * (Bs.Istar / Bs.chi) ≤ max 0 u * (Bs.Istar / Bs.chi) :=
          mul_le_mul_of_nonneg_right hmax hIc
        have e1 : max 0 u * Bs.Istar / Bs.chi = max 0 u * (Bs.Istar / Bs.chi) := by ring
        have e2 : max 0 (X N - Bs.chi) * Bs.Istar / Bs.chi =
            max 0 (X N - Bs.chi) * (Bs.Istar / Bs.chi) := by ring
        have e3 : (Bs.Hp + Bs.Istar / Bs.chi + 2) / (m + 1) = (Bs.Hp + Bs.Istar / Bs.chi + 2) * ε := by
          simp only [ε]; ring
        rw [e1, e2, e3]
        have key : b * Bs.Hp - ε + (max 0 u * (Bs.Istar / Bs.chi) - ε) ≥
            Bs.Hp + max 0 (X N - Bs.chi) * (Bs.Istar / Bs.chi) - (Bs.Hp + Bs.Istar / Bs.chi + 2) * ε := by
          nlinarith
        nlinarith

end
end Okamoto
