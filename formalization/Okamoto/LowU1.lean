import Okamoto.Low3
/-!
# Corollary 15: an upper bound for the information

On `[0,1]` the grid label at mesh `s` and offset `b ∈ [0,s]` takes the values `0, …, K_s`, so it
can be clamped to a finite type without changing the information.  At large depth the joint
masses of the first letter and this label are uniformly close to the masses of the coded
output, and the conditional entropy is uniformly continuous on the cube of masses.  Hence a
lower bound `X` for the limit conditional entropies at every mesh and offset gives
`I_* ≤ H(p) - X`.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal

/-- The largest grid label meeting `[0,1]`. -/
def gK (s : ℝ) : ℕ := ⌊(1 + s) / s⌋₊

/-- The grid label at mesh `s` and offset `b`, clamped to `0, …, gK s`. -/
def clab (s b y : ℝ) : Fin (gK s + 1) :=
  ⟨min (⌊(y + b) / s⌋.toNat) (gK s), Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma measurable_clab (s b : ℝ) : Measurable (clab s b) := by
  have h : Measurable fun y : ℝ => ⌊(y + b) / s⌋ := Int.measurable_floor.comp (by fun_prop)
  exact (measurable_from_top (f := fun k : ℤ => (⟨min k.toNat (gK s),
    Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (gK s + 1)))).comp h

lemma floor_range {s b y : ℝ} (hs : 0 < s) (hb : b ∈ Icc 0 s) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ ⌊(y + b) / s⌋ ∧ ⌊(y + b) / s⌋ ≤ (gK s : ℤ) := by
  constructor
  · exact Int.floor_nonneg.mpr (div_nonneg (by linarith [hy.1, hb.1]) hs.le)
  · have h1 : (y + b) / s ≤ (1 + s) / s := div_le_div_of_nonneg_right (by linarith [hy.2, hb.2]) hs.le
    have h2 : ⌊(y + b) / s⌋ ≤ ⌊(1 + s) / s⌋ := Int.floor_mono h1
    have h3 : (0:ℝ) ≤ (1 + s) / s := by positivity
    rw [gK, Int.natCast_floor_eq_floor h3]
    exact h2

lemma clab_iff {s b y y' : ℝ} (hs : 0 < s) (hb : b ∈ Icc 0 s) (hy : y ∈ Icc (0:ℝ) 1)
    (hy' : y' ∈ Icc (0:ℝ) 1) : clab s b y = clab s b y' ↔ ⌊(y + b) / s⌋ = ⌊(y' + b) / s⌋ := by
  obtain ⟨a1, a2⟩ := floor_range hs hb hy
  obtain ⟨b1, b2⟩ := floor_range hs hb hy'
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [clab] at this
    rw [min_eq_left (by omega), min_eq_left (by omega)] at this
    omega
  · intro h; simp only [clab, h]

lemma intervalAvg_le' {f : ℝ → ℝ} {t K : ℝ} (ht : 0 < t) (hf : IntervalIntegrable f volume 0 t)
    (h : ∀ b ∈ Icc 0 t, f b ≤ K) : (∫ b in (0:ℝ)..t, f b) / t ≤ K := by
  rw [div_le_iff₀ ht]
  calc ∫ b in (0:ℝ)..t, f b ≤ ∫ b in (0:ℝ)..t, K :=
        intervalIntegral.integral_mono_on ht.le hf intervalIntegrable_const h
    _ = K * t := by rw [intervalIntegral.integral_const]; simp; ring

/-- Grid points between two points, one of them in `[0,1]`. -/
lemma grid_between {s b y z : ℝ} (hs : 0 < s) (hb : b ∈ Icc 0 s) (hz : z ∈ Icc (0:ℝ) 1)
    (hyz : |y - z| ≤ 1) (hne : ⌊(y + b) / s⌋ ≠ ⌊(z + b) / s⌋) :
    ∃ k ∈ Finset.Icc (-((⌈3 / s⌉₊ : ℤ) + 1)) ((⌈3 / s⌉₊ : ℤ) + 1), |z - (k * s - b)| ≤ |y - z| := by
  have hc : 3 / s ≤ (⌈3 / s⌉₊ : ℝ) := Nat.le_ceil _
  have hyz' := abs_le.mp hyz
  rcases lt_or_gt_of_ne hne with h | h
  · set k := ⌊(z + b) / s⌋
    have k1 : (k : ℝ) ≤ (z + b) / s := Int.floor_le _
    have k2 : (y + b) / s < k := by
      have := Int.lt_floor_add_one ((y + b) / s)
      have h' : ((⌊(y + b) / s⌋ + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast h
      push_cast at h'; linarith
    rw [le_div_iff₀ hs] at k1
    rw [div_lt_iff₀ hs] at k2
    have hk0 : (0:ℝ) ≤ k := by
      have : (0:ℤ) ≤ k := Int.floor_nonneg.mpr (div_nonneg (by linarith [hz.1, hb.1]) hs.le)
      exact_mod_cast this
    have hk1 : (k : ℝ) ≤ 3 / s + 1 := by
      have : (k : ℝ) * s ≤ 3 + s := by linarith [hz.2, hb.2]
      have e : (3 / s + 1) * s = 3 + s := by field_simp
      nlinarith
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have : (0:ℤ) ≤ k := by exact_mod_cast hk0
      omega
    · have : (k : ℝ) ≤ (⌈3 / s⌉₊ : ℝ) + 1 := by linarith
      have : k ≤ (⌈3 / s⌉₊ : ℤ) + 1 := by exact_mod_cast this
      omega
    · rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; linarith
  · set k := ⌊(y + b) / s⌋
    have k1 : (k : ℝ) ≤ (y + b) / s := Int.floor_le _
    have k2 : (z + b) / s < k := by
      have := Int.lt_floor_add_one ((z + b) / s)
      have h' : ((⌊(z + b) / s⌋ + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast h
      push_cast at h'; linarith
    rw [le_div_iff₀ hs] at k1
    rw [div_lt_iff₀ hs] at k2
    have hk0 : (0:ℝ) ≤ k := by
      have h0 : (0:ℝ) ≤ (z + b) / s := div_nonneg (by linarith [hz.1, hb.1]) hs.le
      have h1 : (0:ℤ) ≤ ⌊(z + b) / s⌋ := Int.floor_nonneg.mpr h0
      have : (0:ℤ) ≤ k := by omega
      exact_mod_cast this
    have hk1 : (k : ℝ) ≤ 3 / s + 1 := by
      have : (k : ℝ) * s ≤ 3 + s := by linarith [hz.2, hb.2]
      have e : (3 / s + 1) * s = 3 + s := by field_simp
      nlinarith
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have : (0:ℤ) ≤ k := by exact_mod_cast hk0
      omega
    · have : (k : ℝ) ≤ (⌈3 / s⌉₊ : ℝ) + 1 := by linarith
      have : k ≤ (⌈3 / s⌉₊ : ℤ) + 1 := by exact_mod_cast this
      omega
    · rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Limit joint masses of the first letter and the clamped grid label. -/
def glim (s b : ℝ) (i : ι) (n : Fin (gK s + 1)) : ℝ :=
  S.p i * S.nu.real {x | clab s b (S.u i + S.l i * x) = n}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma U_mem (m : ℕ) (q : ι × (Fin m → ι)) :
    S.u q.1 + S.l q.1 * S.Tvar m q.2 ∈ Icc (0:ℝ) 1 :=
  S.maps q.1 _ (S.trn_mem _)

/-- **An upper bound for the information.** -/
theorem Istar_le_grid (hna : ∀ x, S.nu {x} = 0) (X : ℝ)
    (hX : ∀ s > 0, ∀ b ∈ Icc 0 s, X ≤ Φc (S.glim s b)) : S.Istar ≤ S.Hp - X := by
  refine ciSup_le fun ⟨s, hs⟩ => ?_
  have hs : 0 < s := hs
  show S.frate s ≤ S.Hp - X
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K := gK s
  set C : Set (ι → Fin (K + 1) → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1
  have hC : IsCompact C := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous continuous_Φc.continuousOn) ε hε
  set M := ⌈3 / s⌉₊
  set Bn : Finset ℤ := Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1)
  have hN : (0:ℝ) < 2 * (Bn.card + 1) := by positivity
  obtain ⟨R0, hR0, hsmall⟩ := S.nu_affine_small hna (ε := δ / (2 * (Bn.card + 1))) (div_pos hδ hN)
  have hev : ∀ᶠ m : ℕ in atTop, S.rmax ^ m ≤ min R0 1 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one).eventually
      (ge_mem_nhds (lt_min hR0 one_pos))
  have hJ : ∀ᶠ m : ℕ in atTop, S.J1 m s ≤ S.Hp - X + ε := by
    filter_upwards [hev] with m hm
    have hmR : S.rmax ^ m ≤ R0 := hm.trans (min_le_left _ _)
    have hm1 : S.rmax ^ m ≤ 1 := hm.trans (min_le_right _ _)
    unfold J1 Jinfo
    refine intervalAvg_le' hs (intervalIntegrable_minfo_lab (S.prodW_cons_nonneg m)
      (S.prodW_cons_sum m) s 0 s) fun b hb => ?_
    set P := prodW S.p (iidP S.p m)
    set U : ι × (Fin m → ι) → ℝ := fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2
    have hcong : minfo P (fun q => q.1) (lab U s b) = minfo P (fun q => q.1)
        (fun q => clab s b (U q)) := by
      have hiff : ∀ q q', lab U s b q = lab U s b q' ↔ clab s b (U q) = clab s b (U q') :=
        fun q q' => (clab_iff hs hb (S.U_mem m q) (S.U_mem m q')).symm
      unfold minfo
      rw [ent_congr (X := lab U s b) (X' := fun q => clab s b (U q)) hiff,
        ent_congr (X := pr (fun q : ι × (Fin m → ι) => q.1) (lab U s b))
          (X' := pr (fun q : ι × (Fin m → ι) => q.1) (fun q => clab s b (U q))) (fun q q' => by
            simp only [pr, Prod.mk.injEq, hiff])]
    rw [hcong, minfo_eq_Φc, S.ent_first m]
    set Mm : ι → Fin (K + 1) → ℝ := fun i n =>
      mass P (pr (fun q : ι × (Fin m → ι) => q.1) fun q => clab s b (U q)) (i, n)
    have hMmC : Mm ∈ C := by
      simp only [C, mem_univ_pi, mem_Icc]
      intro i n
      exact ⟨mass_nonneg (S.prodW_cons_nonneg m) _,
        (mass_le_total (S.prodW_cons_nonneg m) _).trans (S.prodW_cons_sum m).le⟩
    have hglC : S.glim s b ∈ C := by
      simp only [C, mem_univ_pi, mem_Icc]
      intro i n
      exact ⟨mul_nonneg (S.p_nonneg i) measureReal_nonneg,
        mul_le_one₀ (S.p_le_one i) measureReal_nonneg measureReal_le_one⟩
    have hclose : ∀ i n, |Mm i n - S.glim s b i n| < δ := by
      intro i n
      have hmc := S.mass_close m (fun _ y => clab s b y) (fun _ y => clab s b y)
        (fun _ n => (measurable_clab s b) (measurableSet_singleton n))
        (Bn.image fun k : ℤ => (k : ℝ) * s - b) (S.rmax ^ m) (fun i y z hz hyz hne => by
          have hf : ⌊(y + b) / s⌋ ≠ ⌊(z + b) / s⌋ := fun h => hne (by simp only [clab, h])
          obtain ⟨k, hk, hle⟩ := grid_between hs hb hz (hyz.trans hm1) hf
          exact ⟨_, Finset.mem_image_of_mem _ hk, hle.trans hyz⟩) i n
      refine lt_of_le_of_lt hmc ?_
      have hsum : ∑ e ∈ Bn.image (fun k : ℤ => (k : ℝ) * s - b),
          S.nu.real {x | |S.u i + S.l i * x - e| ≤ S.rmax ^ m} ≤
          Bn.card * (δ / (2 * (Bn.card + 1))) := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun e _ => hsmall _ hmR i e).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le)
          (div_pos hδ hN).le
      have hsum0 : 0 ≤ ∑ e ∈ Bn.image (fun k : ℤ => (k : ℝ) * s - b),
          S.nu.real {x | |S.u i + S.l i * x - e| ≤ S.rmax ^ m} :=
        Finset.sum_nonneg fun e _ => measureReal_nonneg
      calc S.p i * ∑ e ∈ Bn.image (fun k : ℤ => (k : ℝ) * s - b),
            S.nu.real {x | |S.u i + S.l i * x - e| ≤ S.rmax ^ m}
          ≤ 1 * (Bn.card * (δ / (2 * (Bn.card + 1)))) :=
            mul_le_mul (S.p_le_one i) hsum hsum0 zero_le_one
        _ < δ := by
          rw [one_mul, mul_div_assoc', div_lt_iff₀ hN]
          nlinarith
    have hd : dist Mm (S.glim s b) < δ := by
      rw [dist_pi_lt_iff hδ]; intro i
      rw [dist_pi_lt_iff hδ]; intro n
      rw [Real.dist_eq]; exact hclose i n
    have h1 := hunif Mm hMmC (S.glim s b) hglC hd
    rw [Real.dist_eq] at h1
    have h2 := hX s hs b hb
    linarith [(abs_sub_lt_iff.mp h1).2]
  exact le_of_tendsto (S.tendsto_J1 hs) hJ

end AffSys
end
end Okamoto.Info
