import Okamoto.Low2
/-!
# Theorem 10, lower certificate: information through a fixed partition

If the coded output has no atoms, the first-letter information `I_*` is at least `H(p) - E`,
where `E` is the conditional entropy of the first letter given the cell of the output in any
finite partition whose cells change only at finitely many breakpoints.  At a small mesh the
grid label is coarsened to the cell of the left end of its grid interval, which loses
information, and the joint masses of this cell at large depth are uniformly close to the limit
masses.
-/
namespace Okamoto.Info
noncomputable section
open Real Filter Topology MeasureTheory Set Metric
open scoped ENNReal

/-- A label whose value changes only across a finite set of breakpoints. -/
def Breaks {κ : Type*} (cell : ℝ → κ) (Br : Finset ℝ) : Prop :=
  ∀ y z, cell y ≠ cell z → ∃ e ∈ Br, |z - e| ≤ |y - z|

lemma floor_grid {s : ℝ} (hs : 0 < s) (b y : ℝ) :
    |((⌊(y + b) / s⌋ : ℤ) : ℝ) * s - b - y| ≤ s := by
  have h1 := Int.floor_le ((y + b) / s)
  have h2 := Int.lt_floor_add_one ((y + b) / s)
  rw [le_div_iff₀ hs] at h1
  rw [div_lt_iff₀ hs, add_mul, one_mul] at h2
  rw [abs_le]; constructor <;> linarith

namespace AffSys
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : AffSys ι)
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Limit joint masses of the first letter and the cell of the output. -/
def tlim {κ : Type*} (cell : ℝ → κ) (i : ι) (n : κ) : ℝ :=
  S.p i * S.nu.real {x | cell (S.u i + S.l i * x) = n}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma p_le_one (i : ι) : S.p i ≤ 1 := by
  rw [← S.p_sum]
  exact Finset.single_le_sum (fun j _ => S.p_nonneg j) (Finset.mem_univ i)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma ent_first (m : ℕ) :
    ent (prodW S.p (iidP S.p m)) (fun q : ι × (Fin m → ι) => q.1) = S.Hp := by
  have e := ent_prodW_fst (P₁ := S.p) (iidP_sum S.p_sum m) (id : ι → ι)
  simp only [id] at e
  rw [e, ent_id_eq]
  rfl

/-- **Information through a partition.** -/
theorem Istar_ge_cells {κ : Type*} [Fintype κ] [DecidableEq κ] (hna : ∀ x, S.nu {x} = 0)
    (cell : ℝ → κ) (hcm : ∀ n, MeasurableSet {y | cell y = n}) (Br : Finset ℝ)
    (hBr : Breaks cell Br) : S.Hp - Φc (S.tlim cell) ≤ S.Istar := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (continuous_Φc.continuousAt (x := S.tlim cell)) ε hε
  have hN : (0:ℝ) < 2 * (Br.card + 1) := by positivity
  obtain ⟨R0, hR0, hsmall⟩ := S.nu_affine_small hna (ε := δ / (2 * (Br.card + 1)))
    (div_pos hδ hN)
  have hs : 0 < R0 / 2 := half_pos hR0
  have hev : ∀ᶠ m : ℕ in atTop, S.rmax ^ m ≤ R0 / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one S.rmax_nonneg S.rmax_lt_one).eventually
      (ge_mem_nhds hs)
  have hJ : ∀ᶠ m : ℕ in atTop, S.Hp - Φc (S.tlim cell) - ε ≤ S.J1 m (R0 / 2) := by
    filter_upwards [hev] with m hm
    set s := R0 / 2 with hsdef
    unfold J1 Jinfo
    refine le_intervalAvg hs (intervalIntegrable_minfo_lab (S.prodW_cons_nonneg m)
      (S.prodW_cons_sum m) s 0 s) fun b => ?_
    have h1 := minfo_comp_le (X := fun q : ι × (Fin m → ι) => q.1)
      (Y := lab (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b) (S.prodW_cons_nonneg m)
      (S.prodW_cons_sum m) fun k : ℤ => cell (k * s - b)
    refine le_trans ?_ h1
    rw [minfo_eq_Φc, S.ent_first m]
    have hclose : ∀ i n, |mass (prodW S.p (iidP S.p m)) (pr (fun q : ι × (Fin m → ι) => q.1)
        ((fun k : ℤ => cell (k * s - b)) ∘ lab (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b))
        (i, n) - S.tlim cell i n| < δ := by
      intro i n
      have hmc := S.mass_close m (fun _ y => cell (((⌊(y + b) / s⌋ : ℤ) : ℝ) * s - b))
        (fun _ z => cell z) (fun _ n => hcm n) Br (s + S.rmax ^ m) (fun i y z _ hyz hne => by
          obtain ⟨e, he, hle⟩ := hBr _ _ hne
          refine ⟨e, he, hle.trans ?_⟩
          calc |((⌊(y + b) / s⌋ : ℤ) : ℝ) * s - b - z|
              ≤ |((⌊(y + b) / s⌋ : ℤ) : ℝ) * s - b - y| + |y - z| := abs_sub_le _ _ _
            _ ≤ s + S.rmax ^ m := add_le_add (floor_grid hs b y) hyz) i n
      refine lt_of_le_of_lt hmc ?_
      have hR : s + S.rmax ^ m ≤ R0 := by linarith
      have hsum : ∑ e ∈ Br, S.nu.real {x | |S.u i + S.l i * x - e| ≤ s + S.rmax ^ m} ≤
          Br.card * (δ / (2 * (Br.card + 1))) := by
        have := Finset.sum_le_card_nsmul Br _ _ fun e _ => hsmall _ hR i e
        simpa [nsmul_eq_mul] using this
      have hsum0 : 0 ≤ ∑ e ∈ Br, S.nu.real {x | |S.u i + S.l i * x - e| ≤ s + S.rmax ^ m} :=
        Finset.sum_nonneg fun e _ => measureReal_nonneg
      calc S.p i * ∑ e ∈ Br, S.nu.real {x | |S.u i + S.l i * x - e| ≤ s + S.rmax ^ m}
          ≤ 1 * (Br.card * (δ / (2 * (Br.card + 1)))) :=
            mul_le_mul (S.p_le_one i) hsum hsum0 zero_le_one
        _ < δ := by
          rw [one_mul, mul_div_assoc', div_lt_iff₀ hN]
          nlinarith
    have hd : dist (fun i n => mass (prodW S.p (iidP S.p m)) (pr (fun q : ι × (Fin m → ι) => q.1)
        ((fun k : ℤ => cell (k * s - b)) ∘ lab (fun q => S.u q.1 + S.l q.1 * S.Tvar m q.2) s b))
        (i, n)) (S.tlim cell) < δ := by
      rw [dist_pi_lt_iff hδ]; intro i
      rw [dist_pi_lt_iff hδ]; intro n
      rw [Real.dist_eq]; exact hclose i n
    have := hcont hd
    rw [Real.dist_eq] at this
    linarith [(abs_sub_lt_iff.mp this).1]
  have hf : S.Hp - Φc (S.tlim cell) - ε ≤ S.frate (R0 / 2) :=
    ge_of_tendsto (S.tendsto_J1 hs) hJ
  linarith [S.frate_le_Istar hs]

end AffSys
end
end Okamoto.Info
