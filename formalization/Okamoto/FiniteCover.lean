import Okamoto.Cover
namespace Okamoto
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

def Wrap (s r c : ℝ) (T : Set Plane) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set Plane) (l : ι → ℝ),
    (T ⊆ ⋃ i, U i) ∧ (∀ i, 0 ≤ l i ∧ l i ≤ r ∧ EMetric.diam (U i) ≤ ENNReal.ofReal (l i)) ∧
    ∑ i, (l i)^s ≤ c
namespace Wrap
variable {s r b c : ℝ} {S T : Set Plane}

lemma mono (h : Wrap s r c T) (hs : S ⊆ T) (hc : c ≤ b) : Wrap s r b S := by
  obtain ⟨ι,f,U,l,h1,h2,h3⟩ := h
  exact ⟨ι,f,U,l,hs.trans h1,h2,h3.trans hc⟩

lemma union (h : Wrap s r b S) (k : Wrap s r c T) : Wrap s r (b+c) (S ∪ T) := by
  obtain ⟨ι,f,U,l,h1,h2,h3⟩ := h
  obtain ⟨κ,g,V,m,k1,k2,k3⟩ := k
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim U V,Sum.elim l m,?_,?_,?_⟩
  · rintro x (hx|hx)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (h1 hx)
      exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (k1 hx)
      exact mem_iUnion.mpr ⟨Sum.inr i,hi⟩
  · rintro (i|i)
    · exact h2 i
    · exact k2 i
  · rw [Fintype.sum_sum_type]
    exact add_le_add h3 k3

lemma many {α : Type} (t : Finset α) (B : α → ℝ) (A : α → Set Plane)
    (h : ∀ i ∈ t, Wrap s r (B i) (A i)) :
    Wrap s r (∑ i ∈ t, B i) (⋃ i ∈ t, A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨Empty,inferInstance,fun _ => ∅,fun _ => 0,by simp,by simp,by simp⟩
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
    exact (h _ (Finset.mem_insert_self _ _)).union (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma uniformly {α : Type} (t : Finset α) (A : α → Set Plane)
    (h : ∀ i ∈ t, Wrap s r b (A i)) :
    Wrap s r ((t.card:ℝ)*b) (⋃ i ∈ t, A i) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using many t (fun _ => b) A h

lemma squares {α : Type} (t : Finset α) (p : α → Plane) (l : ℝ) (hl : 0≤l) (hr : l≤r)
    (hc : S ⊆ ⋃ i ∈ t, square (p i).1 (p i).2 l) :
    Wrap s r ((t.card:ℝ)*l^s) S := by
  refine ⟨↥t,inferInstance,fun i => square (p i.val).1 (p i.val).2 l,fun _ => l,?_,
    fun i => ⟨hl,hr,square_diam _ _ _⟩,by simp⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hz)
  obtain ⟨ht,hz'⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,ht⟩,hz'⟩

lemma dim_bound {R C : ℕ → ℝ} (hs : 0 ≤ s)
    (hr : Tendsto R atTop (𝓝 0)) (hc : Tendsto C atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Wrap s (R n) (C n) T) : dimH T ≤ ENNReal.ofReal s := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hw (n : ℕ) := hN (n+N) (Nat.le_add_left _ _)
  unfold Wrap at hw
  choose ι f U l hcov hd hcost using hw
  letI (n : ℕ) : Fintype (ι n) := f n
  have hr' : Tendsto (fun n => ENNReal.ofReal (R (n+N))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal (hr.comp (tendsto_add_atTop_nat N))
  have hd' (n : ℕ) (i : ι n) : EMetric.diam (U n i) ≤ ENNReal.ofReal (R (n+N)) :=
    (hd n i).2.2.trans (ENNReal.ofReal_le_ofReal (hd n i).2.1)
  have hc' : ∀ᶠ n in atTop, C (n+N) ≤ 1 :=
    (hc.comp (tendsto_add_atTop_nat N)).eventually (ge_mem_nhds zero_lt_one)
  have hm : μH[s] T ≤ 1 := by
    apply (Measure.hausdorffMeasure_le_liminf_sum s T _ hr' U (.of_forall hd') (.of_forall hcov)).trans
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hc'] with n hn
    calc
      _ ≤ ∑ i, ENNReal.ofReal (l n i ^ s) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← ENNReal.ofReal_rpow_of_nonneg (hd n i).1 hs]
        exact ENNReal.rpow_le_rpow (hd n i).2.2 hs
      _ ≤ 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hd n i).1 s)]
        simpa using ENNReal.ofReal_le_ofReal ((hcost n).trans hn)
  let d : ℝ≥0 := ⟨s,hs⟩
  have hn : μH[(d:ℝ)] T ≠ ∞ := (hm.trans_lt ENNReal.one_lt_top).ne
  rw [show ENNReal.ofReal s = ↑d by rw [show s = (d:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]]
  exact dimH_le_of_hausdorffMeasure_ne_top (d:=d) hn

end Wrap
end
end Okamoto
