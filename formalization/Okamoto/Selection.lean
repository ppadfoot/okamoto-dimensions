import Okamoto.Pressure

namespace Okamoto
noncomputable section
open Real Set
variable {a : ℝ} {n k : ℕ}

structure Family (a : ℝ) (n k : ℕ) (S : Finset Block) (L : ℕ) : Prop where
  sub : S ⊆ W n k
  pos : 0<L
  size : 0<S.card
  bound : ∀ j, (S.filter (fun w => row a n k w=j)).card ≤ 2*L

lemma select_rows (a : ℝ) (hk : k≤n) (ht : theta a n k < 1) :
    ∃ (S : Finset Block) (L : ℕ), Family a n k S L ∧
      pressure a n k ≤ (2*(n:ℝ)+1) * (S.card:ℝ) * (L:ℝ)^(theta a n k - 1) := by
  let c (j : ℕ) := Nat.log 2 (M a n k j)
  let A := Finset.range (2*n+1)
  let J (e : ℕ) := (rows a n k).filter (fun j => c j=e)
  let z (j : ℕ) := (M a n k j:ℝ)^theta a n k
  let P (e : ℕ) := ∑ j ∈ J e, z j
  have hc (j : ℕ) (hj : j ∈ rows a n k) : c j ∈ A := by
    refine Finset.mem_range.mpr (Nat.log_lt_of_lt_pow (M_pos hj).ne' ?_)
    apply (M_bound a n k j).trans_lt
    rw [pow_succ,pow_mul]
    have h := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) n
    have := Nat.pow_pos (by decide : 0<2^2) (n:=n)
    omega
  have he : (∑ e ∈ A, P e) = pressure a n k := Finset.sum_fiberwise_of_maps_to hc z
  obtain ⟨e,_,hmax⟩ := Finset.exists_max_image A P (by simp [A])
  have hb : pressure a n k ≤ (2*(n:ℝ)+1) * P e := by
    rw [← he]
    simpa [A,nsmul_eq_mul] using Finset.sum_le_card_nsmul A P (P e) hmax
  let L : ℕ := 2^e
  let S := (W n k).filter (fun w => c (row a n k w)=e)
  have hl : 0<L := by unfold L; positivity
  have hs : ∑ j ∈ J e, M a n k j = S.card := by
    have hi (w : Block) (hw : w ∈ S) : row a n k w ∈ J e :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hw).1,
        (Finset.mem_filter.mp hw).2⟩
    have hsum := Finset.sum_fiberwise_of_maps_to hi (fun _ => (1:ℕ))
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hsum
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    unfold M fiber S
    congr 1
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,by rw [h.2,hj']⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hp : P e ≤ (S.card:ℝ) * (L:ℝ) ^ (theta a n k - 1) := by
    rw [← hs,Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hr,hj'⟩ := Finset.mem_filter.mp hj
    have hM := M_pos hr
    have hL : L ≤ M a n k j := by
      unfold L
      rw [← hj']
      exact Nat.pow_log_le_self _ hM.ne'
    have hm : 0 < (M a n k j:ℝ) := by positivity
    calc
      z j = (M a n k j:ℝ) * (M a n k j:ℝ)^(theta a n k-1) := by
        unfold z
        rw [Real.rpow_sub hm,Real.rpow_one,mul_div_cancel₀ _ hm.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by positivity) (by exact_mod_cast hL) (sub_nonpos.mpr ht.le)) hm.le
  have hfin := hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [← mul_assoc] at hfin
  refine ⟨S,L,⟨Finset.filter_subset _ _,hl,?_,?_⟩,hfin⟩
  · by_contra! h
    have hz : S.card=0 := by omega
    rw [hz,Nat.cast_zero,mul_zero,zero_mul] at hfin
    exact (not_le.mpr (pressure_pos a hk)) hfin
  · intro j
    let T := S.filter (fun w => row a n k w=j)
    rcases T.eq_empty_or_nonempty with h|h
    · change T.card ≤ _
      simp [h]
    obtain ⟨w,hw⟩ := h
    obtain ⟨hw1,hw2⟩ := Finset.mem_filter.mp hw
    have hj : c j=e := by rw [← hw2]; exact (Finset.mem_filter.mp hw1).2
    have hsub : T ⊆ fiber a n k j := by
      intro u hu
      obtain ⟨hu1,hu2⟩ := Finset.mem_filter.mp hu
      exact mem_fiber.mpr ⟨(Finset.mem_filter.mp hu1).1,hu2⟩
    apply (Finset.card_le_card hsub).trans
    change M a n k j ≤ 2 * 2^e
    rw [← hj,← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le

def runs (S : Finset Block) (b : Block) : ℕ → Finset Block
  | 0 => {b}
  | m+1 => (S ×ˢ runs S b m).image (fun u => u.1 ++ u.2)

variable {S : Finset Block} {L : ℕ} (h : Family a n k S L)
include h
lemma Family.length {w : Block} (hw : w ∈ S) : w.length=n := (mem_W.mp (h.sub hw)).1
lemma Family.card_runs (b : Block) (m : ℕ) : (runs S b m).card = S.card^m := by
  induction m with
  | zero => simp [runs]
  | succ m ih =>
    rw [runs,Finset.card_image_iff.mpr,Finset.card_product,ih,pow_succ']
    rintro ⟨u,v⟩ hu ⟨u',v'⟩ hu' he
    have hh := (h.length (Finset.mem_product.mp hu).1).trans
      (h.length (Finset.mem_product.mp hu').1).symm
    exact Prod.ext (List.append_inj he hh).1 (List.append_inj he hh).2
lemma Family.type_runs (b : Block) (m : ℕ) :
    runs S b m ⊆ W (m*n+b.length) (m*k+mid b) := by
  induction m with
  | zero => simp [runs,mem_W]
  | succ m ih =>
    intro w hw
    rw [runs] at hw
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hu
    obtain ⟨h3,h4⟩ := mem_W.mp (h.sub h1)
    obtain ⟨h5,h6⟩ := mem_W.mp (ih h2)
    simp only [mem_W,List.length_append,mid_append,h3,h4,h5,h6,Nat.succ_mul]
    omega
end
end Okamoto
