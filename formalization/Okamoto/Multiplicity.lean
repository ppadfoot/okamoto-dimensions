import Okamoto.Selection
import Okamoto.Scales
namespace Okamoto
noncomputable section
open Real Set
variable {a : ℝ} {S T : Finset Block} {n k L m u v : ℕ} {b : Block}

open scoped Classical
def heads (S T : Finset Block) := S.filter (fun w => ∃ t, w++t ∈ T)

lemma peel (ht : T ⊆ runs S b (m+1)) {A B : ℕ} (hh : (heads S T).card ≤ A)
    (hf : ∀ w ∈ S, ((runs S b m).filter (fun t => w++t ∈ T)).card ≤ B) :
    T.card ≤ A * B := by
  let G (w : Block) := ((runs S b m).filter (fun t => w++t ∈ T)).image (fun t => w++t)
  have he : T ⊆ (heads S T).biUnion G := by
    intro w hw
    have hr := ht hw
    rw [runs] at hr
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hu
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨h1,v,hw⟩,
      Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨h2,hw⟩,rfl⟩⟩
  apply (Finset.card_le_card he).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_card_nsmul _ _ B (fun w hw =>
    Finset.card_image_le.trans (hf w (Finset.mem_filter.mp hw).1))).trans
  simpa only [smul_eq_mul] using Nat.mul_le_mul_right B hh

def narrowX (n u : ℕ) (T : Finset Block) :=
  ∀ w ∈ T, ∀ t ∈ T, |H w 0-H t 0| ≤ mesh n^u
def narrowY (a : ℝ) (n k v : ℕ) (T : Finset Block) :=
  ∀ w ∈ T, ∀ t ∈ T, |V a w 0-V a t 0| ≤ 2*height a n k ^ v

variable (h : Family a n k S L)
include h
lemma horiz_count (hx : narrowX n (u+1) T) : (heads S T).card ≤ 3 := by
  have hb (w : Block) (hw : w ∈ heads S T) :
      ∃ v, w++v ∈ T ∧ H (w++v) 0 ∈ columnI n w := by
    obtain ⟨h1,t,ht⟩ := Finset.mem_filter.mp hw
    refine ⟨t,ht,?_⟩
    rw [H_append]
    exact col_H (mem_words.mpr (h.length h1)) (H_mem _ ⟨le_rfl,zero_le_one⟩)
  apply small_spread _ idx 2
  · intro w hw t ht
    exact idx_inj ((h.length (Finset.mem_filter.mp hw).1).trans
      (h.length (Finset.mem_filter.mp ht).1).symm)
  intro w hw t ht
  obtain ⟨v,hv,h1,h2⟩ := hb _ hw
  obtain ⟨s,hs,h3,h4⟩ := hb _ ht
  have hm : mesh n ≤ 1 := by
    rw [mesh,div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hp := pow_le_pow_of_le_one (mesh_pos n).le hm (show 1 ≤ u+1 by omega)
  rw [pow_one] at hp
  have he : (idx w:ℝ) ≤ idx t + 2 := by
    apply le_of_mul_le_mul_right _ (mesh_pos n)
    linarith [(abs_le.mp (hx _ hv _ hs)).2]
  exact_mod_cast he

lemma vert_count (ha : 1/2<a) (ha1 : a<1) (hk : k≤n) (hy : narrowY a n k (v+1) T) :
    (heads S T).card ≤ 10*L := by
  let A := heads S T
  let f := row a n k
  let J := A.image f
  have sub : A ⊆ S := Finset.filter_subset _ _
  have hb (i : ℕ) (hi : i ∈ J) : ∃ t ∈ T, V a t 0 ∈ strip a n k i := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h1,t,ht⟩ := Finset.mem_filter.mp hw
    refine ⟨w++t,ht,?_⟩
    rw [V_append]
    exact V_row ha ha1 (mem_fiber.mpr ⟨h.sub h1,rfl⟩)
      (V_mem (by linarith : 0<a) ha1 _ ⟨le_rfl,zero_le_one⟩)
  have hc : J.card ≤ 5 := by
    apply small_spread _ id 4 (injOn_id _)
    intro i hi j hj
    obtain ⟨w,hw,h1,h2⟩ := hb _ hi
    obtain ⟨t,ht,h3,h4⟩ := hb _ hj
    have hr := height_pos ha n k
    have hm := (height_le ha ha1 hk).trans (pow_le_one₀ (by linarith : 0≤a) ha1.le)
    have hp := pow_le_pow_of_le_one hr.le hm (show 1 ≤ v+1 by omega)
    rw [pow_one] at hp
    have he : (i:ℝ) ≤ j+4 := by
      apply le_of_mul_le_mul_right _ hr
      linarith [(abs_le.mp (hy _ hw _ ht)).2]
    change i ≤ j+4
    exact_mod_cast he
  have he := Finset.sum_fiberwise_of_maps_to (s:=A) (t:=J) (g:=f)
    (fun _ hw => Finset.mem_image_of_mem _ hw) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at he
  change A.card ≤ _
  rw [← he]
  have hs (j : ℕ) (_ : j ∈ J) : (A.filter (fun i => f i = j)).card ≤ 2*L := by
    apply le_trans _ (h.bound j)
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨sub hl,hr⟩
  apply (Finset.sum_le_card_nsmul J _ (2*L) hs).trans
  simp only [smul_eq_mul]
  nlinarith
lemma narrowX_tail (hx : narrowX n (u+1) T) {w : Block} (hw : w ∈ S) (B : Finset Block) :
    narrowX n u (B.filter (fun t => w++t ∈ T)) := by
  intro t ht r hr
  have hh := hx _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp hr).2
  rw [H_append,H_append,H_eq w,H_eq w,h.length hw,← sub_mul,add_sub_add_left_eq_sub,
    abs_mul,abs_of_pos (mesh_pos _),pow_succ] at hh
  exact le_of_mul_le_mul_right hh (mesh_pos _)
lemma narrowY_tail (ha : 1/2<a) (hy : narrowY a n k (v+1) T) {w : Block} (hw : w ∈ S)
    (B : Finset Block) : narrowY a n k v (B.filter (fun t => w++t ∈ T)) := by
  intro t ht r hr
  have hh := hy _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp hr).2
  rw [V_append,V_append,V_dist,scale_W ha (h.sub hw),pow_succ,← mul_assoc,mul_comm (height a n k)] at hh
  exact le_of_mul_le_mul_right hh (height_pos ha _ _)

lemma Family.vert_runs (ha : 1/2<a) (ha1 : a<1) (hk : k≤n)
    (ht : T ⊆ runs S b (v+m)) (hy : narrowY a n k v T) :
    T.card ≤ (10*L)^v * S.card^m := by
  induction v generalizing T with
  | zero =>
    simp only [zero_add] at ht
    simpa [h.card_runs] using Finset.card_le_card ht
  | succ v ih =>
    rw [Nat.succ_add] at ht
    rw [pow_succ',mul_assoc]
    apply peel ht (vert_count h ha ha1 hk hy)
    intro w hw
    exact ih (Finset.filter_subset _ _) (narrowY_tail h ha hy hw _)

lemma Family.multiplicity (ha : 1/2<a) (ha1 : a<1) (hk : k≤n)
    (ht : T ⊆ runs S b (u+v+m)) (hx : narrowX n u T) (hy : narrowY a n k (u+v) T) :
    T.card ≤ 3^u * ((10*L)^v * S.card^m) := by
  induction u generalizing T with
  | zero =>
    simp only [zero_add,pow_zero,one_mul] at ht hy ⊢
    exact h.vert_runs ha ha1 hk ht hy
  | succ u ih =>
    rw [Nat.succ_add,Nat.succ_add] at ht
    rw [Nat.succ_add] at hy
    rw [pow_succ',mul_assoc]
    apply peel ht (horiz_count h hx)
    intro w hw
    exact ih (Finset.filter_subset _ _) (narrowX_tail h hx hw _) (narrowY_tail h ha hy hw _)
end
end Okamoto
