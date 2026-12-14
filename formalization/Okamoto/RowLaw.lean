import Okamoto.Heights
import Okamoto.Rows
namespace Okamoto.Golden
noncomputable section
open Set
open scoped Classical

variable {g p q x y : ℝ} {F : ℝ → ℝ} (h : Parameters g p q)
include h
lemma Parameters.half : 1/2 < g := by
  nlinarith [h.eq,h.lo]
lemma Parameters.lt_one : g < 1 := by
  nlinarith [h.eq,h.pos]
lemma Parameters.Zpos : 0 < 4*g-1 := by linarith [h.lo]

omit h in
def part (g x y : ℝ) (w : Block) : ℝ :=
  if ∀ t ∈ I, V g w t ∈ Icc x y then Okamoto.scale g w else 0

omit h in
lemma part_nn (g x y : ℝ) (w : Block) : 0 ≤ part g x y w := by
  unfold part
  split_ifs
  · exact scale_nonneg _ _
  · exact le_rfl

omit h in
lemma part_branch (g x y x' y' : ℝ) (i : Digit) (w : Block)
    (inv : ∀ t, vert g i t ∈ Icc x y → t ∈ Icc x' y') :
    part g x y (i::w) ≤ |coeff g i| * part g x' y' w := by
  by_cases he : ∀ t ∈ I, V g (i::w) t ∈ Icc x y
  · have he' : ∀ t ∈ I, V g w t ∈ Icc x' y' := fun t ht => inv _ (he t ht)
    rw [part,if_pos he,part,if_pos he',Okamoto.scale]
  · rw [part,if_neg he]
    exact mul_nonneg (abs_nonneg _) (part_nn _ _ _ _)

lemma part_step (n : ℕ) (x y : ℝ) :
    (∑ w ∈ words (n+1), part g x y w) ≤
      g * (∑ w ∈ words n, part g (x/g) (y/g) w) +
      g^3 * (∑ w ∈ words n, part g ((g-y)/g^3) ((g-x)/g^3) w) +
      g * (∑ w ∈ words n, part g ((x-g^2)/g) ((y-g^2)/g) w) := by
  rw [sum_words,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  have hg := h.pos
  have hc : 0 < g^3 := by positivity
  apply add_le_add
  · apply add_le_add
    · apply Finset.sum_le_sum
      intro w _
      have e : |coeff g 0| = g := by norm_num [coeff,abs_of_pos hg]
      refine (part_branch g x y (x/g) (y/g) 0 w ?_).trans_eq (by rw [e])
      intro t ht
      norm_num [vert] at ht
      exact ⟨(div_le_iff₀ hg).mpr (by linarith),(le_div_iff₀ hg).mpr (by linarith)⟩
    · apply Finset.sum_le_sum
      intro w _
      have e : |coeff g 1| = g^3 := by
        simp [coeff,abs_of_neg (by linarith [h.half] : 1-2*g<0),h.cube]
      refine (part_branch g x y ((g-y)/g^3) ((g-x)/g^3) 1 w ?_).trans_eq (by rw [e])
      intro t ht
      norm_num [vert] at ht
      rw [mem_Icc,div_le_iff₀ hc,le_div_iff₀ hc,h.cube]
      constructor <;> linarith
  · apply Finset.sum_le_sum
    intro w _
    have e : |coeff g 2| = g := by norm_num [coeff,show (2:Digit) ≠ 1 by decide,abs_of_pos hg]
    refine (part_branch g x y ((x-g^2)/g) ((y-g^2)/g) 2 w ?_).trans_eq (by rw [e])
    intro t ht
    norm_num [vert,show (2:Digit) ≠ 0 by decide,show (2:Digit) ≠ 1 by decide] at ht
    rw [mem_Icc,div_le_iff₀ hg,le_div_iff₀ hg]
    constructor <;> linarith [h.eq]

variable (f : FixedLaw g p q F)
include f
lemma part_sum (n : ℕ) (hxy : x ≤ y) :
    (∑ w ∈ words n, part g x y w) ≤ (4*g-1)^n * (F y - F x) := by
  induction n generalizing x y with
  | zero =>
    simp only [words,Finset.sum_singleton,part,pow_zero,one_mul]
    split_ifs with he
    · have h0 : x ≤ 0 := (he 0 ⟨le_rfl,zero_le_one⟩).1
      have h1 : 1 ≤ y := (he 1 ⟨zero_le_one,le_rfl⟩).2
      rw [f.left h0,f.right h1,sub_zero,Okamoto.scale]
    · exact sub_nonneg.mpr (f.mono hxy)
  | succ n ih =>
    have hg := h.pos
    have hc : 0 < g^3 := by positivity
    apply (part_step h n x y).trans
    apply (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih (div_le_div_of_nonneg_right hxy hg.le)) hg.le)
      (mul_le_mul_of_nonneg_left (ih (div_le_div_of_nonneg_right
        (sub_le_sub_left hxy g) hc.le)) hc.le))
      (mul_le_mul_of_nonneg_left (ih (div_le_div_of_nonneg_right
        (sub_le_sub_right hxy (g^2)) hg.le)) hg.le)).trans_eq
    conv_rhs => rw [signed_eq h f y,signed_eq h f x,h.prob,h.middleWeight,pow_succ]
    have hz := h.Zpos.ne'
    have e1 : (4*g-1) * (g/(4*g-1)) = g := mul_div_cancel₀ _ hz
    have e2 : (4*g-1) * (g^3/(4*g-1)) = g^3 := mul_div_cancel₀ _ hz
    linear_combination (-(4*g-1)^n*(F (y/g) - F (x/g) + F ((y-g^2)/g) - F ((x-g^2)/g))) * e1 +
      (-(4*g-1)^n*(F ((g-x)/g^3) - F ((g-y)/g^3))) * e2

theorem row_mass (n k j : ℕ) :
    (M g n k j:ℝ) * height g n k ≤ (4*g-1)^n *
      (F (((j:ℝ)+2)*height g n k) - F (j*height g n k)) := by
  let R := height g n k
  have hr : 0<R := height_pos h.half n k
  let s := fiber g n k j
  have sub : s ⊆ words n := fun _ hw => mem_words.mpr (mem_W.mp (mem_fiber.mp hw).1).1
  have hx : j*R ≤ ((j:ℝ)+2)*R := by linarith
  apply le_trans _ (part_sum h f n hx)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => part_nn _ _ _ _))
  have eq : ∀ w ∈ s, part g (j*R) (((j:ℝ)+2)*R) w = height g n k := by
    intro w hw
    rw [part,if_pos (fun _ ht => V_row h.half h.lt_one hw ht)]
    exact scale_W h.half (mem_fiber.mp hw).1
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul]
  exact le_rfl
end
end Okamoto.Golden
