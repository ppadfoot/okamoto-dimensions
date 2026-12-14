import Okamoto.Monotone
namespace Okamoto
noncomputable section
open Set Filter Metric
open scoped ENNReal NNReal Topology

abbrev Block := List Digit
def prepend : Digit × Block ↪ Block where
  toFun p := p.1 :: p.2
  inj' := by rintro ⟨i,w⟩ ⟨j,u⟩; simp

@[simp] theorem prepend_apply (p : Digit × Block) : prepend p = p.1 :: p.2 := rfl

def words : ℕ → Finset Block
  | 0 => {[]}
  | n+1 => (Finset.univ ×ˢ words n).map prepend

@[simp] theorem mem_words {n : ℕ} {w : Block} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w <;> simp [words,Finset.mem_map,ih]

theorem sum_words (n : ℕ) (f : Block → ℝ) :
    ∑ w ∈ words (n+1), f w =
      (∑ w ∈ words n, f (0::w)) + (∑ w ∈ words n, f (1::w)) + (∑ w ∈ words n, f (2::w)) := by
  rw [words,Finset.sum_map,Finset.sum_product]
  simp [Digit,Fin.sum_univ_succ,add_assoc]

@[simp] theorem card_words (n : ℕ) : (words n).card = 3^n := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp [words,ih, Digit,pow_succ']

def H : Block → ℝ → ℝ
  | [], x => x
  | i::w, x => hor i (H w x)
def V (a : ℝ) : Block → ℝ → ℝ
  | [], y => y
  | i::w, y => vert a i (V a w y)
def coeff (a : ℝ) (i : Digit) := if i=1 then 1-2*a else a
def scale (a : ℝ) : Block → ℝ
  | [] => 1
  | i::w => |coeff a i| * scale a w
def low (a : ℝ) (w : Block) := min (V a w 0) (V a w 1)
def mesh (n : ℕ) : ℝ := 1/3^n
def idx : Block → ℕ
  | [] => 0
  | i::w => i.val * 3^w.length + idx w
def mid : Block → ℕ
  | [] => 0
  | i::w => if i=1 then mid w+1 else mid w
def height (a : ℝ) (n k : ℕ) := a^(n-k) * (2*a-1)^k

theorem H_append (u v : Block) (x : ℝ) : H (u++v) x = H u (H v x) := by
  induction u <;> simp_all [H]
theorem V_append (a : ℝ) (u v : Block) (x : ℝ) : V a (u++v) x = V a u (V a v x) := by
  induction u <;> simp_all [V]
theorem scale_append (a : ℝ) (u v : Block) : scale a (u++v) = scale a u * scale a v := by
  induction u <;> simp_all [scale,mul_assoc]
theorem mid_append (u v : Block) : mid (u++v) = mid u + mid v := by
  induction u with
  | nil => simp [mid]
  | cons i u ih => simp only [List.cons_append,mid,ih]; split_ifs <;> omega
lemma mid_le (w : Block) : mid w ≤ w.length := by
  induction w with
  | nil => simp [mid]
  | cons i u ih => simp only [mid,List.length_cons]; split_ifs <;> omega
lemma idx_lt (w : Block) : idx w < 3^w.length := by
  induction w with
  | nil => simp [idx]
  | cons i w ih =>
    have hi := Nat.mul_le_mul_right (3^w.length) (show i.val ≤ 2 by omega)
    rw [idx,List.length_cons,pow_succ]
    omega
lemma idx_inj {u v : Block} (hlen : u.length = v.length) (h : idx u = idx v) : u=v := by
  induction u generalizing v with
  | nil => simpa using hlen.symm
  | cons i u ih =>
    cases v with
    | nil => simp at hlen
    | cons j v =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      rw [idx,idx,hlen] at h
      have hu := idx_lt u
      rw [hlen] at hu
      have hv := idx_lt v
      have hij : i=j := by
        apply Fin.ext
        rcases lt_trichotomy i.val j.val with h' | h' | h'
        · have hh := Nat.mul_le_mul_right (3^v.length) (show i.val+1 ≤ j.val from h')
          rw [add_mul,one_mul] at hh
          omega
        · exact h'
        · have hh := Nat.mul_le_mul_right (3^v.length) (show j.val+1 ≤ i.val from h')
          rw [add_mul,one_mul] at hh
          omega
      subst j
      rw [ih hlen (Nat.add_left_cancel h)]

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem H_eq (w : Block) (x : ℝ) : H w x = (idx w + x) * mesh w.length := by
  induction w with
  | nil => simp [H,idx,mesh]
  | cons i w ih =>
    simp only [H,hor,ih,idx,List.length_cons,mesh,pow_succ]
    push_cast
    field_simp
    ring
theorem H_mem (w : Block) {x : ℝ} (hx : x ∈ I) : H w x ∈ I := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact hor_mem i ih
theorem H_surj (n : ℕ) {x : ℝ} (hx : x ∈ I) : ∃ w ∈ words n, ∃ t ∈ I, H w t=x := by
  induction n generalizing x with
  | zero => exact ⟨[],by simp,x,hx,rfl⟩
  | succ n ih =>
    obtain ⟨i,t,ht,rfl⟩ := has_digit hx
    obtain ⟨w,hw,u,hu,rfl⟩ := ih ht
    exact ⟨i::w,by simpa using hw,u,hu,rfl⟩

lemma scale_nonneg (a : ℝ) (w : Block) : 0 ≤ scale a w := by
  induction w with
  | nil => exact zero_le_one
  | cons i w ih => exact mul_nonneg (abs_nonneg _) ih
lemma V_dist (a : ℝ) (w : Block) (x y : ℝ) :
    |V a w x - V a w y| = scale a w * |x-y| := by
  induction w with
  | nil => simp [scale,V]
  | cons i w ih =>
    have eq (s t : ℝ) : vert a i s - vert a i t = coeff a i * (s-t) := by
      fin_cases i <;> norm_num [vert,coeff] <;> ring
    rw [V,V,eq,abs_mul,ih,scale,mul_assoc]
lemma V_ends (a : ℝ) (w : Block) : max (V a w 0) (V a w 1) = low a w + scale a w := by
  have h := V_dist a w 0 1
  norm_num at h
  unfold low
  rcases le_total (V a w 0) (V a w 1) with l | l
  · rw [max_eq_right l,min_eq_left l,← h,abs_of_nonpos (sub_nonpos.mpr l)]
    ring
  · rw [max_eq_left l,min_eq_right l,← h,abs_of_nonneg (sub_nonneg.mpr l)]
    ring
lemma V_bounds (a : ℝ) (w : Block) {t : ℝ} (ht : t ∈ I) :
    V a w t ∈ Icc (low a w) (low a w + scale a w) := by
  have l := V_dist a w t 0
  have r := V_dist a w t 1
  rw [sub_zero,abs_of_nonneg ht.1] at l
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at r
  have p := V_ends a w
  unfold low at *
  have hl := abs_le.mp l.le
  have hr := abs_le.mp r.le
  rcases le_total (V a w 0) (V a w 1) with e | e
  · rw [max_eq_right e,min_eq_left e] at p
    rw [min_eq_left e]
    constructor <;> nlinarith [scale_nonneg a w,ht.1,ht.2]
  · rw [max_eq_left e,min_eq_right e] at p
    rw [min_eq_right e]
    constructor <;> nlinarith [scale_nonneg a w,ht.1,ht.2]

variable {a : ℝ}
theorem scale_eq (ha : 1/2 < a) (w : Block) :
    scale a w = height a w.length (mid w) := by
  induction w with
  | nil => simp [scale,height,mid]
  | cons i w ih =>
    rw [scale,ih,List.length_cons,mid,coeff]
    unfold height
    split_ifs
    · rw [abs_of_neg (by linarith : 1-2*a<0), Nat.succ_sub_succ_eq_sub,pow_succ]
      ring
    · rw [abs_of_pos (by linarith : 0<a),Nat.succ_sub (mid_le w),pow_succ]
      ring

theorem total_scale (ha : 1/2 < a) (n : ℕ) :
    ∑ w ∈ words n, scale a w = (4*a-1)^n := by
  induction n with
  | zero => simp [words,scale]
  | succ n ih =>
    rw [sum_words]
    norm_num [scale,coeff,show (2 : Digit) ≠ 1 by decide,abs_of_pos (by linarith : 0<a),abs_of_neg (by linarith : 1-2*a<0),
      ← Finset.mul_sum,ih]
    ring
lemma scale_le (ha : 1/2 < a) (ha1 : a < 1) (w : Block) :
    scale a w ≤ a^w.length := by
  induction w with
  | nil => simp [scale]
  | cons i w ih =>
    rw [scale,List.length_cons,pow_succ']
    apply mul_le_mul _ ih (scale_nonneg a w) (by linarith)
    unfold coeff
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

variable (ha : 0 < a) (ha1 : a < 1)
include ha ha1
theorem fn_zero : fn a 0 = 0 := by
  have t := approx_tendsto ha ha1 (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩)
  exact tendsto_nhds_unique t (by simpa only [approx_zero] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ))))
theorem fn_one : fn a 1 = 1 := by
  have t := approx_tendsto ha ha1 (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩)
  exact tendsto_nhds_unique t (by simpa only [approx_one] using
    (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))))
theorem fn_surj : fn a '' I = I := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact fn_mem ha ha1 hx
  simpa only [fn_zero ha ha1,fn_one ha ha1] using
    intermediate_value_Icc zero_le_one (fn_cont ha ha1)
theorem graph_snd : Prod.snd '' graph a = I := by
  rw [graph,image_image]
  exact fn_surj ha ha1
theorem fn_word (w : Block) {x : ℝ} (hx : x ∈ I) :
    fn a (H w x) = V a w (fn a x) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [H,fn_branch ha ha1 i (H_mem _ hx),ih,V]
theorem V_mem (w : Block) {x : ℝ} (hx : x ∈ I) : V a w x ∈ I := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact vert_mem ha ha1 _ ih
theorem low_nonneg (w : Block) : 0 ≤ low a w :=
  le_min (V_mem ha ha1 w (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩)).1
    (V_mem ha ha1 w (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩)).1
theorem cylinder_range (w : Block) :
    (fun t => fn a (H w t)) '' I = Icc (low a w) (low a w + scale a w) := by
  have h : Continuous (H w) := by
    simp_rw [funext (H_eq w)]
    fun_prop
  have c := (fn_cont ha ha1).comp h.continuousOn (fun _ hx => H_mem w hx)
  change ContinuousOn (fun t => fn a (H w t)) I at c
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    dsimp only
    rw [fn_word ha ha1 w ht]
    exact V_bounds _ _ (fn_mem ha ha1 ht)
  · have x0 : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
    have x1 : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
    rw [← V_ends]
    unfold low
    rcases le_total (V a w 0) (V a w 1) with l | l
    · rw [max_eq_right l,min_eq_left l]
      simpa only [fn_word ha ha1 w x0,fn_word ha ha1 w x1,fn_zero ha ha1,fn_one ha ha1] using
        intermediate_value_Icc zero_le_one c
    · rw [max_eq_left l,min_eq_right l]
      simpa only [fn_word ha ha1 w x0,fn_word ha ha1 w x1,fn_zero ha ha1,fn_one ha ha1] using
        intermediate_value_Icc' zero_le_one c
end
end Okamoto
