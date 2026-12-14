import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Okamoto
noncomputable section
open Set Filter Metric
open scoped ENNReal NNReal Topology

abbrev I := Set.Icc (0:ℝ) 1
abbrev Digit := Fin 3

def hor (i : Digit) (x : ℝ) : ℝ := (x+(i.val:ℝ))/3
def vert (a : ℝ) (i : Digit) (y : ℝ) : ℝ :=
  if i = 0 then a*y else if i = 1 then a+(1-2*a)*y else 1-a+a*y
def rho (a : ℝ) := max a |1-2*a|
def approx (a : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x =>
    if 3*x ≤ 1 then a * approx a n (3*x)
    else if 3*x ≤ 2 then a + (1-2*a) * approx a n (3*x-1)
    else 1-a + a * approx a n (3*x-2)
def fn (a x : ℝ) := limUnder atTop (fun n => approx a n x)
def graph (a : ℝ) : Set (ℝ × ℝ) := (fun x => (x,fn a x)) '' I

variable {a x y : ℝ}
theorem hor_mem (i : Digit) (hx : x ∈ I) : hor i x ∈ I := by
  have hi : (i.val:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  unfold hor
  exact ⟨by linarith [hx.1,Nat.cast_nonneg (α:=ℝ) i.val], by linarith [hx.2]⟩

theorem has_digit (hx : x ∈ I) : ∃ i : Digit, ∃ t ∈ I, hor i t = x := by
  by_cases h : 3*x ≤ 1
  · exact ⟨0,3*x,⟨by linarith [hx.1],h⟩,by norm_num [hor]⟩
  by_cases k : 3*x ≤ 2
  · exact ⟨1,3*x-1,⟨by linarith, by linarith⟩,by norm_num [hor]⟩
  exact ⟨2,3*x-2,⟨by linarith, by linarith [hx.2]⟩,by norm_num [hor]⟩

@[simp] theorem approx_zero (a : ℝ) (n : ℕ) : approx a n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [approx, ih]

@[simp] theorem approx_one (a : ℝ) (n : ℕ) : approx a n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [approx,if_neg (by norm_num),if_neg (by norm_num),show (3:ℝ)*1-2 = 1 by norm_num, ih]
    ring

theorem approx_hor (a : ℝ) (n : ℕ) (i : Digit) (hx : x ∈ I) :
    approx a (n+1) (hor i x) = vert a i (approx a n x) := by
  have h : 3*hor i x = x+(i.val:ℝ) := by unfold hor; ring
  rw [approx,h]
  fin_cases i <;> norm_num [vert]
  · exact fun h' => (not_lt_of_ge hx.2 h').elim
  · rw [if_pos (show x+1 ≤ 2 by linarith [hx.2])]
    split_ifs with h1
    · rw [show x = 0 by linarith [hx.1]]
      norm_num
    · rfl
  · rw [if_neg (show ¬ x+2 ≤ 1 by linarith [hx.1])]
    split_ifs with h2
    · rw [show x = 0 by linarith [hx.1]]
      norm_num
      ring
    · rfl

theorem approx_continuous (a : ℝ) (n : ℕ) : Continuous (approx a n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    rw [show approx a (n+1) = _ from funext (fun x => approx.eq_2 a x n)]
    apply Continuous.if_le
    · fun_prop
    · apply Continuous.if_le
      · fun_prop
      · fun_prop
      · fun_prop
      · fun_prop
      · intro t ht
        rw [ht,show (2:ℝ)-1=1 by norm_num, sub_self,approx_one,approx_zero]
        ring
    · fun_prop
    · fun_prop
    · intro t ht
      rw [ht, if_pos (by norm_num), sub_self, approx_one,approx_zero]
      ring

variable (ha : 0 < a) (ha1 : a < 1)
include ha ha1
lemma vert_mem (i : Digit) (hy : y ∈ I) : vert a i y ∈ I := by
  have y0 := hy.1
  have y1 := hy.2
  have ay := mul_nonneg ha.le y0
  have ay' := mul_le_mul_of_nonneg_left y1 ha.le
  have a1 := mul_nonneg (sub_nonneg.mpr ha1.le) y0
  have a2 := mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr y1)
  fin_cases i <;> norm_num [vert, I] <;> constructor <;> linarith

lemma rho_lt : rho a < 1 :=
  max_lt ha1 (abs_lt.mpr ⟨by linarith,by linarith⟩)

lemma approx_mem (n : ℕ) (hx : x ∈ I) : approx a n x ∈ I := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    obtain ⟨i,t,ht,rfl⟩ := has_digit hx
    rw [approx_hor _ _ _ ht]
    exact vert_mem ha ha1 i (ih ht)

omit ha1 in
lemma vert_lip (i : Digit) (u v : ℝ) :
    |vert a i u-vert a i v| ≤ rho a * |u-v| := by
  have h : |a*(u-v)| ≤ rho a * |u-v| := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have k : |(1-2*a)*(u-v)| ≤ rho a * |u-v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  fin_cases i <;> norm_num [vert]
  · simpa only [mul_sub] using h
  · convert k using 2; ring
  · convert h using 2; ring

lemma oscillation (n m l : ℕ) (hx : x ∈ I) :
    |approx a (n+m) x - approx a (n+l) x| ≤ rho a ^ n := by
  induction n generalizing x with
  | zero =>
    simp only [zero_add,pow_zero]
    obtain ⟨p,q⟩ := approx_mem ha ha1 m hx
    obtain ⟨r,s⟩ := approx_mem ha ha1 l hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | succ n ih =>
    obtain ⟨i,t,ht,rfl⟩ := has_digit hx
    rw [Nat.succ_add, Nat.succ_add,approx_hor _ _ _ ht,approx_hor _ _ _ ht,pow_succ']
    exact (vert_lip ha _ _ _).trans (mul_le_mul_of_nonneg_left (ih ht)
      (le_trans ha.le (le_max_left _ _)))

lemma approx_tendsto (hx : x ∈ I) : Tendsto (fun n => approx a n x) atTop (𝓝 (fn a x)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (le_trans ha.le (le_max_left a |1-2*a|)) (rho_lt ha ha1)
  have hc : CauchySeq (fun n => approx a n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨N,?_⟩
    intro m hm l hl
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (oscillation ha ha1 N m l hx) hN
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  unfold fn
  rw [hu.limUnder_eq]
  exact hu

theorem fn_mem (hx : x ∈ I) : fn a x ∈ I :=
  isClosed_Icc.mem_of_tendsto (approx_tendsto ha ha1 hx)
    (Eventually.of_forall fun n => approx_mem ha ha1 n hx)

theorem fn_cont : ContinuousOn (fn a) I := by
  have hu : TendstoUniformlyOn (approx a) (fn a) atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (le_trans ha.le (le_max_left a |1-2*a|)) (rho_lt ha ha1)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
    have t : Tendsto (fun m => approx a (n+m) x) atTop (𝓝 (fn a x)) := by
      simpa only [Function.comp_def, Nat.add_comm n] using
        (approx_tendsto ha ha1 hx).comp (tendsto_add_atTop_nat n)
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ hn
    exact le_of_tendsto (t.sub_const (approx a n x)).abs
      (.of_forall fun m => (oscillation ha ha1 n m 0 hx))
  exact hu.continuousOn (.of_forall fun n => (approx_continuous _ n).continuousOn)

theorem fn_branch (i : Digit) (hx : x ∈ I) :
    fn a (hor i x) = vert a i (fn a x) := by
  have c : Continuous (vert a i) := by
    unfold vert
    split_ifs <;> fun_prop
  apply tendsto_nhds_unique ((approx_tendsto ha ha1 (hor_mem i hx)).comp (tendsto_add_atTop_nat 1))
  exact ((c.tendsto _).comp (approx_tendsto ha ha1 hx)).congr'
    (.of_forall fun n => (approx_hor a n i hx).symm)

theorem graph_compact : IsCompact (graph a) :=
  isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk (fn_cont ha ha1))

end
end Okamoto
