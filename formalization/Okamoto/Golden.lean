import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- Section 5. The seven numerical coordinates are the unnormalised interval masses.
   This file proves the full matrix inequality for ABBBB. The recurrence relating
   those matrices to Okamoto intervals is a separate mathematical statement. -/
namespace Okamoto.Golden
noncomputable section

abbrev Col := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def column (p : ℝ) : Col :=
  (1, 1, p/(1+p), p/(1+p), 1, 1/(1+p), 1)

def stepA (p q : ℝ) (x : Col) : Col :=
  let (u,v,w,d,e,f,h) := x
  (p*u+q*v+p*w, 0, 0, p*f, h, p*d+q*e+p*u, u)

def stepB (p q : ℝ) (x : Col) : Col :=
  let (u,v,w,d,e,_,_) := x
  (p^2*(d+u)+p*q*e, u, p*(p*u+q*v+p*w), 0, 0, 0, 0)

def scale (t : ℝ) (x : Col) : Col :=
  let (u,v,w,d,e,f,h) := x
  (t*u,t*v,t*w,t*d,t*e,t*f,t*h)

def run (p q : ℝ) (x : Col) : Col :=
  stepA p q (stepB p q (stepB p q (stepB p q (stepB p q x))))

theorem stepB_bound {x y : Col} {p q P Q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ P) (hq' : q ≤ Q)
    (hx : (0 : Col) ≤ x) (hxy : x ≤ y) :
    (0 : Col) ≤ stepB p q x ∧ stepB p q x ≤ stepB P Q y := by
  rcases x with ⟨a,b,c,d,e,f,h⟩
  rcases y with ⟨A,B,C,D,E,F,H⟩
  rcases hx with ⟨ha,hb,hc,hd,he,hf,hh⟩
  rcases hxy with ⟨ha',hb',hc',hd',he',hf',hh'⟩
  change (0:ℝ) ≤ a at ha
  change (0:ℝ) ≤ b at hb
  change (0:ℝ) ≤ c at hc
  change (0:ℝ) ≤ d at hd
  change (0:ℝ) ≤ e at he
  have hP := le_trans hp hp'
  have hQ := le_trans hq hq'
  have hA := le_trans ha ha'
  have hB := le_trans hb hb'
  have hC := le_trans hc hc'
  have hD := le_trans hd hd'
  have hE := le_trans he he'
  have x1 : 0 ≤ p^2*(d+a)+p*q*e := by positivity
  have x3 : 0 ≤ p*(p*a+q*b+p*c) := by positivity
  have y1 : p^2*(d+a)+p*q*e ≤ P^2*(D+A)+P*Q*E := by gcongr
  have y3 : p*(p*a+q*b+p*c) ≤ P*(P*A+Q*B+P*C) := by gcongr
  exact ⟨⟨x1, ha, x3, le_rfl, le_rfl, le_rfl, le_rfl⟩,
         ⟨y1, ha', y3, le_rfl, le_rfl, le_rfl, le_rfl⟩⟩

theorem stepA_bound {x y : Col} {p q P Q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ P) (hq' : q ≤ Q)
    (hx : (0 : Col) ≤ x) (hxy : x ≤ y) :
    stepA p q x ≤ stepA P Q y := by
  rcases x with ⟨a,b,c,d,e,f,h⟩
  rcases y with ⟨A,B,C,D,E,F,H⟩
  rcases hx with ⟨ha,hb,hc,hd,he,hf,hh⟩
  rcases hxy with ⟨ha',hb',hc',hd',he',hf',hh'⟩
  change (0:ℝ) ≤ a at ha
  change (0:ℝ) ≤ b at hb
  change (0:ℝ) ≤ c at hc
  change (0:ℝ) ≤ d at hd
  change (0:ℝ) ≤ e at he
  change (0:ℝ) ≤ f at hf
  have hP := le_trans hp hp'
  have hQ := le_trans hq hq'
  have hA := le_trans ha ha'
  have hB := le_trans hb hb'
  have hC := le_trans hc hc'
  have hD := le_trans hd hd'
  have hE := le_trans he he'
  have hF := le_trans hf hf'
  have y1 : p*a+q*b+p*c ≤ P*A+Q*B+P*C := by gcongr
  have y4 : p*f ≤ P*F := by gcongr
  have y6 : p*d+q*e+p*a ≤ P*D+Q*E+P*A := by gcongr
  exact ⟨y1, le_rfl, le_rfl, y4, hh', y6, ha'⟩

def topColumn : Col := (1,1,3/10,3/10,1,1,1)
def cap : Col := (9/1000,0,0,0,0,7/10000,164/100000)

set_option maxHeartbeats 1500000 in
private theorem rational_witness :
    run (42/100) (161/1000) topColumn ≤ cap := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [run, stepA, stepB, cap, topColumn]

theorem matrix_witness {g p q : ℝ} (hg : 0 < g) (eq : g^2 + g = 1)
    (ep : p = g / (4*g-1)) (eq' : q = 1-2*p) :
    run p q (column p) ≤ scale (3/4*g^9) (column p) := by
  have gl : 618/1000 ≤ g := by
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) hg]
  have gu : g ≤ 6181/10000 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) hg]
  have den : 0 < 4*g-1 := by linarith
  have hp : 0 ≤ p := by rw [ep]; exact (div_pos hg den).le
  have hu : p ≤ 42/100 := by rw [ep, div_le_iff₀ den]; linarith
  have hl : 839/2000 ≤ p := by rw [ep, le_div_iff₀ den]; linarith
  have hq : 0 ≤ q := by linarith
  have hqu : q ≤ 161/1000 := by linarith
  have pos : 0 < 1+p := by linarith
  have he : p/(1+p) ≤ 3/10 := by rw [div_le_iff₀ pos]; linarith
  have hf : 1/(1+p) ≤ 1 := by rw [div_le_iff₀ pos]; linarith
  have hf' : 7/10 ≤ 1/(1+p) := by rw [le_div_iff₀ pos]; linarith
  have he0 := div_nonneg hp pos.le
  have hf0 := div_nonneg (show (0:ℝ) ≤ 1 by norm_num) pos.le
  have h0 : (0:Col) ≤ column p :=
    ⟨zero_le_one,zero_le_one,he0,he0,zero_le_one,hf0,zero_le_one⟩
  have h1 : column p ≤ topColumn :=
    ⟨le_rfl,le_rfl,he,he,le_rfl,hf,le_rfl⟩
  have b1 := stepB_bound hp hq hu hqu h0 h1
  have b2 := stepB_bound hp hq hu hqu b1.1 b1.2
  have b3 := stepB_bound hp hq hu hqu b2.1 b2.2
  have b4 := stepB_bound hp hq hu hqu b3.1 b3.2
  have ha := stepA_bound hp hq hu hqu b4.1 b4.2
  refine le_trans ha (le_trans rational_witness ?_)
  have g9 : 13/1000 ≤ g^9 := by
    exact le_trans (by norm_num : (13:ℝ)/1000 ≤ (618/1000)^9)
      (pow_le_pow_left₀ (by norm_num) gl 9)
  have ht : 39/4000 ≤ 3/4*g^9 := by linarith
  have ht0 : 0 ≤ 3/4*g^9 := by linarith
  have hlast : (7:ℝ)/10000 ≤ 3/4*g^9*(1/(1+p)) :=
    le_trans (by norm_num : (7:ℝ)/10000 ≤ 39/4000*(7/10))
      (mul_le_mul ht hf' (by norm_num) ht0)
  have z : 0 ≤ 3/4*g^9*(p/(1+p)) := mul_nonneg ht0 he0
  have first : 9/1000 ≤ 3/4*g^9*1 := by linarith
  have last : 164/100000 ≤ 3/4*g^9*1 := by linarith
  have base : 0 ≤ 3/4*g^9*1 := by linarith
  exact ⟨first,base,z,z,base,hlast,last⟩

end
end Okamoto.Golden
