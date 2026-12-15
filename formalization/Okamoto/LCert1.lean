import Okamoto.Cert1
/-!
# Theorem 10, lower certificate: the integer computation

For a symmetric law given by integer enclosures of `p`, `q`, `p/(1+p)` and `1/(1+p)` on the
grid `2^{-80}`, the first three masses of every stopping cell of cost `18` are enclosed as in
the upper certificate.  For each cell an upper bound of
`E(t) = Σ_{t_i > 0} t_i log(Σ_j t_j / t_i)` with `t = (p a_0, q a_1, p a_2)` is computed.
Logarithms are bounded above by a binary range reduction and twelve terms of the series of
`2 artanh`, with a geometric bound for the remainder.  The sums over the stopping tree are
split into eight subtrees, each evaluated by the kernel.
-/
namespace Okamoto.Golden.LCert
open Okamoto.Golden.Cert (S mulU mulD V7 stA stB divU)

/-- Integer enclosures of a symmetric law. -/
structure Prm where
  Pl : Nat
  Ph : Nat
  Ql : Nat
  Qh : Nat
  C2l : Nat
  C2h : Nat
  C5l : Nat
  C5h : Nat

/-- An integer stopping cell: lower and upper columns. -/
structure Lf where
  lo : V7
  hi : V7

def base (r : Prm) : Lf := ⟨(S, S, r.C2l, r.C2l, S, r.C5l, S), (S, S, r.C2h, r.C2h, S, r.C5h, S)⟩
def gA (r : Prm) (l : Lf) : Lf := ⟨stA r.Pl r.Ql mulD l.lo, stA r.Ph r.Qh mulU l.hi⟩
def gB (r : Prm) (l : Lf) : Lf := ⟨stB r.Pl r.Ql mulD l.lo, stB r.Ph r.Qh mulU l.hi⟩

/-- `⌈0.69314718057 · 2^80⌉`, above `2^80 log 2`. -/
def L2U : Nat := 837963523384156616373652

/-- Number of series terms. -/
def NS : Nat := 12

/-- The `2 artanh` series from the term of index `j` with current power `t`, rounded up, followed
by the geometric remainder. -/
def serAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, t, w => divU (2 * t * S) (S - w)
  | n + 1, j, t, w => divU (2 * t) (2 * j + 1) + serAux n (j + 1) (mulU t w) w

/-- Upper bound of `2^80 log (a/b)` with a validity flag. -/
def logU (a b : Nat) : Bool × Nat :=
  let k := Nat.log2 (a / b)
  let d := b * 2 ^ k
  let z := (a - d) * S / (a + d) + 1
  let w := z * z / S + 1
  (decide (0 < b) && decide (b ≤ a) && decide (w < S), k * L2U + serAux NS 0 z w)

/-- Upper rounding that keeps exact zeros. -/
def tU (A X : Nat) : Nat := if X = 0 then 0 else mulU A X

/-- Upper bound of `2^80 t log(T/t)` from `t ∈ [tl, th]` and `T ≤ Th`. -/
def termU (th tl Th : Nat) : Bool × Nat :=
  if th = 0 then (true, 0) else ((logU Th tl).1, mulU th (logU Th tl).2)

def addE (x y : Bool × Nat) : Bool × Nat := (x.1 && y.1, x.2 + y.2)

/-- The bound for one stopping cell. -/
def leafE (r : Prm) (l : Lf) : Bool × Nat :=
  let a := tU r.Ph l.hi.1
  let b := tU r.Qh l.hi.2.1
  let c := tU r.Ph l.hi.2.2.1
  if b = 0 ∧ c = 0 then (true, 0) else
    addE (addE (termU a (mulD r.Pl l.lo.1) (a + b + c)) (termU b (mulD r.Ql l.lo.2.1) (a + b + c)))
      (termU c (mulD r.Pl l.lo.2.2.1) (a + b + c))

/-- The bounds summed over the stopping tree below a context `H`. -/
def sumE (r : Prm) : Nat → (Lf → Lf) → Bool × Nat
  | 0, H => leafE r (H (base r))
  | 1, H => addE (leafE r (H (gA r (base r)))) (leafE r (H (gB r (base r))))
  | m + 2, H => addE (sumE r (m + 1) (fun l => H (gA r l))) (sumE r m (fun l => H (gB r l)))

theorem sumE_18 (r : Prm) (H : Lf → Lf) :
    sumE r 18 H = addE (sumE r 17 (fun l => H (gA r l))) (sumE r 16 (fun l => H (gB r l))) := rfl
theorem sumE_17 (r : Prm) (H : Lf → Lf) :
    sumE r 17 H = addE (sumE r 16 (fun l => H (gA r l))) (sumE r 15 (fun l => H (gB r l))) := rfl
theorem sumE_16 (r : Prm) (H : Lf → Lf) :
    sumE r 16 H = addE (sumE r 15 (fun l => H (gA r l))) (sumE r 14 (fun l => H (gB r l))) := rfl
theorem sumE_15 (r : Prm) (H : Lf → Lf) :
    sumE r 15 H = addE (sumE r 14 (fun l => H (gA r l))) (sumE r 13 (fun l => H (gB r l))) := rfl

/-- Enclosures of the golden law, as in the upper certificate. -/
def gPrm : Prm := ⟨Cert.Pl, Cert.Ph, Cert.Ql, Cert.Qh, Cert.C2l, Cert.C2h, Cert.C5l, Cert.C5h⟩

theorem gpart1 : sumE gPrm 17 (fun l => gA gPrm l) = (true, 0) := by
  decide +kernel

theorem gpart2 : sumE gPrm 15 (fun l => gB gPrm (gA gPrm l)) =
    (true, 320415559987188400289185) := by
  decide +kernel

theorem gpart3 : sumE gPrm 14 (fun l => gB gPrm (gB gPrm l)) =
    (true, 164283337191276575067039) := by
  decide +kernel

/-- **The kernel evaluation at the golden law.** -/
theorem gtotal : sumE gPrm 18 (fun l => l) = (true, 484698897178464975356224) := by
  rw [sumE_18, sumE_16, gpart1, gpart2, gpart3]
  rfl

end Okamoto.Golden.LCert
