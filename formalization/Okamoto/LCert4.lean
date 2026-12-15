import Okamoto.LCert1
/-!
# Corollary 15: the integer computation of the lower bound for the conditional entropy

For every stopping word `v` and state `ℓ` the masses `t_i = p_i m_ℓ (A_v e_ℓ)_i` are enclosed
by propagating the first three rows of `A_v` along the stopping tree, from the first letter to
the last.  Each term `t_i log(T/t_i)` is bounded below with a lower bound of the logarithm by
the partial sums of the `2 artanh` series.  Only the subtree below `B` is evaluated, since on
the cells below `A` two of the three masses vanish.
-/
namespace Okamoto.Golden.LCert
open Okamoto.Golden.Cert (S mulU mulD V7 v7get divU)

/-- Row update for `A`. -/
def rowA (P Q : Nat) (m : Nat → Nat → Nat) (r : V7) : V7 :=
  (m P r.1 + m P r.2.2.2.2.2.1 + r.2.2.2.2.2.2, m Q r.1, m P r.1, m P r.2.2.2.2.2.1,
    m Q r.2.2.2.2.2.1, m P r.2.2.2.1, r.2.2.2.2.1)

/-- Row update for `B`. -/
def rowB (P Q : Nat) (m : Nat → Nat → Nat) (r : V7) : V7 :=
  (m P (m P r.1) + r.2.1 + m P (m P r.2.2.1), m P (m Q r.2.2.1), m P (m P r.2.2.1),
    m P (m P r.1), m P (m Q r.1), 0, 0)

abbrev V3 := V7 × V7 × V7

/-- Enclosures of the first three rows. -/
structure Rw where
  lo : V3
  hi : V3

def map3 (f : V7 → V7) (R : V3) : V3 := (f R.1, f R.2.1, f R.2.2)

def hA (r : Prm) (R : Rw) : Rw :=
  ⟨map3 (rowA r.Pl r.Ql mulD) R.lo, map3 (rowA r.Ph r.Qh mulU) R.hi⟩
def hB (r : Prm) (R : Rw) : Rw :=
  ⟨map3 (rowB r.Pl r.Ql mulD) R.lo, map3 (rowB r.Ph r.Qh mulU) R.hi⟩

/-- `⌊0.69314718055 · 2^80⌋`, below `2^80 log 2`. -/
def L2L : Nat := 837963523359978099981359

/-- Partial sums of the `2 artanh` series, rounded down. -/
def serL : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, j, t, w => 2 * t / (2 * j + 1) + serL n (j + 1) (mulD t w) w

/-- Number of series terms for the lower bound. -/
def NL : Nat := 8

/-- Lower bound of `2^80 log(a/b)` for `b ≤ a`. -/
def logL (a b : Nat) : Nat :=
  let k := Nat.log2 (a / b)
  let d := b * 2 ^ k
  let z := (a - d) * S / (a + d)
  k * L2L + serL NL 0 z (z * z / S)

/-- Lower bound of `2^80 t log(T/t)` from `t ≥ tl`, `t ≤ th`, `T ≥ Tl`. -/
def termL (tl th Tl : Nat) : Nat :=
  if tl = 0 ∨ th = 0 ∨ Tl < th then 0 else mulD tl (logL Tl th)

def Ml (r : Prm) : V7 := (S, S, r.C2l, r.C2l, S, r.C5l, S)
def Mh (r : Prm) : V7 := (S, S, r.C2h, r.C2h, S, r.C5h, S)

/-- The bound for one state of one cell. -/
def stateL (r : Prm) (R : Rw) (l : Fin 7) : Nat :=
  let a := mulD r.Pl (mulD (v7get (Ml r) l) (v7get R.lo.1 l))
  let b := mulD r.Ql (mulD (v7get (Ml r) l) (v7get R.lo.2.1 l))
  let c := mulD r.Pl (mulD (v7get (Ml r) l) (v7get R.lo.2.2 l))
  termL a (tU r.Ph (tU (v7get (Mh r) l) (v7get R.hi.1 l))) (a + b + c) +
    termL b (tU r.Qh (tU (v7get (Mh r) l) (v7get R.hi.2.1 l))) (a + b + c) +
    termL c (tU r.Ph (tU (v7get (Mh r) l) (v7get R.hi.2.2 l))) (a + b + c)

def leafL (r : Prm) (R : Rw) : Nat :=
  stateL r R 0 + stateL r R 1 + stateL r R 2 + stateL r R 3 + stateL r R 4 + stateL r R 5 +
    stateL r R 6

/-- The identity rows. -/
def R0 : Rw := ⟨((S, 0, 0, 0, 0, 0, 0), (0, S, 0, 0, 0, 0, 0), (0, 0, S, 0, 0, 0, 0)),
  ((S, 0, 0, 0, 0, 0, 0), (0, S, 0, 0, 0, 0, 0), (0, 0, S, 0, 0, 0, 0))⟩

/-- The bounds summed over the stopping tree, the rows of the prefix given by `H`. -/
def sumL (r : Prm) : Nat → (Rw → Rw) → Nat
  | 0, H => leafL r (H R0)
  | 1, H => leafL r (hA r (H R0)) + leafL r (hB r (H R0))
  | m + 2, H => sumL r (m + 1) (hA r ∘ H) + sumL r m (hB r ∘ H)

/-- The uniform law `p = 1/3`. -/
def uPrm : Prm := ⟨402975273204876391568725, 402975273204876391568726, 402975273204876391568725,
  402975273204876391568726, 302231454903657293676544, 302231454903657293676544,
  906694364710971881029632, 906694364710971881029632⟩

theorem cong2 {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h1 : a = a') (h2 : b = b') :
    f a b = f a' b' := by
  subst h1; subst h2; rfl

theorem sumL_16 (r : Prm) (H : Rw → Rw) :
    sumL r 16 H = sumL r 15 (hA r ∘ H) + sumL r 14 (hB r ∘ H) := rfl
theorem sumL_15 (r : Prm) (H : Rw → Rw) :
    sumL r 15 H = sumL r 14 (hA r ∘ H) + sumL r 13 (hB r ∘ H) := rfl
theorem sumL_14 (r : Prm) (H : Rw → Rw) :
    sumL r 14 H = sumL r 13 (hA r ∘ H) + sumL r 12 (hB r ∘ H) := rfl

/-- `sumE` with the context composed on the right. -/
theorem sumE_ss (r : Prm) (m : Nat) (H : Lf → Lf) :
    sumE r (m + 2) H = addE (sumE r (m + 1) (H ∘ gA r)) (sumE r m (H ∘ gB r)) := rfl

/-- The law `p = 53/125`. -/
def rPrm : Prm := ⟨512584547516602770075418, 512584547516602770075419, 183756724581423634555338,
  183756724581423634555339, 359961058649299698086670, 359961058649299698086671,
  848964760965329476619505, 848964760965329476619506⟩

theorem lchunk1 : sumL uPrm 13 (hA uPrm ∘ (hA uPrm ∘ (hA uPrm ∘ hB uPrm))) =
    69445139523828191604097 := by
  decide +kernel

theorem lchunk2 : sumL uPrm 12 (hB uPrm ∘ (hA uPrm ∘ (hA uPrm ∘ hB uPrm))) =
    70446471590702793818315 := by
  decide +kernel

theorem lchunk3 : sumL uPrm 13 (hB uPrm ∘ (hA uPrm ∘ hB uPrm)) =
    147798497792989866486281 := by
  decide +kernel

theorem lchunk4 : sumL uPrm 13 (hA uPrm ∘ (hB uPrm ∘ hB uPrm)) =
    114681967785089392055247 := by
  decide +kernel

theorem lchunk5 : sumL uPrm 12 (hB uPrm ∘ (hB uPrm ∘ hB uPrm)) =
    25209643329441593367168 := by
  decide +kernel

/-- **The kernel evaluation of the lower bound at the uniform law.** -/
theorem ulow_total : sumL uPrm 16 (hB uPrm) = 427581720022051837331108 := by
  have e : sumL uPrm 16 (hB uPrm) =
      (sumL uPrm 13 (hA uPrm ∘ (hA uPrm ∘ (hA uPrm ∘ hB uPrm))) +
        sumL uPrm 12 (hB uPrm ∘ (hA uPrm ∘ (hA uPrm ∘ hB uPrm))) +
        sumL uPrm 13 (hB uPrm ∘ (hA uPrm ∘ hB uPrm))) +
      (sumL uPrm 13 (hA uPrm ∘ (hB uPrm ∘ hB uPrm)) +
        sumL uPrm 12 (hB uPrm ∘ (hB uPrm ∘ hB uPrm))) :=
    (sumL_16 uPrm (hB uPrm)).trans (cong2 HAdd.hAdd
      ((sumL_15 uPrm (hA uPrm ∘ hB uPrm)).trans (cong2 HAdd.hAdd
        (sumL_14 uPrm (hA uPrm ∘ (hA uPrm ∘ hB uPrm))) rfl))
      (sumL_14 uPrm (hB uPrm ∘ hB uPrm)))
  exact e.trans ((cong2 HAdd.hAdd (cong2 HAdd.hAdd (cong2 HAdd.hAdd lchunk1 lchunk2)
    lchunk3) (cong2 HAdd.hAdd lchunk4 lchunk5)).trans rfl)

theorem uE1 : sumE uPrm 17 (id ∘ gA uPrm) = (true, 0) := by
  decide +kernel

theorem uE2 : sumE uPrm 15 ((id ∘ gB uPrm) ∘ gA uPrm) = (true, 287690764966281885223829) := by
  decide +kernel

theorem uE3 : sumE uPrm 14 ((id ∘ gB uPrm) ∘ gB uPrm) = (true, 139892267170605389658165) := by
  decide +kernel

/-- **The kernel evaluation of the upper bound at the uniform law.** -/
theorem uup_total : sumE uPrm 18 id = (true, 427583032136887274881994) :=
  (sumE_ss uPrm 16 id).trans ((cong2 addE uE1 ((sumE_ss uPrm 14 (id ∘ gB uPrm)).trans
    (cong2 addE uE2 uE3))).trans rfl)

theorem rE1 : sumE rPrm 17 (id ∘ gA rPrm) = (true, 0) := by
  decide +kernel

theorem rE2 : sumE rPrm 15 ((id ∘ gB rPrm) ∘ gA rPrm) = (true, 318959973636168636966165) := by
  decide +kernel

theorem rE3 : sumE rPrm 14 ((id ∘ gB rPrm) ∘ gB rPrm) = (true, 164093146252598787760312) := by
  decide +kernel

/-- **The kernel evaluation of the upper bound at `p = 53/125`.** -/
theorem rup_total : sumE rPrm 18 id = (true, 483053119888767424726477) :=
  (sumE_ss rPrm 16 id).trans ((cong2 addE rE1 ((sumE_ss rPrm 14 (id ∘ gB rPrm)).trans
    (cong2 addE rE2 rE3))).trans rfl)

end Okamoto.Golden.LCert
