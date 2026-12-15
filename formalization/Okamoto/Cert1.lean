/-!
# Theorem 10, upper certificate: the integer computation

All quantities of the stopping certificate at cost `18` are enclosed on the grid `2^{-80}`:
the seven conditional masses of each of the `6765` stopping cells from below and above, its
length from above, the weighted mass `R` from below and `√(|I|/R)` from above.  The sums
`C_i` are accumulated over a tree with the same recursion as the partition, split into
eight subtrees, each evaluated by the kernel.
-/
namespace Okamoto.Golden.Cert

/-- The grid scale `2^80`. -/
def S : Nat := 2 ^ 80

/-- Product on the grid, rounded up. -/
def mulU (A X : Nat) : Nat := A * X / S + 1
/-- Product on the grid, rounded down. -/
def mulD (A X : Nat) : Nat := A * X / S
abbrev V7 := Nat × Nat × Nat × Nat × Nat × Nat × Nat
def Ph : Nat := 507532774987061984981821
def Pl : Nat := 507532774987061984981820
def Qh : Nat := 193860269640505204742535
def Ql : Nat := 193860269640505204742534
def Gh : Nat := 747157246399165135975325
def G2h : Nat := 461768573215464038730852
def C2l : Nat := 357462439182753211026642
def C2h : Nat := 357462439182753211026643
def C5l : Nat := 851463380431875963679533
def C5h : Nat := 851463380431875963679534

/-- The step `A` on an integer column. -/
def stA (P Q : Nat) (m : Nat → Nat → Nat) (x : V7) : V7 :=
  (m P x.1 + m Q x.2.1 + m P x.2.2.1, 0, 0, m P x.2.2.2.2.2.1, x.2.2.2.2.2.2,
    m P x.2.2.2.1 + m Q x.2.2.2.2.1 + m P x.1, x.1)

/-- The step `B` on an integer column. -/
def stB (P Q : Nat) (m : Nat → Nat → Nat) (x : V7) : V7 :=
  (m P (m P (x.2.2.2.1 + x.1)) + m P (m Q x.2.2.2.2.1), x.1,
    m P (m P x.1 + m Q x.2.1 + m P x.2.2.1), 0, 0, 0, 0)

structure Leaf where
  lo : V7
  hi : V7
  len : Nat

def colLo : V7 := (S, S, C2l, C2l, S, C5l, S)
def colHi : V7 := (S, S, C2h, C2h, S, C5h, S)
def base : Leaf := ⟨colLo, colHi, S⟩
def fA (l : Leaf) : Leaf := ⟨stA Pl Ql mulD l.lo, stA Ph Qh mulU l.hi, mulU Gh l.len⟩
def fB (l : Leaf) : Leaf := ⟨stB Pl Ql mulD l.lo, stB Ph Qh mulU l.hi, mulU G2h l.len⟩

/-- Coordinates of an integer column. -/
def v7get (x : V7) : Fin 7 → Nat := fun i =>
  match i with
  | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2.1 | 4 => x.2.2.2.2.1 | 5 => x.2.2.2.2.2.1 | 6 => x.2.2.2.2.2.2

def U : Fin 7 → Nat := fun i =>
  match i with
  | 0 => 56472 | 1 => 327 | 2 => 20359 | 3 => 15360 | 4 => 0 | 5 => 7482 | 6 => 0

/-- Division, rounded up. -/
def divU (a b : Nat) : Nat := a / b + 1

-- ceiling square root: Newton from above, verified
def nsqrt : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | fuel+1, N, r => let r' := (r + N / r) / 2; if r' < r then nsqrt fuel N r' else r
def csqrt (N : Nat) : Nat :=
  let r := nsqrt 12 N (2 ^ (Nat.log2 N / 2 + 1))
  let r := if r * r < N then r + 1 else r
  if N ≤ r * r then r else N

def Yh (l : Leaf) (i : Fin 7) : Nat := divU (v7get l.hi i * S) (v7get colLo i)
def Yl (l : Leaf) (i : Fin 7) : Nat := v7get l.lo i * S / v7get colHi i
def Rl (l : Leaf) : Nat :=
  (U 0 * Yl l 0 + U 1 * Yl l 1 + U 2 * Yl l 2 + U 3 * Yl l 3 + U 4 * Yl l 4 + U 5 * Yl l 5 +
    U 6 * Yl l 6) / 100000

structure Acc where
  ok : Bool
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  deriving DecidableEq

def Acc.add (a b : Acc) : Acc :=
  ⟨a.ok && b.ok, a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5,
    a.c6 + b.c6⟩

def leafAcc (l : Leaf) : Acc :=
  let R := Rl l
  let T := csqrt (divU (l.len * S * S) R)
  ⟨0 < R, divU (Yh l 0 * T) S, divU (Yh l 1 * T) S, divU (Yh l 2 * T) S, divU (Yh l 3 * T) S,
    divU (Yh l 4 * T) S, divU (Yh l 5 * T) S, divU (Yh l 6 * T) S⟩

/-- The certificate sums over the stopping tree below a context `H`. -/
def sumT : Nat → (Leaf → Leaf) → Acc
  | 0, H => leafAcc (H base)
  | 1, H => (leafAcc (H (fA base))).add (leafAcc (H (fB base)))
  | m + 2, H => (sumT (m + 1) (fun l => H (fA l))).add (sumT m (fun l => H (fB l)))


theorem sumT_18 (H : Leaf → Leaf) :
    sumT 18 H = (sumT 17 (fun l => H (fA l))).add (sumT 16 (fun l => H (fB l))) := rfl

theorem sumT_17 (H : Leaf → Leaf) :
    sumT 17 H = (sumT 16 (fun l => H (fA l))).add (sumT 15 (fun l => H (fB l))) := rfl

theorem sumT_16 (H : Leaf → Leaf) :
    sumT 16 H = (sumT 15 (fun l => H (fA l))).add (sumT 14 (fun l => H (fB l))) := rfl

theorem sumT_15 (H : Leaf → Leaf) :
    sumT 15 H = (sumT 14 (fun l => H (fA l))).add (sumT 13 (fun l => H (fB l))) := rfl

theorem chunk0 : sumT 14 (fun l => fA (fA (fA (fA l)))) =
    ⟨true, 59010142123703337289741, 1571, 1571, 676817709146487177163749, 334809506643159421755582, 439956032395264690793095, 140560152857699447415695⟩ := by
  decide +kernel

theorem chunk1 : sumT 13 (fun l => fA (fA (fA (fB l)))) =
    ⟨true, 82600873184097145346333, 947, 947, 279353345608196795202313, 468657701943628950214645, 231081250658742962833741, 196752472424099649857841⟩ := by
  decide +kernel

theorem chunk2 : sumT 14 (fun l => fA (fA (fB l))) =
    ⟨true, 202455333656422380537830, 1586, 1586, 205762053506594008117293, 345197122782455255504783, 287450389295427751400925, 482241723565897584247552⟩ := by
  decide +kernel

theorem chunk3 : sumT 14 (fun l => fA (fB (fA l))) =
    ⟨true, 293755669542374724730221, 1509, 1509, 4838, 1509, 166873033903203378867873, 279954880852308808188486⟩ := by
  decide +kernel

theorem chunk4 : sumT 13 (fun l => fA (fB (fB l))) =
    ⟨true, 171826941124641346271560, 1028, 1028, 3303, 1028, 36572059091462375178098, 61355188468694835960806⟩ := by
  decide +kernel

theorem chunk5 : sumT 14 (fun l => fB (fA (fA l))) =
    ⟨true, 209593188205492607070867, 352321229039038981086784, 210008527871554575490409, 1664, 1664, 1664, 1664⟩ := by
  decide +kernel

theorem chunk6 : sumT 13 (fun l => fB (fA (fB l))) =
    ⟨true, 83278520280581411631903, 472502510342436921508833, 281645125056128904410171, 956, 956, 956, 956⟩ := by
  decide +kernel

theorem chunk7 : sumT 14 (fun l => fB (fB l)) =
    ⟨true, 59417692369444014044713, 337121849772628417228888, 670292568714317158829892, 1557, 1557, 1557, 1557⟩ := by
  decide +kernel

/-- **The certificate total.** -/
theorem sumT_total : sumT 18 (fun l => l) = ⟨true, 1161938360486756966923168, 1161945589154104319831146, 1161946221642000638737113, 1161933108261277980495673, 1148664331369243627481724, 1161932765344101159077909, 1160864418168700325674557⟩ := by
  simp only [sumT_18, sumT_17, sumT_16, sumT_15, chunk0, chunk1, chunk2, chunk3,
    chunk4, chunk5, chunk6, chunk7]
  decide +kernel

/-- The bound `0.9612` on the grid. -/
def bound : Nat := 9612 * S / 10000

theorem total_le : ∀ c ∈ [1161938360486756966923168, 1161945589154104319831146, 1161946221642000638737113, 1161933108261277980495673, 1148664331369243627481724, 1161932765344101159077909, 1160864418168700325674557], c ≤ bound := by decide

end Okamoto.Golden.Cert
