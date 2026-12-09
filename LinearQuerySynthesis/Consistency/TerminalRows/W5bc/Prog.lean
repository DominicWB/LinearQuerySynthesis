import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Gadgets
set_option autoImplicit false

/-!
# The row numbers, generic layer (numbers and programs)

* the derived numbers (`M = 2^K`, `cS`, `low`, `bigQ`, `Aq = size bigQ`, `A`, `cl = size (P-1)`,
 `tD = 2 Aq`, the row word width `W`), as in `RecordRowKinds` and the package's `RowT`;
* `rowNums`, `preList`, `mgL`: the three outputs;
* `derP T`: the common derivation (TwinNum's `powG`, `sizeG`, `letsP`) from the twelve numbers to the
 85-entry environment `e85`, then `T`; the tails `numsT`, `preT`, `mgT`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5bc

open TN

/-- The twelve inputs. -/
structure Inp where
  (L K K₁ K₂ Q Bb P s k D ci qQ : ℕ)

namespace Inp

variable (I : Inp)

def cS : ℕ := 2 ^ I.K₁ * (2 ^ I.K₂ * 2 ^ I.K₁) * I.Q
def cWB : ℕ := I.cS * 2
def cWc : ℕ := 2 * I.cS
def cMA : ℕ := (I.L + 1) * I.k
def low : ℕ := I.cWB * I.cWc * I.cMA
def X : ℕ := I.k + I.s + I.L
def bigQ : ℕ := I.low + 2 ^ I.K + (2 ^ I.qQ * (I.X + 1) + I.X + I.L + I.s) +
  2 ^ I.Bb * ((2 ^ I.qQ + 1) * (2 ^ I.qQ + 1))
def xA : ℕ := (I.L + 2) * 2 ^ I.K + (2 * I.L + 2) * I.P * I.P
def E : ℕ := I.Bb + I.D + I.D + 4
def EA : ℕ := 3 * I.K + 3
def Aq : ℕ := I.bigQ.size
def A : ℕ := I.xA.size
def cl : ℕ := (I.P - 1).size
def tD : ℕ := 2 * I.Aq
def W : ℕ := 2 + (2 * I.A + I.cl + 4) + 25 * (I.A + I.cl) + (I.Aq + 4) + (3 * (I.qQ + 14) + 34 + 8) +
  (2 * I.Aq) * (11 * I.L + 26) + I.K₁ + I.K₂
/-- `RowT.mg tD m`. -/
def mg (m : ℕ) : ℕ := (2 ^ I.tD + m - 1) / m

def divs (j : ℕ) : ℕ :=
  I.ci * (if j = 0 then 1 else if j = 1 then I.low * (2 ^ I.K) ^ I.L else I.low * (2 ^ I.K) ^ (j - 2))
def inMod (j : ℕ) : ℕ := if j = 0 then I.low else 2 ^ I.K

/-- **The row numbers**: `W`, `A`, then divisor and modulus of each of the `L + 2` reads. -/
def rowNums : List ℕ := [I.W, I.A] ++ (List.range (I.L + 2)).flatMap fun j => [I.divs j, I.inMod j]

/-- **The division constants** `RowT.mgL`. -/
def mgL : List ℕ := (List.range I.L).map fun j => I.mg (j + 1)

def nA : ℕ := 15 + I.L
def oC : ℕ := I.nA + 2 * (I.X + 1)
def oD : ℕ := I.oC + 2 * I.X
def o : ℕ := 3 + I.s + (I.K₁ + I.K₂ + 0 + 1)

/-- **The prefix numbers**: `RowT.prms` at the used indices, `0` elsewhere. -/
def preList : List ℕ :=
  [I.W, I.k, I.s, I.L, I.qQ, 2 ^ I.Bb, 0, 0, 0, 0, I.cWB, 0, I.cMA, I.tD, 2 ^ I.qQ, I.X, I.nA, I.nA,
    I.oC, I.oD, I.oD + 9, I.mg I.cWB, I.mg I.cWc, I.mg I.cMA, I.mg I.k, I.K₂ + I.K₁, I.X - 1,
    2 ^ I.qQ + 1, 0, 1, 2, 2 + I.s, I.o, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, I.o + I.oD]

/-- The parameters as integers. -/
def V : List ℤ := [I.L, I.K, I.K₁, I.K₂, I.Q, I.Bb, I.P, I.s, I.k, I.D, I.ci, I.qQ]

/-- A bound of every number the programs compute. -/
def Big : ℕ := 2 ^ I.tD + 2 ^ I.EA + I.W + 16 * 2 ^ I.D + 2 ^ I.Bb + 64

/-- The facts the programs use (all hold at the scheduled configuration, `Bridge.lean`). -/
structure Ok : Prop where
  q : I.Q = 2 ^ I.qQ
  p2 : 2 ≤ I.P
  pK : I.P ≤ 2 ^ I.K
  LK : I.L < 2 ^ I.K
  k1 : 1 ≤ I.k
  c1 : 1 ≤ I.ci
  card : (I.k + I.s + I.L) * (I.low * 2 ^ I.K * (2 ^ I.K) ^ I.L) * I.ci ≤ 2 ^ I.D

end Inp

/-! ## Programs -/

abbrev av (i : ℕ) : Atom := .var i
abbrev al (z : ℤ) : Atom := .lit z

/-- Levels 20-54: `cS`, `low`, `X`, `bigQ`, its size bound `E`, `xA`, `EA`, `P - 1`. -/
def L1 : List Stp :=
  [(.mul, av 16, av 14), (.mul, av 14, av 20), (.mul, av 21, av 4), (.mul, av 22, al 2), (.mul, al 2, av 22),
   (.add, av 0, al 1), (.mul, av 25, av 8), (.mul, av 23, av 24), (.mul, av 27, av 26), (.add, av 8, av 7),
   (.add, av 29, av 0), (.add, av 30, al 1), (.mul, av 4, av 31), (.add, av 32, av 30), (.add, av 33, av 0),
   (.add, av 34, av 7), (.add, av 4, al 1), (.mul, av 36, av 36), (.mul, av 18, av 37), (.add, av 28, av 12),
   (.add, av 39, av 35), (.add, av 40, av 38), (.add, av 5, av 9), (.add, av 42, av 9), (.add, av 43, al 4),
   (.add, av 0, al 2), (.mul, av 45, av 12), (.mul, al 2, av 0), (.add, av 47, al 2), (.mul, av 48, av 6),
   (.mul, av 49, av 6), (.add, av 46, av 50), (.mul, al 3, av 1), (.add, av 52, al 3), (.sub, av 6, al 1)]

/-- Levels 64-84: the row word width `W` (83) and `card i · low` (84). -/
def L3 : List Stp :=
  [(.mul, al 2, av 58), (.add, av 64, av 60), (.add, av 65, al 4), (.add, av 58, av 60), (.mul, al 25, av 67),
   (.add, av 56, al 4), (.add, av 11, al 14), (.mul, al 3, av 70), (.add, av 71, al 34), (.add, av 72, al 8),
   (.mul, al 11, av 0), (.add, av 74, al 26), (.mul, av 61, av 75), (.add, al 2, av 66), (.add, av 77, av 68),
   (.add, av 78, av 69), (.add, av 79, av 73), (.add, av 80, av 76), (.add, av 81, av 2), (.add, av 82, av 3),
   (.mul, av 10, av 28)]

/-- **The derivation**, then `T` at level 85. -/
def derP (T : LProg) : LProg :=
  powG 12 (av 1) (powG 14 (av 2) (powG 16 (av 3) (powG 18 (av 5) (letsP L1
    (sizeG 55 (av 41) (av 44) (sizeG 57 (av 51) (av 53) (sizeG 59 (av 54) (av 1)
      (letsP [(.mul, al 2, av 56)] (powG 62 (av 61) (letsP L3 T))))))))))

/-- `card i · low · 2^(K e)` for `e` at level `d - 1`, then its value and `M`. -/
def powOut (d : ℕ) : LProg :=
  .bind .mul (av 1) (av (d - 1)) (powG (d + 1) (av d) (.bind .mul (av 84) (av (d + 1)) (outsP [av (d + 3), av 12])))

/-- **Row numbers**: `W, A, card i, low`, the read `j = 1`, then the reads `j = 2, …, L + 1`. -/
def numsT : LProg :=
  .seq (outsP [av 83, av 58, av 10, av 28])
    (.seq (.bind .add (av 0) (al 0) (powOut 86)) (.loop (av 0) (powOut 86)))

/-- **Division constants**: `(2^tD + j) / (j + 1)`, `j < L`. -/
def mgT : LProg :=
  .loop (av 0) (.bind .add (av 62) (av 85) (.bind .add (av 85) (al 1) (.bind .div (av 86) (av 87) (outsP [av 88]))))

/-- Levels 85-111: the remaining prefix numbers. -/
def L4 : List Stp :=
  [(.add, av 0, al 15), (.add, av 30, al 1), (.mul, al 2, av 86), (.add, av 85, av 87), (.mul, al 2, av 30),
   (.add, av 88, av 89), (.add, av 90, al 9), (.add, av 62, av 23), (.sub, av 92, al 1), (.div, av 93, av 23),
   (.add, av 62, av 24), (.sub, av 95, al 1), (.div, av 96, av 24), (.add, av 62, av 26), (.sub, av 98, al 1),
   (.div, av 99, av 26), (.add, av 62, av 8), (.sub, av 101, al 1), (.div, av 102, av 8), (.add, av 3, av 2),
   (.sub, av 30, al 1), (.add, al 2, av 7), (.add, av 2, av 3), (.add, al 3, av 7), (.add, av 107, al 1),
   (.add, av 108, av 109), (.add, av 110, av 90)]

/-- The 47 written prefix numbers. -/
def preAt : List Atom :=
  [av 83, av 8, av 7, av 0, av 11, av 18, al 0, al 0, al 0, al 0, av 23, al 0, av 26, av 61, av 4, av 30, av 85,
   av 85, av 88, av 90, av 91, av 94, av 97, av 100, av 103, av 104, av 105, av 36, al 0, al 1, al 2, av 106,
   av 110, al 0, al 0, al 0, al 0, al 0, al 0, al 0, al 0, al 0, al 0, al 0, al 0, al 0, av 111]

/-- **Prefix numbers.** -/
def preT : LProg := letsP L4 (outsP preAt)

/-- The three twins on the twelve numbers. -/
def numsP : LProg := derP numsT
def preP : LProg := derP preT
def mgP : LProg := derP mgT

end W5bc

end LP

end IBC

end LinearQuerySynthesis
