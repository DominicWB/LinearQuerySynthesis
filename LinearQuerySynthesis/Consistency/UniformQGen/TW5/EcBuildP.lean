import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcPH
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcBridge

set_option autoImplicit false

/-!
Over the levels `0 J, 1 jW, 2 cE, 3 K, 4 q, 5 KW, 6 G, 7 S, 8 A, 9 nT, 10 a, 11 Lin, 12 cW, 13 cW + KE,
14 resp` (`bA`), `buildP ec` pushes the powers `2^0 … 2^jW`, the full rows of the `nT` tag codes
(`2 A` cells each: the address bit and its code, `codeZ`), the index (`[start, A]` per code) and runs
`ec` with the start of the index at level `25` (the heap length after the rows at `16`, the heap
length at entry at `15`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- One power: `2^(i+1)` from `2^i` (depth `17`, `i` at `16`, the base at `15`). -/
def pwB : LProg := .bind .add (v 15) (v 16) (.hget (v 17) (.bind .mul (v 18) (c 2) (.push (v 19))))

/-- The powers `2^0, …, 2^jW` (depth `16`). -/
def pw2P : LProg := .seq (.push (c 1)) (.loop (v 1) pwB)

/-- **The code of an address bit** over `cArgs` (`0 jW, 1 K, 2 h0, 3 jW + 3, 4 3K, 5 3K + q, 6 j, 7 k,
8 off, 9 z, 10 c2, 11 c3, 12 c4, 13 s4, 14 a`): pushes `codeQ`. -/
def codeP : LProg :=
  .bind .lt (v 14) (v 0) (.ite (v 15)
    (.bind .add (v 2) (v 14) (.hget (v 16) (.bind .div (v 6) (v 17) (.bind .mod (v 18) (c 2) (.push (v 19))))))
    (.bind .lt (v 14) (v 3) (.ite (v 16)
      (.bind .sub (v 14) (v 0) (.bind .mul (v 17) (v 17) (.bind .add (v 18) (v 17) (.bind .add (v 19) (c 2)
        (.bind .div (v 20) (c 2) (.bind .div (v 7) (v 21) (.bind .mod (v 22) (c 2) (.push (v 23)))))))))
      (.bind .sub (v 14) (v 3) (.bind .lt (v 17) (v 1) (.ite (v 18)
        (.bind .add (v 17) (v 8) (.push (v 19)))
        (.bind .lt (v 17) (v 4) (.ite (v 19)
          (.bind .add (v 17) (v 10) (.bind .mul (v 9) (v 20) (.push (v 21))))
          (.bind .lt (v 17) (v 5) (.ite (v 20)
            (.bind .add (v 17) (v 11) (.push (v 21)))
            (.bind .sub (v 17) (v 13) (.bind .add (v 21) (v 12) (.push (v 22))))))))))))))

/-- One cell pair of a row (depth `43`, `a` at `42`): the address bit, its code. -/
def cellP : LProg :=
  .seq (.push (v 42)) (codeP.call 15 43
    [v 11, v 2, v 10, v 12, v 13, v 14, v 16, v 17, v 20, v 26, v 27, v 34, v 39, v 41, v 42])

/-- **One row** over `rArgs` (`0 J, 1 cE, 2 K, 3 q, 4 KW, 5 G, 6 S, 7 A, 8 g1, 9 g2, 10 h0, 11 jW,
12 jW + 3, 13 3K, 14 3K + q, 15 c`): its constants, then its cells. -/
def rowP : LProg :=
  .bind .div (v 15) (c 8) (.bind .mod (v 15) (c 8) (.bind .sub (v 0) (v 16) (.bind .mul (v 18) (v 1)
  (.bind .add (v 19) (c 2) (.bind .eq (v 17) (c 2) (.bind .eq (v 17) (c 3) (.bind .add (v 21) (v 22)
  (.bind .mul (v 23) (v 6) (.bind .eq (v 16) (c 0) (.bind .sub (c 1) (v 25) (.bind .add (v 5) (v 20)
  (.bind .add (v 8) (v 24) (.bind .mul (v 26) (v 28) (.bind .add (v 2) (c 2) (.bind .mul (v 25) (v 30)
  (.bind .add (v 4) (v 20) (.bind .add (v 32) (v 29) (.bind .add (v 33) (v 31) (.bind .add (v 9) (v 24)
  (.bind .mul (v 26) (v 35) (.bind .mul (v 25) (c 2) (.bind .add (v 36) (v 37) (.bind .add (v 38) (v 20)
  (.bind .mul (v 25) (v 2) (.bind .add (v 40) (v 3) (.loop (v 7) cellP))))))))))))))))))))))))))

/-- One index entry (depth `27`, the tag code at `26`): the start of its row and `A`. -/
def idxP : LProg := .bind .mul (v 26) (v 24) (.bind .add (v 16) (v 27) (.seq (.push (v 28)) (.push (v 8))))

/-- The constants, the rows, the index, then `ec` (depth `17`). -/
def restP (ec : LProg) : LProg :=
  .bind .add (v 1) (c 3) (.bind .mul (v 3) (c 3) (.bind .add (v 18) (v 4) (.bind .mul (v 3) (c 2)
  (.bind .add (v 20) (v 6) (.bind .add (v 21) (c 1) (.bind .add (v 6) (c 1) (.bind .mul (v 8) (c 2)
  (.seq (.loop (v 9) (rowP.call 16 26 [v 0, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 22, v 23, v 15, v 1,
      v 17, v 18, v 19, v 25]))
    (.hlen (.seq (.loop (v 9) idxP) ec))))))))))

/-- **The builder** (depth `15`). -/
def buildP (ec : LProg) : LProg := .hlen (.seq pw2P (.hlen (restP ec)))

/-- The levels of the builder. -/
def bA (J jW cE K q KW G S A nT a Lin cW cWK resp : ℕ) : List ℤ :=
  [(J : ℤ), (jW : ℤ), (cE : ℤ), (K : ℤ), (q : ℤ), (KW : ℤ), (G : ℤ), (S : ℤ), (A : ℤ), (nT : ℤ), (a : ℤ),
    (Lin : ℤ), (cW : ℤ), (cWK : ℤ), (resp : ℤ)]

/-! ### The values -/

/-- **The value `codeP` pushes** (`codeP` over `cArgs`). -/
def codeQ (jW K q j k off z c2 c3 c4 s4 a : ℕ) : ℕ :=
  if a < jW then j / 2 ^ a % 2
  else if a < jW + 3 then k / (((a - jW) * (a - jW) + (a - jW) + 2) / 2) % 2
  else if a - (jW + 3) < K then a - (jW + 3) + off
  else if a - (jW + 3) < K * 3 then z * (a - (jW + 3) + c2)
  else if a - (jW + 3) < K * 3 + q then a - (jW + 3) + c3
  else a - (jW + 3) - s4 + c4

/-- The shift of the local-field codes of a depth-`j` tag, plus `2`. -/
def offZ (J cE j : ℕ) : ℕ := (J - j) * cE + 2

/-- `1` for the terminal depth. -/
def e0Z (j : ℕ) : ℕ := if j = 0 then 1 else 0

/-- The flag shift of the kinds `2, 3`. -/
def fZ (S k : ℕ) : ℕ := ((if k = 2 then 1 else 0) + (if k = 3 then 1 else 0)) * S

/-- **The code of the address bit `a` of the tag `(j, k)`, as `rowP` computes it.** -/
def codeZ (J jW cE K q KW G S j k a : ℕ) : ℕ :=
  codeQ jW K q j k (offZ J cE j) (1 - e0Z j) (G + offZ J cE j)
    (KW + offZ J cE j + (1 - e0Z j) * (K * 2 + G + 1 + fZ S k) + e0Z j * (K + 2))
    ((1 - e0Z j) * (G + 1 + fZ S k) + e0Z j * 2 + offZ J cE j) (e0Z j * K + q) a

/-- The full row of the tag code `c`. -/
def rowZ (J jW cE K q KW G S A c : ℕ) : List (ℕ × ℕ) :=
  (List.range A).map fun a => (a, codeZ J jW cE K q KW G S (c / 8) (c % 8) a)

/-- The powers. -/
def pwL (jW : ℕ) : List ℤ := (List.range (jW + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)

/-! ### Known answer -/

section KA

open Refined.RS.GenA2

/-- `J = 2, jW = 2, cE = 40, K = 2, q = 1, KW = 3, G = 5, r = 1` (`S = 12`, `A = 14`, `nT = 24`). -/
private def kaP : AP := ⟨2, 2, 40, 2, 1, 3, 1, 5⟩

private def kaEnv : List ℤ := bA 2 2 40 2 1 3 5 12 14 24 0 0 0 0 0

private def kaHeap : List ℤ := [7, 7, 7]

private def kaExpect : List ℤ :=
  kaHeap ++ pwL 2 ++ (List.range 24).flatMap (fun c => encRow (rowN kaP 14 (c / 8) (c % 8))) ++
    (List.range 24).flatMap (fun c => [((3 + 3 + 28 * c : ℕ) : ℤ), 14])


end KA

end TW5

end LP

end IBC

end LinearQuerySynthesis

