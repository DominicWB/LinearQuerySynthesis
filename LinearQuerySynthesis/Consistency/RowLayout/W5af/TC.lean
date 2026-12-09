import LinearQuerySynthesis.Gen.RowT
import LinearQuerySynthesis.Consistency.RowLayout.W3i.TwinLibE
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.Iface
set_option autoImplicit false

/-!
# Compiling the package let-program templates to list programs

The package writes the let-programs of the row records as **templates**, closed terms interpreted in an environment of parameters (`Gen.FqT.decT` is the
frequency decoder `FqC.QPar.Dec`, `Gen.RowT.preP` the row prefix `RwC.RPar.preE`). Here every
template is compiled, by structural recursion, to a list program (`IBC.LP.LProg`) that writes
the TwinLX encoding of the interpreted let-program (`TwinLX.encLEs`):

* `cN`, `cZ`: natural and integer expressions, in continuation-passing style: the value is bound at
  the last level and the continuation receives the new depth. Parameters `E.en i` are read from a
  heap table (address at level `Y.lP`), tables `E.tz t`, `E.tn t` through heap directories (levels
  `Y.lZ`, `Y.lN`: base address and length of table `t` at `2t`, `2t + 1`), loop variables from the
  levels `lvs` (default: the level `Y.l0`, holding `0`).
* `cT`: expression templates; writes `encWE` of the expression and pushes its operand code
  (`code`: the variable, or `-1`) on the heap.
* `cP`: program templates; writes `encLEs` of the let-program.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen

/-- Levels of the parameter table address and of the two table directories. -/
structure Lay where
  lP : ℕ
  lZ : ℕ
  lN : ℕ
  /-- A level holding `0` (the default of the loop-variable levels). -/
  l0 : ℕ

/-- The machine comparison of a template comparison. -/
def cmpOp : Cmp → Op
  | .lt => .lt
  | .le => .le
  | .eq => .eq

/-- Read the heap top: the value at level `d + 2`, the body at depth `d + 3`. -/
def rt1 (d : ℕ) (body : LProg) : LProg :=
  .hlen (.bind .sub (.var d) (.lit 1) (.hget (.var (d + 1)) body))

/-- A table read: the index at level `d - 1` (depth `d`), table `t` of the directory at level `lD`;
`0` outside the table. -/
def cTab (lD t d : ℕ) (K : ℕ → LProg) : LProg :=
  .bind .add (.var lD) (.lit (2 * t : ℕ)) (.hget (.var d)
  (.bind .add (.var lD) (.lit (2 * t + 1 : ℕ)) (.hget (.var (d + 2))
  (.bind .lt (.var (d - 1)) (.var (d + 3))
  (.ite (.var (d + 4))
    (.bind .add (.var (d + 1)) (.var (d - 1)) (.hget (.var (d + 5)) (K (d + 7))))
    (.bind .add (.lit 0) (.lit 0) (K (d + 6))))))))

/-- A binary operation on two values (continuation-passing). -/
def binP (o : Op) (Pa Pb : ℕ → (ℕ → LProg) → LProg) (d : ℕ) (K : ℕ → LProg) : LProg :=
  Pa d (fun d1 => Pb d1 (fun d2 => .bind o (.var (d1 - 1)) (.var (d2 - 1)) (K (d2 + 1))))

/-- The minimum of two values: `a - max (a - b) 0`. -/
def minP (Pa Pb : ℕ → (ℕ → LProg) → LProg) (d : ℕ) (K : ℕ → LProg) : LProg :=
  Pa d (fun d1 => Pb d1 (fun d2 => .bind .monus (.var (d1 - 1)) (.var (d2 - 1))
    (.bind .sub (.var (d1 - 1)) (.var d2) (K (d2 + 2)))))

/-- A conditional: the comparison `o` of two values selects `Pa` or `Pb`. -/
def iteP (o : Op) (Px Py Pa Pb : ℕ → (ℕ → LProg) → LProg) (d : ℕ) (K : ℕ → LProg) : LProg :=
  Px d (fun d1 => Py d1 (fun d2 => .bind o (.var (d1 - 1)) (.var (d2 - 1))
    (.ite (.var d2) (Pa (d2 + 1) K) (Pb (d2 + 1) K))))

variable (Y : Lay)

/-- **Natural-number expressions**: the value at level `d' - 1`, the continuation at depth `d'`. -/
def cN (lvs : List ℕ) : NE → ℕ → (ℕ → LProg) → LProg
  | .lit k, d, K => .bind .add (.lit k) (.lit 0) (K (d + 1))
  | .prm i, d, K => .bind .add (.var Y.lP) (.lit i) (.hget (.var d) (K (d + 2)))
  | .lv i, d, K => .bind .add (.var (lvs.getD i Y.l0)) (.lit 0) (K (d + 1))
  | .tab t i, d, K => cN lvs i d (fun d1 => cTab Y.lN t d1 K)
  | .add a b, d, K => binP .add (cN lvs a) (cN lvs b) d K
  | .sub a b, d, K => binP .monus (cN lvs a) (cN lvs b) d K
  | .mul a b, d, K => binP .mul (cN lvs a) (cN lvs b) d K
  | .div a b, d, K => binP .div (cN lvs a) (cN lvs b) d K
  | .mod a b, d, K => binP .mod (cN lvs a) (cN lvs b) d K
  | .min a b, d, K => minP (cN lvs a) (cN lvs b) d K
  | .ite c x y a b, d, K => iteP (cmpOp c) (cN lvs x) (cN lvs y) (cN lvs a) (cN lvs b) d K

/-- **Integer expressions** (the integer parameters `E.ez` are `0`). -/
def cZ (lvs : List ℕ) : ZE → ℕ → (ℕ → LProg) → LProg
  | .ofN a, d, K => cN Y lvs a d K
  | .prm _, d, K => .bind .add (.lit 0) (.lit 0) (K (d + 1))
  | .tab t i, d, K => cN Y lvs i d (fun d1 => cTab Y.lZ t d1 K)
  | .add a b, d, K => binP .add (cZ lvs a) (cZ lvs b) d K
  | .sub a b, d, K => binP .sub (cZ lvs a) (cZ lvs b) d K
  | .mul a b, d, K => binP .mul (cZ lvs a) (cZ lvs b) d K
  | .ite c x y a b, d, K => iteP (cmpOp c) (cN Y lvs x) (cN Y lvs y) (cZ lvs a) (cZ lvs b) d K

/-- The instruction of a binary node `op x y`: the operand codes `ca`, `cb` and the output lengths
`l1` (before `y`), `l2` (after `y`) at their levels, the body at depth `D`. -/
def emitBin (op : ℤ) (ca l1 cb l2 D : ℕ) : LProg :=
  .bind .sub (.var l2) (.var l1) (.bind .div (.var D) (.lit 4) (.bind .add (.var (D + 1)) (.lit 1)
  (.bind .sub (.lit 0) (.var (D + 2)) (.bind .lt (.var ca) (.lit 0) (.bind .lt (.var cb) (.lit 0)
  (.seq (.out (.lit op)) (.seq (.ite (.var (D + 4)) (.out (.var (D + 3))) (.out (.var ca)))
  (.seq (.ite (.var (D + 5)) (.out (.lit (-1))) (.out (.var cb)))
  (.seq (.out (.lit 0)) (.push (.lit (-1))))))))))))

/-- A binary node: `x` at depth `d`, `y` at depth `d + 4`. -/
def bin (op : ℤ) (px py : ℕ → LProg) (d : ℕ) : LProg :=
  .seq (px d) (rt1 d (.blen (.seq (py (d + 4))
    (rt1 (d + 4) (.blen (emitBin op (d + 2) (d + 3) (d + 6) (d + 7) (d + 8)))))))

/-- The add instruction of term `k` of a sum (reverse pass, depth `d1 + 10`): the state `S` (the
size of the rest) at level `d1 + 3`, the length of the term's encoding at `d1 + 6`, its code at
`d1 + 9`; pushes the new state. -/
def revOut (d1 : ℕ) : LProg :=
  .bind .lt (.var (d1 + 9)) (.lit 0) (.bind .add (.var (d1 + 3)) (.lit 1)
  (.bind .sub (.lit 0) (.var (d1 + 11)) (.bind .div (.var (d1 + 6)) (.lit 4)
  (.bind .add (.var (d1 + 13)) (.var (d1 + 11))
  (.seq (.out (.lit 2)) (.seq (.ite (.var (d1 + 10)) (.out (.var (d1 + 12))) (.out (.var (d1 + 9))))
  (.seq (.out (.lit (-1))) (.seq (.out (.lit 0)) (.push (.var (d1 + 14)))))))))))

/-- One step of the reverse pass of a sum (counter at level `d1`, depth `d1 + 1`). -/
def revStep (rev : ℕ → ℕ → LProg) (d1 : ℕ) : LProg :=
  rt1 (d1 + 1) (.bind .sub (.var (d1 - 1)) (.var d1) (.bind .sub (.var (d1 + 4)) (.lit 1)
    (.count (rev (d1 + 5) (d1 + 7)) (rt1 (d1 + 7) (revOut d1)))))

/-- The instructions of a sum after its terms: the count at level `d1 - 1` (depth `d1`); `rev k D`
writes term `k` (its loop variable at level `k`) at depth `D`. -/
def sumTail (rev : ℕ → ℕ → LProg) (d1 : ℕ) : LProg :=
  .seq (.out (.lit 1)) (.seq (.out (.lit 0)) (.seq (.out (.lit 0)) (.seq (.out (.lit 0))
    (.seq (.push (.lit 1)) (.seq (.loop (.var (d1 - 1)) (revStep rev d1)) (.push (.lit (-1))))))))

/-- **Expression templates**: writes `encWE` of the expression, pushes its operand code. -/
def cT : List ℕ → TE → ℕ → LProg
  | lvs, .var a, d => cN Y lvs a d (fun d1 => .push (.var (d1 - 1)))
  | lvs, .cst z, d => cZ Y lvs z d (fun d1 => .seq (.out (.lit 1)) (.seq (.out (.var (d1 - 1)))
      (.seq (.out (.lit 0)) (.seq (.out (.lit 0)) (.push (.lit (-1)))))))
  | lvs, .add x y, d => bin 2 (fun e => cT lvs x e) (fun e => cT lvs y e) d
  | lvs, .sub x y, d => bin 3 (fun e => cT lvs x e) (fun e => cT lvs y e) d
  | lvs, .mul x y, d => bin 4 (fun e => cT lvs x e) (fun e => cT lvs y e) d
  | lvs, .sar x c, d => .seq (cT lvs x d) (rt1 d (cN Y lvs c (d + 3) (fun d1 =>
      .bind .lt (.var (d + 2)) (.lit 0) (.seq (.out (.lit 5))
        (.seq (.ite (.var d1) (.out (.lit (-1))) (.out (.var (d + 2))))
        (.seq (.out (.var (d1 - 1))) (.seq (.out (.lit 0)) (.push (.lit (-1))))))))))
  | lvs, .sum m t, d => cN Y lvs m d (fun d1 =>
      .seq (.loop (.var (d1 - 1)) (cT (lvs ++ [d1]) t (d1 + 1)))
        (sumTail (fun k e => cT (lvs ++ [k]) t e) d1))
  | lvs, .ite c x y a b, d => cN Y lvs x d (fun d1 => cN Y lvs y d1 (fun d2 =>
      .bind (cmpOp c) (.var (d1 - 1)) (.var (d2 - 1))
        (.ite (.var d2) (cT lvs a (d2 + 1)) (cT lvs b (d2 + 1)))))
  | lvs, .letN a t, d => cN Y lvs a d (fun d1 => cT (lvs ++ [d1 - 1]) t d1)

/-- **One entry** of a let-program: the expression, then the end token `[6, opd 1 x, 0, 0]`. -/
def cE (lvs : List ℕ) (t : TE) (d : ℕ) : LProg :=
  .seq (cT Y lvs t d) (rt1 d (.bind .lt (.var (d + 2)) (.lit 0) (.seq (.out (.lit 6))
    (.seq (.ite (.var (d + 3)) (.out (.lit (-1))) (.out (.var (d + 2))))
    (.seq (.out (.lit 0)) (.out (.lit 0)))))))

/-- **Program templates**: writes `encLEs` of the let-program. -/
def cP : List ℕ → PE → ℕ → LProg
  | _, .nil, _ => .skip
  | lvs, .one t, d => cE Y lvs t d
  | lvs, .app p q, d => .seq (cP lvs p d) (cP lvs q d)
  | lvs, .ofFn m t, d => cN Y lvs m d (fun d1 => .loop (.var (d1 - 1)) (cE Y (lvs ++ [d1]) t (d1 + 1)))
  | lvs, .letN a q, d => cN Y lvs a d (fun d1 => cP (lvs ++ [d1 - 1]) q d1)

end TC

end LP

end IBC

end LinearQuerySynthesis
