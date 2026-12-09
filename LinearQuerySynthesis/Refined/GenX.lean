/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WriteCost
import LinearQuerySynthesis.Gen.CompileCost

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the compiler of extended let-programs

The counted versions (in the cost model of `Gen.Basic`: every arithmetic operation on natural
numbers is charged `cN`, reads and the construction of list cells are free) of the compiler of
extended let-programs (`XC.xletsProg`, the registers `XC.xletsReg`) and of the gate compiler of
extended word programs (`XC.xwcirc`, `XC.xwout`), with the restoring division `udivG` and the
digit-by-digit square root `usqrtG` of `ArithCirc`.

* `GenX.udivC_val`, `GenX.usqrtC_val`: the counted gadgets emit the gates and the result wires;
* `GenX.xcompInsC_val`, `GenX.xcompWC_val`, **`GenX.xwcircC_val`**: the counted gate compiler;
* `GenX.xcompEC_val`, `GenX.xletsCompC_val`, **`GenX.xletsProgC_val`**: the counted expression
  compiler.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenX

open Exec SLC Gen XC

/-! ### Counted adder carry and multiplexer -/

/-- The carry wire of the adder. -/
def addCarryC : ℕ → List ℕ → List ℕ → ℕ → Cnt ℕ
  | k, _ :: as, _ :: bs, _ => do
    let k5 ← addN k 5
    let k4 ← addN k 4
    addCarryC k5 as bs k4
  | _, _, _, c => pure c

theorem addCarryC_val : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    (addCarryC k as bs c).val = addCarry k as bs c
  | k, a :: as, b :: bs, c => by
    simp only [addCarryC, val_bind, addN_val, addCarryC_val (k + 5) as bs (k + 4), addCarry]
  | _, [], _, _ => by simp [addCarryC, addCarry]
  | _, _ :: _, [], _ => by simp [addCarryC, addCarry]

/-- The multiplexer of two words. -/
def muxWC : ℕ → ℕ → List ℕ → List ℕ → Cnt (List Gt)
  | k, c, a :: as, b :: bs => do
    let k1 ← addN k 1
    let k3 ← addN k 3
    let r ← muxWC k3 c as bs
    pure ([.xor a b, .and c k, .xor b k1] ++ r)
  | _, _, _, _ => pure []

theorem muxWC_val : ∀ (k c : ℕ) (as bs : List ℕ), (muxWC k c as bs).val = muxW k c as bs
  | k, c, a :: as, b :: bs => by
    simp only [muxWC, val_bind, addN_val, val_pure, muxWC_val (k + 3) c as bs, muxW]
  | _, _, [], _ => by simp [muxWC, muxW]
  | _, _, _ :: _, [] => by simp [muxWC, muxW]

/-- The output wires of the multiplexer. -/
def muxOutC : ℕ → List ℕ → List ℕ → Cnt (List ℕ)
  | k, _ :: as, _ :: bs => do
    let k2 ← addN k 2
    let k3 ← addN k 3
    let r ← muxOutC k3 as bs
    pure (k2 :: r)
  | _, _, _ => pure []

theorem muxOutC_val : ∀ (k : ℕ) (as bs : List ℕ), (muxOutC k as bs).val = muxOut k as bs
  | k, a :: as, b :: bs => by
    simp only [muxOutC, val_bind, addN_val, val_pure, muxOutC_val (k + 3) as bs, muxOut]
  | _, [], _ => by simp [muxOutC, muxOut]
  | _, _ :: _, [] => by simp [muxOutC, muxOut]

/-! ### Counted restoring division -/

/-- A step of the division: its gates, its remainder word and its quotient wire. -/
def stepC' (k a one : ℕ) (rs nbs : List ℕ) : Cnt (List Gt × List ℕ × ℕ) := do
  let g1 ← addWC k (a :: rs) (nbs ++ [one]) one
  let c ← addCarryC k (a :: rs) (nbs ++ [one]) one
  let s ← addSumC k (a :: rs) (nbs ++ [one]) one
  let l ← lenC rs
  let l1 ← addN l 1
  let l5 ← mulN 5 l1
  let km ← addN k l5
  let s' ← takeC l s
  let ar ← takeC l (a :: rs)
  let g2 ← muxWC km c s' ar
  let r ← muxOutC km s' ar
  pure (g1 ++ g2, r, c)

theorem stepC'_val (k a one : ℕ) (rs nbs : List ℕ) :
    (stepC' k a one rs nbs).val = (stepG k a one rs nbs, stepR k a one rs nbs, stepC k a one rs nbs) := by
  simp only [stepC', val_bind, addWC_val, addCarryC_val, addSumC_val, lenC_val, addN_val, mulN_val,
    takeC_val, muxWC_val, muxOutC_val, val_pure, stepG, stepR, stepC, stepA, stepS]

/-- The division loop: its gates and its quotient wires. -/
def loopC : ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Cnt (List Gt × List ℕ)
  | _, _, _, _, qs, [] => pure ([], qs)
  | k, one, nbs, rs, qs, a :: as => do
    let s ← stepC' k a one rs nbs
    let l ← lenC rs
    let l8 ← mulN 8 l
    let l85 ← addN l8 5
    let k' ← addN k l85
    let rest ← loopC k' one nbs s.2.1 (s.2.2 :: qs) as
    pure (s.1 ++ rest.1, rest.2)

theorem loopC_val : ∀ (k one : ℕ) (nbs rs qs as : List ℕ),
    (loopC k one nbs rs qs as).val = (loopG k one nbs rs as, loopQ k one nbs rs qs as)
  | _, _, _, _, _, [] => rfl
  | k, one, nbs, rs, qs, a :: as => by
    simp only [loopC, val_bind, stepC'_val, lenC_val, mulN_val, addN_val, val_pure]
    rw [loopC_val]
    rfl

/-- **The counted division circuit**: its gates and its quotient wires. -/
def udivC (k : ℕ) (as bs : List ℕ) : Cnt (List Gt × List ℕ) := do
  let g1 ← notWC k bs
  let lb ← lenC bs
  let k1 ← addN k lb
  let k2 ← addN k1 1
  let k3 ← addN k1 2
  let nbs ← rangeC k lb
  let rs ← repC lb k2
  let r ← loopC k3 k1 nbs rs [] as.reverse
  pure (g1 ++ [.const 1, .const 0] ++ r.1, r.2)

theorem udivC_val (k : ℕ) (as bs : List ℕ) : (udivC k as bs).val = (udivG k as bs, udivQ k as bs) := by
  simp only [udivC, val_bind, notWC_val, lenC_val, addN_val, rangeC_val, repC_val, loopC_val,
    val_pure, udivG, udivQ]

/-! ### Counted square root -/

/-- A step of the square root: its gates, its remainder word and its root word. -/
def sqStepC (k lo hi one zr : ℕ) (rs qs : List ℕ) : Cnt (List Gt × List ℕ × List ℕ) := do
  let l ← lenC rs
  let lq ← lenC qs
  let d ← subN l lq
  let pad ← repC d zr
  let g1 ← notWC k (one :: zr :: (qs ++ pad))
  let l2 ← addN l 2
  let ka ← addN k l2
  let ws ← rangeC k l2
  let g2 ← addWC ka (lo :: hi :: rs) ws one
  let c ← addCarryC ka (lo :: hi :: rs) ws one
  let s ← addSumC ka (lo :: hi :: rs) ws one
  let l25 ← mulN 5 l2
  let km ← addN ka l25
  let s' ← takeC l s
  let ar ← takeC l (lo :: hi :: rs)
  let g3 ← muxWC km c s' ar
  let r ← muxOutC km s' ar
  pure (g1 ++ (g2 ++ g3), r, c :: qs.dropLast)

theorem sqStepC_val (k lo hi one zr : ℕ) (rs qs : List ℕ) :
    (sqStepC k lo hi one zr rs qs).val =
      (sqStepG k lo hi one zr rs qs, sqStepR k lo hi one rs, sqStepQ k lo hi one rs qs) := by
  simp only [sqStepC, val_bind, lenC_val, subN_val, repC_val, notWC_val, addN_val, rangeC_val,
    addWC_val, addCarryC_val, addSumC_val, mulN_val, takeC_val, muxWC_val, muxOutC_val, val_pure,
    sqStepG, sqStepR, sqStepQ, sqT, sqC, sqS]

/-- The square-root loop: its gates and its root wires. -/
def sqLoopC : ℕ → ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ) → Cnt (List Gt × List ℕ)
  | _, _, _, _, qs, [] => pure ([], qs)
  | k, one, zr, rs, qs, p :: ps => do
    let s ← sqStepC k p.1 p.2 one zr rs qs
    let l ← lenC rs
    let l9 ← mulN 9 l
    let l912 ← addN l9 12
    let k' ← addN k l912
    let rest ← sqLoopC k' one zr s.2.1 s.2.2 ps
    pure (s.1 ++ rest.1, rest.2)

theorem sqLoopC_val : ∀ (k one zr : ℕ) (rs qs : List ℕ) (ps : List (ℕ × ℕ)),
    (sqLoopC k one zr rs qs ps).val = (sqLoopG k one zr rs qs ps, sqLoopQ k one zr rs qs ps)
  | _, _, _, _, _, [] => rfl
  | k, one, zr, rs, qs, p :: ps => by
    simp only [sqLoopC, val_bind, sqStepC_val, lenC_val, mulN_val, addN_val, val_pure]
    rw [sqLoopC_val]
    rfl

/-- **The counted square-root circuit**: its gates and its root wires. -/
def usqrtC (k : ℕ) (as : List ℕ) : Cnt (List Gt × List ℕ) := do
  let la ← lenC as
  let la1 ← addN la 1
  let m ← divN la1 2
  let m1 ← addN m 1
  let k1 ← addN k 1
  let k2 ← addN k 2
  let rs ← repC m1 k1
  let qs ← repC m k1
  let r ← sqLoopC k2 k k1 rs qs (pairsOf k1 as).reverse
  pure ([.const 1, .const 0] ++ r.1, r.2)

theorem usqrtC_val (k : ℕ) (as : List ℕ) : (usqrtC k as).val = (usqrtG k as, usqrtQ k as) := by
  simp only [usqrtC, val_bind, lenC_val, addN_val, divN_val, repC_val, sqLoopC_val, val_pure,
    usqrtG, usqrtQ]

/-! ### The counted gate compiler of extended word programs -/

/-- The gates of one instruction and the word of its result. -/
def xcompInsC (W z0 z1 pW k : ℕ) (R : ℕ → List ℕ) : XIns → Cnt (List Gt × List ℕ)
  | .w ins => compInsC W z0 z1 pW k R ins
  | .div i j => udivC k (R i) (R j)
  | .sqrt i => do
    let r ← usqrtC k (R i)
    let l ← lenC (R i)
    let l1 ← addN l 1
    let h ← divN l1 2
    let t ← subN W h
    let z ← repC t z0
    pure (r.1, r.2 ++ z)

theorem xcompInsC_val (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (ins : XIns) :
    (xcompInsC W z0 z1 (2 ^ W) k R ins).val = xcompIns W z0 z1 k R ins := by
  cases ins with
  | w ins => exact compInsC_val W z0 z1 k R ins
  | div i j => exact udivC_val k (R i) (R j)
  | sqrt i =>
    simp only [xcompInsC, val_bind, usqrtC_val, lenC_val, addN_val, divN_val, subN_val, repC_val,
      val_pure, xcompIns]

/-- **The counted compiler of an extended word program.** -/
def xcompWC (W z0 z1 pW : ℕ) : ℕ → (ℕ → List ℕ) → ℕ → List XIns → Cnt (List Gt × (ℕ → List ℕ))
  | _, R, _, [] => pure ([], R)
  | k, R, n, ins :: is => do
    let r ← xcompInsC W z0 z1 pW k R ins
    let l ← lenC r.1
    let k' ← addN k l
    let n' ← addN n 1
    let rest ← xcompWC W z0 z1 pW k' (Function.update R n r.2) n' is
    pure (r.1 ++ rest.1, rest.2)

theorem xcompWC_val (W z0 z1 : ℕ) : ∀ (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (prog : List XIns),
    (xcompWC W z0 z1 (2 ^ W) k R n prog).val = xcomp W z0 z1 k R n prog
  | _, R, _, [] => rfl
  | k, R, n, ins :: is => by
    simp only [xcompWC, val_bind, lenC_val, addN_val, val_pure, xcompInsC_val]
    rw [xcompWC_val W z0 z1 _ _ (n + 1) is]
    rfl

/-- **The counted circuit of an extended word program**: `2^W`, the constant wires, the table of
input words and the compiled instructions; also the final register words. -/
def xwcircC (W nIn : ℕ) (prog : List XIns) : Cnt (List Gt × (ℕ → List ℕ)) := do
  let pW ← pow2C W
  let kIn ← mulN nIn W
  let z1 ← addN kIn 1
  let k0 ← addN kIn 2
  let tab ← inTabC W nIn
  let c ← xcompWC W kIn z1 pW k0 (fun i => tab.getD i (inWords W i)) nIn prog
  pure (Gt.const 0 :: Gt.const 1 :: c.1, c.2)

theorem xwcircC_val (W nIn : ℕ) (prog : List XIns) :
    (xwcircC W nIn prog).val = (xwcirc W nIn prog, xwout W nIn prog) := by
  simp only [xwcircC, val_bind, pow2C_val, mulN_val, addN_val, inTabC_val, val_pure]
  rw [inTab_get, xcompWC_val]
  rfl

/-! ### The counted compiler of extended let-programs -/

/-- The instructions of an entry, the register of its result and the next free register. -/
def xcompEC (env : ℕ → ℕ) : XE → ℕ → Cnt (List XIns × ℕ × ℕ)
  | .e x, n => do
    let r ← compEC env x n
    pure (r.1.map XIns.w, r.2.1, r.2.2)
  | .div a b, n => do
    let n1 ← addN n 1
    pure ([.div (env a) (env b)], n, n1)
  | .sqrt a, n => do
    let n1 ← addN n 1
    pure ([.sqrt (env a)], n, n1)

theorem xcompEC_val (env : ℕ → ℕ) (x : XE) (n : ℕ) :
    (xcompEC env x n).val.1 = (x.comp env n).1 ∧ (xcompEC env x n).val.2.1 = (x.comp env n).2 ∧
      (xcompEC env x n).val.2.2 = n + (x.comp env n).1.length := by
  cases x with
  | e x =>
    obtain ⟨h1, h2, h3⟩ := compEC_val env x n
    simp only [xcompEC, val_bind, val_pure, XE.comp, List.length_map]
    exact ⟨by rw [h1], h2, h3⟩
  | div a b => simp [xcompEC, XE.comp]
  | sqrt a => simp [xcompEC, XE.comp]

/-- **The counted compiler of an extended let-program**: the instructions and the register of
every variable. -/
def xletsCompC : List XE → (ℕ → ℕ) → ℕ → ℕ → Cnt (List XIns × (ℕ → ℕ))
  | [], env, _, _ => pure ([], env)
  | x :: xs, env, t, n => do
    let r ← xcompEC env x n
    let t1 ← addN t 1
    let rest ← xletsCompC xs (Function.update env t r.2.1) t1 r.2.2
    pure (r.1 ++ rest.1, rest.2)

theorem xletsCompC_val : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ),
    (xletsCompC xs env t n).val = xletsComp xs env t n
  | [], env, t, n => rfl
  | x :: xs, env, t, n => by
    obtain ⟨c1, c2, c3⟩ := xcompEC_val env x n
    simp only [xletsCompC, val_bind, addN_val, val_pure, xletsComp]
    rw [c2, c3, xletsCompC_val xs, c1]

/-- **The counted compiled program and registers of an extended let-program.** -/
def xletsProgC (nIn : ℕ) (xs : List XE) : Cnt (List XIns × (ℕ → ℕ)) := xletsCompC xs id nIn nIn

theorem xletsProgC_val (nIn : ℕ) (xs : List XE) :
    (xletsProgC nIn xs).val = (xletsProg nIn xs, xletsReg nIn xs) := by
  rw [xletsProgC, xletsCompC_val]
  rfl

end GenX

end Refined

end LinearQuerySynthesis
