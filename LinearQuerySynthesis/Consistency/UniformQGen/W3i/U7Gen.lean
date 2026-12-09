import LinearQuerySynthesis.Consistency.UniformQGen.W3j.U6Final
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.U7
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinIface

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-! Supporting definitions and lemmas (`Row_nums`, `Row_eus`, `Row_trm`, `Row_core5`, `Row_core2`, `Row_core6`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen Exec IBC IBC.LP

/-- Auxiliary specification `Row_nums`. -/
def Row_nums : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => [((numsE n p).sE : ℤ), (numsE n p).width, (numsE n p).width3, (numsE n p).resp, (numsE n p).k1, (numsE n p).eL, (numsE n p).eE, (numsE n p).nR, (numsE n p).rq0, (numsE n p).data.length] ++ encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++ encL (numsE n p).addrIn)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_eus`. -/
def Row_eus : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encL (eusL (Prm.L n p)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_trm`. -/
def Row_trm : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (a : ℕ),
    IsTwin T 3 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (a : ℤ)] ∧ (HeapAt m a (encCF (cfE n p))))
      (fun _ _ => encNLU tgP ((e0E n p).map (EOp.num num)))
      (fun _ => 64 * wszT ((e0E n p).map (EOp.num num)) + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_core5`. -/
def Row_core5 : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c5E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c5E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_core2`. -/
def Row_core2 : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c2E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c2E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_core6`. -/
def Row_core6 : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c6E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c6E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_unIn`. -/
def Row_unIn : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (c₅ c₂ : ECirc (WL n p (i + 1))) (a₅ a₂ : ℕ),
    IsTwin T 7 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧ (HeapAt m a₂ (encC (ECirc.map num c₂))))
      (fun _ _ => encNLU tgP ((unInE n p i c₅ c₂).map (EOp.num num)))
      (fun _ => 64 * wszT ((unInE n p i c₅ c₂).map (EOp.num num)) + C * (n + p + c₅.length + c₂.length + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_unOut`. -/
def Row_unOut : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) (a₅ a₂ a₆ : ℕ),
    IsTwin T 9 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ), (a₆ : ℤ), (c₆.length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧ (HeapAt m a₂ (encC (ECirc.map num c₂))) ∧ (HeapAt m a₆ (encC (ECirc.map num c₆))))
      (fun _ _ => encNLU tgP ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)))
      (fun _ => 64 * wszT ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)) + C * (n + p + c₅.length + c₂.length + c₆.length + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_amp`. -/
def Row_amp : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) (a : ℕ),
    IsTwin T 5 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a : ℤ), ((encNLU tgP (u.map (EOp.num num))).length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a (encNLU tgP (u.map (EOp.num num)))))
      (fun _ _ => encNLU tgP ((ampE n p i u).map (EOp.num num)))
      (fun _ => 64 * wszT ((ampE n p i u).map (EOp.num num)) + C * (n + p + (encNLU tgP (u.map (EOp.num num))).length + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_ch`. -/
def Row_ch : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) (a : ℕ),
    IsTwin T 5 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a : ℤ), ((encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length : ℤ)] ∧ (HeapAt m a (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w))))))
      (fun _ _ => encNLU tgP ((chE n p i hi eo).map (EOp.num num)))
      (fun _ => 64 * wszT ((chE n p i hi eo).map (EOp.num num)) + C * (n + p + (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_perm`. -/
def Row_perm : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encNLU tgP ((permE n p i).map (EOp.num num)))
      (fun _ => 64 * wszT ((permE n p i).map (EOp.num num)) + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_ab`. -/
def Row_ab : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encAB (abE (rCh n p) (estar (Prm.L n p))))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_cf`. -/
def Row_cf : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encCF (cfE n p))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_pref`. -/
def Row_pref : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (o a : ℕ),
    IsTwin T 4 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ)] ∧ (HeapAt m a (encAB (abE (rCh n p) (estar (Prm.L n p))))))
      (fun _ _ => encC (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)))
      (fun _ => 64 * 3 * (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)).length + C * (n + p + o + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_ec`. -/
def Row_ec : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) (a : ℕ),
    IsTwin T 4 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (a : ℤ), ((encNLU tgP (os.map (EOp.num num))).length : ℤ)] ∧ (HeapAt m a (encNLU tgP (os.map (EOp.num num)))))
      (fun _ _ => encNL (fun _ => 0) 1 ((ecompile (convE n p) os).map (EOp.num num)))
      (fun _ => 64 * wszT ((ecompile (convE n p) os).map (EOp.num num)) + C * (n + p + (encNLU tgP (os.map (EOp.num num))).length + 1) ^ j) (fun _ => C * (n + p + 1))

/-- Auxiliary specification `Row_amp3`. -/
def Row_amp3 : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (os : List (EOp Unit 1 (CTop n p))) (a : ℕ),
    IsTwin T 4 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (a : ℤ), (os.length : ℤ)] ∧ (HeapAt m a (encNL (fun _ => 0) 1 (os.map (EOp.num num)))))
      (fun _ _ => encNL (fun _ => 0) 1 ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))))
      (fun _ => 64 * wszT ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))) + C * (n + p + os.length + 1) ^ j) (fun _ => C * (n + p + 1))

/-- **The 16 component twins**. -/
structure TwinRows : Prop where
  nums : Row_nums
  eus : Row_eus
  trm : Row_trm
  core5 : Row_core5
  core2 : Row_core2
  core6 : Row_core6
  unIn : Row_unIn
  unOut : Row_unOut
  amp : Row_amp
  ch : Row_ch
  perm : Row_perm
  ab : Row_ab
  cf : Row_cf
  pref : Row_pref
  ec : Row_ec
  amp3 : Row_amp3



end GenA2

end RS

end Refined

end LinearQuerySynthesis


