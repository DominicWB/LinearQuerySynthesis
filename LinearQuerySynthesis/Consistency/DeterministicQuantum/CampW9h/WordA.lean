import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.AddressWires
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.TermA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.StageA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9d.OracleARead
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA

/-!
The package's `OW.wordW_congr`, `stageWordRX_site`, `termWordRX_site` (`Refined.ChainX`),
`WireA.oracleBitWire_addrW`, `wordsOf_eq`, `oracleBitWire_addrAt`, `refined_wire_logical`
(`Refined.WireAddr`, `Refined.WireTop`) and `RS.wordAt_mask`, `oracleBitWire_append`
(`Refined.CmpW`), re-threaded onto the oracle `Bin.OWA.oracleBitWireA` (words `CoefA.cwA` of
each record and its amplitude, the companion tree `PrmB.qAmp`) (see `oracleBitWireA_addrW`, `wordsOfA`, `wordsOfA_eq`, `wordAtA_mask`, `oracleBitWireA_append`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

/-! ### The new oracle at a written address -/

namespace WireA

open Matrix Bin

section Addr

variable {n p r : ℕ} (msk : Fin (OW.KM n p r) → ZMod 2) (j : ℕ) (c : Fin 8) (x mm aa : ℕ)
  (off : Fin (Prm.Q n p)) (lab : Fin (Prm.K₁ n p) → ZMod 2)
  (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n))

/-- **The new oracle at a written address** (`oracleBitWire_addrW`): for a depth `j ≤ J` and a
local field whose numbers fit in `K₁` bits, the oracle bit is the parity of the mask with the word
`OWA.wordWA` of the evaluator's tree and its amplitude companion at the values written. -/
theorem oracleBitWireA_addrW (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hj : j ≤ Prm.J n) (hx : x < 2 ^ Prm.K₁ n p) (hm : mm < 2 ^ Prm.K₁ n p)
    (ha : aa < 2 ^ Prm.K₁ n p) :
    OWA.oracleBitWireA n p r Uin (addrW n p r msk j c x mm aa off lab zs) =
      dot (OWA.wordWA (OWA.cwP n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n)
        (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) zs x mm aa off lab c j (Prm.J n)
        (PrmB.qEval n p (Prm.inQC n p Uin)) (PrmB.qAmp n p (Prm.inQC n p Uin))) msk := by
  have hjW : j < 2 ^ OW.jW n := lt_of_le_of_lt hj (Nat.lt_size_self _)
  unfold OWA.oracleBitWireA OWA.wordAtA
  rw [depthW_addrW _ _ _ _ _ _ _ _ _ hjW, ite_eq_left hj, maskW_addrW, kindW_addrW, offW_addrW,
    labW_addrW, fieldX_addrW _ _ _ _ _ _ _ _ _ hx, fieldM_addrW _ _ _ _ _ _ _ _ _ hm,
    fieldA_addrW _ _ _ _ _ _ _ _ _ ha]
  congr 1
  exact OWA.wordWA_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun l h1 h2 h3 =>
    zAt_addrW msk j c x mm aa off lab zs h1 h3

end Addr

variable (n p r : ℕ)

/-- **The words read from the new oracle**: bit `j` of the word of the lookup `t` at the register
state `y` is the oracle bit at the address with mask `e_j` (`wordsOf`). -/
noncomputable def wordsOfA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    {R : Type} (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
    (loc : Fin (Prm.J n + 1) × Fin 8 → R → LocX (Prm.K₁ n p) (Prm.Q n p)) :
    Fin (Prm.J n + 1) × Fin 8 → R → Fin (OW.KM n p r) → ZMod 2 :=
  fun t y j => OWA.oracleBitWireA n p r Uin (addrAt n p r hist loc t y (Pi.single j 1))

variable {n p r}

/-- The words read from the new oracle are the words `OWA.wordWA` at the fields written. -/
theorem wordsOfA_eq (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) {R : Type}
    (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
    (loc : Fin (Prm.J n + 1) × Fin 8 → R → LocX (Prm.K₁ n p) (Prm.Q n p))
    (t : Fin (Prm.J n + 1) × Fin 8) (y : R)
    (hl : (loc t y).1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.2.1 < 2 ^ Prm.K₁ n p) :
    wordsOfA n p r Uin hist loc t y =
      OWA.wordWA (OWA.cwP n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n)
        (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) (hist y) (loc t y).1 (loc t y).2.1
        (loc t y).2.2.1 (loc t y).2.2.2.1 (loc t y).2.2.2.2 t.2 t.1 (Prm.J n)
        (PrmB.qEval n p (Prm.inQC n p Uin)) (PrmB.qAmp n p (Prm.inQC n p Uin)) := by
  funext j
  rw [wordsOfA, addrAt, oracleBitWireA_addrW (Uin := Uin) (hj := Nat.lt_succ_iff.1 t.1.2)
      (hx := hl.1) (hm := hl.2.1) (ha := hl.2.2),
    dot_single]


variable (n p r)


end WireA

/-! ### The new oracle is linear in the mask -/

namespace RS

open Matrix Bin WireA

section Mask

variable {n p r : ℕ}

/-- `wordAt_mask` for the new oracle: the word and the depth do not read the mask. -/
theorem wordAtA_mask (o : PrmB.Tree n p) (am : PrmB.ATree n p) (m m' : Fin (OW.KM n p r) → ZMod 2)
    (rest : Fin (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) → ZMod 2) :
    OWA.wordAtA n p r o am (Fin.append m rest) = OWA.wordAtA n p r o am (Fin.append m' rest) ∧
      OW.depthW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
        OW.depthW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) := by
  have hf : ∀ o k, OW.KM n p r ≤ o →
      OW.fieldV (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) o k =
        OW.fieldV (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) o k :=
    fun o k ho => fieldV_append m m' rest ho
  have hKH := KM_lt_width (n := n) (p := p) (r := r)
  have hz : OW.zAt (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.zAt (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) := by
    funext l
    unfold OW.zAt OW.blk
    rw [hf _ _ (by omega)]
    congr 1
    funext u h
    rw [hf _ _ (by omega)]
  have hlab : OW.labW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.labW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) := by
    funext i
    exact bitAt_append m m' rest (by simp only [OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ]; omega)
  have hoff : OW.offW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.offW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) :=
    Fin.ext (hf _ _ (by simp only [OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ]; omega))
  have hkind : OW.kindW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.kindW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) :=
    Fin.ext (hf _ _ (by simp only [OW.pC, OW.pJ]; omega))
  have hdep : OW.depthW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.depthW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) :=
    hf _ _ (by simp only [OW.pJ]; omega)
  refine ⟨?_, hdep⟩
  unfold OWA.wordAtA
  rw [hz, hlab, hoff, hkind, hdep, hf (OW.pX n p r) _ (by simp only [OW.pX, OW.pC, OW.pJ]; omega),
    hf (OW.pM n p r) _ (by simp only [OW.pM, OW.pX, OW.pC, OW.pJ]; omega),
    hf (OW.pA n p r) _ (by simp only [OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ]; omega)]

/-- **The new oracle is linear in the mask** (`oracleBitWire_append`): the parity of the mask with
the word read under the unit masks. -/
theorem oracleBitWireA_append (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (m : Fin (OW.KM n p r) → ZMod 2)
    (rest : Fin (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) → ZMod 2) :
    OWA.oracleBitWireA n p r Uin (Fin.append m rest) =
      dot (fun j => OWA.oracleBitWireA n p r Uin (Fin.append (Pi.single j 1) rest)) m := by
  have hw : ∀ m', OWA.wordAtA n p r (PrmB.qEval n p (Prm.inQC n p Uin))
      (PrmB.qAmp n p (Prm.inQC n p Uin)) (Fin.append m' rest) =
      OWA.wordAtA n p r (PrmB.qEval n p (Prm.inQC n p Uin)) (PrmB.qAmp n p (Prm.inQC n p Uin))
        (Fin.append 0 rest) :=
    fun m' => (wordAtA_mask _ _ m' 0 rest).1
  have hd : ∀ m', OW.depthW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) =
      OW.depthW (Fin.append (0 : Fin (OW.KM n p r) → ZMod 2) rest :
        Fin (OW.width n p r) → ZMod 2) :=
    fun m' => (wordAtA_mask (PrmB.qEval n p (Prm.inQC n p Uin))
      (PrmB.qAmp n p (Prm.inQC n p Uin)) m' 0 rest).2
  unfold OWA.oracleBitWireA
  simp only [hd, maskW_append]
  by_cases hJ : OW.depthW (Fin.append (0 : Fin (OW.KM n p r) → ZMod 2) rest :
      Fin (OW.width n p r) → ZMod 2) ≤ Prm.J n
  · simp only [hJ, ite_true, dot_single]
    rw [hw m]
    congr 1
    funext j
    rw [hw (Pi.single j 1)]
  · simp only [hJ, ite_false]
    unfold dot
    simp

end Mask

end RS

end Refined

end LinearQuerySynthesis
