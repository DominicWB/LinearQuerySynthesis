import LinearQuerySynthesis.RandomSubcubic.RecordWordPerm
import LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex

/-! Both permutation-tag payloads from the original numbered register, using
one public division to obtain the target index, then a three-interval affine
permutation. No enumeration of the full EncReg or padding-size lookup. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress
open SLC Exec OracleRecords WiredProduct WiredPhaseAddressIndex FrontPermutation
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

abbrev Rest (C : Config) (i : ℕ) := ((Grid (2^C.K) C.L × (Fin (C.L+1) × Fin (dim C i))) ×
  WcT C.K₁ C.K₂ C.Q) × (Scr C.K₁ C.K₂ C.Q × Bool)
def divr (C : Config) (i : ℕ) := card C i * Enum.card (Rest C i)
def target (C : Config) (i v : ℕ) (h : v/card C i<count C i) : TgR C.L (C.drop (i+1)) (Fin (dim C i)) :=
  (Enum.equiv.symm ⟨v/card C i,h⟩ : Reg C i).1
theorem target_eq (C : Config) (i v : ℕ) (h : v/card C i<count C i) :
    idx (target C i v h)=v/divr C i := by
  let y : Reg C i := Enum.equiv.symm ⟨v/card C i,h⟩
  have en : (Enum.equiv y).val=v/card C i := by simp [y]
  exact (Enum.equiv_prod_of en).1.trans (Nat.div_div_eq_div_mul ..)

structure Layout (C : Config) where
  i : ℕ
  base : ℕ
  U : ℕ
  reg : List ℕ
  z : ℕ
  inv : Bool

namespace Layout
variable {C : Config} (L : Layout C)
abbrev k := dim C L.i
abbrev s := C.drop (L.i+1)
def d := max (max L.U (divr C L.i).size) (max C.K₁ (L.k+L.s).size)+1
def qg := WiredPhaseQuot.gates L.base L.d (divr C L.i) L.reg
def qi := WiredPhaseQuot.refs L.base L.d (divr C L.i) (L.d+2) L.reg
def rotG := RecordWordPerm.codeG (L.base+L.qg.length) L.d (RecordWordPerm.k' L.inv L.k L.s)
  (RecordWordPerm.s' L.inv L.k L.s) L.qi
def gates := L.qg ++ L.rotG
def pins := RecordWordPerm.output (L.base+L.qg.length) L.d (RecordWordPerm.k' L.inv L.k L.s)
  (RecordWordPerm.s' L.inv L.k L.s) C.K₁ C.K₂ L.z L.qi
def cost := SignedDivision.width L.d+(2+42*(SignedDivision.width L.d)^2)+1 +
  (FrontPermutation.width L.d+(2+144*(FrontPermutation.width L.d)^2)+1)

theorem physical [NeZero C.Q] (mem : Mem) (v : ℕ) (h : v/card C L.i < count C L.i)
    (hu : 0<L.U) (valid : InRange L.U (v:ℤ)) (held : Holds mem L.reg L.U (v:ℤ))
    (hb : Below L.base L.reg) (hz : L.z<L.base) (zero : mem L.z=0) :
    WF L.base L.gates ∧ L.gates.length≤L.cost ∧ Below (L.base+L.gates.length) L.pins ∧
      L.pins.map (run mem L.base L.gates) =
        List.ofFn (permWordC C.K₁ C.K₂ (frontPerm L.k L.s) L.inv (target C L.i v h)).val := by
  let x := target C L.i v h
  let y : Reg C L.i := Enum.equiv.symm ⟨v/card C L.i,h⟩
  have rp : 0<Enum.card (Rest C L.i) := Nat.zero_le _ |>.trans_lt (Enum.equiv y.2).isLt
  have hd : 0<L.d := by unfold d; omega
  have bound (j : ℕ) (hj : j.size≤L.d) : j≤2^L.d :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hj)
  have vsmall : v≤2^L.d := by
    have a : v<2^(L.U-1) := by exact_mod_cast valid.2
    exact a.le.trans (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
  have qsmall : v/divr C L.i≤2^L.d := (Nat.div_le_self ..).trans vsmall
  have qiSmall : v/divr C L.i < 2^(L.d+2-1) := qsmall.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have wrap : (v/divr C L.i)%2^(L.d+2)=v/divr C L.i :=
    Nat.mod_eq_of_lt (qsmall.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  obtain ⟨qW,qL,atQ,below⟩ := WiredPhaseQuot.spec (B:=L.d+2) (m:=divr C L.i) mem L.reg hu vsmall valid held hb hd
    (Nat.mul_pos (AssembledBit.card_pos C L.i) rp : 0<divr C L.i)
    (bound (divr C L.i) (by unfold d; omega)) (by unfold SignedDivision.width;omega)
  have wf : WF L.base L.qg := qW
  have ds : idx x=v/divr C L.i := target_eq C L.i v h
  have res : Holds (run mem L.base L.qg) L.qi (L.d+2) (idx x:ℤ) := by
    change Holds (run mem L.base L.qg) L.qi (L.d+2) (((v/divr C L.i)%2^(L.d+2):ℕ):ℤ) at atQ
    rw [ds,←wrap];exact atQ
  have hR : InRange (L.d+2) (idx x:ℤ) := by
    rw [ds]
    constructor
    · exact le_trans (neg_nonpos.mpr (by positivity)) (Int.natCast_nonneg _)
    · exact_mod_cast qiSmall
  obtain ⟨rW,rL,rB,rV⟩ := RecordWordPerm.permWord (d:=L.d) (k:=L.k) (s:=L.s) (K₁:=C.K₁) (K₂:=C.K₂) (run mem L.base L.qg) L.qi L.inv x (by omega) hR res below
    (bound (L.k+L.s) (by unfold d;omega)) (ds ▸ qsmall) (by change C.K₁ ≤ 2*L.d+8; unfold d;omega)
    (hz.trans_le (Nat.le_add_right ..)) ((run_lt _ _ _ hz).trans zero)
  have wf' : WF (L.base+L.qg.length) L.rotG := rW
  refine ⟨WF_append wf wf',?_,?_,?_⟩
  · exact (List.length_append ..).le.trans (Nat.add_le_add qL rL)
  · change Below (L.base+(L.qg++L.rotG).length) L.pins
    rw [List.length_append,←Nat.add_assoc];exact rB
  · rw [gates,run_append];exact rV

end Layout
end LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress
