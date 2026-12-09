import LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex
import LinearQuerySynthesis.RandomSubcubic.WiredPhaseArray
import LinearQuerySynthesis.RandomSubcubic.WiredPhaseQuot

/-! Decode the stage's live numbered register `v` and form its entire addressed
phase in one physical list. One division by the public constant
`card(child) * lowFields` suffices, even when neither radix is a power
of two. The remaining digits are aliases. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddress
open SLC Exec OracleRecords WiredPhaseGrid WiredPhaseAddressIndex WiredProduct ComplexFeedbackInput
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

structure Source (C : Config) where
  i : ℕ
  base : ℕ
  z₀ : ℕ
  U : ℕ
  reg : List ℕ

namespace Source
variable {C : Config} (S : Source C)
abbrev B (_S : Source C) := C.K*(C.L+1)
abbrev m := divisor C S.i
abbrev d := max (max S.U S.B) S.m.size + 1
def qG := WiredPhaseQuot.gates S.base S.d S.m S.reg
def qr := WiredPhaseQuot.refs S.base S.d S.m S.B S.reg
def phase : WiredPhase.Layout := ⟨C.K,C.L,C.drop (S.i+1),C.prime,C.tolerance S.i+1,
  S.base+S.qG.length,S.z₀,WiredPhase.Layout.numberPin C.K C.L S.qr⟩
def full := S.qG++S.phase.gates
def cap := SignedDivision.width S.d+(2+42*(SignedDivision.width S.d)^2)+1+S.phase.cap

theorem from_register [NeZero C.Q] (v : ℕ) (valid : v/card C S.i < count C S.i)
    (mem : Mem) (hz : mem S.z₀=0) (hb : S.z₀<S.base) (hU : 0<S.U)
    (holds : Holds mem S.reg S.U (v:ℤ)) (bd : Below S.base S.reg) (hr : InRange S.U (v:ℤ)) :
    let z := point C S.i v valid
    let post := run mem S.base S.full
    WF S.base S.full ∧ S.full.length≤S.cap ∧
      ArrayAtPins S.phase.W (S.base+S.full.length) S.phase.e 1
        (phaseQ (s:=C.drop (S.i+1)) S.phase.e C.K C.prime z) S.phase.refs post := by
  have hv : v≤2^S.d := by
    have h : v < 2^(S.U-1) := by exact_mod_cast hr.2
    apply h.le.trans (Nat.pow_le_pow_right (by decide) _)
    unfold d;omega
  have hd : 0<S.d := by unfold d;omega
  have hm : S.m≤2^S.d := by
    apply (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) _)
    unfold d;omega
  have hb' : S.B≤SignedDivision.width S.d := by unfold SignedDivision.width d; omega
  obtain ⟨wf,sz,HQ,BQ⟩ := WiredPhaseQuot.spec (B:=S.B) mem S.reg hU hv hr holds bd hd
    (positive C S.i) hm hb'
  let z := point C S.i v valid
  have read : Holds (run mem S.base S.qG) S.qr S.B (number z:ℤ) := by
    rw [show number z = _ from point_number C S.i v valid];exact HQ
  have hh := S.phase.from_number S.qr S.B z (run mem S.base S.qG) ((run_lt _ _ _ hb).trans hz)
    (show S.z₀<S.base+S.qG.length by omega) (by rfl) read BQ
  have wf' : WF (S.base+S.qG.length) S.phase.gates := hh.1
  have size : S.phase.gates.length≤S.phase.cap := hh.2.1
  have AW : ArrayAtPins S.phase.W ((S.base+S.qG.length)+S.phase.gates.length)
      S.phase.e 1 (S.phase.array z) S.phase.refs (run (run mem S.base S.qG) (S.base+S.qG.length) S.phase.gates) := hh.2.2
  refine ⟨WF_append wf wf',?_,?_⟩
  · rw [full,List.length_append];exact Nat.add_le_add sz size
  · rw [full,List.length_append,←Nat.add_assoc,run_append]
    exact AW
end Source
end LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddress
