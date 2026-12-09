import LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress
import LinearQuerySynthesis.RandomSubcubic.RecordWordMask

/-! On an actual permutation-tag request this is a complete numbered gate
list (bank, index, word, mask), not an oracle for a winner flag. A total
miss returns zero even though the permutation payload ran speculatively. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordPermBank
open SLC Exec OracleRecords WiredProduct WiredChainOracle WiredScreenCandidate WiredPhaseAddressIndex
attribute [local instance 2000] Enum.instPi
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {C : Config} [NeZero C.Q]

structure Inputs (C : Config) where
  pub : Public C
  base : ℕ
  U : ℕ
  reg : List ℕ
  inv : Bool

namespace Inputs
variable (P : Inputs C)
abbrev us := P.pub.bank.codes P.pub.i
def win := P.pub.mux P.base P.us
def lay : RecordWordPermAddress.Layout C :=
  ⟨P.pub.i,P.base+P.win.gs.length,P.U,P.reg,P.pub.z,P.inv⟩
def suffix := RecordWordMask.gates (P.pub.passWire P.base P.us) P.lay.pins
def gates := P.win.gs++(P.lay.gates++P.suffix)
def ports := RecordWordMask.pins (P.lay.base+P.lay.gates.length) P.lay.pins.length

theorem spec (X : ArrayAt C (P.pub.i+1)) (x : Mem) (v : ℕ) (hr : v/card C P.pub.i<count C P.pub.i)
    (I : P.pub.Input X P.base x P.us) (hu : 0<P.U) (hR : InRange P.U (v:ℤ))
    (held : Holds x P.reg P.U (v:ℤ)) (bd : Below P.base P.reg) (hi : P.pub.i<C.J)
    (hf : fits X=true) (π : P.pub.bank.perm P.pub.i=frontPerm P.lay.k P.lay.s) :
    let B := P.win.gs.length+P.lay.cost+(C.K₁+C.K₂)
    let tag := recordTag C (P.pub.i+1) (RecordWordMask.field P.inv)
    WF P.base P.gates ∧ P.gates.length≤B ∧ Below (P.base+P.gates.length) P.ports ∧
    ∃ w : Code C, advance P.pub.bank (reference P.pub.bank) P.pub.i (X,tag,v) = .inl w ∧
      P.ports.map (run x P.base P.gates)=List.ofFn w := by
  let S := P.pub
  let b := P.lay.base
  let F := P.win.gs
  let y := run x P.base F
  have bank := S.check_result X P.base x P.us I
  obtain ⟨fb,flag,_⟩ := S.selected X P.base x P.us I
  have zm : y S.z=0 := (run_lt _ _ _ I.hz).trans I.v0
  have zloc : S.z<b := I.hz.trans_le (Nat.le_add_right ..)
  obtain ⟨wf,cost,below,answer⟩ := P.lay.physical y v hr hu hR (held.run bd F)
    (bd.mono (Nat.le_add_right ..)) zloc zm
  let f := S.passWire P.base P.us
  let G := P.lay.gates
  let a := run y b G
  have fb' : f<b := fb
  have ac : (a f=1) ↔ (chooseList S.bank S.i X P.us).isSome := by
    change run y b G f=1 ↔ _
    rw [run_lt _ _ _ fb'];exact flag
  obtain ⟨mw,ms,mb,mv⟩ := RecordWordMask.physical a (b+G.length) f P.lay.pins
    (fb'.trans_le (Nat.le_add_right ..)) below
  have count : P.lay.pins.length=C.K₁+C.K₂ := by
    have u := congrArg List.length answer
    simpa only [List.length_map,List.length_ofFn] using u
  have eqLen : P.base+P.gates.length=(b+G.length)+P.suffix.length := by simp [gates,b,lay,G,Nat.add_assoc]
  have ev : run x P.base P.gates=run a (b+G.length) P.suffix := by
    rw [gates,run_append,run_append]; rfl
  dsimp only
  refine ⟨WF_append bank.1 (WF_append wf mw),?_,eqLen.symm ▸ mb,?_⟩
  · change (P.win.gs++(P.lay.gates++P.suffix)).length ≤ _
    rw [List.length_append,List.length_append]
    have ml : P.suffix.length=C.K₁+C.K₂ := ms.trans count
    omega
  · let tgt := RecordWordPermAddress.target C S.i v hr
    let w := (permWordC C.K₁ C.K₂ (S.bank.perm S.i) P.inv tgt).val
    let ok := (chooseList S.bank S.i X P.us).isSome
    refine ⟨if ok then w else 0,RecordWordMask.at_perm S.bank (reference S.bank) S.i v X P.inv hr hf hi,?_⟩
    rw [ev]
    change (RecordWordMask.pins (b+G.length) P.lay.pins.length).map _ = _
    change (RecordWordMask.pins (b+G.length) P.lay.pins.length).map (run a (b+G.length) (RecordWordMask.gates f P.lay.pins))=_
    rw [mv]
    by_cases hw : (chooseList S.bank S.i X P.us).isSome
    · rw [ite_eq_left (ac.mpr hw),ite_eq_left (show ok=true from hw)]
      change P.lay.pins.map a=List.ofFn (permWordC _ _ (S.bank.perm S.i) P.inv tgt).val
      rw [π];exact answer
    · rw [ite_eq_right (fun h => hw (ac.mp h)),ite_eq_right (show ¬ok=true from hw),count]
      exact (List.ofFn_const _ _).symm
end Inputs
end LinearQuerySynthesis.RandomSubcubic.RecordWordPermBank
