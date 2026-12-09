import LinearQuerySynthesis.RandomSubcubic.WiredScreenReset
import LinearQuerySynthesis.RandomSubcubic.WiredArrayCap

/-! Append the genuine child-cap test, AND the bank-success wire with the
test, and provide a target-independent compact numerical child register.
The downstream wire arrays are meaningful even on histories already dead. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenGuard
open SLC Exec OracleRecords ComplexWireChain ComplexFeedbackInput
set_option maxHeartbeats 1000000
def check {d : ℕ} (base w e : ℕ) (P : ArrayPins d) := WiredArrayCap.gates base w e P
def live {d : ℕ} (base w e : ℕ) (P : ArrayPins d) := base+(check base w e P).length
def both {d : ℕ} (base w e selected : ℕ) : List Gt := [.and selected (WiredArrayCap.flag base d w e)]
def gs {d : ℕ} (base w e selected : ℕ) (P : ArrayPins d) :=
  check base w e P++(both (d:=d) base w e selected ++ WiredScreenReset.gates e (live base w e P) P)
def out {d : ℕ} (base w e : ℕ) (P : ArrayPins d) : ArrayPins d :=
  WiredScreenReset.out (live base w e P+1) e

def budget (d w e : ℕ) :=
  let W := WiredArrayCap.dimW w e
  let n := WiredArrayCap.N d
  n*W+3+6*W^2*(12*n+1)+1+n*(e+4)

theorem guarded {d w e v base selected : ℕ} (X : QArr d d) (P : ArrayPins d) (src : ℕ → ZMod 2)
    (win : Bool) (H : ArrayAtPins w base e v X P src)
    (hs : selected<base) (pass : src selected=1 ↔ win) :
    let G := gs base w e selected P
    let ok := win && fits X
    let m := run src base G
    WF base G ∧ G.length≤budget d w e ∧ live base w e P < base+G.length ∧
      (m (live base w e P)=1 ↔ ok) ∧
      ArrayAtPins (e+4) (base+G.length) e 2 (WiredScreenReset.data ok X) (out base w e P) m := by
  let ck := check base w e P
  let l := live base w e P
  let bb := both (d:=d) base w e selected
  let R := WiredScreenReset.gates e l P
  let x := run src base ck
  let y := run x l bb
  let ok := win && fits X
  obtain ⟨wf,flag,size,cap⟩ := WiredArrayCap.physical X P src H
  have spos : selected<l := hs.trans_le (Nat.le_add_right ..)
  have fpos : WiredArrayCap.flag base d w e<l := flag
  have bwf : WF l bb := by
    intro j hj
    change j<1 at hj
    have eq : j=0 := by omega
    subst j
    exact ⟨spos,fpos⟩
  have wx : x selected=if win then 1 else 0 := by
    rw [show x selected=src selected from run_lt _ _ _ hs]
    cases win with
    | true => exact pass.mpr rfl
    | false =>
      have bit : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
      exact (bit _).resolve_right (by intro h; simpa using pass.mp h)
  have atCap : x (WiredArrayCap.flag base d w e)=if fits X then 1 else 0 := cap
  have wy : y l=if ok then 1 else 0 := by
    change run x l (.and selected (WiredArrayCap.flag base d w e)::[]) l=_
    rw [run_cons_self];simp only [Gt.val,wx,atCap,ok];cases win <;> simp
  have small : ok=true → fits X=true := by simp [ok]
  have raw : ArrayAtPins w (l+1) e v X P y := (H.persist ck).persist bb
  obtain ⟨rwf,rsize,arr⟩ := WiredScreenReset.reset X P y ok raw (by omega : l<l+1) wy small
  have ein : base+(gs base w e selected P).length=l+1+R.length := by
    change base+(ck++(bb++R)).length=(base+ck.length)+1+R.length
    simp only [List.length_append,show bb.length=1 from rfl];omega
  have eval : run src base (gs base w e selected P)=run y (l+1) R := by
    change run src base (ck++(bb++R))=_
    simp only [run_append];rfl
  dsimp only
  rw [ein,eval]
  refine ⟨WF_append wf (WF_append bwf rwf),?_,by omega,?_,arr⟩
  · change (ck++(bb++R)).length≤_
    rw [List.length_append,List.length_append,show bb.length=1 from rfl]
    have cap0 : ck.length ≤ WiredArrayCap.N d * WiredArrayCap.dimW w e + 3 +
        6 * WiredArrayCap.dimW w e ^ 2 * (12 * WiredArrayCap.N d + 1) := size
    have len : R.length=WiredArrayCap.N d*(e+4) := rsize
    rw [len]
    dsimp only [budget]
    omega
  · change run y (l+1) R l=1 ↔ ok=true
    rw [run_lt _ _ _ (by omega : l<l+1),wy]
    cases ok <;> decide

end LinearQuerySynthesis.RandomSubcubic.WiredScreenGuard
