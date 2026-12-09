import LinearQuerySynthesis.RandomSubcubic.AssembledBit
import LinearQuerySynthesis.RandomSubcubic.WiredChainEmit

/-! Scanning the fixed root-pin description: selecting a decoded tag/register
pin is charged even if many requests ask for the same digit. Only these two
short (address-width) words are indexed, never the global gate list. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostRootPins
open SLC Exec Gen RootPins WiredProduct WiredChain

private def lookup : List ℕ → ℕ → Cnt ℕ
  | [],_ => ⟨0,1⟩
  | a::_,0 => ⟨a,1⟩
  | _::as,i+1 => do
    let j ← subN (i+1) 1
    lookup as j

private theorem lookup_val (xs : List ℕ) (j : ℕ) : (lookup xs j).val=xs.getD j 0 := by
  induction xs generalizing j with
  | nil => rfl
  | cons a as ih => cases j with
    | zero => rfl
    | succ i => simp [lookup,ih]

private theorem lookup_cost {Z : ℕ} (one : 1<2^Z) (xs : List ℕ) (j : ℕ) (hj : j<2^Z) :
    (lookup xs j).cost ≤ xs.length*cB Z+1 := by
  induction xs generalizing j with
  | nil => simp [lookup]
  | cons a as ih =>
    cases j with
    | zero => change 1≤_; omega
    | succ i =>
      have h := ih i (by omega)
      have c := cN_le_cB hj one
      simp only [lookup,cost_bind,subN_val,subN_cost,Nat.add_sub_cancel,List.length_cons]
      rw [Nat.add_mul,Nat.one_mul]; omega

def select {w : ℕ} (z o : ℕ) (ts rs : List ℕ) : List (Pin w) → Cnt (List ℕ)
  | [] => pure []
  | p::ps => do
    let a ← match p with
      | .zero => pure z
      | .one => pure o
      | .tag j => lookup ts j.val
      | .reg j => lookup rs j.val
    let t ← select z o ts rs ps
    (⟨a::t,1⟩ : Cnt _)

theorem select_val {w : ℕ} (b : ℕ) (ts rs : List ℕ) (ps : List (Pin w)) :
    (select b (b+1) ts rs ps).val = ps.map (pin b ts rs) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [select,pin,ih,lookup_val]

theorem select_cost {w Z : ℕ} (hz : 1<2^Z) (hw : w<2^Z) (z o : ℕ) (ts rs : List ℕ)
    (ht : ts.length≤w) (hr : rs.length≤w) (ps : List (Pin w)) :
    (select z o ts rs ps).cost≤ps.length*(w*cB Z+2) := by
  induction ps with
  | nil => simp [select]
  | cons p ps ih =>
    have ct := Nat.mul_le_mul_right (cB Z) ht
    have cr := Nat.mul_le_mul_right (cB Z) hr
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    cases p with
    | zero | one => simp only [select,cost_bind,cost_pure,Nat.zero_add]; omega
    | tag i =>
      have h := lookup_cost hz ts i.val (i.isLt.trans hw)
      simp only [select,cost_bind]; omega
    | reg i =>
      have h := lookup_cost hz rs i.val (i.isLt.trans hw)
      simp only [select,cost_bind]; omega

/-- Install the root gate stream exactly once, and return already-relocated
output wires in order. No repeated scan of the child per output wire. -/
def body {w : ℕ} (b : ℕ) (ts rs : List ℕ) (ps : List (Pin w)) (core : Circuit) : Cnt Circuit := do
  let o ← addN b 1
  let s ← addN b 2
  let pins ← select b o ts rs ps
  let m ← lenC pins
  let g ← lenC core.code
  let t ← addN m g
  let gs ← linkC s pins core.code []
  let os ← portsC s t core.out
  (⟨⟨Gt.const 0::Gt.const 1::gs,os⟩,2⟩ : Cnt _)

def overhead (Z w m g K : ℕ) :=
  m*(w*cB Z+2)+(m+g+3)*cB Z+g*(2*cB Z+1)+2*m+K*(2*cB Z+1)+2

theorem body_spec {Z w K b : ℕ} (ts rs : List ℕ) (tsw : ts.length=w) (rsw : rs.length=w)
    (ps : List (Pin w)) (core : Circuit) (hcore : CircuitOK ps.length K core)
    (hfit : b+w+ps.length+core.code.length+4<2^Z) :
    let c := body b ts rs ps core
    let pins := ps.map (pin b ts rs)
    let gs := RootPins.headG++link (b+2) pins core.code
    c.val=⟨gs,core.out.map (port (b+2) (ps.length+core.code.length))⟩ ∧
    c.cost≤overhead Z w ps.length core.code.length K := by
  dsimp only
  let pins := ps.map (pin b ts rs)
  have plen : pins.length=ps.length := List.length_map _
  obtain ⟨lv,lc⟩ := linkC_spec (by omega : b+2<2^Z) pins core.code [] (plen.symm ▸ hcore.wf)
    (by rw [plen]; omega)
  have pc := portsC_cost (by omega : b+2<2^Z) (by omega : ps.length+core.code.length<2^Z) core.out
    (hcore.live.mono (by omega))
  have sel := select_cost (by omega : 1<2^Z) (by omega : w<2^Z) b (b+1) ts rs tsw.le rsw.le ps
  have c1 := cN_le_cB (by omega : b<2^Z) (by omega : 1<2^Z)
  have c2 := cN_le_cB (by omega : b<2^Z) (by omega : 2<2^Z)
  have m := lenC_cost_le (l:=pins) (by rw [plen]; omega : pins.length<2^Z)
  have g := lenC_cost_le (l:=core.code) (by omega : core.code.length<2^Z)
  have s := cN_le_cB (by omega : ps.length<2^Z) (by omega : core.code.length<2^Z)
  simp only [body,val_bind,cost_bind,addN_val,lenC_val,addN_cost,select_val]
  change _ ∧ _ + (_ + (_+((lenC pins).cost+((lenC core.code).cost+(cN pins.length core.code.length+((linkC (b+2) pins core.code []).cost+((portsC (b+2) (pins.length+core.code.length) core.out).cost+2)))))))≤_
  rw [plen]
  constructor
  · rw [portsC_val]
    rw [show (linkC (b+2) (ps.map (pin b ts rs)) core.code []).val=link (b+2) pins core.code from lv.trans (List.append_nil _)]
    rfl
  · rw [hcore.width] at pc; rw [plen] at m lc
    simp only [overhead,Nat.add_mul]; omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostRootPins
