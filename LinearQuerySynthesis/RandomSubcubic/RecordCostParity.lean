import LinearQuerySynthesis.RandomSubcubic.ParityAnswer
import LinearQuerySynthesis.RandomSubcubic.ProductSerial

/-! Generate the last gate of the *raw* oracle and its full parity circuit
using two input pin streams. No lookup into a prefix of the output stream. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostParity
open SLC Exec Gen

def scan (flag : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Cnt (List Gt)
  | k, acc, w::ws,m::ms => do
    let u ← addN k 1
    let n ← addN k 2
    let tail ← scan flag n u ws ms
    (⟨.and w m :: .xor acc k :: tail,2⟩ : Cnt _)
  | _, acc,_,_ => ⟨[.and flag acc],1⟩

theorem scan_value (flag k acc : ℕ) (ws ms : List ℕ) :
    (scan flag k acc ws ms).val = selBit k acc ws ms ++ [.and flag (selOut k acc ws ms)] := by
  induction ws generalizing ms k acc with
  | nil => cases ms <;> rfl
  | cons w ws ih =>
    cases ms with
    | nil => rfl
    | cons m ms => simp [scan,selBit,selOut,ih]

theorem scan_cost {Z : ℕ} (hz : 2<2^Z) (flag k acc : ℕ) (ws ms : List ℕ)
    (hk : k+2*ws.length≤2^Z) :
    (scan flag k acc ws ms).cost≤ws.length*(2*cB Z+2)+1 := by
  induction ws generalizing ms k acc with
  | nil => cases ms <;> simp [scan]
  | cons w ws ih =>
    cases ms with
    | nil => change 1≤_; omega
    | cons m ms =>
      rw [List.length_cons,Nat.mul_add,Nat.mul_one] at hk
      have a := cN_le_cB (by omega : k<2^Z) (by omega : 1<2^Z)
      have b := cN_le_cB (by omega : k<2^Z) hz
      have c := ih (k:=k+2) (acc:=k+1) ms (by omega)
      simp only [scan,cost_bind,addN_val,addN_cost,List.length_cons]
      rw [Nat.add_mul,Nat.one_mul]
      omega

def finish (base flag : ℕ) (ws : List ℕ) : Cnt (List Gt) := do
  let K ← lenC ws
  let ms ← rangeC 0 K
  let n ← addN base 1
  let t ← scan flag n base ws ms
  (⟨Gt.const 0::t,1⟩ : Cnt _)

theorem value {K : ℕ} (base flag : ℕ) (out : Fin K → ℕ) :
    (finish base flag (List.ofFn out)).val = ParityAnswer.finish base flag out Fin.val := by
  have h : List.range' 0 K = List.ofFn (Fin.val (n:=K)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'; simp
  simp [finish,ParityAnswer.finish,ParityAnswer.scan,scan_value,rangeC_val,h]

theorem cost {Z base flag : ℕ} (ws : List ℕ) (hz : 2<2^Z) (fit : base+1+2*ws.length≤2^Z) :
    (finish base flag ws).cost ≤ ws.length*(4*cB Z+2)+cB Z+2 := by
  have a := lenC_cost_le (by omega : ws.length<2^Z)
  have b := rangeC_cost_le (by omega : 0+ws.length<2^Z)
  have c := cN_le_cB (by omega : base<2^Z) (by omega : 1<2^Z)
  have d := scan_cost hz flag (base+1) base ws (List.range' 0 ws.length) fit
  simp only [finish,cost_bind,lenC_val,rangeC_val,addN_cost,addN_val]
  calc
    _ ≤ ws.length*cB Z+(ws.length*cB Z+(cB Z+(ws.length*(2*cB Z+2)+1+1))) := by omega
    _ = _ := by ring

end LinearQuerySynthesis.RandomSubcubic.RecordCostParity
