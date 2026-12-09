import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGatesE
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualPrepared
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualRawData
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualRawHeader
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsFinal
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

def raw (Y : Lay) (a : AT) (k : NE) (L d : ℕ) : Prog :=
  .seq (rawData Y a k L d) (.seq (rawHeader Y d) (emit Y d))

private theorem raw_charge {A B W k len a N o p Z v : ℕ}
    (hB : A+W+1 ≤ B) (ha : a*(o+1) ≤ A) (hn : N ≤ A) (ho : p ≤ A)
    (hk : k+1 ≤ A) (hl : len ≤ A) (hZ : 1 ≤ Z) :
    (8 + ATY.KA 12 12*a*(o+1) + (p + 24*N+8))*cB Z +
    (80*cB Z + (k+1)*(4*W11aeT.U (Z+2) v) +
    (208*(len+0+W+1)*W11aeT.U (Z+2) v + 40*cB Z)) ≤ 20000*B*(v+cB Z) := by
  have hU : W11aeT.U (Z+2) v ≤ 40*(v+cB Z) := by unfold W11aeT.U cB; nlinarith
  have hd : 8 + ATY.KA 12 12*a*(o+1) + (p+24*N+8) ≤ 240*B := by
    norm_num [ATY.KA, Nat.mul_assoc] at *
    omega
  have hh : k+1 ≤ B := by omega
  have he : len+0+W+1 ≤ B := by omega
  have c1 := Nat.mul_le_mul hd (show cB Z ≤ v+cB Z by omega)
  have c2 := Nat.mul_le_mul hh (Nat.mul_le_mul_left 4 hU)
  have c3 := Nat.mul_le_mul (Nat.mul_le_mul_left 208 he) hU
  have misc : cB Z ≤ B*(v+cB Z) := (show cB Z ≤ v+cB Z by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  simp only [Nat.mul_assoc] at c1 c3 ⊢
  rw [show B*(4*(40*(v+cB Z))) = 160*(B*(v+cB Z)) by ring] at c2
  rw [show 208*(B*(40*(v+cB Z))) = 8320*(B*(v+cB Z)) by ring] at c3
  omega

set_option maxHeartbeats 1400000 in
theorem raw_entry {Y : Lay} {F : Fx} {Zb : ℕ} (H : HypB Y F 12 12) (room : CacheRoom Y)
    (a : AT) (k : NE) (L d : ℕ) :
    YTSpecY Y F Zb 20000 (BCYc.crY Y F) (.raw a k) L d (raw Y a k L d) := by
  intro hD ctx bc y s hL hb hlt hwidth hok hy hfit hr hc
  let args := a.eval F.E ctx
  let m := k.eval F.E ctx
  let e := YC.YE.bc args [] (List.range m)
  have ev : (YT.raw a k).eval F.E ctx = e := rfl
  change ytLtV F.E F.Z Zb ctx (.raw a k) at hlt
  have hlt' : atLtV F.E F.Z ctx a ∧ k.Lt F.E ctx F.Z ∧ args.length+m < 2^F.Z := hlt
  have width : (List.range m).length ≤ F.W := hwidth _ _ _ (by rw [ev]; exact List.mem_singleton_self _)
  have vars : ∀ pr ∈ args, pr.1 < y.t := (show e.VarsLt y.t from hok 0 (by simp)).1
  obtain ⟨u,v,w⟩ := y.next_mono F [e]
  have fit0 := FitY.mono hfit u v w
  obtain ⟨rel₁, fr₁, a₁, out₁, data, na, no, c₁⟩ := raw_data a k H room hD hL hb hlt' hy fit0 hr hc vars
  have sA : 1 ≤ szAT a := by cases a <;> simp [szAT]
  have sK := one_le_szNE k
  have hd' : L+d+(szAT a+szNE k+1) ≤ Y.D := hD
  obtain ⟨ready, rel₂, fr₂, ar₂, out₂, c₂⟩ := raw_header (L := L) (d := d) H room (by omega) (by omega) fit0 hy
    rel₁ data na no hlt'.2.2
  obtain ⟨rel₃, gd, out₃, fr₃, win, c₃⟩ := emit_prepared (L := L) (d := d) H room (by omega) (by omega) hy hfit rel₂
    hok width (by simpa using (show args.length < 2^F.Z by have := hlt'.2.2; omega)) ready
  dsimp only [raw, run_seq_val, run_seq_cost]
  refine ⟨rel₃, gd, out₃.trans (by rw [out₂, out₁]; rfl), (fr₁.trans fr₂).trans fr₃, ?_, ?_⟩
  · intro i hi
    exact (win i hi).trans ((congrFun ar₂ i).trans (congrFun a₁ i))
  · let S := szYT (.raw a k)
    let O := YT.ob F.E bc (.raw a k)
    let A := S*(O+1)
    let B := A + (y.gs F [e]).length + (y.ins [e]).length*(F.W+1)
    have hs : S = szAT a + szNE k + 1 := rfl
    have ho : O = a.ob F.E bc + k.ob + k.vb F.E bc + 1 := rfl
    have hS : S ≤ A := Nat.le_mul_of_pos_right _ (by omega)
    have hO : O+1 ≤ A := Nat.le_mul_of_pos_left _ (by omega)
    have hi : (y.ins [e]).length = 1 := rfl
    have hB : A+F.W+1 ≤ B := by dsimp only [B]; rw [hi,one_mul]; omega
    have hlen : args.length ≤ a.ob F.E bc := AT.length_le H.tabOK a hb
    have hval : m ≤ k.vb F.E bc := NE.eval_le_vb H.tabOK hb k
    have cnt := raw_charge (Z := F.Z) (v := F.v) (a := szAT a) (N := szNE k) (o := a.ob F.E bc)
      (p := k.ob) (W := F.W) (len := args.length) (k := m) hB
      (Nat.mul_le_mul (by omega : szAT a ≤ S) (by omega : a.ob F.E bc+1 ≤ O+1)) (by omega) (by omega)
      (by omega) (by omega) H.Z1
    have tc := (Nat.add_le_add c₁ (Nat.add_le_add c₂ c₃)).trans cnt
    change _ ≤ _ + 20000*B*(F.v+cB F.Z)
    exact tc.trans (Nat.le_add_left _ _)

end LinearQuerySynthesis.IBC.D11G.GY.Block
