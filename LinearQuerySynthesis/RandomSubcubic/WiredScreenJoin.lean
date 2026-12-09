import LinearQuerySynthesis.RandomSubcubic.WiredScreenPayload
import LinearQuerySynthesis.RandomSubcubic.WiredScreenFull

/-! Compose the sparse mixer and its two output interfaces with the complete
Gram test and retain the full (not test-rounded) payload for the selector. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenJoin
open SLC Exec OracleRecords WiredScreenBank ComplexWireChain
set_option maxHeartbeats 2000000

variable {C : Config}

structure Feed (d s : ℕ) where
  gs : List Gt
  full : Parts d
  coarse : Port (s+s) (s+s)

def cost (K : Kernel) (s e v c u : ℕ) :=
  (u+1)*K.cost + 6*(WiredScreen.width s (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u))^2*(s+5)

def piece {d s : ℕ} (K : Kernel) (H : s+s ≤ K.k^K.h)
    (base z o W u e v c : ℕ) (g : Feed d s) : Piece :=
  let T := WiredScreen.complete K (base+g.gs.length) z o H g.coarse u e v c
  ⟨g.gs++T.1,T.2,payload d W g.full⟩

theorem piece_spec {i W v c base z o : ℕ} (K : Kernel) (ct : Certified K)
    (b : Bank C) (X : ArrayAt C (i+1)) (u : Code C)
    (H : C.drop (i+1)+C.drop (i+1) ≤ K.k^K.h) (g : Feed (dim C (i+1)) (C.drop (i+1))) (mem : Mem)
    (wf : WF base g.gs) (hz : z<base) (ho : o<base) (v0 : mem z=0) (v1 : mem o=1)
    (bd : Bounded K.W (base+g.gs.length) g.coarse)
    (rx : Reads K.W (SLC.run mem base g.gs) g.coarse
      (ComplexWire.block (ComplexWire.encode (C.testBits i) (coarse b i (mixed b i X u)).get)))
    (hn : C.drop (i+1) ≤ 2^c) (hd : StageWidths.Fits (C.testBits i) v (coarse b i (mixed b i X u)).get)
    (hw : (power C i+1)*((C.testBits i + C.testBits i)+((v+v+c)+c)) ≤ K.w)
    (hparts : ∃ y : Fin (dim C (i+1)) → Fin (dim C (i+1)) → Fin 2 → ℤ,
      (∀ j l, (mixed b i X u).get j l=⟨(y j l 0:ℚ)/2^(C.mixBits i),(y j l 1:ℚ)/2^(C.mixBits i)⟩) ∧
      ∀ j l a, Holds (SLC.run mem base g.gs) (g.full j l a) W (y j l a) ∧ Below (base+g.gs.length) (g.full j l a)) :
    let p := piece K H base z o W (power C i) (C.testBits i) v c g
    let w := SLC.run mem base p.gs
    WF base p.gs ∧ p.gs.length ≤ g.gs.length+cost K (C.drop (i+1)) (C.testBits i) v c (power C i) ∧
      WiredChoice.fits (base+p.gs.length) (WiredChoice.matrixWidth (dim C (i+1)) W) (p.lane u) ∧
      (w p.flag=1 ↔ passed b i (mixed b i X u)=true) ∧
      p.payload.map w=WiredChoice.matrixBits (C.mixBits i) W (mixed b i X u) := by
  let top := base+g.gs.length
  let T := WiredScreen.complete K top z o H g.coarse (power C i) (C.testBits i) v c
  obtain ⟨ww,out,sz,val⟩ := WiredScreen.complete_spec K ct H g.coarse (coarse b i (mixed b i X u))
    (SLC.run mem base g.gs) (hz.trans_le (Nat.le_add_right ..)) (ho.trans_le (Nat.le_add_right ..))
    ((run_lt _ _ _ hz).trans v0) ((run_lt _ _ _ ho).trans v1) bd rx hn hd (power C i) hw
  obtain ⟨y,hq,hy⟩ := hparts
  obtain ⟨low,reads⟩ := payload_spec (mixed b i X u) g.full (SLC.run mem base g.gs) y hq hy
  have ok : (SLC.run (SLC.run mem base g.gs) top T.1 T.2).val = (passed b i (mixed b i X u)).toNat := val
  have vb : SLC.run (SLC.run mem base g.gs) top T.1 T.2=1 ↔ passed b i (mixed b i X u)=true := by
    constructor
    · intro eq
      rw [eq] at ok
      cases he : passed b i (mixed b i X u) <;> simp_all
    · intro eq
      apply ZMod.val_injective 2
      simpa only [eq,Bool.toNat_true,ZMod.val_one] using ok
  change WF base (g.gs++T.1) ∧ (g.gs++T.1).length ≤ _ ∧
    (T.2<base+(g.gs++T.1).length ∧ Below (base+(g.gs++T.1).length) (payload _ W g.full) ∧ _) ∧
    (SLC.run mem base (g.gs++T.1) T.2=1 ↔ _) ∧ (payload _ W g.full).map (SLC.run mem base (g.gs++T.1))=_
  rw [List.length_append,←Nat.add_assoc,run_append]
  exact ⟨WF_append wf ww,Nat.add_le_add_left sz _,⟨out,low.mono (Nat.le_add_right ..),payload_length ..⟩,vb,
    (List.map_congr_left (fun j hj => run_lt _ _ _ (low j hj))).trans reads⟩

end LinearQuerySynthesis.RandomSubcubic.WiredScreenJoin
