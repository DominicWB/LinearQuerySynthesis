import LinearQuerySynthesis.RandomSubcubic.RecordWordFreq
import LinearQuerySynthesis.RandomSubcubic.RecordWordRowInput
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalBatch

/-! Physical composition of frequency decoder and both complete row words.
Primary inputs are the numbered register and the grid digits. No input
supplies acceptance, membership, prefix floors, payloads, or a fixed point. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordRowJoined
open SLC Exec RwC FqC WiredProduct
attribute [local instance 2000] Enum.instPi
set_option maxHeartbeats 1200000

structure Layout where
  R : RPar
  P : ℕ
  KM : ℕ
  A : ℕ

namespace Layout
variable (S : Layout)
def F : RecordWordFreq.Layout := ⟨⟨S.R.W,S.R.s,S.R.L,S.P,S.KM,S.A⟩,1,S.R.L+2,by change 1+S.R.L<S.R.L+2;omega⟩
def D : RecordWordRow.Layout := ⟨S.R,0,1,2,2+S.R.s,3+S.R.s+(S.R.K₁+S.R.K₂+S.R.Kh+S.R.bF),by omega⟩
def select {α : Type} (q m b : α) (u : ℕ→α) (j : ℕ) :=
  if j=0 then q else if j=1 then m else if j<2+S.R.s then u (j-2) else b
def freqEnd := S.F.base+S.F.gateList.length
def words := S.select (inWords S.R.W 0) (S.F.loc S.F.o) (S.F.loc (S.F.o+S.F.R.oFin+S.R.s))
  (fun j => S.F.loc (S.F.o+S.F.R.oFin+j))
def pins := RecordTerminalBatch.flat S.R.W S.D.o S.words
def gs := S.F.gateList++link S.freqEnd S.pins S.D.gateList
def output (v : List ℕ) := v.map (port S.freqEnd (S.pins.length+S.D.gateList.length))

structure Widths (Aq : ℕ) : Prop where
  hp : 2≤S.P
  hpm : S.P≤2^S.KM
  hm : (S.R.L+2)*2^S.KM ≤ 2^S.A
  ha : (2*S.R.L+2)*S.P*S.P ≤ 2^S.A
  hw : 2*S.A+Nat.clog 2 S.P+4<S.R.W-1
  hs : S.R.s≤S.P
  hw' : 25*(S.A+Nat.clog 2 S.P)<S.R.W-1
  hL : S.R.L<2^S.KM
  hmcap : 2^S.KM≤2^Aq
  cWB : 0<S.R.cWB ∧ S.R.cWB≤2^Aq
  cWc : 0<S.R.cWc ∧ S.R.cWc≤2^Aq
  cMA : 0<S.R.cMA ∧ S.R.cMA≤2^Aq
  rad : S.R.cMA=(S.R.L+1)*S.R.k
  k : 0<S.R.k
  size : S.R.Q*(S.R.X+1)+S.R.X+S.R.L+S.R.s ≤ 2^Aq
  tD : 2^Aq*2^Aq≤2^S.R.tD
  width : Aq+4<S.R.W-1
  bF : 1≤S.R.bF
  workspace : 3*GtC.Ks S.R.qQ S.R.bF+(GtC.pF S.R.bF+3)*(S.R.bF+1)+8<S.R.W-1
  ht : Aq+1≤S.R.tD
  wh : S.R.tD*(11*S.R.L+26)<S.R.W-1
  hB : S.R.B*((S.R.Q+1)*(S.R.Q+1))≤2^Aq
  hk₁ : S.R.K₁≤S.R.W
  hk₂ : S.R.K₂≤S.R.W

theorem joined [NeZero S.R.k] [NeZero S.R.B] {Aq q : ℕ} (H : S.Widths Aq)
    (v : ℕ→ℤ) (t : Grid (2^S.KM) S.R.L × (Fin (S.R.L+1) × Fin S.R.k))
    (off : Fin S.R.Q) (lb : Fin S.R.K₁→ZMod 2)
    (em : t.2.1.val=S.R.mN q) (ea : t.2.2.val=S.R.aN q) (ofld : off.val=S.R.offN q) (label : bitsNat lb=S.R.NN q)
    (hq : v 0=(q:ℤ)) (qcap : q<2^Aq) (deg : v 1=t.1.1.val)
    (digits : ∀ j (hj:j<S.R.L),v (2+j)=(t.1.2 ⟨j,hj⟩).val)
    (inRange : ∀ j<S.F.o,InRange S.R.W (v j)) :
    let x := run (S.F.seed v) S.F.base S.gs
    WF S.F.base S.gs ∧ S.gs.length ≤ S.F.cost+(S.D.o*S.R.W+(S.D.cost+1)+1) ∧
      Below (S.F.base+S.gs.length) (S.output S.D.leftPins) ∧ Below (S.F.base+S.gs.length) (S.output S.D.rightPins) ∧
      (S.output S.D.leftPins).map x=List.ofFn (rowWord₁C (s:=S.R.s) S.P S.R.K₁ S.R.K₂ S.R.Q S.R.B (0:Fin S.R.k) t off).val ∧
      (S.output S.D.rightPins).map x=List.ofFn (rowWord₂C (s:=S.R.s) S.P S.R.K₁ S.R.K₂ S.R.Q S.R.B (0:Fin S.R.k) t lb).val := by
  let y := run (S.F.seed v) S.F.base S.F.gateList
  let m:=(-t.1).1.val
  let b : ℕ:=if (decodeQ (s:=S.R.s) S.P (-t.1)).isSome then 1 else 0
  have bcap : b≤1 := by unfold b; split <;> decide
  have mcap : m<2^Aq := (ZMod.val_lt _).trans_le H.hmcap
  have wp : 0<S.R.W := by have := H.width; omega
  obtain ⟨fw,fc,bd,md,ok,u,um,mems⟩ := S.F.decoded v t.1 deg digits inRange H.hp H.hpm H.hm H.ha H.hw H.hs H.hw'
  have qh : Holds (S.F.seed v) (inWords S.R.W 0) S.R.W (q:ℤ) := hq ▸ inBits_holds _ _ v (i:=0) (by change 0<S.R.L+2;omega) wp
  have qb : Below S.F.base (inWords S.R.W 0) := by
    intro j hj; simp [inWords,List.mem_range'_1] at hj
    change j<(S.R.L+2)*S.R.W;nlinarith
  let V := S.select (q:ℤ) (m:ℤ) (b:ℤ) (fun j=>(u j:ℤ))
  have qb' := qb.mono (Nat.le_add_right S.F.base S.F.gateList.length)
  have md' : Holds y (S.F.loc S.F.o) S.R.W (m:ℤ) := md
  have ok' : Holds y (S.F.loc (S.F.o+S.F.R.oFin+S.R.s)) S.R.W (b:ℤ) := by
    unfold b;push_cast;exact ok
  have head : S.F.o<S.F.o+S.F.R.nQ := by dsimp only [QPar.nQ];omega
  have near j (hj:j≤S.R.s) : S.F.o+S.F.R.oFin+j<S.F.o+S.F.R.nQ := by
    change j≤S.F.R.s at hj;dsimp only [QPar.nQ,QPar.oFin];omega
  have pinned (j : ℕ) : Holds y (S.words j) S.R.W (V j) ∧ Below S.freqEnd (S.words j) := by
    dsimp only [V,words,select];split
    · exact ⟨qh.run qb _,qb'⟩
    · split
      · exact ⟨md',bd _ head⟩
      · split
        · rename_i hj;have ix : j-2<S.R.s := by omega
          exact ⟨(um _ ix).2,bd _ (near _ ix.le)⟩
        · exact ⟨ok',bd _ (near _ le_rfl)⟩
  have okread : V (2+S.R.s)=(b:ℤ) := by simp [V,select,show 2+S.R.s≠1 by omega]
  have uread j (hj:j<S.R.s) : V (2+j)=(u j:ℤ) := by simp [V,select,hj,show 2+j≠1 by omega]
  have raw : S.D.Raw V q m Aq b u :=
    ⟨by dsimp only [D];omega,by simp [D,V,select],qcap,by simp [D,V,select],mcap,
     fun j h => ⟨uread j h,(um j h).1⟩,⟨okread,bcap⟩,H.cWB,H.cWc,H.cMA,H.rad,H.k,H.size,H.tD,H.width,H.bF,H.workspace⟩
  have safe (n : ℕ) (h:n<2^Aq) : InRange S.R.W (n:ℤ) := by
    have p := h.trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (show Aq≤S.R.W-1 by have := H.width;omega))
    exact ⟨(neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg _),by exact_mod_cast p⟩
  have safeBit (n : ℕ) (h:n≤1) : InRange S.R.W (n:ℤ) := by
    have p : 1<2^(S.R.W-1) := Nat.one_lt_two_pow (by have := H.width;omega)
    exact ⟨(neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg _),by exact_mod_cast h.trans_lt p⟩
  have safeV (j : ℕ) : InRange S.R.W (V j) := by
    dsimp only [V,select];split
    · exact safe _ qcap
    · split
      · exact safe _ mcap
      · split
        · exact safeBit _ (um (j-2) (by change j-2<S.R.s;omega)).1
        · exact safeBit _ bcap
  let : NeZero S.D.R.k := ‹NeZero S.R.k›
  let : NeZero S.D.R.B := ‹NeZero S.R.B›
  obtain ⟨dw,dc,_,_,lval,rval⟩ := S.D.actual V raw t S.P off lb em ea ofld label rfl rfl mems H.hL H.ht H.wh
    (fun j _ => safeV j) H.hB H.hk₁ H.hk₂
  have plen : S.pins.length=S.D.base := List.length_ofFn
  obtain ⟨bp,eq⟩ := RecordTerminalBatch.pin_spec wp V y S.words (n:=S.D.o) (fun j _ => pinned j)
  have dw' : WF S.pins.length S.D.gateList := plen.symm ▸ dw
  have graph := link_wf _ _ _ bp dw'
  have bound (p : List ℕ) : Below (S.F.base+S.gs.length) (S.output p) := by
    intro j hj;obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    rw [gs,List.length_append,WiredProduct.length,←Nat.add_assoc]
    exact (port_lt _ _ _).trans_le (by dsimp only [freqEnd];omega)
  have eq' : input y S.pins=S.D.memory V := eq
  have map (p : List ℕ) : (S.output p).map (run (S.F.seed v) S.F.base S.gs) = p.map (run (S.D.memory V) S.D.base S.D.gateList) := by
    rw [gs,run_append,output,List.map_map]
    apply List.map_congr_left;intro j _
    exact (link_spec S.freqEnd S.pins S.D.gateList y bp dw' j).trans (by rw [eq',plen])
  refine ⟨WF_append fw graph,?_,bound _,bound _,(map _).trans lval,(map _).trans rval⟩
  rw [gs,List.length_append,WiredProduct.length,plen]
  exact Nat.add_le_add fc (Nat.add_le_add_right (Nat.add_le_add_left dc _) _)
end Layout
end LinearQuerySynthesis.RandomSubcubic.RecordWordRowJoined
