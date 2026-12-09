import LinearQuerySynthesis.Consistency.SubcubicCounts.ColPhase
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalPort

/-!
Stages (all package modules): the seed and the cumulative floors of the masses
(`Route.live_floors`), the phase residues of the conjugated path outputs (`column_phases`,
part 1), then the terminal reader twice (`RecordTerminalPort.publish`, tags 1 and 2). The terminal
width `aw` is chosen from the stage widths, so no width side condition is left to the caller,
on every tape (`hF` from the floors' signed range, `hP` from `angleIdx < 2^bB`).
-/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnWords
open SLC Exec FbC TermS WiredProduct WiredChain RecordColumn RecordColumn.Arrays RecordTerminalRead
  RecordTerminalPort FlattenRecord ComplexFeedbackInput

theorem phaseQ_diagonal {s L : ℕ} (b K Pr : ℕ) (z : Grid (2^K) L) :
    (phaseQ (s:=s) b K Pr z).get = Matrix.diagonal fun l => (phaseQ (s:=s) b K Pr z).get l l := by
  unfold phaseQ
  rw [QArr.get_ofMat]
  simp

theorem mass_nonneg {s k L : ℕ} (b : ℕ) (Z X : QArr s s) (C : QArr s k) (i : Fin s)
    (ma : Fin (L+1) × Fin k) : 0 ≤ colMassQ b Z X C i ma := by
  unfold colMassQ
  split
  · rfl
  · unfold QC.normSq
    exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- The parameters and input pins of one internal-column record-word block. -/
structure Plan (P : Shape) (d : ℕ) where
  R : Route P d
  n : ℕ
  L : ℕ
  Q : ℕ
  ea : ℕ
  ez : ℕ
  va : ℕ
  vz : ℕ
  prec : ℕ
  bB : ℕ
  K₁ : ℕ
  K₂ : ℕ
  base : ℕ
  zp : ℕ
  op : ℕ
  a : ArrayPins d
  z : ArrayPins P.s
  reg : List ℕ
  T : List ℕ
  lb : List ℕ

namespace Plan
variable {P : Shape} {d : ℕ} (G : Plan P d)
def e := Route.E G.ea G.ez P.b
def w := Route.wide G.n G.e G.va G.vz G.L
def w' := RecordColumnMass.wide G.L P.k G.Q G.w
def D := RecordColumnMass.dim G.L P.k
def inPins := G.R.portInputs G.n G.e G.ea G.ez G.va G.vz G.L G.zp G.a G.z G.reg
def seed := Seed.code P G.w G.e G.L G.base G.zp G.op G.inPins
def r (j : ℕ) (c : Fin P.k) (q : ℕ) := Seed.port P G.w G.e G.L G.base G.zp G.op G.inPins j c.val q
/-- Seed and cumulative floors. -/
def floorsG := G.seed ++ RecordColumnMass.code G.L P.k G.Q P.b G.w (G.base+G.seed.length) G.zp G.op G.r
def F := RecordColumnMass.out G.L P.k G.Q P.b G.w (G.base+G.seed.length) G.zp G.op G.r
def base₁ := G.base+G.floorsG.length
/-- Phase residues. -/
def phaseG := gates G.L P.k G.w G.prec G.bB G.base₁ G.zp G.r
def Ap (t : ℕ) := pins G.L P.k G.w G.prec G.bB G.base₁ t
def base₂ := G.base₁+G.phaseG.length
/-- The terminal reader's width parameter. -/
def aw := G.w'+G.bB+G.K₁+G.K₂+Nat.size G.Q+Nat.size G.D+1
def Tp := WiredScreen.resize G.T (Idx.W G.D G.aw)
def Lp := WiredScreen.resize G.lb (Idx.W G.D G.aw)
/-- The first-lookup reader (tag 1) and the second-lookup reader (tag 2). -/
def c₁ := connector G.D G.aw G.Q (2^G.bB) G.K₁ G.K₂ G.base₂ G.zp G.op G.op G.zp G.Tp G.Lp G.F G.Ap
def base₃ := G.base₂+G.c₁.code.length
def c₂ := connector G.D G.aw G.Q (2^G.bB) G.K₁ G.K₂ G.base₃ G.zp G.op G.zp G.op G.Tp G.Lp G.F G.Ap
/-- The whole block. -/
def code := G.floorsG++G.phaseG++G.c₁.code++G.c₂.code
def flBound := 6*G.w^2*(P.n*16+G.L*P.stride*(4*P.s+2))+84*G.w'^2*(G.D+1)
/-- Its worst-case gate count. -/
def size := G.flBound+cost G.L P.k G.w G.prec G.bB+2*bound G.D G.aw G.K₁ G.K₂
end Plan

/-- The internal-column masses and phase residues at the array `A` through the route. -/
abbrev mOf {P : Shape} {d : ℕ} (R : Route P d) (L b : ℕ) (Z : QArr P.s P.s) (A : QArr d d)
    (i : Fin P.s) := colMassQ (L:=L) b Z (QArr.ofMat ((R.D A)*Z.get)) (R.C A) i
abbrev pOf {P : Shape} {d : ℕ} (R : Route P d) (L prec bB b : ℕ) (Z : QArr P.s P.s) (A : QArr d d)
    (i : Fin P.s) := colPhQ (L:=L) prec bB b Z (QArr.ofMat ((R.D A)*Z.get)) (R.C A) i

/-- **Internal-column record words on live pins (`ColWords.one`).** For every tape: from live array pins of
`A`, of the diagonal phase array `phaseQ bz K Pr zgrid`, of the row register (value `i`), of the
tape index `t` and of the label word `lw`, the block `G.code` is well formed, has at most
`G.size` gates, and its two output registers hold the two record words of the internal column
`i` of `colRecsQ` for every `Vq` whose lower blocks are the routed blocks of `A`. -/
theorem words {P : Shape} {d : ℕ} [NeZero P.k] (G : Plan P d) {bz K Pr wr wa wz wT wN : ℕ}
    (hs : P.s≤2^G.n) {x : ℕ → ZMod 2} (zlt : G.zp<G.base) (olt : G.op<G.base)
    (z0 : x G.zp=0) (o1 : x G.op=1) {A : QArr d d} (zgrid : Grid (2^K) G.L)
    (hA : ArrayAtPins wa G.base G.ea G.va A G.a x)
    (hZ : ArrayAtPins wz G.base G.ez G.vz (phaseQ (s:=P.s) bz K Pr zgrid) G.z x)
    {i : Fin P.s} (hr : Holds x G.reg wr (i.val:ℤ)) (ir : Below G.base G.reg)
    (hw : 1≤wr) (signed : InRange wr (i.val:ℤ))
    (hE : P.E=Route.E G.ea G.ez P.b+Route.E G.ea G.ez P.b) (hp : 7≤G.prec) (hb : 1≤G.bB)
    (Vq : Matrix (Fin P.k ⊕ Fin P.s) (Fin P.k ⊕ Fin P.s) QC)
    (hD : Vq.toBlocks₂₂=G.R.D A) (hC : Vq.toBlocks₂₁=A.get.submatrix G.R.rr G.R.cr)
    (t : Fin G.Q) (lw : Fin G.K₁ → ZMod 2)
    (Tv : Holds x G.T wT (t.val:ℤ)) (Tb : Below G.base G.T) (sT : 1≤wT) (iT : InRange wT (t.val:ℤ))
    (Lv : Holds x G.lb wN (bitsNat lw:ℤ)) (Lb : Below G.base G.lb) (sN : 1≤wN)
    (iN : InRange wN (bitsNat lw:ℤ)) :
    let recs := colRecsQ G.Q G.prec G.bB P.b bz K Pr Vq (.inl (.inr i)) zgrid
    WF G.base G.code ∧ G.code.length≤G.size ∧
      Below (G.base+G.code.length) G.c₁.out ∧ Below (G.base+G.code.length) G.c₂.out ∧
      G.c₁.out.map (run x G.base G.code) =
        List.ofFn (wordR₁ G.K₁ G.K₂ G.Q (2^G.bB) (codeCol (0:Fin P.k)) recs (lgC 0) t) ∧
      G.c₂.out.map (run x G.base G.code) =
        List.ofFn (wordR₂ G.K₁ G.K₂ G.Q (2^G.bB) (decCol (0:Fin P.k)) recs lw) := by
  intro recs
  have diag := phaseQ_diagonal (s:=P.s) (L:=G.L) bz K Pr zgrid
  -- stage 1: seed and floors
  obtain ⟨fwf,flen,fval⟩ := G.R.live_floors (Q:=G.Q) (L:=G.L) hs zlt olt z0 o1 hA hZ diag hr ir hw
    signed hE
  change WF G.base G.floorsG at fwf
  change G.floorsG.length≤G.flBound at flen
  obtain ⟨-,-,svals⟩ := G.R.live (L:=G.L) hs zlt olt z0 o1 hA hZ diag hr ir hw signed hE
  have we : 1≤G.w := by unfold Plan.w Route.wide Shape.W; omega
  have sl : G.base+G.seed.length≤G.base₁ := by
    show G.base+G.seed.length≤G.base+(G.seed++_).length
    rw [List.length_append]; omega
  have xs : run x G.base G.floorsG = run (run x G.base G.seed) (G.base+G.seed.length)
      (RecordColumnMass.code G.L P.k G.Q P.b G.w (G.base+G.seed.length) G.zp G.op G.r) := run_append ..
  -- stage 2: phase residues
  obtain ⟨pwf,plen,pval⟩ := column_phases (L:=G.L) (b:=P.b) (Zt:=phaseQ (s:=P.s) bz K Pr zgrid)
    (X:=QArr.ofMat ((G.R.D A)*(phaseQ (s:=P.s) bz K Pr zgrid).get)) (C:=G.R.C A) (i:=i)
    (x:=run x G.base G.floorsG) (base:=G.base₁) we hp hb (zlt.trans_le (Nat.le_add_right ..))
    ((run_lt _ _ _ zlt).trans z0) G.r
    (fun j hj c q hq => by
      obtain ⟨h,bd,iv⟩ := svals j hj c q hq
      refine ⟨?_,bd.mono sl,iv⟩
      rw [xs]; exact h.run bd _)
  change WF G.base₁ G.phaseG at pwf
  change G.phaseG.length≤cost G.L P.k G.w G.prec G.bB at plen
  have hb₁ : G.base≤G.base₁ := Nat.le_add_right ..
  have hb₂ : G.base₁≤G.base₂ := Nat.le_add_right ..
  -- widths of the terminal reader
  have sF : 0<G.w' := by unfold Plan.w' RecordColumnMass.wide RecordColumnPrefix.width; omega
  obtain ⟨-,-,hV⟩ := width_gt G.w G.prec G.bB
  have pw {u v : ℕ} (h : u≤v) : 2^u≤2^v := Nat.pow_le_pow_right (by decide) h
  have ha : 0<G.aw := by unfold Plan.aw; omega
  have qs := Nat.lt_size_self G.Q
  have ds := Nat.lt_size_self G.D
  have hq : G.Q+1≤2^G.aw := qs.trans_le (pw (by unfold Plan.aw; omega))
  have hbb : 2^G.bB≤2^G.aw := pw (by unfold Plan.aw; omega)
  have hw₂ : G.K₂≤RecordTerminalPayload.width G.aw := by
    unfold RecordTerminalPayload.width Plan.aw; omega
  have hW : 0<Idx.W G.D G.aw := by show 0<(G.aw+2)*40+2; omega
  have hzW : Idx.h G.D≤Idx.W G.D G.aw := by
    have : Nat.clog 2 (G.D+1)≤Nat.size G.D := Nat.clog_le_of_le_pow ds
    show Nat.clog 2 (G.D+1)≤(G.aw+2)*40+2
    unfold Plan.aw; omega
  have ht : t.val≤2^G.aw := (t.isLt.trans qs).le.trans (pw (by unfold Plan.aw; omega))
  have hN : bitsNat lw≤2^G.aw := (bitsNat_lt lw).le.trans (pw (by unfold Plan.aw; omega))
  have hd : 2*G.D≤2^G.aw := by
    have : 2^(Nat.size G.D+1)≤2^G.aw := pw (by unfold Plan.aw; omega)
    rw [pow_succ] at this; omega
  have hF (k : ℕ) (hk : k≤G.D) :
      cumF G.Q (flat (mOf G.R G.L P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i)) k≤2^G.aw := by
    obtain ⟨-,-,iv⟩ := fval k hk
    have lt : (cumF G.Q (flat (mOf G.R G.L P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i)) k:ℤ)<
      2^(G.w'-1) := iv.2
    have lt' : cumF G.Q (flat (mOf G.R G.L P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i)) k<
      2^(G.w'-1) := by exact_mod_cast lt
    exact lt'.le.trans (pw (by unfold Plan.aw; omega))
  -- the shared inputs of both readers, at any later memory agreeing below `base₂`
  have conn (y : ℕ → ZMod 2) (n q₁ q₂ tag : ℕ) (hn : G.base₂≤n)
      (agree : ∀ j<G.base₂, y j=run (run x G.base G.floorsG) G.base₁ G.phaseG j)
      (hf : q₁<n) (hg : q₂<n) (fok : y q₁=1 ↔ tag=1) (gok : y q₂=1 ↔ tag=2) :
      let c := connector G.D G.aw G.Q (2^G.bB) G.K₁ G.K₂ n G.zp G.op q₁ q₂ G.Tp G.Lp G.F G.Ap
      CircuitOK n (G.K₁+G.K₂) c ∧ c.code.length≤bound G.D G.aw G.K₁ G.K₂ ∧
        evaluate n c y=List.ofFn (if tag=1 then WiredTerminal.first G.K₁ G.K₂ G.Q (2^G.bB)
            (flat (mOf G.R G.L P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i))
            (flat (pOf G.R G.L G.prec G.bB P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i)) t.val
          else if tag=2 then WiredTerminal.second G.K₁ G.K₂ G.Q (2^G.bB)
            (flat (mOf G.R G.L P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i))
            (flat (pOf G.R G.L G.prec G.bB P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i)) (bitsNat lw)
          else 0) := by
    have mv {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds (run (run x G.base G.floorsG) G.base₁ G.phaseG) ws W v)
        (bd : Below G.base₂ ws) : Holds y ws W v ∧ Below n ws :=
      ⟨h.congr fun j hj => (agree j (bd j hj)).symm,bd.mono hn⟩
    have mx {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds x ws W v) (bd : Below G.base ws) :
        Holds y ws W v ∧ Below n ws :=
      mv ((h.run bd G.floorsG).run (bd.mono hb₁) G.phaseG) (bd.mono (hb₁.trans hb₂))
    have zv : y G.zp=0 := (agree _ (zlt.trans_le (hb₁.trans hb₂))).trans
      ((run_lt _ _ _ (zlt.trans_le hb₁)).trans ((run_lt _ _ _ zlt).trans z0))
    have ov : y G.op=1 := (agree _ (olt.trans_le (hb₁.trans hb₂))).trans
      ((run_lt _ _ _ (olt.trans_le hb₁)).trans ((run_lt _ _ _ olt).trans o1))
    refine publish (d:=G.D) (t:=t.val) (N:=bitsNat lw) y
      (flat (mOf G.R G.L P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i))
      (flat (pOf G.R G.L G.prec G.bB P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i)) G.F G.Ap G.Tp G.Lp
      sF (by omega : 0<Wp G.w G.prec G.bB) ?_ ?_ ?_ ?_ ha hq (Nat.two_pow_pos _) hbb hw₂ hW hzW
      (fun _ => mass_nonneg ..) ht hN hd hF
      (fun _ => (phase_lt (b:=P.b) ..).le.trans hbb)
      (zlt.trans_le ((hb₁.trans hb₂).trans hn)) (olt.trans_le ((hb₁.trans hb₂).trans hn)) zv ov
      hf hg fok gok
    · intro k hk v
      obtain ⟨h,bd,iv⟩ := fval k hk
      obtain ⟨h',bd'⟩ := mv (h.run bd G.phaseG) (bd.mono hb₂)
      exact ⟨h',bd',iv⟩
    · intro k v
      obtain ⟨h,bd,iv⟩ := pval k
      obtain ⟨h',bd'⟩ := mv h bd
      exact ⟨h',bd',iv⟩
    · have rT := WiredScreen.resize_port x ⟨Tv,Tb⟩ sT iT (Idx.W G.D G.aw)
      exact mx rT.1 rT.2
    · have rL := WiredScreen.resize_port x ⟨Lv,Lb⟩ sN iN (Idx.W G.D G.aw)
      exact mx rL.1 rL.2
  -- memories and bases
  have x2 : run x G.base (G.floorsG++G.phaseG)=run (run x G.base G.floorsG) G.base₁ G.phaseG :=
    run_append ..
  have b2 : G.base+(G.floorsG++G.phaseG).length=G.base₂ := by
    rw [List.length_append,←Nat.add_assoc]; rfl
  have zb : G.zp<G.base₂ := zlt.trans_le (hb₁.trans hb₂)
  have ob : G.op<G.base₂ := olt.trans_le (hb₁.trans hb₂)
  have zv₂ : run (run x G.base G.floorsG) G.base₁ G.phaseG G.zp=0 :=
    (run_lt _ _ _ (zlt.trans_le hb₁)).trans ((run_lt _ _ _ zlt).trans z0)
  have ov₂ : run (run x G.base G.floorsG) G.base₁ G.phaseG G.op=1 :=
    (run_lt _ _ _ (olt.trans_le hb₁)).trans ((run_lt _ _ _ olt).trans o1)
  obtain ⟨ok₁,len₁,ev₁⟩ := conn (run (run x G.base G.floorsG) G.base₁ G.phaseG) G.base₂ G.op G.zp 1
    le_rfl (fun _ _ => rfl) ob zb ⟨fun _ => rfl,fun _ => ov₂⟩ (by rw [zv₂]; decide)
  change CircuitOK G.base₂ (G.K₁+G.K₂) G.c₁ at ok₁
  change G.c₁.code.length≤bound G.D G.aw G.K₁ G.K₂ at len₁
  have hb₃ : G.base₂≤G.base₃ := Nat.le_add_right ..
  obtain ⟨ok₂,len₂,ev₂⟩ := conn (run (run (run x G.base G.floorsG) G.base₁ G.phaseG) G.base₂ G.c₁.code)
    G.base₃ G.zp G.op 2 hb₃ (fun j hj => run_lt _ _ _ hj) (zb.trans_le hb₃) (ob.trans_le hb₃)
    (by rw [run_lt _ _ _ zb,zv₂]; decide) ⟨fun _ => rfl,fun _ => (run_lt _ _ _ ob).trans ov₂⟩
  change CircuitOK G.base₃ (G.K₁+G.K₂) G.c₂ at ok₂
  change G.c₂.code.length≤bound G.D G.aw G.K₁ G.K₂ at len₂
  have b3 : G.base+(G.floorsG++G.phaseG++G.c₁.code).length=G.base₃ := by
    rw [List.length_append,←Nat.add_assoc,b2]; rfl
  have x3 : run x G.base (G.floorsG++G.phaseG++G.c₁.code)=
      run (run (run x G.base G.floorsG) G.base₁ G.phaseG) G.base₂ G.c₁.code := by
    rw [run_append,x2,b2]
  have xall : run x G.base G.code=run (run (run (run x G.base G.floorsG) G.base₁ G.phaseG) G.base₂
      G.c₁.code) G.base₃ G.c₂.code := by
    show run x G.base (G.floorsG++G.phaseG++G.c₁.code++G.c₂.code)=_
    rw [run_append,x3,b3]
  have lenAll : G.code.length=G.floorsG.length+G.phaseG.length+G.c₁.code.length+G.c₂.code.length := by
    simp only [Plan.code,List.length_append]
  have top : G.base+G.code.length=G.base₃+G.c₂.code.length := by
    rw [lenAll]
    show _=G.base+G.floorsG.length+G.phaseG.length+G.c₁.code.length+G.c₂.code.length
    omega
  have keep (y : ℕ → ZMod 2) (k : ℕ) (gs : List Gt) (ws : List ℕ) (bd : Below k ws) :
      ws.map (run y k gs)=ws.map y :=
    List.map_congr_left fun j hj => run_lt _ _ _ (bd j hj)
  -- the record words of the internal column
  have em : colMassQ (L:=G.L) P.b (phaseQ (s:=P.s) bz K Pr zgrid)
      (QArr.ofMat (Vq.toBlocks₂₂*(phaseQ (s:=P.s) bz K Pr zgrid).get)) (QArr.ofMat Vq.toBlocks₂₁) i =
      mOf G.R G.L P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i := by
    rw [hD,hC,mOf,Route.C]
  have ep : colPhQ (L:=G.L) G.prec G.bB P.b (phaseQ (s:=P.s) bz K Pr zgrid)
      (QArr.ofMat (Vq.toBlocks₂₂*(phaseQ (s:=P.s) bz K Pr zgrid).get)) (QArr.ofMat Vq.toBlocks₂₁) i =
      pOf G.R G.L G.prec G.bB P.b (phaseQ (s:=P.s) bz K Pr zgrid) A i := by
    rw [hD,hC,pOf,Route.C]
  have key := FlattenColumnWords.both (L:=G.L) (k:=P.k) (Q:=G.Q) (B:=2^G.bB) (K₁:=G.K₁) (K₂:=G.K₂)
    (colMassQ (L:=G.L) P.b (phaseQ (s:=P.s) bz K Pr zgrid)
      (QArr.ofMat (Vq.toBlocks₂₂*(phaseQ (s:=P.s) bz K Pr zgrid).get)) (QArr.ofMat Vq.toBlocks₂₁) i)
    (fun _ => mass_nonneg ..)
    (colPhQ (L:=G.L) G.prec G.bB P.b (phaseQ (s:=P.s) bz K Pr zgrid)
      (QArr.ofMat (Vq.toBlocks₂₂*(phaseQ (s:=P.s) bz K Pr zgrid).get)) (QArr.ofMat Vq.toBlocks₂₁) i)
    t lw
  obtain ⟨k₁,k₂⟩ := key
  rw [←em,←ep] at ev₁ ev₂
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · show WF G.base (G.floorsG++G.phaseG++G.c₁.code++G.c₂.code)
    refine WF_append (WF_append (WF_append fwf pwf) ?_) ?_
    · rw [b2]; exact ok₁.wf
    · rw [b3]; exact ok₂.wf
  · rw [lenAll]
    show _≤G.flBound+cost G.L P.k G.w G.prec G.bB+2*bound G.D G.aw G.K₁ G.K₂
    omega
  · rw [top]; exact ok₁.live.mono (Nat.le_add_right ..)
  · rw [top]; exact ok₂.live
  · rw [xall,keep _ G.base₃ _ _ (ok₁.live : Below G.base₃ G.c₁.out)]
    refine ev₁.trans ?_
    rw [ite_eq_left rfl]
    exact congrArg List.ofFn k₁.symm
  · rw [xall]
    refine ev₂.trans ?_
    rw [ite_eq_right (show ¬(2:ℕ)=1 by decide),ite_eq_left rfl]
    exact congrArg List.ofFn k₂.symm

end LinearQuerySynthesis.RandomSubcubic.ColumnWords
