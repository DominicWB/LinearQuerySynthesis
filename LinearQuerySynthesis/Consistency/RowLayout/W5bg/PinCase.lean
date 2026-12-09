import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PrefixCtx
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC SLC RowTwin RecordWordRowJoined
open LinearQuerySynthesis.RandomSubcubic.W5bf (natAbs_lt_of encGtL_length)

def pickK (left : Bool) (x : ℕ) := if left then x else 0
def qoff (left : Bool) : ℕ := if left then 7 else 8
def locIndex (S : Layout) (j : ℕ) := S.D.o+S.R.oD+j

def pinCode (left : Bool) (TL : LProg) : LProg :=
  .bind .div (av 16) (al 3) (.bind .mul (av 6) (av 0) (.bind .add (av 17) (av 18)
    (.bind .add (av 10) (al (qoff left)) ((pairProg TL).call 10 21
      [av 0,av 6,av 15,av 13,av 10,if left then av 11 else al 0,av 20,av 12,
       if left then al 0 else av 11,av 19]))))

def pinCap (S : Layout) := S.D.o*S.R.W+S.D.gs.length+S.D.o+(preCells S).length+9
def pinBits (S : Layout) (CL : ℕ) := (pinCap S).size+CL+10
def pinTime (S : Layout) (CL : ℕ) (left : Bool) :=
  4+(2+4*(pickK (!left) S.R.K₁)+(locWork CL S.R.W S.D.o (preCells S).length (pickK left S.R.K₁)+
    locWork CL S.R.W S.D.o (preCells S).length S.R.K₂))
def pinsOut (S : Layout) (left : Bool) := encL (if left then S.D.leftPins else S.D.rightPins)

theorem idxOK (S : Layout) {j : ℕ} (hj : j<9) :
    locIndex S j < S.D.o+(S.D.es.map Refined.LX.LE.e).length := by
  rw [List.length_map,RowL.es_length]
  change S.D.o+S.R.oD+j<S.D.o+(S.R.oD+9)
  omega

theorem pinValue (S : Layout) (left : Bool) (h1 : S.R.K₁≤S.R.W) (h2 : S.R.K₂≤S.R.W) :
    encL (List.replicate (pickK (!left) S.R.K₁) (S.D.o*S.R.W+S.D.gs.length) ++
      (RowL.prs (locIndex S 0) (pickK left S.R.K₁)).map (TwinLX.lpo S.R.W S.D.o (S.D.es.map Refined.LX.LE.e)) ++
      (RowL.prs (locIndex S (qoff left)) S.R.K₂).map (TwinLX.lpo S.R.W S.D.o (S.D.es.map Refined.LX.LE.e)))
       = pinsOut S left := by
  cases left
  · simp [pickK,qoff,pinsOut,RowL.rightPins_eq S.D h2,locIndex,RowL.prs]; rfl
  · simp [pickK,qoff,pinsOut,RowL.leftPins_eq S.D h1 h2,locIndex,RowL.prs]; rfl

theorem pinCode_pt {TL : LProg} {CL : ℕ}
    (hL : ∀ (Wd n : ℕ) (xs : List Refined.LX.LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TL 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((TwinLX.encLEs xs).length : ℤ), (aO : ℤ),
          (o.length : ℤ)] ∧ HeapAt m a (TwinLX.encLEs xs) ∧ HeapAt m aO (encPr o) ∧
          Refined.LX.LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (TwinLX.lpo Wd n xs)))
        (fun _ => CL * (n + (TwinLX.encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CL))
    (S : Layout) (aP aM aE : ℕ) (left : Bool) (hW : 1≤S.R.W) (h1 : S.R.K₁≤S.R.W) (h2 : S.R.K₂≤S.R.W) :
    PT (pinCode left TL) (ctxEnv S aP aM aE)
      (fun m=>tableQ S aP aM m ∧ HeapAt m aE (preCells S)) (pinsOut S left) (pinTime S CL left) (pinBits S CL) := by
  let E := ctxEnv S aP aM aE
  let Q : Mem→Prop := fun m=>tableQ S aP aM m ∧ HeapAt m aE (preCells S)
  let F := S.D.gs.length
  let O := S.D.o*S.R.W
  let P := F+O
  let J := locIndex S (qoff left)
  let E' := E++[(F:ℤ)]++[(O:ℤ)]++[(P:ℤ)]++[(J:ℤ)]
  have hq : HMono Q := hmono_and (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) (hmono_heapAt _ _)
  have hk : pickK left S.R.K₁ ≤ S.R.W := by cases left <;> simp [pickK,h1]
  have j9 : qoff left<9 := by cases left <;> decide
  have hE : (S.D.es.map Refined.LX.LE.e).length ≤ (preCells S).length :=
    (Nat.le_mul_of_pos_left _ (by decide : 1≤4)).trans (TwinLX.TW9.length_xs_le _)
  have ji := idxOK S j9
  have bJ : J≤pinCap S := by unfold J pinCap;omega
  have bF : F≤pinCap S := by dsimp [F,pinCap];omega
  have bO : O≤pinCap S := by dsimp [O,pinCap];omega
  have bP : P≤pinCap S := by dsimp [P,F,O,pinCap];omega
  have safe : ∀ x : ℕ, x≤pinCap S → ∀ Z, pinBits S CL ≤ Z → ((x:ℤ)).natAbs < 2^Z :=
    fun _ hx _ hz=>natAbs_lt_of hx (by unfold pinBits;omega) hz
  have hx := pair_pt hL S.R.W S.D.o aE (locIndex S 0) (pickK left S.R.K₁) J S.R.K₂
    (pickK (!left) S.R.K₁) P (S.D.es.map Refined.LX.LE.e) Q hq (fun _ h=>h.2) (RowL.lletsOK S.D) hW
    (idxOK S (by decide)) hk ji h2
  let args : List Atom := [av 0,av 6,av 15,av 13,av 10,if left then av 11 else al 0,av 20,av 12,
    if left then al 0 else av 11,av 19]
  have hr := pt_call (L:=E') (Q:=Q) hx args (by cases left <;> rfl)
    (by rw [show E'.length=21 from rfl];cases left <;> simp [args,Atom.WS])
    (fun _ hu=>⟨by cases left <;> rfl,hu⟩) (fun _ _=>rfl)
  have alit : argsLmax args=0 := by cases left <;> decide
  rw [show E'.length=21 from rfl,alit,Nat.max_zero] at hr
  have rr := pt_mono (pt_eq hr (o':=pinsOut S left) (by simpa [P,F,O,Nat.add_comm] using pinValue S left h1 h2))
    le_rfl (B':=pinBits S CL) (by unfold pinBits;omega)
  have hl : (encGtL S.D.gs).length = 3*F := LinearQuerySynthesis.RandomSubcubic.W5bf.encGtL_length _
  have hJ := pt_bind (L:=E++[(F:ℤ)]++[(O:ℤ)]++[(P:ℤ)]) (Q:=Q) .add (av 10) (al (qoff left))
    (by simp [Atom.WS,E,e13,W5bf.eC,copyLevels]) (by simp [Atom.WS])
    (x:=(J:ℤ)) (by simp [J,locIndex,E,e13,W5bf.eC,copyLevels,Atom.ev,Op.app])
    rr (fun Z _ hz _ _ _ _=> safe J bJ Z hz)
  have hP := pt_bind (L:=E++[(F:ℤ)]++[(O:ℤ)]) (Q:=Q) .add (av 17) (av 18)
    (by simp [Atom.WS,E,e13,W5bf.eC,copyLevels]) (by simp [Atom.WS,E,e13,W5bf.eC,copyLevels])
    (x:=(P:ℤ)) (by simp [P,E,e13,W5bf.eC,copyLevels,Atom.ev,Op.app]) hJ
    (fun Z _ hz _ _ _ _=> safe P bP Z hz)
  have hO := pt_bind (L:=E++[(F:ℤ)]) (Q:=Q) .mul (av 6) (av 0)
    (by simp [Atom.WS,E,e13,W5bf.eC,copyLevels]) (by simp [Atom.WS,E,e13,W5bf.eC,copyLevels])
    (x:=(O:ℤ)) (by simp [O,E,e13,W5bf.eC,copyLevels,Atom.ev,Op.app]) hP
    (fun Z _ hz _ _ _ _=> safe O bO Z hz)
  have hF := pt_bind (L:=E) (Q:=Q) .div (av 16) (al 3)
    (by simp [Atom.WS,E,e13,W5bf.eC,copyLevels]) (by simp [Atom.WS])
    (x:=(F:ℤ)) (by simp [E,e13,W5bf.eC,copyLevels,Atom.ev,Op.app,hl]) hO
    (fun Z _ hz _ _ _ _=> safe F bF Z hz)
  exact pt_mono hF (by dsimp only [pinTime,preCells];omega) le_rfl

end LinearQuerySynthesis.RandomSubcubic.W5bgF
