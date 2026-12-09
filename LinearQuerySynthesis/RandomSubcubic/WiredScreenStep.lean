import LinearQuerySynthesis.RandomSubcubic.WiredScreenNumber
import LinearQuerySynthesis.RandomSubcubic.WiredScreenGuard

/-! End-to-end local stage. Its Boolean output is the success bit and it
returns a bounded numerical array even on failure, so later physical stages
can always be run on a small register. The gate bound includes the point
decoder, candidate bank, feedback, inclusive overflow test and data reset. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenStep
open SLC Exec OracleRecords WiredScreenBank WiredChoice ComplexFeedbackInput ComplexWireChain WiredScreenCandidate
open ComplexFeedback ComplexFeedbackFull WiredScreenNumber
set_option maxHeartbeats 2000000
variable {C : Config} {S : Public C}
variable (A : Stage S)

def top (base : ℕ) (grid : List ℕ) (us : List (Code C)) := base+(A.gs base grid us).length
def parentOK (S : Public C) (base : ℕ) (grid : List ℕ) (us : List (Code C)) :=
  S.passWire (Stage.next S base grid) us
def pins (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V : ℕ) :=
  (A.hor base grid).afterPins (Stage.next S base grid) us V
def finish (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V : ℕ) :=
  WiredScreenGuard.gs (top A base grid us) V (A.lay base grid us).b (parentOK S base grid us) (pins A base grid us V)
def gates (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V : ℕ) :=
  A.gs base grid us ++ finish A base grid us V
def live (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V : ℕ) :=
  WiredScreenGuard.live (top A base grid us) V (A.lay base grid us).b (pins A base grid us V)
def output (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V : ℕ) :=
  WiredScreenGuard.out (top A base grid us) V (A.lay base grid us).b (pins A base grid us V)

def reference (S : Public C) (X : ArrayAt C (S.i+1)) (us : List (Code C)) (pt : Grid (2^C.K) C.L) :
    Option (ArrayAt C S.i) := do
  let (_,M) ← chooseList S.bank S.i X us
  let Y := OracleRecords.child S.bank S.i M pt
  if fits Y then some Y else none

theorem reference_spec (S : Public C) (X : ArrayAt C (S.i+1)) (us : List (Code C)) (pt : Grid (2^C.K) C.L) :
    let p := chooseList S.bank S.i X us
    let y := OracleRecords.child S.bank S.i (S.actual X us) pt
    let ok := p.isSome && fits y
    (reference S X us pt).isSome = ok ∧
      (reference S X us pt).getD (QArr.ofMat 0)=WiredScreenReset.data ok y := by
  cases he : chooseList S.bank S.i X us with
  | none => simp [reference,he,Public.actual,WiredScreenReset.data]
  | some pair =>
    obtain ⟨u,M⟩ := pair
    by_cases hf : fits (OracleRecords.child S.bank S.i M pt)=true <;>
      simp [reference,he,Public.actual,WiredScreenReset.data,hf]

def budget (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V g : ℕ) :=
  let L := A.lay base grid us
  (Stage.template S base).cap+
    (2+us.length*((S.U+1)*S.K.cost+WiredScreenCost.rowsAndFlags S g+3*WiredScreenCost.muxWidth S)
      +(S.d*S.d+S.s*S.s)*(6*A.kernel.W)+(L.m+2)*A.kernel.cost)+WiredScreenGuard.budget (dim C S.i) V L.b

/-- Exact non-product part of the displayed local budget. No dimension
cubed term is hidden here; the linked complex products are separated below. -/
def overhead (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V g : ℕ) :=
  let L := A.lay base grid us
  (Stage.template S base).cap+2+us.length*(WiredScreenCost.rowsAndFlags S g+3*WiredScreenCost.muxWidth S)
    +(S.d*S.d+S.s*S.s)*(6*A.kernel.W)+WiredScreenGuard.budget (dim C S.i) V L.b

theorem group (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V g : ℕ) :
    budget A base grid us V g = overhead A base grid us V g
      +(us.length*(S.U+1))*S.K.cost+((A.lay base grid us).m+2)*A.kernel.cost := by
  dsimp only [budget,overhead]
  ring

/-- Insert the common physical product estimate (e.g. from the published
rational-rank interface). R(U+1)+m+2 products are charged. The estimate
also permits two different physical kernels with the same public upper bound. -/
theorem with_rank (base : ℕ) (grid : List ℕ) (us : List (Code C)) (V g : ℕ)
    (D H B x : ℝ) (screen : (S.K.cost:ℝ)≤B*D^x*H^3) (hor : (A.kernel.cost:ℝ)≤B*D^x*H^3) :
    (budget A base grid us V g:ℝ)≤(overhead A base grid us V g:ℝ)+
        ((us.length:ℝ)*((S.U:ℝ)+1)+((A.lay base grid us).m:ℝ)+2)*(B*D^x*H^3) := by
  rw [group];push_cast
  have sc := mul_le_mul_of_nonneg_left screen (by positivity : 0≤(us.length:ℝ)*((S.U:ℝ)+1))
  have hc := mul_le_mul_of_nonneg_left hor (by positivity : 0≤((A.lay base grid us).m:ℝ)+2)
  linarith

/-- No hit or overflow premise. The result's magnitude exponent is always two;
only the original input and public schedule data are assumptions. -/
theorem physical (X : ArrayAt C (S.i+1)) (base : ℕ) (src : Mem) (us : List (Code C)) (I : S.Input X base src us)
    (pt : Grid (2^C.K) C.L) (grid : List ℕ) (B : ℕ)
    (big : C.K*(C.L+1)≤B) (atGrid : Holds src grid B (WiredPhaseGrid.number pt:ℤ)) (below : Below base grid)
    (ct : Certified A.kernel) (dim : side (dim C S.i) S.s≤2^A.c)
    (hw : guard (A.lay base grid us).e (max S.outW 1) A.c (A.lay base grid us).m≤A.kernel.w)
    (V : ℕ) (hv : (A.lay base grid us).b+mag (max S.outW 1) A.c (A.lay base grid us).m+4≤V)
    (g : ℕ) (rows : ∀ u∈us,(S.bank.rows S.i u).length≤g) :
    let G := gates A base grid us V
    let res := reference S X us pt
    let e := (A.lay base grid us).b
    let x := run src base G
    WF base G ∧ G.length ≤ budget A base grid us V g ∧ live A base grid us V<base+G.length ∧
      (x (live A base grid us V)=1 ↔ res.isSome) ∧ ArrayAtPins (e+4) (base+G.length) e 2
        (res.getD (QArr.ofMat 0)) (output A base grid us V) x := by
  let F := A.gs base grid us
  let P := finish A base grid us V
  let x := run src base F
  obtain ⟨wf,cost,addr,win,num⟩ := A.level X base src us I pt grid B big atGrid below ct dim hw V hv g rows
  obtain ⟨gW,gL,gB,gV,gA⟩ := WiredScreenGuard.guarded _ _ x (chooseList S.bank S.i X us).isSome num addr win
  obtain ⟨answer,Y⟩ := reference_spec S X us pt
  have eqlen : base+(gates A base grid us V).length=base+F.length+P.length := by
    change base+(F++P).length=_;rw [List.length_append,Nat.add_assoc]
  have eval : run src base (gates A base grid us V)=run x (base+F.length) P := run_append ..
  dsimp only
  rw [eqlen,eval,answer,Y]
  refine ⟨WF_append wf gW,?_,gB,gV,gA⟩
  change (F++P).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add cost gL

end LinearQuerySynthesis.RandomSubcubic.WiredScreenStep
