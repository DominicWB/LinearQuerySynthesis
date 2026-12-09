import LinearQuerySynthesis.RandomSubcubic.WiredScreenLevel

/-! A public budget for the actual multi-candidate level: the dense spatial
charge occurs exactly R(U+1) times. Every other gate is linear in the
candidate count and at most quadratic in the original side (apart from
public widths and row-program length). -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenCost
open SLC Exec OracleRecords WiredChoice WiredScreenCandidate WiredScreenBank ComplexWireChain
variable {C : Config} (S : Public C)

def ww (g : ℕ) := S.w+S.b+2*g+4
def traceW (g : ℕ) := S.U*(4*S.e+2*ww S g+2*S.c+6)+S.s.log2+5
def rowsAndFlags (g : ℕ) :=
  S.d^2*(72*(ww S g)^2*(g+1)+6*S.K.W)+6*(traceW S g)^2*(S.d+5)
def muxWidth := width (C.K₁+C.K₂) (matrixWidth S.d S.outW)

theorem bound_one (u : Code C) (g : ℕ) (hg : (S.bank.rows S.i u).length≤g) :
    S.bound u≤(S.U+1)*S.K.cost+rowsAndFlags S g := by
  let l := (S.bank.rows S.i u).length
  let W := S.work u
  have wle : W≤ww S g := by dsimp [W,Public.work,WiredRowsFinish.width,ww]; omega
  have sd : S.s≤S.d := by change C.drop (S.i+1)≤ dim C S.i + C.drop (S.i+1);omega
  have tle : WiredScreen.width S.s (WiredScreen.gramE S.e S.U) S.U (WiredScreen.numBits S.e W S.c S.U) ≤traceW S g := by
    unfold traceW WiredScreen.width WiredScreen.numBits WiredScreen.gramE WiredScreen.gramMag
    calc
      _ = S.U*(4*S.e+2*W+2*S.c+6)+S.s.log2+5 := by ring
      _ ≤ _ := by gcongr
  have core : (S.layout 0 u).cap =
      S.d^2*(72*W^2*(l+1))+S.s^2*(6*S.K.W) := by
    change 6*W^2*(l*(S.d*(S.d*4))*3+S.d*(S.d*2)*6)+S.s*S.s*(6*S.K.W)=_
    ring
  change (S.layout 0 u).cap+((S.U+1)*S.K.cost+
    6*(WiredScreen.width S.s (WiredScreen.gramE S.e S.U) S.U (WiredScreen.numBits S.e W S.c S.U))^2*(S.s+5)) ≤ _
  rw [core]
  unfold rowsAndFlags
  rw [Nat.mul_add (S.d^2)]
  have a : S.d^2*(72*W^2*(l+1)) ≤ S.d^2*(72*(ww S g)^2*(g+1)) := by gcongr
  have b : S.s^2*(6*S.K.W) ≤ S.d^2*(6*S.K.W) := by gcongr
  have t : 6*(WiredScreen.width S.s (WiredScreen.gramE S.e S.U) S.U (WiredScreen.numBits S.e W S.c S.U))^2*(S.s+5)
      ≤ 6*(traceW S g)^2*(S.d+5) := by gcongr
  omega

theorem ledger (us : List (Code C)) (g : ℕ) (hg : ∀ u∈us,(S.bank.rows S.i u).length≤g) :
    (us.map S.bound).sum+2+3*muxWidth S*us.length ≤
      2+us.length*((S.U+1)*S.K.cost+rowsAndFlags S g+3*muxWidth S) := by
  have h : (us.map S.bound).sum≤us.length*((S.U+1)*S.K.cost+rowsAndFlags S g) := by
    induction us with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (bound_one S u g (hg u (.head _)))
        (ih (fun w hw => hg w (List.mem_cons_of_mem _ hw)))).trans_eq (Nat.add_comm ..)
  calc
    _ ≤ us.length*((S.U+1)*S.K.cost+rowsAndFlags S g)+2+3*muxWidth S*us.length := by omega
    _ = _ := by ring

theorem level {X : ArrayAt C (S.i+1)} {base : ℕ} {mem : Mem} (us : List (Code C)) (g : ℕ)
    (hg : ∀ u∈us,(S.bank.rows S.i u).length≤g) (hs : Spec S.bank X S.b S.outW base mem S.make S.bound) :
    (WiredScreenBank.choose S.make base (matrixWidth S.d S.outW) us).gs.length ≤
      2+us.length*((S.U+1)*S.K.cost+rowsAndFlags S g+3*muxWidth S) :=
  (choose_spec mem hs us).2.2.2.1.trans (ledger S us g hg)

theorem with_rank {X : ArrayAt C (S.i+1)} {base : ℕ} {mem : Mem} (us : List (Code C)) (g : ℕ)
    (hg : ∀ u∈us,(S.bank.rows S.i u).length≤g) (hs : Spec S.bank X S.b S.outW base mem S.make S.bound)
    (d H B x : ℝ) (hcost : (S.K.cost:ℝ)≤B*d^x*H^3) :
    ((WiredScreenBank.choose S.make base (matrixWidth S.d S.outW) us).gs.length:ℝ) ≤
      2+(us.length:ℝ)*(((S.U:ℝ)+1)*(B*d^x*H^3)+(rowsAndFlags S g:ℝ)+3*(muxWidth S:ℝ)) := by
  have hh := level S us g hg hs
  calc
    _ ≤ ((2+us.length*((S.U+1)*S.K.cost+rowsAndFlags S g+3*muxWidth S):ℕ):ℝ) := by exact_mod_cast hh
    _ ≤ _ := by push_cast; gcongr

end LinearQuerySynthesis.RandomSubcubic.WiredScreenCost
