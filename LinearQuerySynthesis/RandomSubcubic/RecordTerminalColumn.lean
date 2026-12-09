import LinearQuerySynthesis.RandomSubcubic.RecordTerminalBatch
import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput

/-! Select the whole live dyadic terminal column. Indices outside the
square matrix select an all-zero spectator column, including padded indices. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalColumn
open SLC Exec TermS WiredChain WiredProduct ComplexFeedbackInput RecordTerminalTable ComplexWireChain
set_option maxHeartbeats 1000000

def pin {d : ℕ} (P : ArrayPins d) (U z j t : ℕ) : List ℕ :=
  if h:j<d ∧ t/2<d then P ⟨t/2,h.2⟩ ⟨j,h.1⟩ ⟨t%2,Nat.mod_lt _ (by decide)⟩ else List.replicate U z
def value {d : ℕ} (X : QArr d d) (E j t : ℕ) : ℤ :=
  if h:j<d ∧ t/2<d then DyadicM10b.word E (coordQ (X.get ⟨t/2,h.2⟩ ⟨j,h.1⟩) ⟨t%2,Nat.mod_lt _ (by decide)⟩) else 0

def row {d : ℕ} (P : ArrayPins d) (U z j : ℕ) :=
  RecordTerminalBatch.flat U (2*d) (pin P U z j)

def selection {d : ℕ} (P : ArrayPins d) (U z base : ℕ) (idx : List ℕ) :=
  emit base (row P U z) idx
def coord (ws : List ℕ) (U i : ℕ) := List.ofFn (fun j : Fin U => ws.getD (i*U+j.val) 0)

private theorem eqNum (x y : Mem) {a b : List ℕ} (p : bits x a=bits y b) : numW x a=numW y b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [bits,numW]
  | cons z zs ih =>
    cases b with
    | nil => simp [bits] at p
    | cons k ks => simp only [bits,List.map_cons,List.cons.injEq] at p;rw [numW,numW,p.1,ih p.2]

theorem read {d U E v base z N : ℕ} (x : Mem) (X : QArr d d) (P : ArrayPins d) (idx : List ℕ)
    (A : ArrayAtPins U base E v X P x) (hz:z<base) (h0:x z=0) (bi:Below base idx) (ix:numW x idx=N) :
    let c:=selection P U z base idx
    let y:=run x base c.code
    CircuitOK base (2*d*U) c ∧ c.code.length=3*(2*d*U)*(2^idx.length-1) ∧
      ∀ t<2*d,Holds y (coord c.out U t) U (value X E N t) ∧
        Below (base+c.code.length) (coord c.out U t) ∧ InRange U (value X E N t) := by
  have vals (j t : ℕ) (ht:t<2*d) :
      Holds x (pin P U z j t) U (value X E j t) ∧ Below base (pin P U z j t) ∧ InRange U (value X E j t) := by
    unfold pin value
    split
    · exact A.words _ _ _
    · have eq := numW_replicate x z U
      simp [h0] at eq
      refine ⟨⟨List.length_replicate,by simp [eq]⟩,fun k h => (List.mem_replicate.mp h).2 ▸ hz,?_⟩
      change -(2:ℤ)^(U-1)≤0 ∧ 0<(2:ℤ)^(U-1)
      have hp : (0:ℤ)<2^(U-1) := by positivity
      exact ⟨neg_nonpos.mpr hp.le,hp⟩
  have tab (j) : Below base (row P U z j) ∧ (row P U z j).length=2*d*U :=
    ⟨(RecordTerminalBatch.pin_spec A.pos _ x _ (fun i hi => ⟨(vals j i hi).1,(vals j i hi).2.1⟩)).1,List.length_ofFn⟩
  obtain ⟨cc,cl,rd⟩:=circuit x idx base (2*d*U) (row P U z) bi (fun j _=>tab j)
  let c:=selection P U z base idx
  let y:=run x base c.code
  change bits y c.out=bits x (row P U z (numW x idx)) at rd
  rw [ix] at rd
  refine ⟨cc,cl,?_⟩
  intro t ht
  have top (j : Fin U) : t*U+j.val<2*d*U :=
    calc _ < t*U+U := Nat.add_lt_add_left j.isLt _
         _ = (t+1)*U := (Nat.succ_mul ..).symm
         _ ≤ _ := Nat.mul_le_mul_right U ht
  have rowInfo:=vals N t ht
  have readWord : bits y (coord c.out U t)=bits x (pin P U z N t) := by
    apply List.ext_getElem
    · simp [bits,coord,rowInfo.1.1]
    · intro j hj hj'
      have jw : j<U := by simpa [bits,coord] using hj
      let k:=t*U+j
      have kb:k<2*d*U:=top ⟨j,jw⟩
      have yc:k<c.out.length := cc.width.symm ▸ kb
      have kr:k<(row P U z N).length := (tab N).2.symm ▸ kb
      have kv:=List.getElem_of_eq rd (i:=k) (by simp [bits,yc])
      have dv:k/U=t := by dsimp [k];rw [Nat.mul_comm t U,Nat.mul_add_div A.pos,Nat.div_eq_of_lt jw,Nat.add_zero]
      have md:k%U=j := by simp [k,Nat.mod_eq_of_lt jw]
      simp only [bits,List.getElem_map] at kv ⊢
      rw [show (coord c.out U t)[j]'(by simpa [coord] using jw) = c.out.getD k 0 from List.getElem_ofFn ..,List.getD_eq_getElem _ _ yc,kv]
      change x ((RecordTerminalBatch.flat U (2*d) (pin P U z N))[k]'kr)=_
      rw [show (RecordTerminalBatch.flat U (2*d) (pin P U z N))[k]'kr=(pin P U z N (k/U)).getD (k%U) 0 from List.getElem_ofFn ..,dv,md,List.getD_eq_getElem _ _ (rowInfo.1.1.symm ▸ jw)]
  refine ⟨⟨List.length_ofFn,?_,⟩,?_,rowInfo.2.2⟩
  · rw [eqNum y x readWord];exact rowInfo.1.2
  · intro k hk;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hk
    rw [List.getD_eq_getElem _ _ (cc.width.symm ▸ top j)]; exact cc.live _ (List.getElem_mem ..)

/-- Converting the selected words to Gaussian rationals reproduces the
column or the zero spectator exactly, at both real and imaginary parts. -/
theorem gaussian {d U E b base N : ℕ} (x : Mem) (X : QArr d d) (P : ArrayPins d) (A : ArrayAtPins U base E b X P x)
    (i : Fin d) :
    let v:=value X E N
    (⟨(v (2*i.val):ℚ)/2^E,(v (2*i.val+1):ℚ)/2^E⟩ : QC)= if h:N<d then X.get i ⟨N,h⟩ else 0 := by
  by_cases hn : N<d
  · have h1 : (2*i.val)/2=i.val := by omega
    have h2 : (2*i.val+1)/2=i.val := by omega
    have m1 : (2*i.val)%2=0 := by omega
    have m2 : (2*i.val+1)%2=1 := by omega
    have H:=A.fits i ⟨N,hn⟩
    have re:=StageWidths.round_on_grid H.1.1
    have im:=StageWidths.round_on_grid H.1.2
    apply QC.ext
    · simpa [value,hn,h1,m1,i.isLt,coordQ,DyadicM10b.word,rndQ] using re
    · simpa [value,hn,h2,m2,i.isLt,coordQ,DyadicM10b.word,rndQ] using im
  · simp [value,hn];rfl
/-- A zero spectator may go through the same angle circuit. No special
per-column phase oracle is required: all bisection tests tie, and the
final rounding wraps the last sector to zero. -/
theorem zero_angle (prec b : ℕ) (hb:1≤b) : angleIdx prec b 0=0 := by
  have quad : quadrant (0:QC)=3 := by decide
  have r0 (j : ℕ) : rotQuad j (0:QC)=0 := by
    induction j with
    | zero => rfl
    | succ j ih => simpa [rotQuad,show rotNegI (0:QC)=0 by decide] using ih
  have bs (j k : ℕ) : bisect prec j k (0:QC)+1=2^k := by
    induction k with
    | zero=>rfl
    | succ k ih =>
      have zz (z : QC) : (0:QC)*z=0 := QC.ext (by change 0*z.re-0*z.im=0;ring) (by change 0*z.im+0*z.re=0;ring)
      rw [bisect,zz,ite_eq_left (show (0:QC).im≥0 by decide),Nat.add_assoc,ih,pow_succ];omega
  unfold angleIdx angleFloor
  rw [quad,r0, Nat.add_assoc,bs]
  have e : b+1-2+1=b := by omega
  have pp : 2*2^(b+1-2)=2^b := by rw [←pow_succ',e]
  have nn : (3*2^(b+1-2)+2^(b+1-2))/2=2^b := by omega
  rw [nn,Nat.mod_self]

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalColumn
