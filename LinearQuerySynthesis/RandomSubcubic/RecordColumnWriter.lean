import LinearQuerySynthesis.RandomSubcubic.RecordColumnSetup
/-! Complete numerical emitter of the internal column cache. Each stage's
public bit layout is independent of the incoming row label, diagonal, and
matrix entries. The vectors over all degrees are returned on one coherent
set of classical circuit outputs. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Seed
open SLC SLC.WExp Exec FbC Matrix
variable (P : Shape)
def prep (w e base z o : ℕ) (pins : ℕ → List ℕ) :=
  SLC.comp w z o base pins (P.n+1) (letsProg (P.n+1) (prog P w e))
def pref (w e base z o : ℕ) (pins : ℕ → List ℕ) (u : ℕ) :=
  (prep P w e base z o pins).2 (letsReg (P.n+1) (prog P w e) (P.n+1+u))

theorem prepare {w e n m base z o : ℕ} {v : ℕ → ℤ} {x : ℕ → ZMod 2}
    (hz : z<base) (ho : o<base) (z0 : x z=0) (o1 : x o=1)
    (pins : ℕ → List ℕ) (hp : ∀ j<P.n+1,Holds x (pins j) w (v j) ∧ Below base (pins j))
    (hs : P.s≤2^n) (hv : ∀ j<P.n+1,(v j).natAbs≤2^m) (hw : outBits m n e<w-1) :
    let gs := (prep P w e base z o pins).1
    WF base gs ∧ gs.length≤6*w^2*(P.n*16) ∧
    ∀ j<P.n,Holds (run x base gs) (pref P w e base z o pins j) w (output P w e v j) ∧
      Below (base+gs.length) (pref P w e base z o pins j) := by
  let es := prog P w e
  let prog' := letsProg (P.n+1) es
  have len : es.length=P.n := List.length_ofFn
  have en : EnvOK id (P.n+1) (P.n+1) v v := fun _ hj => ⟨hj,rfl⟩
  obtain ⟨wf,_,vs,hr⟩ := letsComp_spec es id (P.n+1) (P.n+1) v v (vars P w e).letsOK en
  have inB : LetsIn w es v (P.n+1) :=
    LetsIn_block _ _ _ _ (vars P w e) (fun _ hh => by
      obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hh;exact (guard P hs hv hw u.isLt).1)
  have safe (j) (hj : j<P.n+1+prog'.length) : InRange w (wexec v (P.n+1) prog' j) := by
    by_cases h0 : j<P.n+1
    · rw [wexec_lt _ _ _ h0]
      exact inRange_of_abs (by rw [Int.abs_eq_natAbs];exact_mod_cast hv j h0)
        (Nat.pow_lt_pow_right (by decide) (by unfold outBits at hw;omega : m<w-1))
    · exact hr _ inB _ (by omega) hj
  obtain ⟨gw,read,count⟩ := comp_spec (by omega : 1≤w) prog' x base pins (P.n+1) v wf hz ho z0 o1 hp safe
  have cost : prog'.length≤P.n*16 := by
    change (letsComp es id (P.n+1) (P.n+1)).1.length≤_
    rw [length_letsComp];exact size_bound P w e
  refine ⟨gw,count.trans (Nat.mul_le_mul_left _ cost),?_⟩
  intro j hj
  obtain ⟨ix,eq⟩ := vs (P.n+1+j) (by rw [len];omega)
  obtain ⟨hval,below⟩ := read _ ix
  refine ⟨?_,below⟩
  have eq₂ : letsEval es v (P.n+1) (P.n+1+j)=output P w e v j := by
    rw [letsEval_block _ _ _ (vars P w e),bEnv_at _ _ _ _ (len ▸ hj)]
    exact congrArg (fun x : WExp => x.eval v) (List.getElem_ofFn ..)
  exact eq.trans eq₂ ▸ hval

def code (w e L base z o : ℕ) (pins : ℕ → List ℕ) :=
  let gs := (prep P w e base z o pins).1
  gs ++ (P.plan w L (base+gs.length) z o (pref P w e base z o pins)).1
def port (w e L base z o : ℕ) (pins : ℕ → List ℕ) (j a q : ℕ) :=
  P.out w L (base+(prep P w e base z o pins).1.length) z o (pref P w e base z o pins) (P.t j+(2*(P.s+a)+q))

/-- Previous wires contain just the live index, diagonal phases and the
selected dense blocks D and C. No DZ array, seed row or intermediate
product has to be supplied independently. On every such input the one
bounded-fan-in list computes all reference column outputs simultaneously. -/
theorem numerical {e n m L base z o : ℕ} {v : ℕ → ℤ} {x : ℕ → ZMod 2}
    (hz : z<base) (ho : o<base) (z0 : x z=0) (o1 : x o=1)
    (pins : ℕ → List ℕ) (hs : P.s≤2^n) (hv : ∀ j<P.n+1,(v j).natAbs≤2^m)
    (hp : ∀ j<P.n+1,Holds x (pins j) (Shape.W n (outBits m n e) L) (v j) ∧ Below base (pins j))
    (hE : P.E=e+e) (hb : P.b≤P.E) {Z : QArr P.s P.s} {D : Matrix (Fin P.s) (Fin P.s) QC}
    {C : QArr P.s P.k} {i : Fin P.s} (I : Source P e v Z D C i) :
    let w := Shape.W n (outBits m n e) L
    let gs := code P w e L base z o pins
    WF base gs ∧ gs.length≤6*w^2*(P.n*16+L*P.stride*(4*P.s+2)) ∧
      ∀ j<L, ∀ a : Fin P.k, ∀ q<2,
      let ws := port P w e L base z o pins j a.val q
      let val := DyadicM10b.word P.b (part q ((colRow P.b Z (QArr.ofMat (D*Z.get)) C i (j+1)).get 0 a))
      Holds (run x base gs) ws w val ∧ Below (base+gs.length) ws ∧ InRange w val := by
  let w := Shape.W n (outBits m n e) L
  have hw : outBits m n e<w-1 := by unfold w Shape.W Shape.expN;omega
  let step := (prep P w e base z o pins).1
  have he := prepare P hz ho z0 o1 pins hp hs hv hw
  obtain ⟨wf,hg,out⟩ := he
  have funOK := represents P hs hv hw hE I
  have bound (u) (hu : u<P.n) : ((output P w e v) u).natAbs≤2^outBits m n e := (guard P hs hv hw hu).2
  have bp : base≤base+step.length := Nat.le_add_right .. 
  have p := P.live_cache (L:=L) (hz.trans_le bp) (ho.trans_le bp)
    ((run_lt _ _ step hz).trans z0) ((run_lt _ _ step ho).trans o1) hs bound _ out funOK hb
  obtain ⟨wf',len,vals⟩ := p
  refine ⟨WF_append wf wf',?_,?_⟩
  · rw [code,List.length_append,Nat.mul_add]
    exact Nat.add_le_add hg len
  · intro j hj a q hq
    have value := vals j hj a q hq
    simpa only [code,port,run_append,List.length_append,Nat.add_assoc,step,w] using value
end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Seed
