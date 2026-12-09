import LinearQuerySynthesis.RandomSubcubic.RecordTerminalRead
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalJobs
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalColumn
/-! On a *single* physical history, run the terminal prefix-floor circuit
and all per-row angle circuits. Matrix selection for a live index and the
spectator convention are proved in RecordTerminalColumn. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalFront
open SLC Exec TermS WiredChain WiredProduct ComplexWireChain RecordTerminalJobs
set_option maxHeartbeats 1100000

structure Params where
  d : ℕ
  Q : ℕ
  E : ℕ
  M : ℕ
  prec : ℕ
  b : ℕ
  wf : ℕ

namespace Params
def floorOp (s : Params) := floors s.d s.Q s.E s.wf
def phaseOp (s : Params) := phases s.M s.prec s.b
def R (ps : ℕ→List ℕ) (w : ℕ) := fun i=> WiredScreen.resize (ps i) w
def tier₁ (s : Params) (base : ℕ) (ps : ℕ→List ℕ) := s.floorOp.jobs base (fun _=>R ps s.wf) 1
def mid (s : Params) (base : ℕ) := base+s.floorOp.size
def tier₂ (s : Params) (base : ℕ) (ps : ℕ→List ℕ) := s.phaseOp.jobs (s.mid base)
  (fun k j=>R ps s.phaseOp.w (2*k+j)) s.d
def gates (s : Params) (base : ℕ) (ps : ℕ→List ℕ) := s.tier₁ base ps ++s.tier₂ base ps
def F (s : Params) (base j : ℕ) := s.floorOp.out base j
def A (s : Params) (base k : ℕ) := s.phaseOp.out (s.mid base+k*s.phaseOp.size) 0
def mass (s : Params) (v : ℕ→ℤ) := WiredTerminalFloor.signal s.d s.E v
def phase (s : Params) (v : ℕ→ℤ) := fun i : Fin s.d=>angleIdx s.prec s.b (Z v s.E i)
def cap (s : Params) := 2*s.d*s.wf+(2+6*s.wf^2*((s.d+1)*(4*s.d+4)))+1+
  s.d*(2*s.phaseOp.w+(2+6*s.phaseOp.w^2*(AngC.nA s.b*(3*s.b+20)))+1)

theorem numeric (s : Params) {base U : ℕ} (x : Mem) (ps : ℕ→List ℕ) (v : ℕ→ℤ)
    (hU:0<U) (H:∀ i<2*s.d,Holds x (ps i) U (v i) ∧ Below base (ps i) ∧ InRange U (v i))
    (hw:0<s.wf) (hp:7≤s.prec) (hb:1≤s.b) (hv:∀ i<2*s.d,(v i).natAbs≤2^s.M)
    (hM:2^s.M<2^(s.wf-1)) (hQ:s.Q<2^(s.wf-1))
    (hc:(s.Q+1)*((s.d+1)*(2^s.M*2^s.M+2^s.M*2^s.M))<2^(s.wf-1)) :
    let gs:=s.gates base ps
    let y:=run x base gs
    WF base gs ∧ gs.length≤s.cap ∧
    (∀ j≤s.d,Holds y (s.F base j) s.wf (cumF s.Q (s.mass v) j:ℤ) ∧ Below (base+gs.length) (s.F base j)) ∧
    (∀ k : Fin s.d,Holds y (s.A base k) s.phaseOp.w (s.phase v k:ℤ) ∧ Below (base+gs.length) (s.A base k)) := by
  let L:=s.tier₁ base ps
  let G:=s.tier₂ base ps
  let m:=s.mid base
  let y:=run x base L
  have llen:L.length=s.floorOp.size:=by simpa only [L,tier₁,Nat.one_mul] using s.floorOp.size_jobs base (fun _=>R ps s.wf) 1
  have mm:base+L.length=m:=congrArg (base+·) llen
  have B (V j : ℕ) (hj:j<2*s.d) : Holds x (R ps V j) V (v j) ∧ Below base (R ps V j) :=
    WiredScreen.resize_port x ⟨(H j hj).1,(H j hj).2.1⟩ hU (H j hj).2.2 V
  have hv' (i) (hi:i<2*s.d) : |v i|≤((2^s.M:ℕ):ℤ) := by rw [←Int.natCast_natAbs];exact_mod_cast hv i hi
  obtain ⟨wL,sizeL,vals⟩:=terminal_floors x (R ps s.wf) v hw hv' hM hQ hc (B s.wf)
  have inputP (j) (hj:j<2*s.d) : Holds y (R ps s.phaseOp.w j) s.phaseOp.w (v j) ∧ Below m (R ps s.phaseOp.w j) := by
    obtain ⟨v0,b0⟩:=B s.phaseOp.w j hj
    exact ⟨v0.run b0 L,b0.mono (Nat.le_add_right ..)⟩
  obtain ⟨wR,sizeR,res⟩:=terminal_phases (d:=s.d) (E:=s.E) y (R ps s.phaseOp.w) v hp hb hv inputP
  change WF m G at wR
  change G.length≤_ at sizeR
  change L.length≤_ at sizeL
  change WF base (L++G) ∧ (L++G).length≤_ ∧ _
  refine ⟨WF_append wL (mm.symm ▸ wR),(List.length_append ..).le.trans (Nat.add_le_add sizeL sizeR),?_,?_⟩
  · intro j hj
    obtain ⟨v0,b0⟩:=vals j hj
    change Holds (run x base (L++G)) _ _ _ ∧ Below (base+(L++G).length) _
    rw [run_append,List.length_append]
    exact ⟨v0.run b0 _,b0.mono (by change base+L.length≤_;omega)⟩
  · intro k
    have V:=res k k.isLt
    change Holds (run x base (L++G)) _ _ _ ∧ Below (base+(L++G).length) _
    rw [run_append,List.length_append,←Nat.add_assoc,mm]
    exact V
end Params
end LinearQuerySynthesis.RandomSubcubic.RecordTerminalFront
