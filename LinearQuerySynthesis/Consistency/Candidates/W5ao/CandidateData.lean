import LinearQuerySynthesis.Consistency.Candidates.W5j.G0Lets
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateBounds
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section

def progOf {R : LProg→ℕ→Prop} (h : ∃ T c, R T c) := h.choose
def coeff {R : LProg→ℕ→Prop} (h : ∃ T c, R T c) := h.choose_spec.choose
theorem spec {R : LProg→ℕ→Prop} (h : ∃ T c, R T c) : R (progOf h) (coeff h) := h.choose_spec.choose_spec

structure Data where
  Cf : Config
  L : WiredRowsCandidate.Layout Cf
  m : ℕ
  g : ℕ
  w₀ : ℕ
  src : ℕ → List ℕ
  aU : ℕ
  aP : ℕ
  aR : ℕ
  ok : CandOK L m g w₀ src

namespace Data
variable (x : Data)
def c := coeff decode_twin + coeff resizeTab_twin + coeff compLets_twin + coeff compLetsOut_twin +
  coeff rhoBits_twin + coeff patch_twin + coeff gauss_twin + coeff gport_twin + 1
def cFinal := 4194304*(c*c)
abbrev K := x.Cf.K₁+x.Cf.K₂
abbrev S := count x.L x.g
abbrev V := bits x.L
abbrev F := candWork x.L x.g
abbrev D := candNums x.L x.w₀
abbrev N := x.D+65536*(c*x.F)
abbrev B := (x.N+64).size+c
abbrev U := usC x.L
abbrev G := gates x.L x.m x.g
abbrev rc := x.L.rs.length
abbrev zlen := (circuit x.L).length
abbrev es := program x.L
abbrev cell := cells x.L
abbrev srcs := source x.L x.src
abbrev nc := cornerCount x.L
abbrev heap := CandHeap x.L x.src x.aU x.aP x.aR
abbrev dW := coeff decode_twin*(x.g+1)*(x.K+1)
abbrev pW := 20*(x.m+1)
abbrev eW := elpW x.L.d x.rc
abbrev sW := coeff resizeTab_twin*(x.cell+1)*(x.L.W+1)
abbrev zW := coeff compLets_twin*(x.cell+x.es.length+1)*(x.L.W+1)^2
abbrev uW := 7+x.L.s*(10+x.L.s*10)
abbrev fW := coeff compLetsOut_twin*(x.cell+x.es.length+x.U.length+1)*(x.L.W+1)^3
abbrev shW := 2+x.nc*(4+x.L.W*15)
abbrev rW := coeff rhoBits_twin*((x.L.b+1)^2+x.L.W+1)
abbrev paW := coeff patch_twin*(x.zlen+1)
abbrev gaW := coeff gauss_twin*(x.L.s*x.L.s+1)*(x.L.V+1)
abbrev gpW := coeff gport_twin*(x.L.s*x.L.s+1)*(x.L.V+1)
abbrev wr := 8*(x.dW+x.pW+x.eW+x.sW+x.zW+x.uW+x.fW+x.shW)+200
abbrev gf := (x.L.s+x.L.W+x.L.V+(x.L.base+x.zlen)+x.L.z₀+x.L.z₁+6*(x.L.s*x.L.s+1)*(x.L.V+1)).size

theorem heapM : HMono x.heap :=
  hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _))

end Data

theorem atInput {T : LProg} {k : ℕ} {pre : List ℤ→Mem→Prop} {O : List ℤ} {L : List ℤ} {Q : Mem→Prop}
    {W B W' B' : ℕ} (t : IsTwin T k pre (fun _ _=>O) (fun _=>W) (fun _=>B))
    (hk : L.length=k) (hp : ∀ m,Q m→pre L m) (hw : W≤W') (hb : B≤B') : PT T L Q O W' B' := by
  subst hk
  exact t.mono (fun xs m _ hm=>by rcases hm with ⟨rfl,hh⟩; exact hp m hh) (fun _ _ _ _=>rfl)
    (fun _=>hw) (fun _=>hb)

end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
