import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Mux
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontA
set_option autoImplicit false

/-!
`front_PT`: the program copies the floor block's gates (`fcode_twin`) and the resized input words to the
heap and links them at `base` (`link_twin`); then copies the phase block's gates (`pcode_twin`) and,
for each `k < s.d`, the resized pair `(2k, 2k + 1)` and links it at `s.mid base + k · s.phaseOp.size`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC TwinRC RecordTerminalFront RecordTerminalJobs

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (encGtL_append)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (encGtL_flatMap)

theorem flat_resize (V n : ℕ) (f : ℕ → List ℕ) :
    RecordTerminalBatch.flat V n (fun i => WiredScreen.resize (f i) V) =
      (List.range n).flatMap fun i => WiredScreen.resize (f i) V :=
  flat_eq _ _ _ (fun _ _ => WiredScreen.resize_length _ _)

/-- **The gates of the front, as two links.** -/
theorem gates_eq (s : Params) (base : ℕ) (ps : ℕ → List ℕ) :
    s.gates base ps = WiredProduct.link base ((List.range (2 * s.d)).flatMap fun i =>
        WiredScreen.resize (ps (0 + i)) s.wf) (WiredTerminalFloor.code s.d s.Q s.E s.wf) ++
      (List.range s.d).flatMap fun k => WiredProduct.link
        (base + (2 * s.d * s.wf + (WiredTerminalFloor.code s.d s.Q s.E s.wf).length + 1) +
          k * (2 * WiredTerminalPhase.width s.M s.prec s.b + (WiredTerminalPhase.code s.M s.prec s.b).length + 1))
        ((List.range 2).flatMap fun j => WiredScreen.resize (ps (2 * k + j)) (WiredTerminalPhase.width s.M s.prec s.b))
        (WiredTerminalPhase.code s.M s.prec s.b) := by
  simp only [Params.gates, Params.tier₁, Params.tier₂, jobs_eq, Op.one, Params.floorOp, Params.phaseOp, floors,
    phases, Params.mid, Op.size, Params.R, flat_resize, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  rw [show Params.R ps s.wf = fun i => WiredScreen.resize (ps i) s.wf from rfl, flat_resize]


theorem rsz_len (n V : ℕ) (f : ℕ → List ℕ) :
    ((List.range n).flatMap fun i => WiredScreen.resize (f i) V).length = n * V := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [WiredScreen.resize_length]; ring

def gSS2 : List Stp := [.bd .div (.var 11) (.lit 3)]
def gSS3 : List Stp :=
  [.bd .mul (.lit 2) (.var 3), .bd .add (.var 4) (.lit 3), .bd .add (.var 5) (.lit 1), .bd .mul (.var 19) (.var 20),
    .bd .add (.var 18) (.var 21), .bd .add (.var 22) (.lit 10), .bd .mul (.var 10) (.var 6), .bd .add (.var 24) (.var 17),
    .bd .add (.var 25) (.lit 1), .bd .add (.var 7) (.var 26)]
def gSS4 : List Stp :=
  [.bd .div (.var 28) (.lit 3), .bd .mul (.lit 2) (.var 23), .bd .add (.var 32) (.var 31), .bd .add (.var 33) (.lit 1)]
def gSS5 : List Stp := [.bd .mul (.var 35) (.var 34), .bd .add (.var 27) (.var 36), .bd .mul (.lit 2) (.var 35)]

def gBody (TK : LProg) : LProg :=
  chain gSS5 (matP 39 (shiftP (rszP.call 5 39 [.lit 2, .var 23, .var 8, .var 9, .var 38]) 39 1)
    (TK.call 5 42 [.var 37, .var 41, .var 39, .var 30, .var 31]))

/-- The program of the gates of the front, parameters `frontArgs s base ++ [w, a]`. -/
def frontGP (TF TP TK : LProg) : LProg :=
  chain [.bd .mul (.lit 2) (.var 0)] (matP 11 (shiftP (TF.call 4 11 [.var 0, .var 1, .var 2, .var 6]) 11 1)
    (matP 14 (shiftP (rszP.call 5 14 [.var 10, .var 6, .var 8, .var 9, .lit 0]) 14 1)
      (chain gSS2 (.seq (TK.call 5 18 [.var 7, .var 16, .var 14, .var 13, .var 17])
        (chain gSS3 (matP 28 (shiftP (TP.call 3 28 [.var 3, .var 4, .var 5]) 28 1)
          (chain gSS4 (.loop (.var 0) (gBody TK)))))))))

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
