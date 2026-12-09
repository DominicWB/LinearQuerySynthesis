import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.TopDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FComb

set_option autoImplicit false

/-!
`frontP` writes `encGtL H.front` (`FrontTwin.front_split`, `W5u/TopDefs.lean:61`) from the 38 parameters `frontArgs H aK aU`,
parameterized by the twelve component contracts collected in `Subs`: `AffT`, `QuotT` (`quot_twin_pf`),
`RefsT` (`quotRefs_twin_pf`), `PhT`, `InT`, `CircT`, `MuxT` (`muxPins_twin'`), `AftT`, `GuardT`
(`guard_twin_ns` in `GuardNS.lean`), `RemT` (`rem_twin_pf`), `CapT` (`cap_twin_pf_concrete`), and
`FlagT` (`capFlag_twin_pf_concrete`); every piece is copied to the heap (`matP`) and emitted in the
order of `front_split`, followed by the final AND gate `[2, capBit, pass]`.

Environment levels (after the 38 parameters): see the comments in `frontP`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

noncomputable section

/-!  ## The component twins, as predicates of `(T, C)` -/

/-- Contract for `GateTwin.affine_twin`. -/
def AffT (T : LProg) (C : ℕ) : Prop := ∀ (a s m : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => C * (m + 1)) (fun _ => (a + s * m).size + C)

/-- Contract for the quotient-gates twin (`quot_twin_pf`). -/
def QuotT (T : LProg) (C : ℕ) : Prop := ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
        HeapAt mm a (encL ws))
      (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
      (fun _ => C * (ws.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + ws.length + C * (d + 1) ^ 2).size + C)

/-- Contract for the quotient-reference twin (`quotRefs_twin_pf`). -/
def RefsT (T : LProg) (C : ℕ) : Prop := ∀ (base d m B : ℕ) (ws : List ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
      (fun _ _ => encL (WiredPhaseQuot.refs base d m B ws))
      (fun _ => C * (d + 1) ^ 3)
      (fun _ => (base + 4 * m + B + C * (d + 1) ^ 3).size + C)

/-- Contract for the phase-gates twin (`PhT.phase_gates_checked`). -/
def PhT (T : LProg) (C : ℕ) : Prop := ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
    IsTwin T 9 (fun xs mm => xs = phArgs A aW ws ∧ HeapAt mm aW (encL ws))
      (fun _ _ => encGtL (A.numbered ws).gates)
      (fun _ => C * phWork A)
      (fun _ => (A.base + A.z₀ + A.P + A.t + C * phWork A).size + C)

/-- Predicate `InT` for the input-pins twin (`inputPins_twin_stmt`, discharged by `inputPins_twin_concrete`). -/
def InT (T : LProg) (C : ℕ) : Prop := ∀ (d w W z₀ : ℕ) (R : ComplexFeedbackInput.ArrayPins d)
    (a : ℕ), (∀ i j c, (R i j c).length = w) →
    IsTwin T 5 (fun xs m => xs = [(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ∧ HeapAt m a (encAP R))
      (fun _ _ => RowsTwin.encWords (WiredRows.cells d d) (WiredRowsInput.pins W z₀ R))
      (fun _ => C * (d * d + 1) * (W + 1)) (fun _ => (d + w + W + z₀ + 1).size + C)

/-- Predicate `CircT` for the Horner-circuit twin (`circ_twin_stmt`, discharged by `circ_twin'`). -/
def CircT (T : LProg) (C : ℕ) : Prop := ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 42 (fun xs mm => xs = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid mm)
      (fun _ _ => encGtL ((H.F.stage.hor b grid).circ
        (WiredScreenNumber.Stage.next H.F.layout b grid) H.ds))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C)

/-- Contract for the selector-pins twin (`HorW.muxPins_twin'`). -/
def MuxT (T : LProg) (C : ℕ) : Prop := ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b : ℕ), FrontOK H →
    IsTwin T 40 (fun xs mm => xs = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧
        BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm)
      (fun _ _ => encL (H.F.layout.mux b H.ds).pins)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C)

/-- Predicate `AftT` for the post-selector pins twin (`afterPins_twin_stmt`). -/
def AftT (T : LProg) (C : ℕ) : Prop := ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 42 (fun xs mm => xs = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid mm)
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins
        (WiredScreenNumber.Stage.next H.F.layout b grid) H.ds H.V))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C)

/-- Contract for the guard twin (`guard_twin_ns` in `GuardNS.lean`, with the fit width independent of `sel`). -/
def GuardT (T : LProg) (C : ℕ) : Prop := ∀ (base w e sel d v : ℕ) (P : ArrayPins d) (a : ℕ),
    (∀ x y k, (P x y k).length = v) →
    IsTwin T 7 (fun xs mm => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (sel : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ∧
        HeapAt mm a (encAP P))
      (fun _ _ => encGtL (WiredScreenGuard.gs base w e sel P))
      (fun _ => C * (d * d + 1) * (v + (w + e + 6) ^ 3))
      (fun _ => (base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C)

/-- Contract for the remainder-gates twin (`rem_twin_pf`). -/
def RemT (T : LProg) (C : ℕ) : Prop := ∀ (base d m : ℕ) (r : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (r.length : ℤ)] ∧
        HeapAt mm a (encL r))
      (fun _ _ => encGtL (remG base d m r))
      (fun _ => C * (r.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + r.length + C * (d + 1) ^ 2).size + C)

/-- Contract for the cap-gates twin (`cap_twin_pf_concrete`). -/
def CapT (T : LProg) (C : ℕ) : Prop := ∀ (base w e d v : ℕ) (P : ArrayPins d) (a : ℕ),
    (∀ x y k, (P x y k).length = v) →
    IsTwin T 6 (fun xs mm => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ∧
        HeapAt mm a (encAP P))
      (fun _ _ => encGtL (WiredArrayCap.gates base w e P))
      (fun _ => C * (d * d + 1) * (v + (w + e + 6) ^ 3))
      (fun _ => (base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C)

/-- Contract for the cap-flag twin (`capFlag_twin_pf_concrete`). -/
def FlagT (T : LProg) (C : ℕ) : Prop := ∀ (base d w e : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)])
      (fun _ _ => [(WiredArrayCap.flag base d w e : ℤ)])
      (fun _ => C * (d * d + 1) * (w + e + 6) ^ 3)
      (fun _ => (base + C * (d * d + 1) * (w + e + 6) ^ 3).size + C)

/-- **The component twins of the front**, with their programs and constants. -/
structure Subs where
  Ta : LProg
  Ca : ℕ
  ha : AffT Ta Ca
  Tq : LProg
  Cq : ℕ
  hq : QuotT Tq Cq
  Tr : LProg
  Cr : ℕ
  hr : RefsT Tr Cr
  Tp : LProg
  Cp : ℕ
  hp : PhT Tp Cp
  Ti : LProg
  Ci : ℕ
  hi : InT Ti Ci
  Tc : LProg
  Cc : ℕ
  hc : CircT Tc Cc
  Tm : LProg
  Cm : ℕ
  hm : MuxT Tm Cm
  Tf : LProg
  Cf : ℕ
  hf : AftT Tf Cf
  Tg : LProg
  Cg : ℕ
  hg : GuardT Tg Cg
  Tt : LProg
  Ct : ℕ
  ht : RemT Tt Ct
  Tk : LProg
  Ck : ℕ
  hk : CapT Tk Ck
  Tb : LProg
  Cb : ℕ
  hb : FlagT Tb Cb

/-- The sum of the component constants. -/
def Subs.Csum (K : Subs) : ℕ :=
  K.Ca + K.Cq + K.Cr + K.Cp + K.Ci + K.Cc + K.Cm + K.Cf + K.Cg + K.Ct + K.Ck + K.Cb

/-- **The constant of `front_twin`.** -/
def Subs.Cfin (K : Subs) : ℕ := 1000000 * (K.Csum + 1)

/-- The fit width of `front_twin` at the constant `C`. -/
def Bfix {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (C : ℕ) : ℕ :=
  (frontNum H + C * frontWork H).size + frontLit H + C

end

/-! ## The program -/

/-- Copy the output of a call to the heap, then continue (what `FrE.matE` runs). -/
def mc (k : ℕ) (G : LProg) (kG : ℕ) (args : List Atom) (body : LProg) : LProg :=
  matP k (shiftP (G.call kG k args) k 1) body

/-- Write the six heap pieces and the final AND gate (levels as in `frontP`). -/
def outD : LProg :=
  .seq (outHP.call 2 99 [.var 44, .var 42])
  (.seq (outHP.call 2 99 [.var 54, .var 52])
  (.seq (outHP.call 2 99 [.var 72, .var 70])
  (.seq (outHP.call 2 99 [.var 84, .var 82])
  (.seq (outHP.call 2 99 [.var 89, .var 87])
  (.seq (outHP.call 2 99 [.var 94, .var 92])
  (outsP [.lit 2, .var 98, .var 78]))))))

/-- Segment C (from level 87): the remainder, `M₂`, the cap, its flag, `capBit`; then `body`. -/
def segC (Tt Tk Tb body : LProg) : LProg :=
  mc 87 Tt 5 [.var 86, .var 5, .var 9, .var 41, .var 39]               -- 87 |tail|·3, 88, 89 aT
  (.bind .div (.var 87) (.lit 3)                                        -- 90 |tailG|
  (.bind .add (.var 86) (.var 90)                                       -- 91 M₂
  (mc 92 Tk 6 [.var 91, .var 59, .var 6, .var 1, .var 59, .var 65]     -- 92 |cap|·3, 93, 94 aCap
  (mc 95 Tb 4 [.var 91, .var 1, .var 59, .var 6]                       -- 95 1, 96, 97 aCB
  (.hget (.var 97)                                                      -- 98 capBit
  body)))))

/-- Segment B (from level 70): the Horner circuit, `top`, the selector's pins, `pass`, the child
words, the guard, `M`; then `body`. -/
def segB (Tc Tm Tf Tg body : LProg) : LProg :=
  mc 70 Tc 42 (idArgs 38 ++ [.var 69, .var 46, .var 51, .var 49])     -- 70 |circ|·3, 71, 72 aC
  (.bind .div (.var 70) (.lit 3)                                        -- 73 |circG|
  (.bind .add (.var 56) (.var 73)                                       -- 74 top
  (mc 75 Tm 40 (idArgs 38 ++ [.var 69, .var 56])                       -- 75 |pins|, 76, 77 aMu
  (.hget (.var 77)                                                      -- 78 pass
  (mc 79 Tf 42 (idArgs 38 ++ [.var 69, .var 46, .var 51, .var 49])    -- 79 |cpins|, 80, 81 aA
  (mc 82 Tg 7 [.var 74, .var 22, .var 33, .var 78, .var 2, .var 22, .var 81] -- 82 |fin|·3, 83, 84 aF
  (.bind .div (.var 82) (.lit 3)                                        -- 85 |finG|
  (.bind .add (.var 74) (.var 85)                                       -- 86 M
  body))))))))

/-- Segment A (from level 38): the register word, the address quotient, `after`, the grid word, the
phase circuit, `nxt`, the state's value words, the source words; then `body`. -/
def segA (Ta Tq Tr Tp Ti body : LProg) : LProg :=
  .bind .add (.var 4) (.lit 2)                                          -- 38 W + 2
  (mc 39 Ta 3 [.var 38, .lit 1, .var 4]                                 -- 39 W, 40, 41 aR
  (mc 42 Tq 5 [.var 8, .var 11, .var 10, .var 41, .var 39]             -- 42 |qG|·3, 43, 44 aQ
  (.bind .div (.var 42) (.lit 3)                                        -- 45 |qG|
  (.bind .add (.var 8) (.var 45)                                        -- 46 after
  (.bind .add (.var 13) (.lit 1)                                        -- 47 L + 1
  (.bind .mul (.var 12) (.var 47)                                       -- 48 K (L + 1)
  (mc 49 Tr 4 [.var 8, .var 11, .var 10, .var 48]                      -- 49 |grid|, 50, 51 aG
  (mc 52 Tp 9 [.var 12, .var 13, .var 3, .var 14, .var 15, .var 46, .lit 0, .var 51, .var 49]
                                                                        -- 52 |phG|·3, 53, 54 aP
  (.bind .div (.var 52) (.lit 3)                                        -- 55 |phG|
  (.bind .add (.var 46) (.var 55)                                       -- 56 nxt
  (.bind .mul (.var 4) (.lit 2)                                         -- 57 2 W
  (.bind .add (.var 57) (.lit 2)                                        -- 58 2 W + 2
  (.bind .add (.var 6) (.lit 4)                                         -- 59 e + 4
  (.bind .mul (.var 1) (.var 1)                                         -- 60 d d
  (.bind .mul (.var 60) (.lit 2)                                        -- 61 2 d d
  (.bind .mul (.var 61) (.var 59)                                       -- 62 2 d d (e + 4)
  (mc 63 Ta 3 [.var 58, .lit 1, .var 62]                                -- 63, 64, 65 aMx
  (.bind .add (.var 19) (.lit 2)                                        -- 66 w + 2
  (mc 67 Ti 5 [.var 1, .var 59, .var 66, .lit 0, .var 65]              -- 67, 68, 69 aS
  body)))))))))))))))))))

/-- **The program of `front_twin`.** -/
def frontP (K : Subs) : LProg :=
  segA K.Ta K.Tq K.Tr K.Tp K.Ti (segB K.Tc K.Tm K.Tf K.Tg (segC K.Tt K.Tk K.Tb outD))

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
