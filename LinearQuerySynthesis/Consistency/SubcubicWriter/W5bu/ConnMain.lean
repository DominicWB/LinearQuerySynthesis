import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bu.ConnSub

set_option autoImplicit false

/-! # B3C: `conn_twin_of` and `connOut_twin_of` -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bu

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC GateTwin W5bt

/-! ## Frozen B3Sub interfaces as propositions -/

/-- Frozen B3I statement `idxGates_twin`. -/
def RowIdxGates : Prop :=
  ∃ (T : LProg) (c : ℕ), ∀ (d a Q : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ)])
      (fun _ _ => encGtL (RecordTerminalIndex.gates d a Q))
      (fun _ => c * (d + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + c)

/-- Frozen B3I statement `idxRegs_twin`. -/
def RowIdxRegs : Prop :=
  ∃ (T : LProg) (c : ℕ), ∀ (d a Q i : ℕ), i < 3 →
    IsTwin T 4 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (i : ℤ)])
      (fun _ _ => encL (RecordTerminalIndex.regs d a Q i))
      (fun _ => c * (d + a + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + c)

/-- Frozen B3L statement `layer_twin`. -/
def RowLayer : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B z b b0 aF wF aA wA : ℕ) (F A : ℕ → List ℕ),
    IsTwin T 11 (fun xs m => xs = layArgs a d Q B z b b0 aF wF aA wA ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => encGtL (RecordTerminalBatch.layer a Q B b (RecordTerminalPort.data d a z b0 F A) (d + 1)))
      (fun _ => c * (d + 1) * (a + 1) ^ j)
      (fun _ => (b + b0 + Q + B + c * (d + 1) * (a + 1) ^ j).size + c)

/-- Frozen B3M statement `mux_twin`. -/
def RowMux : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ),
    K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 16 (fun xs m => xs = muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ∧
        HeapAt m aI (encL I) ∧ HeapAt m aJ (encL J))
      (fun _ _ => encGtL (muxC a d Q B K₁ K₂ b z o top f g I J).code)
      (fun _ => muxWork a d K₁ K₂ I.length J.length c j)
      (fun _ => (top + b + Q + B + muxWork a d K₁ K₂ I.length J.length c j).size + c)

/-- Frozen B3M statement `muxOut_twin`. -/
def RowMuxOut : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ),
    K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 16 (fun xs m => xs = muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ∧
        HeapAt m aI (encL I) ∧ HeapAt m aJ (encL J))
      (fun _ _ => encL (muxC a d Q B K₁ K₂ b z o top f g I J).out)
      (fun _ => muxWork a d K₁ K₂ I.length J.length c j)
      (fun _ => (top + b + Q + B + muxWork a d K₁ K₂ I.length J.length c j).size + c)

/-! ## Shared connector prefix (`connPreP`, depth 19 → 37 → 61) -/

/-- Straight-line arithmetic chain 1 (depths `19..28`): `W`, `Widx`, `base₁`, `d+3`, `pLen`. -/
def connChain1 : List (Op × Atom × Atom) :=
  [(.mul, .lit 5, .var 1), (.add, .var 19, .lit 3), (.mul, .var 20, .lit 200), (.add, .var 21, .lit 4),
   (.add, .var 1, .lit 2), (.mul, .var 23, .lit 40), (.add, .var 24, .lit 2), (.add, .var 6, .var 22),
   (.add, .var 0, .lit 3), (.mul, .var 27, .var 25)]

/-- Straight-line arithmetic chain 2 (depths `37..48`): `Lidx`, `totIdx`, `n`, `bLay`, `Lcode`, `cost`, `top`. -/
def connChain2 : List (Op × Atom × Atom) :=
  [(.div, .var 29, .lit 3), (.add, .var 28, .var 37), (.add, .var 26, .var 38), (.add, .var 39, .lit 1),
   (.add, .var 40, .lit 1), (.div, .var 32, .lit 3), (.mul, .lit 3, .var 22), (.add, .var 43, .var 42),
   (.add, .var 44, .lit 1), (.add, .var 0, .lit 1), (.mul, .var 46, .var 45), (.add, .var 41, .var 47)]

/-- Second half of the shared prefix (depth `37 → 61`). -/
def connPre2 (TIR body : LProg) : LProg :=
  bindsP connChain2 (
  matP 49 (shiftP (TIR.call 4 49 [.var 0, .var 1, .var 2, .lit 0]) 49 1) (
  matP 52 (shiftP (portTakeP.call 5 52 [.var 26, .var 38, .var 51, .var 49, .var 36]) 52 1) (
  matP 55 (shiftP (TIR.call 4 55 [.var 0, .var 1, .var 2, .lit 2]) 55 1) (
  matP 58 (shiftP (portTakeP.call 5 58 [.var 26, .var 38, .var 57, .var 55, .var 36]) 58 1)
    body))))

/-- Shared prefix computing index gates, payload cost, `d.size`, `I`, and `J` on heap, then `body` at depth 61. -/
def connPreP (TIG TPC TSz TIR body : LProg) : LProg :=
  bindsP connChain1 (
  matP 29 (shiftP (TIG.call 3 29 [.var 0, .var 1, .var 2]) 29 1) (
  .count (TPC.call 3 33 [.var 1, .var 2, .var 3]) (
  matP 33 (shiftP (TSz.call 2 33 [.var 0, .var 0]) 33 1) (
  .hget (.var 35) (
  connPre2 TIR body)))))

/-- Continuation at depth 61 for `connOut_twin`. -/
def connOutCont (TMuxO : LProg) : LProg :=
  TMuxO.call 16 61 [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
    .var 40, .var 10, .var 54, .var 52, .var 60, .var 58]

/-- Continuation at depth 61 for `conn_twin`. -/
def connCodeCont (TRsz TIR TLink TLay TMux : LProg) : LProg :=
  matP 61 (shiftP ((idxPinsP TRsz).call 8 61 [.var 0, .var 25, .var 11, .var 12, .var 13, .var 14, .var 15, .var 16]) 61 1) (
  matP 64 (shiftP (TIR.call 4 64 [.var 0, .var 1, .var 2, .lit 1]) 64 1) (
  .hget (.var 66) (
  .bind .monus (.var 67) (.var 38) (
  .bind .sub (.var 67) (.var 68) (
  .bind .add (.var 26) (.var 69) (
  .seq (natGP.call 2 71 [.var 22, .var 2]) (
  .seq (TLink.call 5 71 [.var 26, .var 63, .var 28, .var 31, .var 37]) (
  .seq (TW5.outs [.lit 2, .var 9, .var 70]) (
  .seq (TLay.call 11 71 [.var 1, .var 0, .var 2, .var 3, .var 7, .var 41, .var 6, .var 15, .var 16, .var 17, .var 18])
       (TMux.call 16 71 [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
          .var 40, .var 10, .var 54, .var 52, .var 60, .var 58]))))))))))

/-! ## Helper lemmas and environment definitions -/

theorem hmono_tabHeap (d aF wF aA wA : ℕ) (F A : ℕ → List ℕ) :
    HMono (TabHeap d F A aF wF aA wA) := fun m m' h hp =>
  ⟨hmono_heapAt _ _ m m' h.1 hp, hmono_heapAt _ _ m m' h.2.1 hp, h.2.2⟩

theorem size_two_mul_le (X : ℕ) : (2 * X).size ≤ X.size + 1 := by
  rw [Nat.size_le, pow_succ']
  have := Nat.lt_size_self X
  omega

/-- The level-37 environment after `hget (.var 35)`. -/
def env37 (d a Q B K₁ K₂ base z o q₁ q₂ aT lT aN lN aF wF aA wA aGs aSz : ℕ) : List ℤ :=
  let W := RecordTerminalPayload.width a
  let Widx := RecordTerminalRead.Idx.W d a
  let base₁ := base + W
  let pLen := (d + 3) * Widx
  let Lidx := (RecordTerminalIndex.gates d a Q).length
  let Lcode := (RecordTerminalPayload.code a Q B).length
  connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT lT aN lN aF wF aA wA ++
  [((5 * a : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ), (((5 * a + 3) * 200 : ℕ) : ℤ), (W : ℤ),
   ((a + 2 : ℕ) : ℤ), (((a + 2) * 40 : ℕ) : ℤ), (Widx : ℤ), (base₁ : ℤ), ((d + 3 : ℕ) : ℤ), (pLen : ℤ)] ++
  [((3 * Lidx : ℕ) : ℤ), ((aGs + 3 * Lidx : ℕ) : ℤ), (aGs : ℤ)] ++
  [((3 * Lcode : ℕ) : ℤ)] ++
  [(1 : ℤ), ((aSz + 1 : ℕ) : ℤ), (aSz : ℤ)] ++
  [(d.size : ℤ)]

/-- The level-61 environment produced by `connPreP`. -/
def env61 (d a Q B K₁ K₂ base z o q₁ q₂ aT lT aN lN aF wF aA wA aGs aSz aR0 aI aR2 aJ : ℕ) : List ℤ :=
  let W := RecordTerminalPayload.width a
  let Widx := RecordTerminalRead.Idx.W d a
  let base₁ := base + W
  let pLen := (d + 3) * Widx
  let Lidx := (RecordTerminalIndex.gates d a Q).length
  let totIdx := pLen + Lidx
  let n := base₁ + totIdx + 1
  let bLay := n + 1
  let Lcode := (RecordTerminalPayload.code a Q B).length
  let totPay := 3 * W + Lcode
  let cost := totPay + 1
  let top := bLay + (d + 1) * cost
  let lI := min d.size Widx
  env37 d a Q B K₁ K₂ base z o q₁ q₂ aT lT aN lN aF wF aA wA aGs aSz ++
  [(Lidx : ℤ), (totIdx : ℤ), ((base₁ + totIdx : ℕ) : ℤ), (n : ℤ), (bLay : ℤ),
   (Lcode : ℤ), ((3 * W : ℕ) : ℤ), (totPay : ℤ), (cost : ℤ), ((d + 1 : ℕ) : ℤ),
   (((d + 1) * cost : ℕ) : ℤ), (top : ℤ)] ++
  [(Widx : ℤ), ((aR0 + Widx : ℕ) : ℤ), (aR0 : ℤ)] ++
  [(lI : ℤ), ((aI + lI : ℕ) : ℤ), (aI : ℤ)] ++
  [(Widx : ℤ), ((aR2 + Widx : ℕ) : ℤ), (aR2 : ℤ)] ++
  [(lI : ℤ), ((aJ + lI : ℕ) : ℤ), (aJ : ℤ)]

/-- Heap predicate at level 37. -/
def Q37 (d a Q aT aN aF wF aA wA aGs : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ) (m : Mem) : Prop :=
  HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m ∧
  HeapAt m aGs (encGtL (RecordTerminalIndex.gates d a Q))

/-- Heap predicate at level 61 after `connPreP`. -/
def Q61 (d a Q base aT aN aF wF aA wA aGs aI aJ : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ) (m : Mem) : Prop :=
  let base₁ := base + RecordTerminalPayload.width a
  HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m ∧
  HeapAt m aGs (encGtL (RecordTerminalIndex.gates d a Q)) ∧
  HeapAt m aI (encL (RecordTerminalRead.Idx.idword d a Q base₁ 0)) ∧
  HeapAt m aJ (encL (RecordTerminalRead.Idx.idword d a Q base₁ 2))

theorem hmono_Q37 (d a Q aT aN aF wF aA wA aGs : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ) :
    HMono (Q37 d a Q aT aN aF wF aA wA aGs Tw Nw F A) :=
  hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_and (hmono_tabHeap _ _ _ _ _ _ _)
    (hmono_heapAt _ _)))

theorem hmono_Q61 (d a Q base aT aN aF wF aA wA aGs aI aJ : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ) :
    HMono (Q61 d a Q base aT aN aF wF aA wA aGs aI aJ Tw Nw F A) :=
  hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_and (hmono_tabHeap _ _ _ _ _ _ _)
    (hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)))))

/-! ## `connPre2_pt`: depth 37 → 61 -/

set_option maxHeartbeats 1200000 in
theorem connPre2_pt {TIR body : LProg} {cIR Wb Btot : ℕ} {outV : List ℤ}
    (hIR : ∀ d a Q i : ℕ, i < 3 → IsTwin TIR 4 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (i : ℤ)])
      (fun _ _ => encL (RecordTerminalIndex.regs d a Q i))
      (fun _ => cIR * (d + a + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + cIR))
    (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA aGs aSz : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ)
    (hB_IR : (Q + d + a + 2).size + cIR ≤ Btot)
    (hB4 : 4 ≤ Btot)
    (hB_top : (base + RecordTerminalPayload.width a +
        (d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length + 2 +
        (d + 1) * RecordTerminalBatch.cost a Q B).size ≤ Btot)
    (hbody : ∀ aR0 aI aR2 aJ : ℕ,
      PT body (env61 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz aR0 aI aR2 aJ)
        (Q61 d a Q base aT aN aF wF aA wA aGs aI aJ Tw Nw F A) outV Wb Btot) :
    let Widx := RecordTerminalRead.Idx.W d a
    PT (connPre2 TIR body)
      (env37 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz)
      (Q37 d a Q aT aN aF wF aA wA aGs Tw Nw F A) outV
      (12 + (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
        ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
         (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
          ((4 + 10 * min d.size Widx) + 7 * min d.size Widx + Wb + 10) + 10) + 10) + 10))
      Btot := by
  intro Widx
  set W := RecordTerminalPayload.width a
  set base₁ := base + W
  set pLen := (d + 3) * Widx
  set Lidx := (RecordTerminalIndex.gates d a Q).length
  set totIdx := pLen + Lidx
  set n := base₁ + totIdx + 1
  set bLay := n + 1
  set Lcode := (RecordTerminalPayload.code a Q B).length
  set totPay := 3 * W + Lcode
  set cost := RecordTerminalBatch.cost a Q B
  set top := bLay + (d + 1) * cost
  set lI := min d.size Widx
  set Cap := base + W + (d + 3) * Widx + Lidx + 2 + (d + 1) * cost
  set E37 := env37 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz
  set Q0' := Q37 d a Q aT aN aF wF aA wA aGs Tw Nw F A
  have hQ0' : HMono Q0' := hmono_Q37 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hcost_def : cost = totPay + 1 := rfl
  have hCap_top : top = Cap := by dsimp [top, bLay, n, base₁, totIdx, pLen, Cap]; omega
  have hbt : (base₁ + totIdx).size ≤ Btot :=
    le_trans (Nat.size_le_size (by dsimp [base₁, totIdx, pLen, Cap]; omega)) hB_top
  have hR0len : (encL (RecordTerminalIndex.regs d a Q 0)).length = Widx := by simp [encL, idx_regs_length, Widx]
  have hR2len : (encL (RecordTerminalIndex.regs d a Q 2)).length = Widx := by simp [encL, idx_regs_length, Widx]
  have hIlen : (encL (RecordTerminalRead.Idx.idword d a Q base₁ 0)).length = lI := by
    simp [encL, idx_idword_length, lI, Widx]
  have hJlen : (encL (RecordTerminalRead.Idx.idword d a Q base₁ 2)).length = lI := by
    simp [encL, idx_idword_length, lI, Widx]
  set vs2 : List ℤ := [(Lidx : ℤ), (totIdx : ℤ), ((base₁ + totIdx : ℕ) : ℤ), (n : ℤ), (bLay : ℤ),
    (Lcode : ℤ), ((3 * W : ℕ) : ℤ), (totPay : ℤ), (cost : ℤ), ((d + 1 : ℕ) : ℤ),
    (((d + 1) * cost : ℕ) : ℤ), (top : ℤ)]
  set E49 := E37 ++ vs2
  have hlen49 : E49.length = 49 := by simp [E49, E37, env37, connArgs, vs2]
  have hcallR0 := pt_call (L := E49) (Q := Q0') (hIR d a Q 0 (by decide)) [.var 0, .var 1, .var 2, .lit 0] rfl
    (by simp [E49, E37, env37, connArgs, vs2, Atom.WS])
    (fun _ _ => by simp [E49, E37, env37, connArgs, vs2, argVals, Atom.ev]) (fun _ _ => rfl)
  rw [hlen49] at hcallR0
  have hstep1 : ∀ aR0 : ℕ,
      PT (matP 52 (shiftP (portTakeP.call 5 52 [.var 26, .var 38, .var 51, .var 49, .var 36]) 52 1) (
          matP 55 (shiftP (TIR.call 4 55 [.var 0, .var 1, .var 2, .lit 2]) 55 1) (
          matP 58 (shiftP (portTakeP.call 5 58 [.var 26, .var 38, .var 57, .var 55, .var 36]) 58 1) body)))
        (E49 ++ [((encL (RecordTerminalIndex.regs d a Q 0)).length : ℤ),
          ((aR0 + (encL (RecordTerminalIndex.regs d a Q 0)).length : ℕ) : ℤ), (aR0 : ℤ)])
        (fun mm => Q0' mm ∧ HeapAt mm aR0 (encL (RecordTerminalIndex.regs d a Q 0)))
        outV
        ((4 + 10 * lI) + 7 * lI +
         (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
          ((4 + 10 * lI) + 7 * lI + Wb + 10) + 10) + 10) Btot := fun aR0 => by
    set E52 := E49 ++ [((encL (RecordTerminalIndex.regs d a Q 0)).length : ℤ),
      ((aR0 + (encL (RecordTerminalIndex.regs d a Q 0)).length : ℕ) : ℤ), (aR0 : ℤ)]
    have hlen52 : E52.length = 52 := by simp [E52, hlen49]
    set Q1' : Mem → Prop := fun mm => Q0' mm ∧ HeapAt mm aR0 (encL (RecordTerminalIndex.regs d a Q 0))
    have hQ1' : HMono Q1' := hmono_and hQ0' (hmono_heapAt _ _)
    have hptI := pt_callP (L := E52)
      (portTakeP_pt hQ1'.stableM base₁ totIdx aR0 d.size (RecordTerminalIndex.regs d a Q 0) (fun mm hm => hm.2))
      [.var 26, .var 38, .var 51, .var 49, .var 36] rfl
      (by simp [E52, E49, E37, env37, connArgs, vs2, Atom.WS])
      (by simp [E52, E49, E37, env37, connArgs, vs2, argVals, Atom.ev, hR0len, idx_regs_length, Widx, base₁, W])
      (fun _ hm => hm)
    rw [hlen52] at hptI
    have hIeq : encL ((List.range (min d.size (RecordTerminalIndex.regs d a Q 0).length)).map fun t =>
        base₁ + min ((RecordTerminalIndex.regs d a Q 0).getD t 0) totIdx) =
        encL (RecordTerminalRead.Idx.idword d a Q base₁ 0) := by rw [idx_regs_length, idx_idword_eq]; rfl
    have hstep2 : ∀ aI : ℕ,
        PT (matP 55 (shiftP (TIR.call 4 55 [.var 0, .var 1, .var 2, .lit 2]) 55 1) (
            matP 58 (shiftP (portTakeP.call 5 58 [.var 26, .var 38, .var 57, .var 55, .var 36]) 58 1) body))
          (E52 ++ [((encL (RecordTerminalRead.Idx.idword d a Q base₁ 0)).length : ℤ),
            ((aI + (encL (RecordTerminalRead.Idx.idword d a Q base₁ 0)).length : ℕ) : ℤ), (aI : ℤ)])
          (fun mm => Q1' mm ∧ HeapAt mm aI (encL (RecordTerminalRead.Idx.idword d a Q base₁ 0)))
          outV
          (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
            ((4 + 10 * lI) + 7 * lI + Wb + 10) + 10) Btot := fun aI => by
      set E55 := E52 ++ [((encL (RecordTerminalRead.Idx.idword d a Q base₁ 0)).length : ℤ),
        ((aI + (encL (RecordTerminalRead.Idx.idword d a Q base₁ 0)).length : ℕ) : ℤ), (aI : ℤ)]
      have hlen55 : E55.length = 55 := by simp [E55, hlen52]
      set Q2' : Mem → Prop := fun mm => Q1' mm ∧ HeapAt mm aI (encL (RecordTerminalRead.Idx.idword d a Q base₁ 0))
      have hQ2' : HMono Q2' := hmono_and hQ1' (hmono_heapAt _ _)
      have hcallR2 := pt_call (L := E55) (Q := Q2') (hIR d a Q 2 (by decide)) [.var 0, .var 1, .var 2, .lit 2] rfl
        (by simp [E55, E52, E49, E37, env37, connArgs, vs2, Atom.WS])
        (fun _ _ => by simp [E55, E52, E49, E37, env37, connArgs, vs2, argVals, Atom.ev]) (fun _ _ => rfl)
      rw [hlen55] at hcallR2
      have hstep3 : ∀ aR2 : ℕ,
          PT (matP 58 (shiftP (portTakeP.call 5 58 [.var 26, .var 38, .var 57, .var 55, .var 36]) 58 1) body)
            (E55 ++ [((encL (RecordTerminalIndex.regs d a Q 2)).length : ℤ),
              ((aR2 + (encL (RecordTerminalIndex.regs d a Q 2)).length : ℕ) : ℤ), (aR2 : ℤ)])
            (fun mm => Q2' mm ∧ HeapAt mm aR2 (encL (RecordTerminalIndex.regs d a Q 2)))
            outV ((4 + 10 * lI) + 7 * lI + Wb + 10) Btot := fun aR2 => by
        set E58 := E55 ++ [((encL (RecordTerminalIndex.regs d a Q 2)).length : ℤ),
          ((aR2 + (encL (RecordTerminalIndex.regs d a Q 2)).length : ℕ) : ℤ), (aR2 : ℤ)]
        have hlen58 : E58.length = 58 := by simp [E58, hlen55]
        set Q3' : Mem → Prop := fun mm => Q2' mm ∧ HeapAt mm aR2 (encL (RecordTerminalIndex.regs d a Q 2))
        have hQ3' : HMono Q3' := hmono_and hQ2' (hmono_heapAt _ _)
        have hptJ := pt_callP (L := E58)
          (portTakeP_pt hQ3'.stableM base₁ totIdx aR2 d.size (RecordTerminalIndex.regs d a Q 2) (fun mm hm => hm.2))
          [.var 26, .var 38, .var 57, .var 55, .var 36] rfl
          (by simp [E58, E55, E52, E49, E37, env37, connArgs, vs2, Atom.WS])
          (by simp [E58, E55, E52, E49, E37, env37, connArgs, vs2, argVals, Atom.ev, hR2len, idx_regs_length, Widx, base₁, W])
          (fun _ hm => hm)
        rw [hlen58] at hptJ
        have hJeq : encL ((List.range (min d.size (RecordTerminalIndex.regs d a Q 2).length)).map fun t =>
            base₁ + min ((RecordTerminalIndex.regs d a Q 2).getD t 0) totIdx) =
            encL (RecordTerminalRead.Idx.idword d a Q base₁ 2) := by rw [idx_regs_length, idx_idword_eq]; rfl
        have hstep4 : ∀ aJ : ℕ,
            PT body (E58 ++ [((encL (RecordTerminalRead.Idx.idword d a Q base₁ 2)).length : ℤ),
              ((aJ + (encL (RecordTerminalRead.Idx.idword d a Q base₁ 2)).length : ℕ) : ℤ), (aJ : ℤ)])
              (fun mm => Q3' mm ∧ HeapAt mm aJ (encL (RecordTerminalRead.Idx.idword d a Q base₁ 2)))
              outV Wb Btot := fun aJ => by
          have henv : E58 ++ [((encL (RecordTerminalRead.Idx.idword d a Q base₁ 2)).length : ℤ),
              ((aJ + (encL (RecordTerminalRead.Idx.idword d a Q base₁ 2)).length : ℕ) : ℤ), (aJ : ℤ)] =
              env61 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz aR0 aI aR2 aJ := by
            simp only [env61, E58, E55, E52, E49, E37, vs2, hR0len, hIlen, hR2len, hJlen,
              W, Widx, base₁, pLen, Lidx, totIdx, n, bLay, Lcode, totPay, cost, RecordTerminalBatch.cost,
              top, lI, List.append_assoc, List.cons_append, List.nil_append]
          rw [henv]
          exact pt_weak (hbody aR0 aI aR2 aJ) (fun mm hm => ⟨hm.1.1.1.1.1, hm.1.1.1.1.2.1, hm.1.1.1.1.2.2.1,
            hm.1.1.1.1.2.2.2, hm.1.1.2, hm.2⟩)
        have hmJ := pt_mat (L := E58) hQ3' (pt_eq hptJ hJeq) hstep4
        rw [hlen58] at hmJ
        refine pt_mono hmJ (by rw [hJlen, idx_regs_length]) ?_
        have hlm : argsLmax [.var 26, .var 38, .var 57, .var 55, .var 36] = 0 := by decide
        rw [hlm]; exact max_le (max_le hbt (by omega)) le_rfl
      have hmR2 := pt_mat (L := E55) hQ2' hcallR2 hstep3
      rw [hlen55] at hmR2
      refine pt_mono hmR2 (by rw [hR2len]) ?_
      have hlm : argsLmax [.var 0, .var 1, .var 2, .lit 2] ≤ 4 := by decide
      exact max_le (max_le hB_IR (by omega)) le_rfl
    have hmI := pt_mat (L := E52) hQ1' (pt_eq hptI hIeq) hstep2
    rw [hlen52] at hmI
    refine pt_mono hmI (by rw [hIlen, idx_regs_length]) ?_
    have hlm : argsLmax [.var 26, .var 38, .var 51, .var 49, .var 36] = 0 := by decide
    rw [hlm]; exact max_le (max_le hbt (by omega)) le_rfl
  have hmR0 := pt_mat (L := E49) hQ0' hcallR0 hstep1
  rw [hlen49] at hmR0
  have hmR0' : PT (matP 49 (shiftP (TIR.call 4 49 [.var 0, .var 1, .var 2, .lit 0]) 49 1) (
      matP 52 (shiftP (portTakeP.call 5 52 [.var 26, .var 38, .var 51, .var 49, .var 36]) 52 1) (
      matP 55 (shiftP (TIR.call 4 55 [.var 0, .var 1, .var 2, .lit 2]) 55 1) (
      matP 58 (shiftP (portTakeP.call 5 58 [.var 26, .var 38, .var 57, .var 55, .var 36]) 58 1) body))))
      E49 Q0' outV
      (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
        ((4 + 10 * lI) + 7 * lI +
         (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
          ((4 + 10 * lI) + 7 * lI + Wb + 10) + 10) + 10) + 10) Btot := by
    refine pt_mono hmR0 (by rw [hR0len]) ?_
    have hlm : argsLmax [.var 0, .var 1, .var 2, .lit 0] = 0 := by decide
    rw [hlm]; exact max_le (max_le hB_IR (by omega)) le_rfl
  have hch2 : ChainOK connChain2 vs2 E37 := by
    simp only [connChain2, vs2, E37, env37, connArgs, ChainOK, Atom.WS, Atom.ev, Op.app,
      List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.length_cons,
      List.length_nil]
    refine ⟨by norm_num, trivial, by dsimp [Lidx]; omega,
      by norm_num, by norm_num, by dsimp [totIdx, pLen, Lidx],
      by norm_num, by norm_num, by dsimp [base₁, totIdx, pLen, Lidx],
      by norm_num, trivial, by dsimp [n],
      by norm_num, trivial, by dsimp [bLay],
      by norm_num, trivial, by dsimp [Lcode]; omega,
      trivial, by norm_num, by dsimp [W],
      by norm_num, by norm_num, by dsimp [totPay],
      by norm_num, trivial, by dsimp [cost, RecordTerminalBatch.cost, totPay],
      by norm_num, trivial, by push_cast; rfl,
      by norm_num, by norm_num, by push_cast; ring,
      by norm_num, by norm_num, by dsimp [top], trivial⟩
  have hvs2 : ∀ x ∈ vs2, ∀ Z, Btot ≤ Z → x.natAbs < 2 ^ Z := by
    intro x hx Z hZ
    simp only [vs2, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hcost_le : cost ≤ (d + 1) * cost := Nat.le_mul_of_pos_left _ (by omega)
    have hd1 : d + 1 ≤ (d + 1) * cost := Nat.le_mul_of_pos_right _ (by omega)
    have hval : ∀ y : ℕ, y ≤ Cap → ((y : ℕ) : ℤ).natAbs < 2 ^ Z := fun y hy =>
      natAbs_lt_of_size hy (le_trans hB_top hZ)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hval _ (by dsimp [Cap]; omega)
    · exact hval _ (by dsimp [Cap, totIdx, pLen]; omega)
    · exact hval _ (by dsimp [Cap, base₁, totIdx, pLen]; omega)
    · exact hval _ (by dsimp [Cap, n, base₁, totIdx, pLen]; omega)
    · exact hval _ (by dsimp [Cap, bLay, n, base₁, totIdx, pLen]; omega)
    · exact hval _ (by dsimp [Cap]; omega)
    · exact hval _ (by dsimp [Cap]; omega)
    · exact hval _ (by dsimp [Cap]; omega)
    · exact hval _ (by dsimp [Cap]; omega)
    · exact hval _ (by dsimp [Cap]; omega)
    · exact hval _ (by dsimp [Cap]; omega)
    · exact hval _ (by rw [hCap_top])
  exact pt_chain connChain2 vs2 E37 hch2 hvs2 hmR0'

/-! ## `connPre_pt`: depth 19 → 61 -/

set_option maxHeartbeats 1200000 in
theorem connPre_pt {TIG TPC TSz TIR body : LProg} {cIG cPC cSz cIR Wb Btot : ℕ} {outV : List ℤ}
    (hIG : ∀ d a Q : ℕ, IsTwin TIG 3 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ)])
      (fun _ _ => encGtL (RecordTerminalIndex.gates d a Q))
      (fun _ => cIG * (d + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + cIG))
    (hPC : ∀ a Q B : ℕ, IsTwin TPC 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
      (fun _ _ => encGtL (RecordTerminalPayload.code a Q B))
      (fun _ => cPC * (a + 1) ^ 2) (fun _ => (Q + B + a + 2).size + cPC))
    (hSz : ∀ x m : ℕ, x < 2 ^ m → IsTwin TSz 2 (fun xs _ => xs = [(x : ℤ), (m : ℤ)])
      (fun _ _ => [(x.size : ℤ)]) (fun _ => cSz * (m + 1)) (fun _ => cSz))
    (hIR : ∀ d a Q i : ℕ, i < 3 → IsTwin TIR 4 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (i : ℤ)])
      (fun _ _ => encL (RecordTerminalIndex.regs d a Q i))
      (fun _ => cIR * (d + a + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + cIR))
    (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ)
    (hB_IG : (Q + d + a + 2).size + cIG ≤ Btot)
    (hB_PC : (Q + B + a + 2).size + cPC ≤ Btot)
    (hB_Sz : cSz ≤ Btot)
    (hB_IR : (Q + d + a + 2).size + cIR ≤ Btot)
    (hB4 : 4 ≤ Btot)
    (hB_top : (base + RecordTerminalPayload.width a +
        (d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length + 2 +
        (d + 1) * RecordTerminalBatch.cost a Q B).size ≤ Btot)
    (hbody : ∀ aGs aSz aR0 aI aR2 aJ : ℕ,
      PT body (env61 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz aR0 aI aR2 aJ)
        (Q61 d a Q base aT aN aF wF aA wA aGs aI aJ Tw Nw F A) outV Wb Btot) :
    let Widx := RecordTerminalRead.Idx.W d a
    let Lidx := (RecordTerminalIndex.gates d a Q).length
    PT (connPreP TIG TPC TSz TIR body)
      (connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA)
      (fun mm => HeapAt mm aT (encL Tw) ∧ HeapAt mm aN (encL Nw) ∧ TabHeap d F A aF wF aA wA mm)
      outV
      (10 + (cIG * (d + 1) * (a + 1) ^ 2 + 7 * (3 * Lidx) +
       (4 + cPC * (a + 1) ^ 2 +
        (cSz * (d + 1) + 7 * 1 + (2 + (12 +
         (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
          ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
           (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
            ((4 + 10 * min d.size Widx) + 7 * min d.size Widx + Wb + 10) + 10) + 10) + 10))) + 10)) + 10))
      Btot := by
  intro Widx Lidx
  set W := RecordTerminalPayload.width a
  set base₁ := base + W
  set pLen := (d + 3) * Widx
  set Lcode := (RecordTerminalPayload.code a Q B).length
  set Cap := base + W + (d + 3) * Widx + Lidx + 2 + (d + 1) * RecordTerminalBatch.cost a Q B
  set L0 := connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA
  set Q0 : Mem → Prop := fun mm => HeapAt mm aT (encL Tw) ∧ HeapAt mm aN (encL Nw) ∧ TabHeap d F A aF wF aA wA mm
  have hQ0 : HMono Q0 := hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_tabHeap _ _ _ _ _ _ _))
  have hIGlen : (encGtL (RecordTerminalIndex.gates d a Q)).length = 3 * Lidx := encGtL_len' _
  have hPClen : (encGtL (RecordTerminalPayload.code a Q B)).length = 3 * Lcode := encGtL_len' _
  set vs1 : List ℤ := [((5 * a : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ), (((5 * a + 3) * 200 : ℕ) : ℤ), (W : ℤ),
    ((a + 2 : ℕ) : ℤ), (((a + 2) * 40 : ℕ) : ℤ), (Widx : ℤ), (base₁ : ℤ), ((d + 3 : ℕ) : ℤ), (pLen : ℤ)]
  set E29 := L0 ++ vs1
  have hlen29 : E29.length = 29 := by simp [E29, L0, connArgs, vs1]
  have hcallIG := pt_call (L := E29) (Q := Q0) (hIG d a Q) [.var 0, .var 1, .var 2] rfl
    (by simp [E29, L0, connArgs, vs1, Atom.WS])
    (fun _ _ => by simp [E29, L0, connArgs, vs1, argVals, Atom.ev]) (fun _ _ => rfl)
  rw [hlen29] at hcallIG
  have hstep1 : ∀ aGs : ℕ,
      PT (.count (TPC.call 3 33 [.var 1, .var 2, .var 3]) (
          matP 33 (shiftP (TSz.call 2 33 [.var 0, .var 0]) 33 1) (.hget (.var 35) (connPre2 TIR body))))
        (E29 ++ [((encGtL (RecordTerminalIndex.gates d a Q)).length : ℤ),
          ((aGs + (encGtL (RecordTerminalIndex.gates d a Q)).length : ℕ) : ℤ), (aGs : ℤ)])
        (fun mm => Q0 mm ∧ HeapAt mm aGs (encGtL (RecordTerminalIndex.gates d a Q)))
        outV
        (4 + cPC * (a + 1) ^ 2 +
         (cSz * (d + 1) + 7 * 1 + (2 + (12 +
          (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
           ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
            (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
             ((4 + 10 * min d.size Widx) + 7 * min d.size Widx + Wb + 10) + 10) + 10) + 10))) + 10))
        Btot := fun aGs => by
    set E32 := E29 ++ [((encGtL (RecordTerminalIndex.gates d a Q)).length : ℤ),
      ((aGs + (encGtL (RecordTerminalIndex.gates d a Q)).length : ℕ) : ℤ), (aGs : ℤ)]
    have hlen32 : E32.length = 32 := by simp [E32, hlen29]
    set E33 := E32 ++ [((encGtL (RecordTerminalPayload.code a Q B)).length : ℤ)]
    have hlen33 : E33.length = 33 := by simp [E33, hlen32]
    set Q1 : Mem → Prop := fun mm => Q0 mm ∧ HeapAt mm aGs (encGtL (RecordTerminalIndex.gates d a Q))
    have hQ1 : HMono Q1 := hmono_and hQ0 (hmono_heapAt _ _)
    have hcallSz := pt_call (L := E33) (Q := Q1) (hSz d d Nat.lt_two_pow_self) [.var 0, .var 0] rfl
      (by simp [E33, E32, E29, L0, connArgs, vs1, Atom.WS])
      (fun _ _ => by simp [E33, E32, E29, L0, connArgs, vs1, argVals, Atom.ev]) (fun _ _ => rfl)
    rw [hlen33] at hcallSz
    have hstep2 : ∀ aSz : ℕ,
        PT (.hget (.var 35) (connPre2 TIR body))
          (E33 ++ [([(d.size : ℤ)].length : ℤ), ((aSz + [(d.size : ℤ)].length : ℕ) : ℤ), (aSz : ℤ)])
          (fun mm => Q1 mm ∧ HeapAt mm aSz [(d.size : ℤ)])
          outV
          (2 + (12 + (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
           ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
            (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
             ((4 + 10 * min d.size Widx) + 7 * min d.size Widx + Wb + 10) + 10) + 10) + 10)))
          Btot := fun aSz => by
      set E36 := E33 ++ [([(d.size : ℤ)].length : ℤ), ((aSz + [(d.size : ℤ)].length : ℕ) : ℤ), (aSz : ℤ)]
      have hpre2 := connPre2_pt hIR d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA aGs aSz Tw Nw F A
        hB_IR hB4 hB_top (hbody aGs aSz)
      have henv37 : E36 ++ [(d.size : ℤ)] =
          env37 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz := by
        simp only [env37, E36, E33, E32, E29, L0, vs1, hIGlen, hPClen, List.length_singleton, Nat.cast_one,
          W, Widx, base₁, pLen, Lidx, Lcode, List.append_assoc, List.cons_append, List.nil_append]
      rw [← henv37] at hpre2
      exact pt_hget (L := E36) (.var 35) (by simp [E36, E33, E32, E29, L0, connArgs, vs1, Atom.WS])
        (x := (d.size : ℤ))
        (fun mm hm => by
          have hc := hm.2.2 0 (by simp)
          simpa [E36, E33, E32, E29, L0, connArgs, vs1, Atom.ev] using hc)
        (fun mm hm => by
          have h1 := hm.2.1; simp only [List.length_singleton] at h1
          simp only [E36, E33, E32, E29, L0, connArgs, vs1, Atom.ev, List.append_assoc, List.cons_append,
            List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]; omega)
        (pt_weak hpre2 (fun mm hm => ⟨hm.1.1.1, hm.1.1.2.1, hm.1.1.2.2, hm.1.2⟩))
    have hmSz := pt_mat (L := E33) hQ1 hcallSz hstep2
    rw [hlen33] at hmSz
    have hmSz' : PT (matP 33 (shiftP (TSz.call 2 33 [.var 0, .var 0]) 33 1) (.hget (.var 35) (connPre2 TIR body)))
        E33 Q1 outV
        (cSz * (d + 1) + 7 * 1 + (2 + (12 +
         (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
          ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
           (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
            ((4 + 10 * min d.size Widx) + 7 * min d.size Widx + Wb + 10) + 10) + 10) + 10))) + 10)
        Btot := by
      refine pt_mono hmSz (by simp) ?_
      have hlm : argsLmax [.var 0, .var 0] = 0 := by decide
      rw [hlm]; exact max_le (max_le hB_Sz (by omega)) le_rfl
    have hcallPC : IsTwin (TPC.call 3 33 [.var 1, .var 2, .var 3]) (E32.length + 1)
        (fun ys mm => (∃ t : ℤ, ys = E32 ++ [t]) ∧ Q1 mm)
        (fun _ _ => encGtL (RecordTerminalPayload.code a Q B))
        (fun _ => cPC * (a + 1) ^ 2) (fun _ => Btot) := by
      rw [hlen32]
      have hc := TW5.call (k := 33) (hPC a Q B) [.var 1, .var 2, .var 3] rfl (by simp [Atom.WS])
        (fun ys mm => (∃ t : ℤ, ys = E32 ++ [t]) ∧ Q1 mm)
        (fun ys mm _ ⟨⟨t, ht⟩, _⟩ => by subst ht; simp [E32, E29, L0, connArgs, vs1, argVals, Atom.ev])
      refine TW5.weaken hc (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => ?_)
      have hlm : argsLmax [.var 1, .var 2, .var 3] = 0 := by decide
      rw [hlm]; exact max_le hB_PC (by omega)
    exact pt_mono (pt_count (L := E32) hQ1 hcallPC hmSz') le_rfl (max_le le_rfl le_rfl)
  have hmIG := pt_mat (L := E29) hQ0 hcallIG hstep1
  rw [hlen29] at hmIG
  have hmIG' : PT (matP 29 (shiftP (TIG.call 3 29 [.var 0, .var 1, .var 2]) 29 1) (
      .count (TPC.call 3 33 [.var 1, .var 2, .var 3]) (
      matP 33 (shiftP (TSz.call 2 33 [.var 0, .var 0]) 33 1) (.hget (.var 35) (connPre2 TIR body)))))
      E29 Q0 outV
      (cIG * (d + 1) * (a + 1) ^ 2 + 7 * (3 * Lidx) +
       (4 + cPC * (a + 1) ^ 2 +
        (cSz * (d + 1) + 7 * 1 + (2 + (12 +
         (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
          ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
           (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
            ((4 + 10 * min d.size Widx) + 7 * min d.size Widx + Wb + 10) + 10) + 10) + 10))) + 10)) + 10)
      Btot := by
    refine pt_mono hmIG (by rw [hIGlen]) ?_
    have hlm : argsLmax [.var 0, .var 1, .var 2] = 0 := by decide
    rw [hlm]; exact max_le (max_le hB_IG (by omega)) le_rfl
  have hch1 : ChainOK connChain1 vs1 L0 := by
    simp only [connChain1, vs1, L0, connArgs, ChainOK, Atom.WS, Atom.ev, Op.app, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil]
    refine ⟨trivial, by norm_num, by rfl,
      by norm_num, trivial, by rfl,
      by norm_num, trivial, by rfl,
      by norm_num, trivial, by dsimp [W, RecordTerminalPayload.width],
      by norm_num, trivial, by rfl,
      by norm_num, trivial, by rfl,
      by norm_num, trivial, by dsimp [Widx, RecordTerminalRead.Idx.W, RecordTerminalIndex.width],
      by norm_num, by norm_num, by dsimp [base₁],
      by norm_num, trivial, by rfl,
      by norm_num, by norm_num, by dsimp [pLen], trivial⟩
  have hvs1 : ∀ x ∈ vs1, ∀ Z, Btot ≤ Z → x.natAbs < 2 ^ Z := by
    intro x hx Z hZ
    simp only [vs1, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hWle : W ≤ Cap := by dsimp [Cap]; omega
    have hWpos : 1 ≤ Widx := idx_W_pos d a
    have hpLe : pLen ≤ Cap := by dsimp [Cap, pLen]; omega
    have hd3 : d + 3 ≤ pLen := Nat.le_mul_of_pos_right _ hWpos
    have hWidxLe : Widx ≤ pLen := Nat.le_mul_of_pos_left _ (by omega)
    have hval : ∀ y : ℕ, y ≤ Cap → ((y : ℕ) : ℤ).natAbs < 2 ^ Z := fun y hy =>
      natAbs_lt_of_size hy (le_trans hB_top hZ)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hval _ (by dsimp [W, RecordTerminalPayload.width] at hWle; omega)
    · exact hval _ (by dsimp [W, RecordTerminalPayload.width] at hWle; omega)
    · exact hval _ (by dsimp [W, RecordTerminalPayload.width] at hWle; omega)
    · exact hval _ hWle
    · exact hval _ (by dsimp [Widx, RecordTerminalRead.Idx.W, RecordTerminalIndex.width] at hWidxLe; omega)
    · exact hval _ (by dsimp [Widx, RecordTerminalRead.Idx.W, RecordTerminalIndex.width] at hWidxLe; omega)
    · exact hval _ (by omega)
    · exact hval _ (by dsimp [base₁, Cap]; omega)
    · exact hval _ (by omega)
    · exact hval _ hpLe
  exact pt_chain connChain1 vs1 L0 hch1 hvs1 hmIG'

/-! ## `connOut_twin_of` -/

set_option maxHeartbeats 1200000 in
theorem connOut_twin_of (hIG : RowIdxGates) (hIR : RowIdxRegs) (hPC : RowPayCode) (hMO : RowMuxOut) :
    ∃ (T : LProg) (c j : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ), K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA ∧
        HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => encL (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).out)
      (fun _ => connWork d a K₁ K₂ c j) (fun _ => (base + Q + B + connWork d a K₁ K₂ c j).size + c) := by
  obtain ⟨TIG, cIG, hIG⟩ := hIG
  obtain ⟨TIR, cIR, hIR⟩ := hIR
  obtain ⟨TPC, cPC, hPC⟩ := hPC
  obtain ⟨TMuxO, cMO, jMO, hMO⟩ := hMO
  obtain ⟨TSz, cSz, hSz⟩ := PlanTwin.Kit.size_twin
  set j := max jMO 3
  set c := 40 * cIG + 10 * cIR + 10 * cPC + 2 * cSz + 10 * (cMO * 2 ^ j) + 30000
  refine ⟨connPreP TIG TPC TSz TIR (connOutCont TMuxO), c, j,
    fun d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA Tw Nw F A hK => ?_⟩
  set W := RecordTerminalPayload.width a
  set Widx := RecordTerminalRead.Idx.W d a
  set base₁ := base + W
  set Lidx := (RecordTerminalIndex.gates d a Q).length
  set totIdx := (d + 3) * Widx + Lidx
  set n := base₁ + totIdx + 1
  set bLay := n + 1
  set Lcode := (RecordTerminalPayload.code a Q B).length
  set cost := RecordTerminalBatch.cost a Q B
  set top := bLay + (d + 1) * cost
  set I := RecordTerminalRead.Idx.idword d a Q base₁ 0
  set J := RecordTerminalRead.Idx.idword d a Q base₁ 2
  set S := a + K₁ + K₂ + d.size + 1
  set M := (d + 1) * S ^ j
  set Wtot := connWork d a K₁ K₂ c j
  set Btot := (base + Q + B + Wtot).size + c
  have hWdef : Wtot = c * M := by change c * (d + 1) * S ^ j = c * ((d + 1) * S ^ j); ring
  have hS1 : 1 ≤ S := by omega
  have hS3 : S ^ 3 ≤ S ^ j := Nat.pow_le_pow_right hS1 (by omega)
  have hS2 : S ^ 2 ≤ S ^ j := le_trans (Nat.pow_le_pow_right hS1 (by omega)) hS3
  have hS1j : S ≤ S ^ j := by simpa using Nat.pow_le_pow_right hS1 (show 1 ≤ j by omega)
  have h1Sj : 1 ≤ S ^ j := Nat.one_le_pow _ _ hS1
  have hDS : (d + 1) * S ≤ M := Nat.mul_le_mul_left (d + 1) hS1j
  have h1M : 1 ≤ M := le_trans (Nat.mul_pos (by omega) hS1) hDS
  have hdM : d + 1 ≤ M := Nat.le_mul_of_pos_right (d + 1) h1Sj
  have hSM : S ≤ M := le_trans (Nat.le_mul_of_pos_left S (by omega)) hDS
  have ha2 : (a + 1) ^ 2 ≤ S ^ j := le_trans (Nat.pow_le_pow_left (by omega) 2) hS2
  have ha3 : (a + 1) ^ 3 ≤ S ^ j := le_trans (Nat.pow_le_pow_left (by omega) 3) hS3
  have hLidx3 : 3 * Lidx ≤ cIG * (d + 1) * (a + 1) ^ 2 := by
    have := outLen' (hIG d a Q) (m := ⟨[], []⟩) rfl rfl
    rwa [encGtL_len'] at this
  have hLcode3 : 3 * Lcode ≤ cPC * (a + 1) ^ 2 := by
    have := outLen' (hPC a Q B) (m := ⟨[], []⟩) rfl rfl
    rwa [encGtL_len'] at this
  have hWle : W ≤ 1004 * S := by dsimp [W, RecordTerminalPayload.width]; omega
  have hWidxLe : Widx ≤ 82 * S := by dsimp [Widx, RecordTerminalRead.Idx.W, RecordTerminalIndex.width]; omega
  have hpLenLe : (d + 3) * Widx ≤ 246 * M := by
    have h1 := Nat.mul_le_mul (show d + 3 ≤ 3 * (d + 1) by omega) hWidxLe
    have h2 : 3 * (d + 1) * (82 * S) = 246 * ((d + 1) * S) := by ring
    exact le_trans (by linarith) (Nat.mul_le_mul_left 246 hDS)
  have hcostLe : cost ≤ (cPC + 3013) * (a + 1) ^ 2 := by
    have ha1 : a + 1 ≤ (a + 1) ^ 2 := by nlinarith
    have h1 : 1 ≤ (a + 1) ^ 2 := by nlinarith
    have h3 : W ≤ 1004 * (a + 1) := by dsimp [W, RecordTerminalPayload.width]; omega
    have hLc : Lcode ≤ cPC * (a + 1) ^ 2 := by omega
    have e : (cPC + 3013) * (a + 1) ^ 2 = cPC * (a + 1) ^ 2 + 3012 * (a + 1) ^ 2 + (a + 1) ^ 2 := by ring
    dsimp [cost, RecordTerminalBatch.cost]; omega
  have hIGw : cIG * (d + 1) * (a + 1) ^ 2 ≤ cIG * M := by
    calc cIG * (d + 1) * (a + 1) ^ 2 = cIG * ((d + 1) * (a + 1) ^ 2) := by ring
      _ ≤ cIG * M := Nat.mul_le_mul_left cIG (Nat.mul_le_mul_left (d + 1) ha2)
  have hPCw : cPC * (a + 1) ^ 2 ≤ cPC * M :=
    Nat.mul_le_mul_left cPC (le_trans ha2 (Nat.le_mul_of_pos_left _ (by omega)))
  have hIRw : cIR * (d + a + 1) * (a + 1) ^ 2 ≤ cIR * M := by
    have h1 : d + a + 1 ≤ (d + 1) * (a + 1) := by nlinarith
    have h2 : (d + a + 1) * (a + 1) ^ 2 ≤ (d + 1) * (a + 1) ^ 3 := by
      calc (d + a + 1) * (a + 1) ^ 2 ≤ ((d + 1) * (a + 1)) * (a + 1) ^ 2 := Nat.mul_le_mul_right _ h1
        _ = (d + 1) * (a + 1) ^ 3 := by ring
    calc cIR * (d + a + 1) * (a + 1) ^ 2 = cIR * ((d + a + 1) * (a + 1) ^ 2) := by ring
      _ ≤ cIR * M := Nat.mul_le_mul_left cIR (le_trans h2 (Nat.mul_le_mul_left (d + 1) ha3))
  have hSzw : cSz * (d + 1) ≤ cSz * M := Nat.mul_le_mul_left cSz hdM
  have hIl : I.length ≤ d.size := by rw [idx_idword_length]; exact Nat.min_le_left _ _
  have hJl : J.length ≤ d.size := by rw [idx_idword_length]; exact Nat.min_le_left _ _
  have hMuxW : muxWork a d K₁ K₂ I.length J.length cMO jMO ≤ (5 * (cMO * 2 ^ j)) * M := by
    have h1 : muxWork a d K₁ K₂ I.length J.length cMO jMO ≤ (cMO * 5 * 2 ^ jMO) * (d + 1) * S ^ jMO :=
      muxWork_le_connWork (d := d) (a := a) (K₁ := K₁) (K₂ := K₂) (cM := cMO) (jM := jMO) hIl hJl
    have h2 : 2 ^ jMO ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : S ^ jMO ≤ S ^ j := Nat.pow_le_pow_right hS1 (by omega)
    have h4 : cMO * 5 * 2 ^ jMO ≤ 5 * (cMO * 2 ^ j) := by
      calc cMO * 5 * 2 ^ jMO = 5 * (cMO * 2 ^ jMO) := by ring
        _ ≤ 5 * (cMO * 2 ^ j) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left cMO h2)
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul_right (d + 1) h4) h3
    have e : (5 * (cMO * 2 ^ j)) * (d + 1) * S ^ j = (5 * (cMO * 2 ^ j)) * M := by ring
    exact le_trans h1 (by rw [← e]; exact h5)
  have hMle : W + (d + 3) * Widx + Lidx + 2 + (d + 1) * cost ≤ (cIG + cPC + 5013) * M := by
    have h1 : (d + 1) * cost ≤ (cPC + 3013) * M := by
      have h1a := Nat.mul_le_mul_left (d + 1) (le_trans hcostLe (Nat.mul_le_mul_left _ ha2))
      have e : (d + 1) * ((cPC + 3013) * S ^ j) = (cPC + 3013) * M := by ring
      linarith
    have h2 : Lidx ≤ cIG * M := by omega
    have e : (cIG + cPC + 5013) * M = cIG * M + (cPC + 3013) * M + 2000 * M := by ring
    omega
  have hTopLe : top ≤ base + (cIG + cPC + 5013) * M := by dsimp [top, bLay, n, base₁, totIdx]; omega
  have hTopW : top ≤ base + Q + B + Wtot := by
    have : (cIG + cPC + 5013) * M ≤ Wtot := by rw [hWdef]; exact Nat.mul_le_mul_right M (by omega)
    omega
  have hMuxFit : (top + bLay + Q + B + muxWork a d K₁ K₂ I.length J.length cMO jMO).size + cMO ≤ Btot := by
    have hbLay : bLay ≤ top := by dsimp [top]; omega
    have hWbig : (2 * cIG + 2 * cPC + 10026 + 5 * (cMO * 2 ^ j)) * M ≤ 2 * Wtot := by
      rw [hWdef]
      calc (2 * cIG + 2 * cPC + 10026 + 5 * (cMO * 2 ^ j)) * M ≤ (2 * c) * M := Nat.mul_le_mul_right M (by omega)
        _ = 2 * (c * M) := by ring
    have e : (2 * cIG + 2 * cPC + 10026 + 5 * (cMO * 2 ^ j)) * M =
        2 * ((cIG + cPC + 5013) * M) + (5 * (cMO * 2 ^ j)) * M := by ring
    have h2X : top + bLay + Q + B + muxWork a d K₁ K₂ I.length J.length cMO jMO ≤ 2 * (base + Q + B + Wtot) := by omega
    have hs := le_trans (Nat.size_le_size h2X) (size_two_mul_le _)
    have hcMO : cMO + 1 ≤ c := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have h2 : cMO ≤ cMO * 2 ^ j := Nat.le_mul_of_pos_right cMO h1
      omega
    omega
  have hQda : Q + d + a + 2 ≤ base + Q + B + Wtot := by
    have : d + a + 2 ≤ 2 * M := by omega
    have : 2 * M ≤ Wtot := by rw [hWdef]; exact Nat.mul_le_mul_right M (by omega)
    omega
  have hQBa : Q + B + a + 2 ≤ base + Q + B + Wtot := by
    have : a + 2 ≤ 2 * M := by omega
    have : 2 * M ≤ Wtot := by rw [hWdef]; exact Nat.mul_le_mul_right M (by omega)
    omega
  have hCapW : base + W + (d + 3) * Widx + Lidx + 2 + (d + 1) * cost ≤ base + Q + B + Wtot := by
    dsimp [top, bLay, n, base₁, totIdx] at hTopW; omega
  have hpre := connPre_pt (body := connOutCont TMuxO) (Btot := Btot)
    hIG hPC hSz hIR d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA Tw Nw F A
    (by have := Nat.size_le_size hQda; omega)
    (by have := Nat.size_le_size hQBa; omega)
    (by omega)
    (by have := Nat.size_le_size hQda; omega)
    (by omega)
    (le_trans (Nat.size_le_size hCapW) (Nat.le_add_right _ _))
    (Wb := muxWork a d K₁ K₂ I.length J.length cMO jMO)
    (outV := encL (muxC a d Q B K₁ K₂ bLay z o top n q₂ I J).out)
    (fun aGs aSz aR0 aI aR2 aJ => by
      unfold connOutCont
      have hc := pt_call
        (L := env61 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz aR0 aI aR2 aJ)
        (Q := Q61 d a Q base aT aN aF wF aA wA aGs aI aJ Tw Nw F A)
        (hMO a d Q B K₁ K₂ bLay z o top n q₂ aI aJ I J hK)
        [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
         .var 40, .var 10, .var 54, .var 52, .var 60, .var 58] rfl
        (by simp [env61, env37, connArgs, Atom.WS])
        (fun mm hm => ⟨by
          simp only [env61, env37, connArgs, argVals, Atom.ev, muxArgs, List.cons_append,
            List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
            I, J, idx_idword_length, RecordTerminalBatch.cost, bLay, n, base₁, totIdx, Lidx, top, W, cost]
          rfl, hm.2.2.2.2.1, hm.2.2.2.2.2⟩)
        (fun _ _ => rfl)
      refine pt_mono hc le_rfl ?_
      have hlm : argsLmax [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
        .var 40, .var 10, .var 54, .var 52, .var 60, .var 58] = 0 := by decide
      rw [hlm]; exact max_le hMuxFit (by omega))
  refine of_pt hpre ?_ ?_ le_rfl
  · exact congrArg encL (connector_parts d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).2.symm
  · rw [hWdef]
    have hWidxM : Widx ≤ 82 * M := by omega
    have hminM : min d.size Widx ≤ 82 * M := le_trans (Nat.min_le_right _ _) hWidxM
    have hsplit : c * M = 40 * (cIG * M) + 10 * (cIR * M) + 10 * (cPC * M) + 2 * (cSz * M) +
        2 * ((5 * (cMO * 2 ^ j)) * M) + 30000 * M := by
      dsimp only [c]; ring
    change 10 + (cIG * (d + 1) * (a + 1) ^ 2 + 7 * (3 * Lidx) +
      (4 + cPC * (a + 1) ^ 2 +
        (cSz * (d + 1) + 7 * 1 + (2 + (12 +
          (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
            ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
              (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
                ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
                  muxWork a d K₁ K₂ I.length J.length cMO jMO + 10) + 10) + 10) + 10))) + 10)) + 10) ≤ c * M
    omega

/-! ## `connCodeTail_pt` and `connCode_pt`: depth 61 → 67 → 71 continuation for `conn_twin` -/

set_option maxHeartbeats 1200000 in
theorem connCodeTail_pt {TLink TLay TMux : LProg} {CLink cLay jLay cM jM Btot : ℕ}
    (hLink : ∀ (base m : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ), (∀ g ∈ gs, g.Reads m) →
      IsTwin TLink 5 (fun xs mm => xs = [(base : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt mm aP (encL pins) ∧ HeapAt mm aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link base pins gs))
        (fun _ => CLink * (pins.length + gs.length + 1)) (fun _ => (base + m).size + CLink))
    (hLay : ∀ (a d Q B z b b0 aF wF aA wA : ℕ) (F A : ℕ → List ℕ),
      IsTwin TLay 11 (fun xs m => xs = layArgs a d Q B z b b0 aF wF aA wA ∧ TabHeap d F A aF wF aA wA m)
        (fun _ _ => encGtL (RecordTerminalBatch.layer a Q B b (RecordTerminalPort.data d a z b0 F A) (d + 1)))
        (fun _ => cLay * (d + 1) * (a + 1) ^ jLay)
        (fun _ => (b + b0 + Q + B + cLay * (d + 1) * (a + 1) ^ jLay).size + cLay))
    (hMux : ∀ (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ),
      K₂ ≤ RecordTerminalPayload.width a →
      IsTwin TMux 16 (fun xs m => xs = muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ∧
          HeapAt m aI (encL I) ∧ HeapAt m aJ (encL J))
        (fun _ _ => encGtL (muxC a d Q B K₁ K₂ b z o top f g I J).code)
        (fun _ => muxWork a d K₁ K₂ I.length J.length cM jM)
        (fun _ => (top + b + Q + B + muxWork a d K₁ K₂ I.length J.length cM jM).size + cM))
    (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA aGs aSz aR0 aI aR2 aJ aPins aR1 : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ) (hK : K₂ ≤ RecordTerminalPayload.width a)
    (hB_Link : (base + RecordTerminalPayload.width a +
      ((d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length)).size + CLink ≤ Btot)
    (hB4 : 4 ≤ Btot)
    (hB_Lay : (base + RecordTerminalPayload.width a +
        ((d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length) + 2 +
        base + Q + B + cLay * (d + 1) * (a + 1) ^ jLay).size + cLay ≤ Btot)
    (hB_Mux : (base + RecordTerminalPayload.width a +
        ((d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length) + 2 +
        (d + 1) * RecordTerminalBatch.cost a Q B +
        (base + RecordTerminalPayload.width a +
          ((d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length) + 2) +
        Q + B + muxWork a d K₁ K₂
          (RecordTerminalRead.Idx.idword d a Q (base + RecordTerminalPayload.width a) 0).length
          (RecordTerminalRead.Idx.idword d a Q (base + RecordTerminalPayload.width a) 2).length cM jM).size + cM ≤ Btot) :
    let W := RecordTerminalPayload.width a
    let Widx := RecordTerminalRead.Idx.W d a
    let base₁ := base + W
    let pLen := (d + 3) * Widx
    let Lidx := (RecordTerminalIndex.gates d a Q).length
    let totIdx := pLen + Lidx
    let n := base₁ + totIdx + 1
    let bLay := n + 1
    let top := bLay + (d + 1) * RecordTerminalBatch.cost a Q B
    let I := RecordTerminalRead.Idx.idword d a Q base₁ 0
    let J := RecordTerminalRead.Idx.idword d a Q base₁ 2
    let en := RecordTerminalRead.Idx.enable d a Q base₁
    let pins := RecordTerminalRead.Idx.P d a (RecordTerminalPort.index d a Tw Nw F)
    let Gidx := RecordTerminalRead.Idx.G d a Q base₁ (RecordTerminalPort.index d a Tw Nw F)
    let lay := RecordTerminalBatch.layer a Q B bLay (RecordTerminalPort.data d a z base F A) (d + 1)
    let E64 := env61 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz aR0 aI aR2 aJ ++
      [((encL pins).length : ℤ), ((aPins + (encL pins).length : ℕ) : ℤ), (aPins : ℤ)]
    let E67 := E64 ++ [((encL (RecordTerminalIndex.regs d a Q 1)).length : ℤ),
      ((aR1 + (encL (RecordTerminalIndex.regs d a Q 1)).length : ℕ) : ℤ), (aR1 : ℤ)]
    PT (.hget (.var 66) (
        .bind .monus (.var 67) (.var 38) (
        .bind .sub (.var 67) (.var 68) (
        .bind .add (.var 26) (.var 69) (
        .seq (natGP.call 2 71 [.var 22, .var 2]) (
        .seq (TLink.call 5 71 [.var 26, .var 63, .var 28, .var 31, .var 37]) (
        .seq (TW5.outs [.lit 2, .var 9, .var 70]) (
        .seq (TLay.call 11 71 [.var 1, .var 0, .var 2, .var 3, .var 7, .var 41, .var 6, .var 15, .var 16, .var 17, .var 18])
             (TMux.call 16 71 [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
                .var 40, .var 10, .var 54, .var 52, .var 60, .var 58])))))))))
      E67
      (fun mm => (Q61 d a Q base aT aN aF wF aA wA aGs aI aJ Tw Nw F A mm ∧ HeapAt mm aPins (encL pins)) ∧
        HeapAt mm aR1 (encL (RecordTerminalIndex.regs d a Q 1)))
      (encGtL (SLC.natG W Q) ++ (encGtL Gidx ++ ([2, (q₁ : ℤ), (en : ℤ)] ++
        (encGtL lay ++ encGtL (muxC a d Q B K₁ K₂ bLay z o top n q₂ I J).code))))
      (2 + (1 + (1 + (1 +
        ((4 + 16 * W) +
         (CLink * (pLen + Lidx + 1) +
          (6 + (cLay * (d + 1) * (a + 1) ^ jLay +
                muxWork a d K₁ K₂ I.length J.length cM jM)))))))) Btot := by
  intro W Widx base₁ pLen Lidx totIdx n bLay top I J en pins Gidx lay E64 E67
  set u0 := (RecordTerminalIndex.regs d a Q 1).getD 0 0
  set E68 := E67 ++ [(u0 : ℤ)]
  set E69 := E68 ++ [((u0 - totIdx : ℕ) : ℤ)]
  set E70 := E69 ++ [((min u0 totIdx : ℕ) : ℤ)]
  set E71 := E70 ++ [(en : ℤ)]
  have hlen61 : (env61 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz aR0 aI aR2 aJ).length = 61 := by
    simp [env61, env37, connArgs]
  have hlen71 : E71.length = 71 := by simp [E71, E70, E69, E68, E67, E64, hlen61]
  have hR1len : (encL (RecordTerminalIndex.regs d a Q 1)).length = Widx := by
    simp [encL, idx_regs_length, Widx]
  have hR1pos : 0 < (RecordTerminalIndex.regs d a Q 1).length := by
    rw [idx_regs_length]; exact idx_W_pos d a
  set Q63 : Mem → Prop := fun mm =>
    (Q61 d a Q base aT aN aF wF aA wA aGs aI aJ Tw Nw F A mm ∧ HeapAt mm aPins (encL pins)) ∧
    HeapAt mm aR1 (encL (RecordTerminalIndex.regs d a Q 1))
  have hQ63 : HMono Q63 := hmono_and (hmono_and (hmono_Q61 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (hmono_heapAt _ _))
    (hmono_heapAt _ _)
  have h1 := pt_callP (L := E71) (natGP_pt hQ63.stableM W Q) [.var 22, .var 2] rfl
    (by simp [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (by simp [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, argVals, Atom.ev, W])
    (fun _ hm => hm)
  have h2 := pt_call (L := E71) (Q := Q63)
    (hLink base₁ totIdx pins (RecordTerminalIndex.gates d a Q) aPins aGs (idx_gates_reads d a Q))
    [.var 26, .var 63, .var 28, .var 31, .var 37] rfl
    (by simp [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (fun mm hm => ⟨by
      simp only [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, argVals, Atom.ev,
        List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        List.map_cons, List.map_nil, pins, RecordTerminalRead.Idx.P, RecordTerminalBatch.flat,
        List.length_ofFn, RecordTerminalIndex.source, base₁, W], hm.1.2, hm.1.1.2.2.2.1⟩)
    (fun _ _ => rfl)
  have h3 := pt_outs (L := E71) (Q := Q63) [.lit 2, .var 9, .var 70]
    (by simp [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
  have h4 := pt_call (L := E71) (Q := Q63) (hLay a d Q B z bLay base aF wF aA wA F A)
    [.var 1, .var 0, .var 2, .var 3, .var 7, .var 41, .var 6, .var 15, .var 16, .var 17, .var 18] rfl
    (by simp [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (fun mm hm => ⟨by
      simp only [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, argVals, Atom.ev, layArgs,
        List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        List.map_cons, List.map_nil, bLay, n, base₁, totIdx, pLen, Lidx, W, Widx], hm.1.1.2.2.1⟩)
    (fun _ _ => rfl)
  have h5 := pt_call (L := E71) (Q := Q63) (hMux a d Q B K₁ K₂ bLay z o top n q₂ aI aJ I J hK)
    [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
     .var 40, .var 10, .var 54, .var 52, .var 60, .var 58] rfl
    (by simp [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (fun mm hm => ⟨by
      simp only [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, argVals, Atom.ev, muxArgs,
        List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        List.map_cons, List.map_nil, I, J, idx_idword_length, RecordTerminalBatch.cost, bLay, n, base₁,
        totIdx, Lidx, top, W]
      rfl, hm.1.1.2.2.2.2.1, hm.1.1.2.2.2.2.2⟩)
    (fun _ _ => rfl)
  rw [hlen71] at h1 h2 h4 h5
  have hseq : PT (.seq (natGP.call 2 71 [.var 22, .var 2]) (
      .seq (TLink.call 5 71 [.var 26, .var 63, .var 28, .var 31, .var 37]) (
      .seq (TW5.outs [.lit 2, .var 9, .var 70]) (
      .seq (TLay.call 11 71 [.var 1, .var 0, .var 2, .var 3, .var 7, .var 41, .var 6, .var 15, .var 16, .var 17, .var 18])
           (TMux.call 16 71 [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
              .var 40, .var 10, .var 54, .var 52, .var 60, .var 58])))))
      E71 Q63
      (encGtL (SLC.natG W Q) ++ (encGtL Gidx ++ ([2, (q₁ : ℤ), (en : ℤ)] ++
        (encGtL lay ++ encGtL (muxC a d Q B K₁ K₂ bLay z o top n q₂ I J).code))))
      ((4 + 16 * W) + (CLink * (pLen + Lidx + 1) +
        (6 + (cLay * (d + 1) * (a + 1) ^ jLay + muxWork a d K₁ K₂ I.length J.length cM jM)))) Btot := by
    have hs0 := pt_seq hQ63.stableM h1 (pt_seq hQ63.stableM h2
      (pt_seq hQ63.stableM h3 (pt_seq hQ63.stableM h4 h5)))
    refine pt_mono (pt_eq hs0 ?_) ?_ ?_
    · simp [E71, E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.ev,
        Gidx, RecordTerminalRead.Idx.G, pins, lay]
    · simp only [pins, RecordTerminalRead.Idx.P, RecordTerminalBatch.flat, List.length_ofFn,
        RecordTerminalIndex.source, pLen, Widx, Lidx, List.length_cons, List.length_nil]; omega
    · have hlm1 : argsLmax [.var 22, .var 2] = 0 := by decide
      have hlm2 : argsLmax [.var 26, .var 63, .var 28, .var 31, .var 37] = 0 := by decide
      have hlm3 : argsLmax [.lit 2, .var 9, .var 70] ≤ 4 := by decide
      have hlm4 : argsLmax [.var 1, .var 0, .var 2, .var 3, .var 7, .var 41, .var 6, .var 15, .var 16, .var 17, .var 18] = 0 := by decide
      have hlm5 : argsLmax [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
        .var 40, .var 10, .var 54, .var 52, .var 60, .var 58] = 0 := by decide
      rw [hlm1, hlm2, hlm4, hlm5]
      exact max_le (max_le (by omega) (by omega)) (max_le (max_le hB_Link (by omega))
        (max_le (by omega) (max_le (max_le hB_Lay (by omega)) (max_le hB_Mux (by omega)))))
  have hbt : (base₁ + totIdx).size ≤ Btot := by dsimp [base₁, totIdx, pLen, W, Widx, Lidx]; omega
  have hadd := pt_bind (L := E70) .add (.var 26) (.var 69)
    (by simp [E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (by simp [E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (x := (en : ℤ)) (by
      simp only [E70, E69, E68, E67, E64, env61, env37, connArgs, Atom.ev, Op.app,
        List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        en, idx_enable_eq, u0, RecordTerminalIndex.source, base₁, totIdx, pLen, W, Widx, Lidx]
      push_cast; rfl) hseq
    (fun Z _ hB _ _ _ _ => by
      have hen : en ≤ base₁ + totIdx := by
        rw [show en = base₁ + min u0 totIdx from idx_enable_eq d a Q base₁]
        exact Nat.add_le_add_left (Nat.min_le_right _ _) _
      exact natAbs_lt_of_size hen (le_trans hbt hB))
  have hsub := pt_bind (L := E69) .sub (.var 67) (.var 68)
    (by simp [E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (by simp [E69, E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (x := ((min u0 totIdx : ℕ) : ℤ))
    (by simp [E69, E68, E67, E64, env61, env37, connArgs, Atom.ev, Op.app]; omega) hadd
    (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (le_trans (Nat.min_le_right _ _) (Nat.le_add_left totIdx base₁))
      (le_trans hbt hB))
  have hmon := pt_bind (L := E68) .monus (.var 67) (.var 38)
    (by simp [E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (by simp [E68, E67, E64, env61, env37, connArgs, Atom.WS])
    (x := ((u0 - totIdx : ℕ) : ℤ))
    (by
      simp only [E68, E67, E64, env61, env37, connArgs, Atom.ev, Op.app, List.append_assoc,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      dsimp only [totIdx, pLen, Widx, Lidx]
      omega) hsub
    (fun Z _ _ hEnv _ _ _ => by
      have hu : (u0 : ℤ).natAbs < 2 ^ Z := hEnv _ (by simp [E68])
      simp only [Int.natAbs_natCast] at hu ⊢; omega)
  exact pt_hget (L := E67) (.var 66)
    (by simp [E67, E64, env61, env37, connArgs, Atom.WS]) (x := (u0 : ℤ))
    (fun mm hm => by
      have hc := hm.2.2 0 (by simp [encL, hR1pos])
      simp only [E67, E64, env61, env37, connArgs, Atom.ev, List.append_assoc, List.cons_append,
        List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      have h0 : aR1 + 0 = aR1 := Nat.add_zero aR1
      rw [← h0, hc]
      simp only [u0, encL, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (RecordTerminalIndex.regs d a Q 1)[0]? <;> simp)
    (fun mm hm => by
      have h1 := hm.2.1; rw [hR1len] at h1
      have hpos : 0 < Widx := idx_W_pos d a
      simp only [E67, E64, env61, env37, connArgs, Atom.ev, List.append_assoc, List.cons_append,
        List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]; omega)
    hmon

set_option maxHeartbeats 1200000 in
theorem connCode_pt {TRsz TIR TLink TLay TMux : LProg} {cRsz cIR CLink cLay jLay cM jM Btot : ℕ}
    (hRsz : ∀ (ws : List ℕ) (V a : ℕ),
      IsTwin TRsz 3 (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
        (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => cRsz * (V + 1)) (fun _ => cRsz))
    (hIR : ∀ d a Q i : ℕ, i < 3 → IsTwin TIR 4 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (i : ℤ)])
      (fun _ _ => encL (RecordTerminalIndex.regs d a Q i))
      (fun _ => cIR * (d + a + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + cIR))
    (hLink : ∀ (base m : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ), (∀ g ∈ gs, g.Reads m) →
      IsTwin TLink 5 (fun xs mm => xs = [(base : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt mm aP (encL pins) ∧ HeapAt mm aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link base pins gs))
        (fun _ => CLink * (pins.length + gs.length + 1)) (fun _ => (base + m).size + CLink))
    (hLay : ∀ (a d Q B z b b0 aF wF aA wA : ℕ) (F A : ℕ → List ℕ),
      IsTwin TLay 11 (fun xs m => xs = layArgs a d Q B z b b0 aF wF aA wA ∧ TabHeap d F A aF wF aA wA m)
        (fun _ _ => encGtL (RecordTerminalBatch.layer a Q B b (RecordTerminalPort.data d a z b0 F A) (d + 1)))
        (fun _ => cLay * (d + 1) * (a + 1) ^ jLay)
        (fun _ => (b + b0 + Q + B + cLay * (d + 1) * (a + 1) ^ jLay).size + cLay))
    (hMux : ∀ (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ),
      K₂ ≤ RecordTerminalPayload.width a →
      IsTwin TMux 16 (fun xs m => xs = muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ∧
          HeapAt m aI (encL I) ∧ HeapAt m aJ (encL J))
        (fun _ _ => encGtL (muxC a d Q B K₁ K₂ b z o top f g I J).code)
        (fun _ => muxWork a d K₁ K₂ I.length J.length cM jM)
        (fun _ => (top + b + Q + B + muxWork a d K₁ K₂ I.length J.length cM jM).size + cM))
    (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA aGs aSz aR0 aI aR2 aJ : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ) (hK : K₂ ≤ RecordTerminalPayload.width a)
    (hB_Rsz : (d + 1).size + cRsz + 2 ≤ Btot)
    (hB_IR : (Q + d + a + 2).size + cIR ≤ Btot)
    (hB_Link : (base + RecordTerminalPayload.width a +
      ((d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length)).size + CLink ≤ Btot)
    (hB4 : 4 ≤ Btot)
    (hB_Lay : (base + RecordTerminalPayload.width a +
        ((d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length) + 2 +
        base + Q + B + cLay * (d + 1) * (a + 1) ^ jLay).size + cLay ≤ Btot)
    (hB_Mux : (base + RecordTerminalPayload.width a +
        ((d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length) + 2 +
        (d + 1) * RecordTerminalBatch.cost a Q B +
        (base + RecordTerminalPayload.width a +
          ((d + 3) * RecordTerminalRead.Idx.W d a + (RecordTerminalIndex.gates d a Q).length) + 2) +
        Q + B + muxWork a d K₁ K₂
          (RecordTerminalRead.Idx.idword d a Q (base + RecordTerminalPayload.width a) 0).length
          (RecordTerminalRead.Idx.idword d a Q (base + RecordTerminalPayload.width a) 2).length cM jM).size + cM ≤ Btot) :
    let W := RecordTerminalPayload.width a
    let Widx := RecordTerminalRead.Idx.W d a
    let base₁ := base + W
    let pLen := (d + 3) * Widx
    let Lidx := (RecordTerminalIndex.gates d a Q).length
    let totIdx := pLen + Lidx
    let n := base₁ + totIdx + 1
    let bLay := n + 1
    let top := bLay + (d + 1) * RecordTerminalBatch.cost a Q B
    let I := RecordTerminalRead.Idx.idword d a Q base₁ 0
    let J := RecordTerminalRead.Idx.idword d a Q base₁ 2
    let en := RecordTerminalRead.Idx.enable d a Q base₁
    let Gidx := RecordTerminalRead.Idx.G d a Q base₁ (RecordTerminalPort.index d a Tw Nw F)
    let lay := RecordTerminalBatch.layer a Q B bLay (RecordTerminalPort.data d a z base F A) (d + 1)
    PT (connCodeCont TRsz TIR TLink TLay TMux)
      (env61 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz aR0 aI aR2 aJ)
      (Q61 d a Q base aT aN aF wF aA wA aGs aI aJ Tw Nw F A)
      (encGtL (SLC.natG W Q) ++ (encGtL Gidx ++ ([2, (q₁ : ℤ), (en : ℤ)] ++
        (encGtL lay ++ encGtL (muxC a d Q B K₁ K₂ bLay z o top n q₂ I J).code))))
      ((7 + 18 * Widx + (d + 1) * (cRsz * (Widx + 1) + 4)) + 7 * pLen +
       (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
        (2 + (1 + (1 + (1 +
          ((4 + 16 * W) +
           (CLink * (pLen + Lidx + 1) +
            (6 + (cLay * (d + 1) * (a + 1) ^ jLay +
                  muxWork a d K₁ K₂ I.length J.length cM jM)))))))) + 10) + 10)
      Btot := by
  intro W Widx base₁ pLen Lidx totIdx n bLay top I J en Gidx lay
  set pins := RecordTerminalRead.Idx.P d a (RecordTerminalPort.index d a Tw Nw F)
  set E61 := env61 d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA aGs aSz aR0 aI aR2 aJ
  have hlen61 : E61.length = 61 := by simp [E61, env61, env37, connArgs]
  set Q61' := Q61 d a Q base aT aN aF wF aA wA aGs aI aJ Tw Nw F A
  have hQ61 : HMono Q61' := hmono_Q61 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hpinsLen : (encL pins).length = pLen := by
    simp [pins, encL, RecordTerminalRead.Idx.P, RecordTerminalBatch.flat, RecordTerminalIndex.source, pLen, Widx]
  have hR1len : (encL (RecordTerminalIndex.regs d a Q 1)).length = Widx := by
    simp [encL, idx_regs_length, Widx]
  have hcallP := pt_callP (L := E61)
    (idxPinsP_pt hRsz hQ61.stableM d a aT aN aF wF aA wA Tw Nw F A
      (fun mm hm => hm.1) (fun mm hm => hm.2.1) (fun mm hm => hm.2.2.1))
    [.var 0, .var 25, .var 11, .var 12, .var 13, .var 14, .var 15, .var 16] rfl
    (by simp [E61, env61, env37, connArgs, Atom.WS])
    (by simp [E61, env61, env37, connArgs, argVals, Atom.ev]) (fun _ hm => hm)
  rw [hlen61] at hcallP
  have hstep1 : ∀ aPins : ℕ,
      PT (matP 64 (shiftP (TIR.call 4 64 [.var 0, .var 1, .var 2, .lit 1]) 64 1) (
          .hget (.var 66) (
          .bind .monus (.var 67) (.var 38) (
          .bind .sub (.var 67) (.var 68) (
          .bind .add (.var 26) (.var 69) (
          .seq (natGP.call 2 71 [.var 22, .var 2]) (
          .seq (TLink.call 5 71 [.var 26, .var 63, .var 28, .var 31, .var 37]) (
          .seq (TW5.outs [.lit 2, .var 9, .var 70]) (
          .seq (TLay.call 11 71 [.var 1, .var 0, .var 2, .var 3, .var 7, .var 41, .var 6, .var 15, .var 16, .var 17, .var 18])
               (TMux.call 16 71 [.var 1, .var 0, .var 2, .var 3, .var 4, .var 5, .var 41, .var 7, .var 8, .var 48,
                  .var 40, .var 10, .var 54, .var 52, .var 60, .var 58]))))))))))
        (E61 ++ [((encL pins).length : ℤ), ((aPins + (encL pins).length : ℕ) : ℤ), (aPins : ℤ)])
        (fun mm => Q61' mm ∧ HeapAt mm aPins (encL pins))
        (encGtL (SLC.natG W Q) ++ (encGtL Gidx ++ ([2, (q₁ : ℤ), (en : ℤ)] ++
          (encGtL lay ++ encGtL (muxC a d Q B K₁ K₂ bLay z o top n q₂ I J).code))))
        (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
         (2 + (1 + (1 + (1 +
           ((4 + 16 * W) +
            (CLink * (pLen + Lidx + 1) +
             (6 + (cLay * (d + 1) * (a + 1) ^ jLay +
                   muxWork a d K₁ K₂ I.length J.length cM jM)))))))) + 10) Btot := fun aPins => by
    set E64 := E61 ++ [((encL pins).length : ℤ), ((aPins + (encL pins).length : ℕ) : ℤ), (aPins : ℤ)]
    have hlen64 : E64.length = 64 := by simp [E64, hlen61]
    set Q62 : Mem → Prop := fun mm => Q61' mm ∧ HeapAt mm aPins (encL pins)
    have hQ62 : HMono Q62 := hmono_and hQ61 (hmono_heapAt _ _)
    have hcallR1 := pt_call (L := E64) (Q := Q62) (hIR d a Q 1 (by decide)) [.var 0, .var 1, .var 2, .lit 1] rfl
      (by simp [E64, E61, env61, env37, connArgs, Atom.WS])
      (fun _ _ => by simp [E64, E61, env61, env37, connArgs, argVals, Atom.ev]) (fun _ _ => rfl)
    rw [hlen64] at hcallR1
    have hstep2 := fun aR1 => connCodeTail_pt (Btot := Btot) hLink hLay hMux
      d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA aGs aSz aR0 aI aR2 aJ aPins aR1 Tw Nw F A
      hK hB_Link hB4 hB_Lay hB_Mux
    have hmR1 := pt_mat (L := E64) hQ62 hcallR1 hstep2
    rw [hlen64] at hmR1
    refine pt_mono hmR1 (by rw [hR1len]) ?_
    have hlm : argsLmax [.var 0, .var 1, .var 2, .lit 1] ≤ 4 := by decide
    exact max_le (max_le hB_IR (by omega)) le_rfl
  have hmP := pt_mat (L := E61) hQ61 hcallP hstep1
  rw [hlen61] at hmP
  refine pt_mono hmP (by rw [hpinsLen]) ?_
  have hlm : argsLmax [.var 0, .var 25, .var 11, .var 12, .var 13, .var 14, .var 15, .var 16] = 0 := by decide
  rw [hlm]; exact max_le (max_le hB_Rsz (by omega)) le_rfl

/-! ## `conn_twin_of` -/

set_option maxHeartbeats 1200000 in
theorem conn_twin_of (hIG : RowIdxGates) (hIR : RowIdxRegs) (hPC : RowPayCode)
    (hLay : RowLayer) (hMux : RowMux) :
    ∃ (T : LProg) (c j : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ), K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA ∧
        HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => encGtL (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).code)
      (fun _ => connWork d a K₁ K₂ c j) (fun _ => (base + Q + B + connWork d a K₁ K₂ c j).size + c) := by
  obtain ⟨TIG, cIG, hIG⟩ := hIG
  obtain ⟨TIR, cIR, hIR⟩ := hIR
  obtain ⟨TPC, cPC, hPC⟩ := hPC
  obtain ⟨TLay, cLay, jLay, hLay⟩ := hLay
  obtain ⟨TMux, cM, jM, hMux⟩ := hMux
  obtain ⟨TSz, cSz, hSz⟩ := PlanTwin.Kit.size_twin
  obtain ⟨TRsz, cRsz, hRsz⟩ := PlanTwin.Kit.resize_twin
  obtain ⟨TLink, CLink, hLink⟩ := GateTwin.link_twin
  set j := max (max jLay jM) 3
  set c := 40 * cIG + 10 * cIR + 10 * cPC + 2 * cSz + 200 * cRsz + 20 * (CLink * (cIG + 300)) +
    4 * cLay + 10 * (cM * 2 ^ j) + 60000
  refine ⟨connPreP TIG TPC TSz TIR (connCodeCont TRsz TIR TLink TLay TMux), c, j,
    fun d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA Tw Nw F A hK => ?_⟩
  set W := RecordTerminalPayload.width a
  set Widx := RecordTerminalRead.Idx.W d a
  set base₁ := base + W
  set pLen := (d + 3) * Widx
  set Lidx := (RecordTerminalIndex.gates d a Q).length
  set totIdx := pLen + Lidx
  set n := base₁ + totIdx + 1
  set bLay := n + 1
  set Lcode := (RecordTerminalPayload.code a Q B).length
  set cost := RecordTerminalBatch.cost a Q B
  set top := bLay + (d + 1) * cost
  set I := RecordTerminalRead.Idx.idword d a Q base₁ 0
  set J := RecordTerminalRead.Idx.idword d a Q base₁ 2
  set en := RecordTerminalRead.Idx.enable d a Q base₁
  set Gidx := RecordTerminalRead.Idx.G d a Q base₁ (RecordTerminalPort.index d a Tw Nw F)
  set lay := RecordTerminalBatch.layer a Q B bLay (RecordTerminalPort.data d a z base F A) (d + 1)
  set S := a + K₁ + K₂ + d.size + 1
  set M := (d + 1) * S ^ j
  set Wtot := connWork d a K₁ K₂ c j
  set Btot := (base + Q + B + Wtot).size + c
  have hWdef : Wtot = c * M := by change c * (d + 1) * S ^ j = c * ((d + 1) * S ^ j); ring
  have hS1 : 1 ≤ S := by omega
  have hS3 : S ^ 3 ≤ S ^ j := Nat.pow_le_pow_right hS1 (by omega)
  have hS2 : S ^ 2 ≤ S ^ j := le_trans (Nat.pow_le_pow_right hS1 (by omega)) hS3
  have hS1j : S ≤ S ^ j := by simpa using Nat.pow_le_pow_right hS1 (show 1 ≤ j by omega)
  have h1Sj : 1 ≤ S ^ j := Nat.one_le_pow _ _ hS1
  have hDS : (d + 1) * S ≤ M := Nat.mul_le_mul_left (d + 1) hS1j
  have h1M : 1 ≤ M := le_trans (Nat.mul_pos (by omega) hS1) hDS
  have hdM : d + 1 ≤ M := Nat.le_mul_of_pos_right (d + 1) h1Sj
  have hSM : S ≤ M := le_trans (Nat.le_mul_of_pos_left S (by omega)) hDS
  have ha2 : (a + 1) ^ 2 ≤ S ^ j := le_trans (Nat.pow_le_pow_left (by omega) 2) hS2
  have ha3 : (a + 1) ^ 3 ≤ S ^ j := le_trans (Nat.pow_le_pow_left (by omega) 3) hS3
  have haLay : (a + 1) ^ jLay ≤ S ^ j :=
    le_trans (Nat.pow_le_pow_left (by omega) jLay) (Nat.pow_le_pow_right hS1 (by omega))
  have hLidx3 : 3 * Lidx ≤ cIG * (d + 1) * (a + 1) ^ 2 := by
    have := outLen' (hIG d a Q) (m := ⟨[], []⟩) rfl rfl
    rwa [encGtL_len'] at this
  have hLcode3 : 3 * Lcode ≤ cPC * (a + 1) ^ 2 := by
    have := outLen' (hPC a Q B) (m := ⟨[], []⟩) rfl rfl
    rwa [encGtL_len'] at this
  have hWle : W ≤ 1004 * S := by dsimp [W, RecordTerminalPayload.width]; omega
  have hWidxLe : Widx ≤ 82 * S := by dsimp [Widx, RecordTerminalRead.Idx.W, RecordTerminalIndex.width]; omega
  have hpLenLe : pLen ≤ 246 * M := by
    have h1 := Nat.mul_le_mul (show d + 3 ≤ 3 * (d + 1) by omega) hWidxLe
    have h2 : 3 * (d + 1) * (82 * S) = 246 * ((d + 1) * S) := by ring
    dsimp [pLen]; exact le_trans (by linarith) (Nat.mul_le_mul_left 246 hDS)
  have hcostLe : cost ≤ (cPC + 3013) * (a + 1) ^ 2 := by
    have ha1 : a + 1 ≤ (a + 1) ^ 2 := by nlinarith
    have h1 : 1 ≤ (a + 1) ^ 2 := by nlinarith
    have h3 : W ≤ 1004 * (a + 1) := by dsimp [W, RecordTerminalPayload.width]; omega
    have hLc : Lcode ≤ cPC * (a + 1) ^ 2 := by omega
    have e : (cPC + 3013) * (a + 1) ^ 2 = cPC * (a + 1) ^ 2 + 3012 * (a + 1) ^ 2 + (a + 1) ^ 2 := by ring
    dsimp [cost, RecordTerminalBatch.cost]; omega
  have hIGw : cIG * (d + 1) * (a + 1) ^ 2 ≤ cIG * M := by
    calc cIG * (d + 1) * (a + 1) ^ 2 = cIG * ((d + 1) * (a + 1) ^ 2) := by ring
      _ ≤ cIG * M := Nat.mul_le_mul_left cIG (Nat.mul_le_mul_left (d + 1) ha2)
  have hPCw : cPC * (a + 1) ^ 2 ≤ cPC * M :=
    Nat.mul_le_mul_left cPC (le_trans ha2 (Nat.le_mul_of_pos_left _ (by omega)))
  have hIRw : cIR * (d + a + 1) * (a + 1) ^ 2 ≤ cIR * M := by
    have h1 : d + a + 1 ≤ (d + 1) * (a + 1) := by nlinarith
    have h2 : (d + a + 1) * (a + 1) ^ 2 ≤ (d + 1) * (a + 1) ^ 3 := by
      calc (d + a + 1) * (a + 1) ^ 2 ≤ ((d + 1) * (a + 1)) * (a + 1) ^ 2 := Nat.mul_le_mul_right _ h1
        _ = (d + 1) * (a + 1) ^ 3 := by ring
    calc cIR * (d + a + 1) * (a + 1) ^ 2 = cIR * ((d + a + 1) * (a + 1) ^ 2) := by ring
      _ ≤ cIR * M := Nat.mul_le_mul_left cIR (le_trans h2 (Nat.mul_le_mul_left (d + 1) ha3))
  have hSzw : cSz * (d + 1) ≤ cSz * M := Nat.mul_le_mul_left cSz hdM
  have hLayW : cLay * (d + 1) * (a + 1) ^ jLay ≤ cLay * M := by
    calc cLay * (d + 1) * (a + 1) ^ jLay = cLay * ((d + 1) * (a + 1) ^ jLay) := by ring
      _ ≤ cLay * M := Nat.mul_le_mul_left cLay (Nat.mul_le_mul_left (d + 1) haLay)
  have hIl : I.length ≤ d.size := by rw [idx_idword_length]; exact Nat.min_le_left _ _
  have hJl : J.length ≤ d.size := by rw [idx_idword_length]; exact Nat.min_le_left _ _
  have hMuxW : muxWork a d K₁ K₂ I.length J.length cM jM ≤ (5 * (cM * 2 ^ j)) * M := by
    have h1 : muxWork a d K₁ K₂ I.length J.length cM jM ≤ (cM * 5 * 2 ^ jM) * (d + 1) * S ^ jM :=
      muxWork_le_connWork (d := d) (a := a) (K₁ := K₁) (K₂ := K₂) (cM := cM) (jM := jM) hIl hJl
    have h2 : 2 ^ jM ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : S ^ jM ≤ S ^ j := Nat.pow_le_pow_right hS1 (by omega)
    have h4 : cM * 5 * 2 ^ jM ≤ 5 * (cM * 2 ^ j) := by
      calc cM * 5 * 2 ^ jM = 5 * (cM * 2 ^ jM) := by ring
        _ ≤ 5 * (cM * 2 ^ j) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left cM h2)
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul_right (d + 1) h4) h3
    have e : (5 * (cM * 2 ^ j)) * (d + 1) * S ^ j = (5 * (cM * 2 ^ j)) * M := by ring
    exact le_trans h1 (by rw [← e]; exact h5)
  have hRszw : (d + 1) * (cRsz * (Widx + 1) + 4) ≤ (83 * cRsz + 4) * M := by
    have h1 : Widx + 1 ≤ 83 * S := by omega
    have h2 : cRsz * (Widx + 1) ≤ 83 * cRsz * S := by
      calc cRsz * (Widx + 1) ≤ cRsz * (83 * S) := Nat.mul_le_mul_left cRsz h1
        _ = 83 * cRsz * S := by ring
    have h3 : cRsz * (Widx + 1) + 4 ≤ (83 * cRsz + 4) * S := by
      have e : (83 * cRsz + 4) * S = 83 * cRsz * S + 4 * S := by ring
      omega
    calc (d + 1) * (cRsz * (Widx + 1) + 4) ≤ (d + 1) * ((83 * cRsz + 4) * S) := Nat.mul_le_mul_left _ h3
      _ = (83 * cRsz + 4) * ((d + 1) * S) := by ring
      _ ≤ (83 * cRsz + 4) * M := Nat.mul_le_mul_left _ hDS
  have hLinkw : CLink * (pLen + Lidx + 1) ≤ CLink * (cIG + 247) * M := by
    have h1 : pLen + Lidx + 1 ≤ (cIG + 247) * M := by
      have hL : Lidx ≤ cIG * M := by omega
      have e : (cIG + 247) * M = cIG * M + 247 * M := by ring
      omega
    calc CLink * (pLen + Lidx + 1) ≤ CLink * ((cIG + 247) * M) := Nat.mul_le_mul_left CLink h1
      _ = CLink * (cIG + 247) * M := by ring
  have hMle : W + pLen + Lidx + 2 + (d + 1) * cost ≤ (cIG + cPC + 5013) * M := by
    have h1 : (d + 1) * cost ≤ (cPC + 3013) * M := by
      have h1a := Nat.mul_le_mul_left (d + 1) (le_trans hcostLe (Nat.mul_le_mul_left _ ha2))
      have e : (d + 1) * ((cPC + 3013) * S ^ j) = (cPC + 3013) * M := by ring
      linarith
    have h2 : Lidx ≤ cIG * M := by omega
    have e : (cIG + cPC + 5013) * M = cIG * M + (cPC + 3013) * M + 2000 * M := by ring
    omega
  have hTopLe : top ≤ base + (cIG + cPC + 5013) * M := by dsimp [top, bLay, n, base₁, totIdx]; omega
  have hTopW : top ≤ base + Q + B + Wtot := by
    have : (cIG + cPC + 5013) * M ≤ Wtot := by rw [hWdef]; exact Nat.mul_le_mul_right M (by omega)
    omega
  have hBTot_Link : (base₁ + totIdx).size + CLink ≤ Btot := by
    have h1 := Nat.size_le_size (show base₁ + totIdx ≤ base + Q + B + Wtot by dsimp [top, bLay, n] at hTopW; omega)
    have h2 : CLink ≤ CLink * (cIG + 300) := Nat.le_mul_of_pos_right CLink (by omega)
    omega
  have hMuxFit : (top + bLay + Q + B + muxWork a d K₁ K₂ I.length J.length cM jM).size + cM ≤ Btot := by
    have hbLay : bLay ≤ top := by dsimp [top]; omega
    have hWbig : (2 * cIG + 2 * cPC + 10026 + 5 * (cM * 2 ^ j)) * M ≤ 2 * Wtot := by
      rw [hWdef]
      calc (2 * cIG + 2 * cPC + 10026 + 5 * (cM * 2 ^ j)) * M ≤ (2 * c) * M := Nat.mul_le_mul_right M (by omega)
        _ = 2 * (c * M) := by ring
    have e : (2 * cIG + 2 * cPC + 10026 + 5 * (cM * 2 ^ j)) * M =
        2 * ((cIG + cPC + 5013) * M) + (5 * (cM * 2 ^ j)) * M := by ring
    have h2X : top + bLay + Q + B + muxWork a d K₁ K₂ I.length J.length cM jM ≤ 2 * (base + Q + B + Wtot) := by omega
    have hs := le_trans (Nat.size_le_size h2X) (size_two_mul_le _)
    have hcM : cM + 1 ≤ c := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have h2 : cM ≤ cM * 2 ^ j := Nat.le_mul_of_pos_right cM h1
      omega
    omega
  have hLayFit : (bLay + base + Q + B + cLay * (d + 1) * (a + 1) ^ jLay).size + cLay ≤ Btot := by
    have hbLay : bLay ≤ top := by dsimp [top]; omega
    have hWbig : (cIG + cPC + 5013 + cLay) * M ≤ 2 * Wtot := by
      rw [hWdef]
      calc (cIG + cPC + 5013 + cLay) * M ≤ (2 * c) * M := Nat.mul_le_mul_right M (by omega)
        _ = 2 * (c * M) := by ring
    have e : (cIG + cPC + 5013 + cLay) * M = (cIG + cPC + 5013) * M + cLay * M := by ring
    have h2X : bLay + base + Q + B + cLay * (d + 1) * (a + 1) ^ jLay ≤ 2 * (base + Q + B + Wtot) := by omega
    have hs := le_trans (Nat.size_le_size h2X) (size_two_mul_le _)
    omega
  have hQda : Q + d + a + 2 ≤ base + Q + B + Wtot := by
    have : d + a + 2 ≤ 2 * M := by omega
    have : 2 * M ≤ Wtot := by rw [hWdef]; exact Nat.mul_le_mul_right M (by omega)
    omega
  have hQBa : Q + B + a + 2 ≤ base + Q + B + Wtot := by
    have : a + 2 ≤ 2 * M := by omega
    have : 2 * M ≤ Wtot := by rw [hWdef]; exact Nat.mul_le_mul_right M (by omega)
    omega
  have hB_Rsz : (d + 1).size + cRsz + 2 ≤ Btot := by
    have h1 : d + 1 ≤ base + Q + B + Wtot := by
      have : M ≤ Wtot := by rw [hWdef]; exact Nat.le_mul_of_pos_left M (by omega)
      omega
    have := Nat.size_le_size h1
    omega
  have hCapW : base + W + (d + 3) * Widx + Lidx + 2 + (d + 1) * cost ≤ base + Q + B + Wtot := by
    dsimp [top, bLay, n, base₁, totIdx, pLen] at hTopW; omega
  have hpre := connPre_pt (Btot := Btot) hIG hPC hSz hIR d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA Tw Nw F A
    (by have := Nat.size_le_size hQda; omega)
    (by have := Nat.size_le_size hQBa; omega)
    (by omega)
    (by have := Nat.size_le_size hQda; omega)
    (by omega)
    (le_trans (Nat.size_le_size hCapW) (Nat.le_add_right _ _))
    (fun aGs aSz aR0 aI aR2 aJ =>
      connCode_pt (Btot := Btot) hRsz hIR hLink hLay hMux d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA
        aGs aSz aR0 aI aR2 aJ Tw Nw F A hK hB_Rsz (by have := Nat.size_le_size hQda; omega)
        hBTot_Link (by omega) hLayFit hMuxFit)
  refine of_pt hpre ?_ ?_ le_rfl
  · rw [(connector_parts d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).1]
    simp only [W5bt.encGtL_append]
    rfl
  · rw [hWdef]
    have hWidxM : Widx ≤ 82 * M := by omega
    have hminM : min d.size Widx ≤ 82 * M := le_trans (Nat.min_le_right _ _) hWidxM
    have hWM : W ≤ 1004 * M := by omega
    have hRszM : (83 * cRsz + 4) * M = 83 * (cRsz * M) + 4 * M := by ring
    have hLinkM : CLink * (cIG + 247) * M ≤ (CLink * (cIG + 300)) * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul_left CLink (by omega))
    have hsplit : c * M = 40 * (cIG * M) + 10 * (cIR * M) + 10 * (cPC * M) + 2 * (cSz * M) +
        200 * (cRsz * M) + 20 * ((CLink * (cIG + 300)) * M) + 4 * (cLay * M) +
        2 * ((5 * (cM * 2 ^ j)) * M) + 60000 * M := by
      dsimp only [c]; ring
    change 10 + (cIG * (d + 1) * (a + 1) ^ 2 + 7 * (3 * Lidx) +
      (4 + cPC * (a + 1) ^ 2 +
        (cSz * (d + 1) + 7 * 1 + (2 + (12 +
          (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
            ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
              (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
                ((4 + 10 * min d.size Widx) + 7 * min d.size Widx +
                  ((7 + 18 * Widx + (d + 1) * (cRsz * (Widx + 1) + 4)) + 7 * pLen +
                    (cIR * (d + a + 1) * (a + 1) ^ 2 + 7 * Widx +
                      (2 + (1 + (1 + (1 +
                        ((4 + 16 * W) +
                          (CLink * (pLen + Lidx + 1) +
                            (6 + (cLay * (d + 1) * (a + 1) ^ jLay +
                              muxWork a d K₁ K₂ I.length J.length cM jM)))))))) + 10) + 10) + 10) + 10) + 10) + 10))) + 10)) + 10) ≤ c * M
    omega

end W5bu

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
