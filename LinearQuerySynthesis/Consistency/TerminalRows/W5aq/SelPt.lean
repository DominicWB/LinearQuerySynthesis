import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Consistency.TerminalRows.W5aq.SelProg
set_option autoImplicit false

/-! Supporting definitions and lemmas (`TableSpec`, `AffSpec`, `OutSpec`, `row_length`, `encRows_length`, `map_getD_range`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SelTwin

open IBC IBC.LP IBC.LP.TW5 TwinRC

/-!  ## The statements used -/

/-- Body of `GateTwin.table_twin` (G0Iface) at the program `TT` and constant `CT`. -/
def TableSpec (TT : LProg) (CT : ℕ) : Prop := ∀ (b w : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (aR aZ : ℕ),
    (∀ i < 2 ^ as.length, (row i).length = w) →
    IsTwin TT 5 (fun xs m => xs = [(b : ℤ), (w : ℤ), (aR : ℤ), (aZ : ℤ), (as.length : ℤ)] ∧
        HeapAt m aR (GateTwin.encRows row as.length) ∧ HeapAt m aZ (encL as))
      (fun _ _ => encGtL (RecordTerminalTable.emit b row as).code)
      (fun _ => CT * 2 ^ as.length * (as.length + w + 1))
      (fun _ => (b + 3 * w * 2 ^ as.length + 2 ^ as.length + as.length).size + CT)

/-- Body of `GateTwin.affine_twin` (G0Iface) at the program `TA` and constant `CA`. -/
def AffSpec (TA : LProg) (CA : ℕ) : Prop := ∀ (a s m : ℕ),
    IsTwin TA 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => CA * (m + 1)) (fun _ => (a + s * m).size + CA)

/-- The statement of `GateTwin.table_out` (G0Iface). -/
def OutSpec : Prop := ∀ (b w : ℕ) (row : ℕ → List ℕ) (as : List ℕ),
    (∀ i < 2 ^ as.length, (row i).length = w) →
    (RecordTerminalTable.emit b row as).out =
      if as = [] then row 0 else (List.range w).map fun i => b + 3 * w * (2 ^ as.length - 2) + 2 + 3 * i

/-! ## Lists -/

theorem row_length {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z j : ℕ) :
    (RecordTerminalColumn.row P U z j).length = 2 * d * U := by
  simp [RecordTerminalColumn.row, RecordTerminalBatch.flat]

theorem encRows_length (row : ℕ → List ℕ) (k w : ℕ) (h : ∀ i, (row i).length = w) :
    (GateTwin.encRows row k).length = 2 ^ k * w := by
  unfold GateTwin.encRows
  exact GuardTwin.flatMap_range_length _ w _ (fun j _ => by simp [encL, h])

theorem map_getD_range (ws : List ℕ) : (List.range ws.length).map (fun i => ws.getD i 0) = ws := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.map_range_getD, *]

/-- **The selected words are the output wires**: `2 d₀` words of width `U` cut from a list of
`2 d₀ U` wires, concatenated, give the list back. -/
theorem encWords_coord (n U : ℕ) (ws : List ℕ) (h : ws.length = n * U) :
    TermTwin.encWords n (RecordTerminalColumn.coord ws U) = encL ws := by
  unfold TermTwin.encWords
  congr 1
  have e1 : ∀ t, RecordTerminalColumn.coord ws U t =
      (List.range U).flatMap (fun j => [ws.getD (t * U + j) 0]) := by
    intro t
    rw [GuardTwin.flatMap_single]
    unfold RecordTerminalColumn.coord
    rw [List.ofFn_eq_map, ← GuardTwin.map_val_finRange, List.map_map]
    rfl
  rw [show RecordTerminalColumn.coord ws U = fun t => (List.range U).flatMap (fun j => [ws.getD (t * U + j) 0])
    from funext e1]
  have e2 := GuardTwin.flatMap_range_mul (fun x => [ws.getD x 0]) U n
  rw [← e2, GuardTwin.flatMap_single, ← h, map_getD_range]

/-! ## Arithmetic -/

theorem two_pow_clog_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 := Nat.clog_pos (b := 2) (by norm_num) h
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 n = c + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
    rw [hc] at h1 ⊢
    rw [Nat.pred_succ] at h1
    rw [pow_succ]; omega
  · have : n = 1 := by omega
    subst this; simp [Nat.clog_one_right]

theorem val_lt {v V B Z : ℕ} (hv : v ≤ V) (hV : V < 2 ^ B) (hZ : B ≤ Z) : ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact lt_of_le_of_lt hv (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) hZ))

/-! ## Point twins at a given depth -/

section At

variable {L : List ℤ} {Q : Mem → Prop}

theorem call_ws {T : LProg} {k n : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) (args : List Atom) (hk : args.length = k)
    (hargs : ∀ a ∈ args, a.WS n) : (T.call k n args).WS n := by
  simpa using ws_call hk hargs T 0 (by simpa using h.ws)

theorem pt_call_at {T : LProg} {k n : ℕ} {pre : List ℤ → Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : IsTwin T k pre (fun _ _ => o) (fun _ => W) (fun _ => B)) (args : List Atom) (hk : args.length = k)
    (hL : L.length = n) (hargs : ∀ a ∈ args, a.WS n) (hpre : ∀ m, Q m → pre (argVals L args) m) :
    PT (T.call k n args) L Q o W (max B (argsLmax args)) := by
  subst hL; exact GuardTwin.pt_call h args hk hargs hpre

theorem pt_mat_at {T body : LProg} {n : ℕ} {oT ob : List ℤ} {WT BT Wb Bb : ℕ} (hL : L.length = n)
    (hQ : GuardTwin.HS Q) (hT : PT T L Q oT WT BT)
    (hb : ∀ h : ℕ, PT body (L ++ [(oT.length : ℤ), ((h + oT.length : ℕ) : ℤ), (h : ℤ)])
      (fun m => Q m ∧ HeapAt m h oT) ob Wb Bb) :
    PT (matP n (shiftP T n 1) body) L Q ob (WT + 7 * oT.length + Wb + 10) (max BT Bb) := by
  subst hL; exact GuardTwin.pt_mat hQ hT hb

end At

/-! ## The program at one argument list -/

/-- The rows of the selection on the canonical array. -/
abbrev rowF (d Wd e : ℕ) : ℕ → List ℕ := RecordTerminalColumn.row (RecordRoot.matrix d Wd e) (e + 4) 0

/-- **The work of `selProg`** (explicit). -/
def selW (CT CA d e k : ℕ) : ℕ :=
  23 + 10 * (d * d * (e + 4) + 1) + 7 * (d * (d * (2 * (e + 4)))) + 108 * 2 ^ k * (d * (e + 4) + 1) +
    7 * (2 ^ k * (2 * d * (e + 4))) + CT * 2 ^ k * (k + 2 * d * (e + 4) + 1) + 1 +
    (7 + CA * (2 * d * (e + 4) + 1) + 7 * (2 ^ k * (2 * d * (e + 4))))

/-- The memory facts after both copies. -/
def Q2 (d Wd e aJ h h' : ℕ) (idx : List ℕ) (m : Mem) : Prop :=
  (HeapAt m aJ (encL idx) ∧ HeapAt m h (TermTwin.encAP (RecordRoot.matrix d Wd e))) ∧
    HeapAt m h' (GateTwin.encRows (rowF d Wd e) idx.length)

theorem hs_Q2 (d Wd e aJ h h' : ℕ) (idx : List ℕ) : GuardTwin.HS (Q2 d Wd e aJ h h' idx) :=
  GuardTwin.hs_and (GuardTwin.hs_and (GuardTwin.hs_heapAt _ _) (GuardTwin.hs_heapAt _ _))
    (GuardTwin.hs_heapAt _ _)

section Tail

variable {TT TA : LProg} {CT CA : ℕ} (hT : TableSpec TT CT) (hA : AffSpec TA CA) (hO : OutSpec)
  (d L Qc K₁ K₂ prec Bb e Wd base aJ B : ℕ) (idx : List ℕ)

include hT hA hO in
/-- **The tail** (depth 21): the table, then the output wires. -/
theorem tail_pt (h h' : ℕ)
    (hB2 : idx.length + 6 ≤ B)
    (hB3 : (base + 3 * (2 * d * (e + 4)) * 2 ^ idx.length + 2 ^ idx.length + idx.length).size + CT ≤ B)
    (hB4 : (base + 3 * (2 * d * (e + 4)) * (2 ^ idx.length - 2) + 2 + 3 * (2 * d * (e + 4))).size + CA ≤ B)
    (hV : e + 4 + 6 * (2 * d * (e + 4)) + 3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2 < 2 ^ B) :
    PT (tailP TT TA)
      [(d : ℤ), (L : ℤ), (Qc : ℤ), (K₁ : ℤ), (K₂ : ℤ), (prec : ℤ), (Bb : ℤ), (e : ℤ), (Wd : ℤ),
        (base : ℤ), (aJ : ℤ), (idx.length : ℤ), ((e + 4 : ℕ) : ℤ), ((d * (e + 4) : ℕ) : ℤ),
        ((2 * d * (e + 4) : ℕ) : ℤ), ((TermTwin.encAP (RecordRoot.matrix d Wd e)).length : ℤ),
        ((h + (TermTwin.encAP (RecordRoot.matrix d Wd e)).length : ℕ) : ℤ), (h : ℤ),
        ((GateTwin.encRows (rowF d Wd e) idx.length).length : ℤ),
        ((h' + (GateTwin.encRows (rowF d Wd e) idx.length).length : ℕ) : ℤ), (h' : ℤ)]
      (Q2 d Wd e aJ h h' idx)
      (encGtL (RecordTerminalTable.emit base (rowF d Wd e) idx).code ++
        encL (RecordTerminalTable.emit base (rowF d Wd e) idx).out)
      (CT * 2 ^ idx.length * (idx.length + 2 * d * (e + 4) + 1) +
        (1 + (7 + CA * (2 * d * (e + 4) + 1) + 7 * (2 ^ idx.length * (2 * d * (e + 4)))))) B := by
  have hrowL : ∀ i, (rowF d Wd e i).length = 2 * d * (e + 4) := fun i => row_length _ _ _ _
  have hlen2 : (GateTwin.encRows (rowF d Wd e) idx.length).length = 2 ^ idx.length * (2 * d * (e + 4)) :=
    encRows_length _ _ _ hrowL
  -- the table
  have hTab := pt_call_at (L := [(d : ℤ), (L : ℤ), (Qc : ℤ), (K₁ : ℤ), (K₂ : ℤ), (prec : ℤ), (Bb : ℤ), (e : ℤ),
        (Wd : ℤ), (base : ℤ), (aJ : ℤ), (idx.length : ℤ), ((e + 4 : ℕ) : ℤ), ((d * (e + 4) : ℕ) : ℤ),
        ((2 * d * (e + 4) : ℕ) : ℤ), ((TermTwin.encAP (RecordRoot.matrix d Wd e)).length : ℤ),
        ((h + (TermTwin.encAP (RecordRoot.matrix d Wd e)).length : ℕ) : ℤ), (h : ℤ),
        ((GateTwin.encRows (rowF d Wd e) idx.length).length : ℤ),
        ((h' + (GateTwin.encRows (rowF d Wd e) idx.length).length : ℕ) : ℤ), (h' : ℤ)])
    (Q := Q2 d Wd e aJ h h' idx) (n := 21)
    (hT base (2 * d * (e + 4)) (rowF d Wd e) idx h' aJ (fun i _ => hrowL i))
    [.var 9, .var 14, .var 20, .var 10, .var 11] rfl rfl (by simp [Atom.WS])
    (fun m hm => ⟨by simp [argVals, Atom.ev], hm.2, hm.1.1⟩)
  have hTab' := pt_mono hTab le_rfl (max_le hB3 (by simp [argsLmax, Atom.lmax]))
  unfold tailP
  refine pt_mono (GuardTwin.pt_seq' hTab' ?_
    (fun m hm => ⟨hm, (hs_Q2 d Wd e aJ h h' idx).stable m _ _ hm⟩)) le_rfl (max_le le_rfl (le_refl B))
  -- the output wires
  by_cases h0 : idx = []
  · -- `k = 0`: row 0, read back from the heap
    subst h0
    have hl : GateTwin.encRows (rowF d Wd e) ([] : List ℕ).length = encL (rowF d Wd e 0) := by
      simp [GateTwin.encRows]
    have hOut := pt_call_at (L := [(d : ℤ), (L : ℤ), (Qc : ℤ), (K₁ : ℤ), (K₂ : ℤ), (prec : ℤ), (Bb : ℤ), (e : ℤ),
        (Wd : ℤ), (base : ℤ), (aJ : ℤ), (([] : List ℕ).length : ℤ), ((e + 4 : ℕ) : ℤ), ((d * (e + 4) : ℕ) : ℤ),
        ((2 * d * (e + 4) : ℕ) : ℤ), ((TermTwin.encAP (RecordRoot.matrix d Wd e)).length : ℤ),
        ((h + (TermTwin.encAP (RecordRoot.matrix d Wd e)).length : ℕ) : ℤ), (h : ℤ),
        ((GateTwin.encRows (rowF d Wd e) ([] : List ℕ).length).length : ℤ),
        ((h' + (GateTwin.encRows (rowF d Wd e) ([] : List ℕ).length).length : ℕ) : ℤ), (h' : ℤ)])
      (Q := Q2 d Wd e aJ h h' []) (n := 21)
      (outH_twin (GateTwin.encRows (rowF d Wd e) ([] : List ℕ).length) h') [.var 20, .var 18] rfl rfl
      (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev], hm.2⟩)
    have hcall : (TA.call 3 26 [.var 25, .lit 3, .var 14]).WS 26 := call_ws (hA 0 0 0) _ rfl (by simp [Atom.WS])
    refine pt_iteF (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev]) ?_ ?_
    · refine pt_mono (pt_eq hOut (by rw [hl]; rfl)) (by omega) (by simp [argsLmax, Atom.lmax])
    · simpa [LProg.WS, Atom.WS] using hcall
  · -- `k ≥ 1`: the progression of step 3
    have hk1 : 1 ≤ idx.length := List.length_pos_of_ne_nil h0
    have hK2 : 2 ≤ 2 ^ idx.length := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk1
      simpa using this
    have hx3 : 3 * (2 * d * (e + 4)) * (2 ^ idx.length - 2) ≤ 3 * (2 ^ idx.length * (2 * d * (e + 4))) := by
      have := Nat.mul_le_mul_left (3 * (2 * d * (e + 4))) (Nat.sub_le (2 ^ idx.length) 2)
      calc _ ≤ 3 * (2 * d * (e + 4)) * 2 ^ idx.length := this
        _ = _ := by ring
    rw [hO base (2 * d * (e + 4)) (rowF d Wd e) idx (fun i _ => hrowL i)]
    simp only [h0, ↓reduceIte]
    have hq : (outHP.call 2 21 [.var 20, .var 18]).WS 21 :=
      call_ws (outH_twin [] 0) _ rfl (by simp [Atom.WS])
    refine pt_iteT (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev, h0]) ?_ (by simpa using hq)
    refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + CA * (2 * d * (e + 4) + 1)))))) ?_ (by omega) le_rfl
    refine pt_bind .mul (.var 18) (.lit 3) (by simp [Atom.WS]) trivial
      (x := ((2 ^ idx.length * (2 * d * (e + 4)) * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, hlen2]) ?_
      (fun Z m hZ _ _ _ _ => val_lt (V := e + 4 + 6 * (2 * d * (e + 4)) +
        3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2) (by omega) hV hZ)
    refine pt_bind .mul (.var 14) (.lit 6) (by simp [Atom.WS]) trivial
      (x := ((2 * d * (e + 4) * 6 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
      (fun Z m hZ _ _ _ _ => val_lt (V := e + 4 + 6 * (2 * d * (e + 4)) +
        3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2) (by omega) hV hZ)
    refine pt_bind .sub (.var 21) (.var 22) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((3 * (2 * d * (e + 4)) * (2 ^ idx.length - 2) : ℕ) : ℤ)) ?_ ?_
      (fun Z m hZ _ _ _ _ => val_lt (V := e + 4 + 6 * (2 * d * (e + 4)) +
        3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2) (by omega) hV hZ)
    · simp only [Atom.ev, Op.app]
      simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      push_cast [Nat.cast_sub hK2]
      ring
    refine pt_bind .add (.var 9) (.var 23) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((base + 3 * (2 * d * (e + 4)) * (2 ^ idx.length - 2) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
      (fun Z m hZ _ _ _ _ => val_lt (V := e + 4 + 6 * (2 * d * (e + 4)) +
        3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2) (by omega) hV hZ)
    refine pt_bind .add (.var 24) (.lit 2) (by simp [Atom.WS]) trivial
      (x := ((base + 3 * (2 * d * (e + 4)) * (2 ^ idx.length - 2) + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
      (fun Z m hZ _ _ _ _ => val_lt (V := e + 4 + 6 * (2 * d * (e + 4)) +
        3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2) (by omega) hV hZ)
    refine pt_mono (pt_call_at (n := 26)
      (hA (base + 3 * (2 * d * (e + 4)) * (2 ^ idx.length - 2) + 2) 3 (2 * d * (e + 4)))
      [.var 25, .lit 3, .var 14] rfl (by simp) (by simp [Atom.WS]) (fun m _ => by simp [argVals, Atom.ev]))
      le_rfl (max_le hB4 (by simp [argsLmax, Atom.lmax]; omega))

include hT hA hO in
/-- **The column selection at one argument list**: gates, then output wires; work `selW`, fit width
any `B` above the five bounds. -/
theorem sel_pt_gen
    (hB1 : (RecordRoot.cap d Wd e).size + 3 ≤ B) (hB2 : idx.length + 6 ≤ B)
    (hB3 : (base + 3 * (2 * d * (e + 4)) * 2 ^ idx.length + 2 ^ idx.length + idx.length).size + CT ≤ B)
    (hB4 : (base + 3 * (2 * d * (e + 4)) * (2 ^ idx.length - 2) + 2 + 3 * (2 * d * (e + 4))).size + CA ≤ B)
    (hV : e + 4 + 6 * (2 * d * (e + 4)) + 3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2 < 2 ^ B) :
    PT (selProg TT TA)
      [(d : ℤ), (L : ℤ), (Qc : ℤ), (K₁ : ℤ), (K₂ : ℤ), (prec : ℤ), (Bb : ℤ), (e : ℤ), (Wd : ℤ),
        (base : ℤ), (aJ : ℤ), (idx.length : ℤ)]
      (fun m => HeapAt m aJ (encL idx))
      (encGtL (RecordTerminalTable.emit base (rowF d Wd e) idx).code ++
        encL (RecordTerminalTable.emit base (rowF d Wd e) idx).out)
      (selW CT CA d e idx.length) B := by
  have hrowL : ∀ i, (rowF d Wd e i).length = 2 * d * (e + 4) := fun i => row_length _ _ _ _
  have hlen1 : (TermTwin.encAP (RecordRoot.matrix d Wd e)).length = d * (d * (2 * (e + 4))) :=
    GuardTwin.encAP_len _ _ (TermTwin.matrix_length d Wd e)
  have hlen2 : (GateTwin.encRows (rowF d Wd e) idx.length).length = 2 ^ idx.length * (2 * d * (e + 4)) :=
    encRows_length _ _ _ hrowL
  have hw2 : 2 * d * (e + 4) = 2 * (d * (e + 4)) := by ring
  unfold selProg
  refine pt_mono (W := 1 + (1 + (1 + (10 * (d * d * (e + 4) + 1) +
      7 * (TermTwin.encAP (RecordRoot.matrix d Wd e)).length +
      (108 * 2 ^ idx.length * (d * (e + 4) + 1) + 7 * (GateTwin.encRows (rowF d Wd e) idx.length).length +
        (CT * 2 ^ idx.length * (idx.length + 2 * d * (e + 4) + 1) +
          (1 + (7 + CA * (2 * d * (e + 4) + 1) + 7 * (2 ^ idx.length * (2 * d * (e + 4)))))) + 10) + 10))))
    ?_ (by unfold selW; omega) le_rfl
  refine pt_bind .add (.var 7) (.lit 4) (by simp [Atom.WS]) trivial (x := ((e + 4 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_
    (fun Z m hZ _ _ _ _ => val_lt (V := e + 4 + 6 * (2 * d * (e + 4)) +
      3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2) (by omega) hV hZ)
  refine pt_bind .mul (.var 0) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((d * (e + 4) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z m hZ _ _ _ _ => val_lt (V := e + 4 + 6 * (2 * d * (e + 4)) +
      3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2) (by omega) hV hZ)
  refine pt_bind .mul (.var 13) (.lit 2) (by simp [Atom.WS]) trivial
    (x := ((2 * d * (e + 4) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) ?_
    (fun Z m hZ _ _ _ _ => val_lt (V := e + 4 + 6 * (2 * d * (e + 4)) +
      3 * (2 ^ idx.length * (2 * d * (e + 4))) + base + 2) (by omega) hV hZ)
  -- the array of value words, copied to the heap at `h`
  refine pt_mono (pt_mat_at (n := 15) (by simp) (GuardTwin.hs_heapAt _ _)
    (pt_call_at (TermTwin.matrix_twin_explicit d Wd e) [.var 0, .var 8, .var 7] rfl (by simp)
      (by simp [Atom.WS]) (fun m _ => by simp [argVals, Atom.ev]))
    (fun h => ?_)) le_rfl (max_le (max_le hB1 (by simp [argsLmax, Atom.lmax])) le_rfl)
  -- the rows, copied to the heap at `h'`
  refine pt_mono (pt_mat_at (n := 18) (by simp)
    (GuardTwin.hs_and (GuardTwin.hs_heapAt _ _) (GuardTwin.hs_heapAt _ _))
    (pt_call_at (GuardTwin.sel_pt (RecordRoot.matrix d Wd e) (e + 4) 0 idx.length (e + 4) h
        (TermTwin.matrix_length d Wd e))
      [.var 0, .var 12, .lit 0, .var 11, .var 12, .var 17] rfl (by simp) (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev], hm.2⟩))
    (fun h' => ?_)) le_rfl (max_le (max_le (by omega) (by simp [argsLmax, Atom.lmax])) le_rfl)
  exact tail_pt hT hA hO d L Qc K₁ K₂ prec Bb e Wd base aJ B idx h h' hB2 hB3 hB4 hV

end Tail

end SelTwin

end RandomSubcubic

end LinearQuerySynthesis
