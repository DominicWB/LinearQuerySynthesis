import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW9Pos
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4PortA
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Perm

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-!
`portP` computes the sizes `n + K`, `n + K + 3`, `lptG n K` and the phase target, writes the three
index tables (ranges), the program `lportProg n K D` (a template), its compiled circuit
(`lcircLE_twin_of`), the wire map (`lwordPos_twin`), the output wire (`TwinLX.TW9.lprogOut_twin_of`, read back from the
heap), the phase circuit on wire numbers (`phase_twin`), and relabels it through the table of `ν` with
padding (`relab_twin`). `port0_map` identifies the result; `port_arith` bounds the work.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem SLC Refined Refined.LX Refined.RS Refined.RS.GenA2
  Refined.RS.GenA2.NatW TwinRC

namespace TW4

/-- **The program of `port0_twin`** over `[D, n, K, bZ neg, z, aν]`. -/
def portP (TL TW TO TQ : LProg) : LProg :=
  .bind .add (.var 1) (.var 2) <| .bind .add (.var 6) (.lit 3) <| .bind .mul (.var 7) (.lit 46) <|
  .bind .add (.var 8) (.lit 2) <| .bind .add (.var 7) (.var 9) <|
  matP 11 (shiftP (rangeP.call 3 11 [.lit 0, .var 6, .var 10]) 11 1) <|
  matP 14 (shiftP (rangeP.call 3 14 [.var 6, .lit 3, .var 10]) 14 1) <|
  matP 17 (shiftP (rangeP.call 3 17 [.var 7, .var 9, .var 10]) 17 1) <|
  matP 20 (shiftP ((outsP encPt).call 3 20 [.var 0, .var 1, .var 2]) 20 1) <|
  matP 23 (shiftP (TL.call 4 23 [.var 7, .lit 1, .var 22, .var 20]) 23 1) <|
  .bind .div (.var 23) (.lit 3) <| .bind .add (.var 7) (.var 26) <|
  matP 28 (shiftP (TW.call 9 28
    [.var 7, .var 6, .lit 1, .var 9, .var 27, .var 10, .var 13, .var 16, .var 19]) 28 1) <|
  .bind .add (.var 3) (.lit 6) <|
  matP 32 (shiftP ((outsP [.var 0, .lit 0]).call 1 32 [.var 31]) 32 1) <|
  matP 35 (shiftP (TO.call 6 35 [.var 7, .lit 1, .var 22, .var 20, .var 34, .lit 1]) 35 1) <|
  .hget (.var 37) <|
  matP 39 (shiftP (TQ.call 6 39 [.var 7, .var 30, .var 25, .var 26, .var 38, .var 10]) 39 1) <|
  .bind .div (.var 39) (.lit 3) <|
  relabP.call 4 43 [.var 41, .var 42, .var 5, .var 4]

/-- The output selector of the port test. -/
abbrev opv (neg : Bool) : ℕ := if neg then 7 else 6

/-- The compiled program of the port test. -/
abbrev gsP (D n K : ℕ) : List Gt := lwcirc (n + K + 3) 1 (lletsProg 1 (lportProg n K D))

/-- The phase target on wire numbers, as `lportC` writes it. -/
abbrev pD (n K : ℕ) : ℕ := paE n K (Sum.inr (Sum.inr ()))

/-- The size of the wire-map table. -/
abbrev nPv (D n K : ℕ) : ℕ := n + K + 3 + (gsP D n K).length

/-- The phase circuit on wire numbers. -/
abbrev cPt (D n K : ℕ) (neg : Bool) : ECirc ℕ := LX.lportC D (pzE n K) (pbE n K) (pzb n K) (paE n K) neg

/-- **The 43 bound values of `portP`.** -/
def portS (D n K : ℕ) (neg : Bool) (z aν : ℕ) (ν : PortW n K → ℕ) : List Slot :=
  [.val D, .val n, .val K, .val (bZ neg), .val z, .adr aν (encL ((Enum.labels (PortW n K)).map ν)),
    .val ((n + K : ℕ) : ℤ), .val ((n + K + 3 : ℕ) : ℤ), .val ((46 * (n + K + 3) : ℕ) : ℤ),
    .val ((lptG n K : ℕ) : ℤ), .val ((pT n K : ℕ) : ℤ),
    .val (encL (List.range' 0 (n + K))).length, .any, .tab (encL (List.range' 0 (n + K))) 0,
    .val (encL (List.range' (n + K) 3)).length, .any, .tab (encL (List.range' (n + K) 3)) 0,
    .val (encL (List.range' (n + K + 3) (lptG n K))).length, .any,
    .tab (encL (List.range' (n + K + 3) (lptG n K))) 0,
    .val (encLEs (lportProg n K D)).length, .any, .tab (encLEs (lportProg n K D)) 0,
    .val (encGtL (gsP D n K)).length, .any, .tab (encGtL (gsP D n K)) 0,
    .val ((gsP D n K).length : ℤ), .val ((nPv D n K : ℕ) : ℤ),
    .val (tbl (nPv D n K) (lwordPos (n + K + 3) (n + K) (pF n K) (pD n K))).length, .any,
    .tab (tbl (nPv D n K) (lwordPos (n + K + 3) (n + K) (pF n K) (pD n K))) 0,
    .val ((opv neg : ℕ) : ℤ),
    .val (encPr [(opv neg, 0)]).length, .any, .tab (encPr [(opv neg, 0)]) 0,
    .val (encL ([(opv neg, 0)].map (lpo (n + K + 3) 1 (lportProg n K D)))).length, .any,
    .tab (encL ([(opv neg, 0)].map (lpo (n + K + 3) 1 (lportProg n K D)))) 0,
    .val ((lpo (n + K + 3) 1 (lportProg n K D) (opv neg, 0) : ℕ) : ℤ),
    .val (encC (cPt D n K neg)).length, .any, .tab (encC (cPt D n K neg)) 0,
    .val ((cPt D n K neg).length : ℤ)]

theorem fit_natv {Z W : ℕ} {x : ℤ} (v : ℕ) (hx : x = v) (hv : v ≤ W) (hW : 1 + W < 2 ^ Z) :
    x.natAbs < 2 ^ Z := by
  rw [hx]; exact fit_of_le hv hW

/-- The port test on wire numbers has as many gates as the port test. -/
theorem length_cPt_le (D n K : ℕ) (neg : Bool) :
    (cPt D n K neg).length ≤ 2 * (19 * (4 * lptG n K + 1)) + 4 := by
  have e : (cPt D n K neg).length = (port0 D n K neg).length := by
    rw [cPt, ← port0_index]; simp only [ECirc.map, List.length_map]
  rw [e]
  unfold port0
  exact length_lportC_le _ _ _ _ _ _

/-- **The work arithmetic of `portP`**, with `P = (1 + CL + CW + CO + CP)² (n + K + z + 1)²`. -/
theorem port_arith {CL CW CO CP n K z lE lo g c NP P : ℕ}
    (hP : P = (1 + CL + CW + CO + CP) ^ 2 * (n + K + z + 1) ^ 2)
    (hlE : lE = 92) (hlo : lo = 1)
    (hg : 3 * g ≤ CL * (1 + lE + 1) * (n + K + 3 + 1) ^ 2) (hNP : NP = n + K + 3 + g)
    (hc : c ≤ 2 * (19 * (4 * lptG n K + 1)) + 4) :
    1 ≤ P ∧ n + K + z + 1 ≤ P ∧ g ≤ 502 * P ∧ c ≤ 21322 * P ∧
      CL * (1 + lE + 1) * (n + K + 3 + 1) ^ 2 ≤ 1504 * P ∧ CW * (NP + 1) ≤ 506 * P ∧
      CO * (1 + lE + lo + 1) * (n + K + 3 + 1) ^ 2 ≤ 1520 * P ∧ CP * (g + 1) ≤ 503 * P ∧
      28 * (c + 1) * (z + 1) ≤ 600000 * P := by
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + CL + CW + CO + CP := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n + K + z + 1 := ⟨_, rfl⟩
  rw [← hX, ← hM] at hP
  have hG : lptG n K = 2 + 46 * (n + K + 3) := rfl
  have hX1 : 1 ≤ X := by omega
  have hM1 : 1 ≤ M := by omega
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow two_ne_zero X
  have hMM : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
  have hXMP : X * M ^ 2 ≤ P := by rw [hP]; exact Nat.mul_le_mul_right _ hXX
  have hM2 : M ^ 2 ≤ X * M ^ 2 := Nat.le_mul_of_pos_left _ hX1
  have hAL : CL * (1 + lE + 1) * (n + K + 3 + 1) ^ 2 ≤ 1504 * (X * M ^ 2) := by
    calc _ ≤ X * 94 * (4 * M) ^ 2 := by gcongr <;> omega
      _ = 1504 * (X * M ^ 2) := by ring
  have hAO : CO * (1 + lE + lo + 1) * (n + K + 3 + 1) ^ 2 ≤ 1520 * (X * M ^ 2) := by
    calc _ ≤ X * 95 * (4 * M) ^ 2 := by gcongr <;> omega
      _ = 1520 * (X * M ^ 2) := by ring
  have hg' : g ≤ 502 * (X * M ^ 2) := by omega
  have hcM : c + 1 ≤ 21323 * M := by omega
  have hBW : CW * (NP + 1) ≤ 506 * P := by
    calc _ ≤ X * (506 * (X * M ^ 2)) := by gcongr <;> omega
      _ = 506 * (X ^ 2 * M ^ 2) := by ring
      _ = 506 * P := by rw [hP]
  have hDP : CP * (g + 1) ≤ 503 * P := by
    calc _ ≤ X * (503 * (X * M ^ 2)) := by gcongr <;> omega
      _ = 503 * (X ^ 2 * M ^ 2) := by ring
      _ = 503 * P := by rw [hP]
  have hE : 28 * (c + 1) * (z + 1) ≤ 600000 * P := by
    calc _ ≤ 28 * (21323 * M) * M := by gcongr; omega
      _ = 597044 * M ^ 2 := by ring
      _ ≤ 600000 * P := by omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, hBW, by omega, hDP, hE⟩

/-- **`port0_twin`**, relative to the target component twins. -/
theorem port0_twin : ∃ (T : LProg) (C j : ℕ), ∀ (D n K : ℕ) (neg : Bool) (ν : PortW n K → ℕ)
    (z aν : ℕ),
    IsTwin T 6 (fun ys m => ys = [(D : ℤ), (n : ℤ), (K : ℤ), bZ neg, (z : ℤ), (aν : ℤ)] ∧
        HeapAt m aν (encL ((Enum.labels (PortW n K)).map ν)))
      (fun _ _ => encCz z (ECirc.map ν (port0 D n K neg)))
      (fun _ => C * (n + K + z + 1) ^ j) (fun _ => C) := by
  obtain ⟨TL, CL, hL⟩ := TW9.lcircLE_twin_of TW19.lletsProg_twin
  obtain ⟨TW, CW, hW⟩ := TW9.lwordPos_twin
  obtain ⟨TO, CO, hO⟩ := TW9.lprogOut_twin_of TW19.lletsProg_twin TW19.lletsReg_twin
  obtain ⟨TQ, CP, hQ⟩ := TwinRC.phase_twin
  refine ⟨portP TL TW TO TQ, 10000000 * (1 + CL + CW + CO + CP) ^ 2, 2,
    fun D n K neg ν z aν => ?_⟩
  set S := portS D n K neg z aν ν with hS
  have hav : ∀ (ys : List ℤ) (args : List Atom), argVals ys args = args.map (Atom.ev ys) :=
    fun _ _ => rfl
  have hBc : 5 ≤ CL + CW + CO + CP + 8 := by omega
  have hG : lptG n K = 2 + 46 * (n + K + 3) := rfl
  have hlE := length_encLEs_lport D n K
  have hW1 : 1 ≤ n + K + 3 := by omega
  -- 43: relabel through the table of `ν`
  have cR := twin_call_slot (Q := True) (S := S.take 43) (d := 43)
    (args := [.var 41, .var 42, .var 5, .var 4])
    (TW4L.IsTwin.exists (α := ℕ) fun aC => relab_twin (cPt D n K neg)
      ((Enum.labels (PortW n K)).map ν) z aC aν (egOK_port n K D neg ν))
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      obtain ⟨a41, e41, h41⟩ := slot_tab h (j := 41) rfl
      have e42 := slot_val h (j := 42) rfl
      obtain ⟨e5, h5⟩ := slot_adr h (j := 5) rfl
      have e4 := slot_val h (j := 4) rfl
      refine ⟨a41, ?_, h41, h5⟩
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e41, e42, e5, e4, Nat.add_zero])
    (by omega) (by simp [Atom.lmax]) hBc
  -- 42: the gate count
  have b42 := twin_bind_slotW (Q := True) (S := S.take 42) (s := .val ((cPt D n K neg).length : ℤ))
    .div (a := .var 39) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) cR
    (fun ys m _ _ h => by
      have e39 := slot_val h (j := 39) rfl
      simp only [Slot.ok, Atom.ev, e39, length_encC]
      exact div3 _)
    (fun Z ys m hl _ h _ hE _ => by
      have e39 := slot_val h (j := 39) rfl
      simp only [Atom.ev, e39, length_encC]
      rw [div3]
      exact fit_of_env hE (j := 39) (by omega) (by rw [e39, length_encC, Int.natAbs_natCast]; omega))
  -- 39: the phase circuit on wire numbers
  have cQ := twin_call_slot (Q := True) (S := S.take 39) (d := 39)
    (args := [.var 7, .var 30, .var 25, .var 26, .var 38, .var 10])
    (TW4L.IsTwin.exists (α := ℕ × ℕ) fun t =>
      hQ (lwordPos (n + K + 3) (n + K) (pF n K) (pD n K)) (nPv D n K) (1 * (n + K + 3))
        (gsP D n K) (lprogOut (n + K + 3) 1 (lportProg n K D) (fun _ : Fin 1 => (opv neg, 0)) 0)
        (pD n K) t.1 t.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      obtain ⟨a30, e30, h30⟩ := slot_tab h (j := 30) rfl
      obtain ⟨a25, e25, h25⟩ := slot_tab h (j := 25) rfl
      have e26 := slot_val h (j := 26) rfl
      have e38 := slot_val h (j := 38) rfl
      have e10 := slot_val h (j := 10) rfl
      have hlt : lpo (n + K + 3) 1 (lportProg n K D) (opv neg, 0) <
          1 * (n + K + 3) + (gsP D n K).length :=
        lpo_lt hW1 (lportProg_ok n K D) (by simp only [opv]; split <;> simp [lportProg])
      refine ⟨(a30, a25), ?_, h30, h25, lletsCirc_wf hW1 (lportProg_ok n K D),
        by simp only [nPv]; omega, by simp only [lprogOut_eq_lpo, nPv]; omega⟩
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e7, e30, e25, e26, e38, e10,
        Nat.add_zero, Nat.one_mul, lprogOut_eq_lpo, paE_tgt])
    (by omega) (by simp [Atom.lmax]) hBc
  have m39 := twin_mat_slotV (k := 39) (Q := True) (S := S.take 39)
    (v := encC (cPt D n K neg)) cQ b42
  -- 38: the output wire, read back
  have h38 := twin_hget_slot (Q := True) (S := S.take 38)
    (s := .val ((lpo (n + K + 3) 1 (lportProg n K D) (opv neg, 0) : ℕ) : ℤ)) (a := .var 37)
    (by simp [Atom.WS]) m39
    (fun ys m _ _ h => by
      have := hget_tab h (j := 37) (c := 0) rfl (by simp [encL])
      simp only [Atom.ev]
      refine ⟨?_, this.2⟩
      rw [Slot.ok, this.1]
      simp [encL])
  -- 35: the output wire table
  have cO := twin_call_slot (Q := True) (S := S.take 35) (d := 35)
    (args := [.var 7, .lit 1, .var 22, .var 20, .var 34, .lit 1])
    (TW4L.IsTwin.exists (α := ℕ × ℕ) fun t =>
      hO (n + K + 3) 1 (lportProg n K D) [(opv neg, 0)] t.1 t.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      obtain ⟨a22, e22, h22⟩ := slot_tab h (j := 22) rfl
      have e20 := slot_val h (j := 20) rfl
      obtain ⟨a34, e34, h34⟩ := slot_tab h (j := 34) rfl
      refine ⟨(a22, a34), ?_, h22, h34, lportProg_ok n K D, hW1, fun q hq => ?_⟩
      · simp only [hav, List.map_cons, List.map_nil, Atom.ev, e7, e22, e20, e34, Nat.add_zero,
          Nat.cast_one, List.length_singleton]
      · rw [List.mem_singleton] at hq
        subst hq
        simp only [opv]
        split <;> simp [lportProg])
    (by omega) (by simp [Atom.lmax]) hBc
  have m35 := twin_mat_slotV (k := 35) (Q := True) (S := S.take 35) cO h38
  -- 32: the output pair
  have cE := twin_call_slot (Q := True) (S := S.take 32) (d := 32) (args := [.var 31])
    (TW4L.IsTwin.monoP (isTwin_outs (k := 1) (B := fun _ => 0)
        (pre := fun xs _ => xs = [((opv neg : ℕ) : ℤ)]) [.var 0, .lit 0] (by simp [Atom.WS])
        (fun _ Z _ a ha => TW5.lit_lt_of_le (by simp at ha; rcases ha with rfl | rfl <;> simp [Atom.lmax])))
      (fun _ _ _ h => h) (out' := fun _ _ => encPr [(opv neg, 0)])
      (fun xs _ _ h => by subst h; simp [Atom.ev, TwinRC.encPr]) (W' := fun _ => 4)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e31 := slot_val h (j := 31) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e31])
    (by omega) (by simp [Atom.lmax]) hBc
  have m32 := twin_mat_slotV (k := 32) (Q := True) (S := S.take 32) cE m35
  have b31 := twin_bind_slotW (Q := True) (S := S.take 31) (s := .val ((opv neg : ℕ) : ℤ))
    .add (a := .var 3) (b := .lit 6) (by simp [Atom.WS]) (by simp [Atom.WS]) m32
    (fun ys m _ _ h => by
      have e3 := slot_val h (j := 3) rfl
      simp only [Slot.ok, Atom.ev, e3, Op.app, opv, bZ]
      split <;> simp)
    (fun Z ys m _ _ h _ _ hW1' => by
      have e3 := slot_val h (j := 3) rfl
      refine fit_natv (opv neg) (by simp only [Atom.ev, e3, Op.app, opv, bZ]; split <;> simp) ?_ hW1'
      simp only [opv]; split <;> omega)
  -- 28: the wire map
  have cW := twin_call_slot (Q := True) (S := S.take 28) (d := 28)
    (args := [.var 7, .var 6, .lit 1, .var 9, .var 27, .var 10, .var 13, .var 16, .var 19])
    (TW4L.IsTwin.exists (α := ℕ × ℕ × ℕ) fun t =>
      hW (n + K + 3) (n + K) 1 (lptG n K) (nPv D n K) (pF n K) (pD n K) t.1 t.2.1 t.2.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      have e6 := slot_val h (j := 6) rfl
      have e9 := slot_val h (j := 9) rfl
      have e27 := slot_val h (j := 27) rfl
      have e10 := slot_val h (j := 10) rfl
      obtain ⟨a13, e13, h13⟩ := slot_tab h (j := 13) rfl
      obtain ⟨a16, e16, h16⟩ := slot_tab h (j := 16) rfl
      obtain ⟨a19, e19, h19⟩ := slot_tab h (j := 19) rfl
      refine ⟨(a13, a16, a19), ?_, ?_, ?_, ?_⟩
      · simp only [hav, List.map_cons, List.map_nil, Atom.ev, e7, e6, e9, e27, e10, e13, e16, e19,
          Nat.add_zero, Nat.cast_one, paE_tgt]
      · rw [ptab_data]; exact h13
      · rw [ptab_pad]; exact h16
      · rw [ptab_work]; exact h19)
    (by omega) (by simp [Atom.lmax]) hBc
  have m28 := twin_mat_slotV (k := 28) (Q := True) (S := S.take 28) cW b31
  -- 27, 26: the table size and the gate count of the program
  have b27 := twin_bind_slotW (Q := True) (S := S.take 27) (s := .val ((nPv D n K : ℕ) : ℤ))
    .add (a := .var 7) (b := .var 26) (by simp [Atom.WS]) (by simp [Atom.WS]) m28
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      have e26 := slot_val h (j := 26) rfl
      simp only [Slot.ok, Atom.ev, e7, e26]
      exact cast_add _ _)
    (fun Z ys m _ _ h _ _ hW1' => by
      have e7 := slot_val h (j := 7) rfl
      have e26 := slot_val h (j := 26) rfl
      simp only [Atom.ev, e7, e26]
      rw [cast_add]
      refine fit_of_le ?_ hW1'
      have : (tbl (nPv D n K) (lwordPos (n + K + 3) (n + K) (pF n K) (pD n K))).length =
          n + K + 3 + (gsP D n K).length := length_tbl _ _
      omega)
  have b26 := twin_bind_slotW (Q := True) (S := S.take 26) (s := .val ((gsP D n K).length : ℤ))
    .div (a := .var 23) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) b27
    (fun ys m _ _ h => by
      have e23 := slot_val h (j := 23) rfl
      simp only [Slot.ok, Atom.ev, e23, length_encGtL]
      exact div3 _)
    (fun Z ys m hl _ h _ hE _ => by
      have e23 := slot_val h (j := 23) rfl
      simp only [Atom.ev, e23, length_encGtL]
      rw [div3]
      exact fit_of_env hE (j := 23) (by omega)
        (by rw [e23, length_encGtL, Int.natAbs_natCast]; omega))
  -- 23: the compiled program
  have cL := twin_call_slot (Q := True) (S := S.take 23) (d := 23)
    (args := [.var 7, .lit 1, .var 22, .var 20])
    (TW4L.IsTwin.exists (α := ℕ) fun a => hL (n + K + 3) 1 (lportProg n K D) a)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      obtain ⟨a22, e22, h22⟩ := slot_tab h (j := 22) rfl
      have e20 := slot_val h (j := 20) rfl
      refine ⟨a22, ?_, h22, lportProg_ok n K D, hW1⟩
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e7, e22, e20, Nat.add_zero,
        Nat.cast_one])
    (by omega) (by simp [Atom.lmax]) hBc
  have m23 := twin_mat_slotV (k := 23) (Q := True) (S := S.take 23) (v := encGtL (gsP D n K)) cL b26
  -- 20: the program as a template
  have cT := twin_call_slot (Q := True) (S := S.take 20) (d := 20)
    (args := [.var 0, .var 1, .var 2]) (encPtT D n K) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e0, e1, e2])
    (by omega) (by simp [Atom.lmax]) hBc
  have m20 := twin_mat_slotV (k := 20) (Q := True) (S := S.take 20) cT m23
  -- 17, 14, 11: the index tables
  have cR17 := twin_call_slot (Q := True) (S := S.take 17) (d := 17)
    (args := [.var 7, .var 9, .var 10]) (rangeT_twin (n + K + 3) (lptG n K) (pT n K) le_rfl)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      have e9 := slot_val h (j := 9) rfl
      have e10 := slot_val h (j := 10) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e7, e9, e10])
    (by omega) (by simp [Atom.lmax]) hBc
  have m17 := twin_mat_slotV (k := 17) (Q := True) (S := S.take 17) cR17 m20
  have cR14 := twin_call_slot (Q := True) (S := S.take 14) (d := 14)
    (args := [.var 6, .lit 3, .var 10]) (rangeT_twin (n + K) 3 (pT n K) (by unfold pT; omega))
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e6 := slot_val h (j := 6) rfl
      have e10 := slot_val h (j := 10) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e6, e10, Nat.cast_ofNat])
    (by omega) (by simp [Atom.lmax]) hBc
  have m14 := twin_mat_slotV (k := 14) (Q := True) (S := S.take 14) cR14 m17
  have cR11 := twin_call_slot (Q := True) (S := S.take 11) (d := 11)
    (args := [.lit 0, .var 6, .var 10]) (rangeT_twin 0 (n + K) (pT n K) (by unfold pT; omega))
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e6 := slot_val h (j := 6) rfl
      have e10 := slot_val h (j := 10) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e6, e10, Nat.cast_zero])
    (by omega) (by simp [Atom.lmax]) hBc
  have m11 := twin_mat_slotV (k := 11) (Q := True) (S := S.take 11) cR11 m14
  -- 10 .. 6: the sizes
  have b10 := twin_bind_slotW (Q := True) (S := S.take 10) (s := .val ((pT n K : ℕ) : ℤ))
    .add (a := .var 7) (b := .var 9) (by simp [Atom.WS]) (by simp [Atom.WS]) m11
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      have e9 := slot_val h (j := 9) rfl
      simp only [Slot.ok, Atom.ev, e7, e9]
      exact cast_add _ _)
    (fun Z ys m _ _ h _ _ hW1' => by
      have e7 := slot_val h (j := 7) rfl
      have e9 := slot_val h (j := 9) rfl
      simp only [Atom.ev, e7, e9]
      rw [cast_add]
      exact fit_of_le (by simp only [length_encL, List.length_range'] at hW1' ⊢; omega) hW1')
  have b9 := twin_bind_slotW (Q := True) (S := S.take 9) (s := .val ((lptG n K : ℕ) : ℤ))
    .add (a := .var 8) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b10
    (fun ys m _ _ h => by
      have e8 := slot_val h (j := 8) rfl
      simp only [Slot.ok, Atom.ev, e8, Op.app, hG]; push_cast; ring)
    (fun Z ys m _ _ h _ _ hW1' => by
      have e8 := slot_val h (j := 8) rfl
      exact fit_natv (lptG n K) (by simp only [Atom.ev, e8, Op.app, hG]; push_cast; ring)
        (by omega) hW1')
  have b8 := twin_bind_slotW (Q := True) (S := S.take 8) (s := .val ((46 * (n + K + 3) : ℕ) : ℤ))
    .mul (a := .var 7) (b := .lit 46) (by simp [Atom.WS]) (by simp [Atom.WS]) b9
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      simp only [Slot.ok, Atom.ev, e7, Op.app]; push_cast; ring)
    (fun Z ys m _ _ h _ _ hW1' => by
      have e7 := slot_val h (j := 7) rfl
      exact fit_natv (46 * (n + K + 3)) (by simp only [Atom.ev, e7, Op.app]; push_cast; ring)
        (by omega) hW1')
  have b7 := twin_bind_slotW (Q := True) (S := S.take 7) (s := .val ((n + K + 3 : ℕ) : ℤ))
    .add (a := .var 6) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) b8
    (fun ys m _ _ h => by
      have e6 := slot_val h (j := 6) rfl
      simp only [Slot.ok, Atom.ev, e6, Op.app]; push_cast; ring)
    (fun Z ys m _ _ h _ _ hW1' => by
      have e6 := slot_val h (j := 6) rfl
      exact fit_natv (n + K + 3) (by simp only [Atom.ev, e6, Op.app]; push_cast; ring)
        (by omega) hW1')
  have b6 := twin_bind_slotW (Q := True) (S := S.take 6) (s := .val ((n + K : ℕ) : ℤ))
    .add (a := .var 1) (b := .var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b7
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      simp only [Slot.ok, Atom.ev, e1, e2]
      exact cast_add _ _)
    (fun Z ys m _ _ h _ _ hW1' => by
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      simp only [Atom.ev, e1, e2]
      rw [cast_add]
      exact fit_of_le (by omega) hW1')
  refine TW4L.IsTwin.monoP b6 (fun ys m _ hp => ⟨trivial, ?_⟩)
    (fun _ _ _ _ => (congrArg (encCz z) (port0_map n K D neg ν)).symm) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => ?_)
  · obtain ⟨hys, hν⟩ := hp
    subst hys
    exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, hν⟩, trivial⟩
  · clear cR b42 cQ m39 h38 cO m35 cE m32 b31 cW m28 b27 b26 cL m23 cT m20 cR17 m17 cR14 m14 cR11
      m11 b10 b9 b8 b7 b6 hav
    have hg : (encGtL (gsP D n K)).length ≤
        CL * (1 + (encLEs (lportProg n K D)).length + 1) * (n + K + 3 + 1) ^ 2 :=
      out_len_le (hL (n + K + 3) 1 (lportProg n K D) 0)
        (xs := [((n + K + 3 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ),
          ((encLEs (lportProg n K D)).length : ℤ)])
        (m := ⟨[], encLEs (lportProg n K D)⟩) rfl ⟨rfl, heapAt_zero _, lportProg_ok n K D, hW1⟩ rfl
    rw [length_encGtL] at hg
    have hc := length_cPt_le D n K neg
    have hs : (TwinRC.encPr [(opv neg, 0)]).length = 2 := rfl
    have hlo : [(opv neg, 0)].length = 1 := rfl
    have hnP : nPv D n K = n + K + 3 + (gsP D n K).length := rfl
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
      port_arith (P := (1 + CL + CW + CO + CP) ^ 2 * (n + K + z + 1) ^ 2) (CW := CW) (CO := CO)
        (CP := CP) (z := z) (lo := [(opv neg, 0)].length) (NP := nPv D n K) rfl hlE rfl hg rfl hc
    clear hL hW hO hQ hg hc
    simp only [length_encGtL, length_tbl, length_encC, length_encL, List.length_map,
      List.length_range']
    rw [show 10000000 * (1 + CL + CW + CO + CP) ^ 2 * (n + K + z + 1) ^ 2 =
      10000000 * ((1 + CL + CW + CO + CP) ^ 2 * (n + K + z + 1) ^ 2) from Nat.mul_assoc _ _ _]
    omega
  · have := Nat.le_self_pow two_ne_zero (1 + CL + CW + CO + CP)
    omega

end TW4

end TwinLX

end LinearQuerySynthesis
