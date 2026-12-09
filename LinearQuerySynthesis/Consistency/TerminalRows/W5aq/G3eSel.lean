import LinearQuerySynthesis.Consistency.TerminalRows.W5aq.SelPt
set_option autoImplicit false

/-!
The selected words are the output wires themselves (`encWords_coord`), so the value is
`encCirc sel` with the target `encWords` form of its outputs.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP TwinRC

/--
 **(e2), explicit constants, relative to the twins** (stronger form of `sel_twin_W5aq`): one program
`SelTwin.selProg TT TA`, work `(2000 + 26 CT + 11 CA) (termSize + 1)^3`, for every selector of at most
`colBits C` wires.
-/
theorem sel_twin_of {TT TA : LProg} {CT CA : ℕ} (hT : SelTwin.TableSpec TT CT) (hA : SelTwin.AffSpec TA CA)
    (hO : SelTwin.OutSpec) : ∀ (C : OracleRecords.Config) (es : ℕ → ℕ) (base : ℕ)
    (idx : List ℕ) (aJ : ℕ), idx.length ≤ RecordTerminalLeaf.colBits C →
    IsTwin (SelTwin.selProg TT TA) 12 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (aJ : ℤ), (idx.length : ℤ)] ∧
        HeapAt m aJ (encL idx))
      (fun _ _ => encGtL (RecordTerminalColumn.selection (RecordTerminalLeaf.mat C es) (es 0 + 4)
          (RecordTerminalLeaf.zP C es) base idx).code ++
        encWords (2 * C.d₀) (RecordTerminalColumn.coord (RecordTerminalColumn.selection
          (RecordTerminalLeaf.mat C es) (es 0 + 4) (RecordTerminalLeaf.zP C es) base idx).out (es 0 + 4)))
      (fun _ => (2000 + 26 * CT + 11 * CA) * (termSize C es + 1) ^ 3)
      (fun _ => (base + (2000 + 26 * CT + 11 * CA) * (termSize C es + 1) ^ 3).size +
        (2000 + 26 * CT + 11 * CA) * (termSize C es + 1)) := by
  intro C es base idx aJ hk
  -- the value: `selection = emit` on the rows of the canonical array, the words are the wires
  have hz : RecordTerminalLeaf.zP C es = 0 := TermTwin.num_z _ _ _
  have hsel : RecordTerminalColumn.selection (RecordTerminalLeaf.mat C es) (es 0 + 4) (RecordTerminalLeaf.zP C es)
      base idx = RecordTerminalTable.emit base (SelTwin.rowF C.d₀ (AssembledBit.W C) (es 0)) idx := by
    rw [hz]; rfl
  have hrowL : ∀ i, (SelTwin.rowF C.d₀ (AssembledBit.W C) (es 0) i).length = 2 * C.d₀ * (es 0 + 4) :=
    fun i => SelTwin.row_length _ _ _ _
  have hout : (RecordTerminalTable.emit base (SelTwin.rowF C.d₀ (AssembledBit.W C) (es 0)) idx).out.length =
      2 * C.d₀ * (es 0 + 4) := by
    rw [hO base _ _ idx (fun i _ => hrowL i)]
    split
    · exact hrowL 0
    · simp
  rw [hsel, SelTwin.encWords_coord _ _ _ hout]
  -- sizes
  set N := termSize C es + 1 with hN
  set c := 2000 + 26 * CT + 11 * CA with hc
  have hN1 : 1 ≤ N := by omega
  have hd : C.d₀ ≤ N := by simp only [hN, termSize]; omega
  have hd1 : 1 ≤ C.d₀ := C.positive
  have he4 : es 0 + 4 ≤ 5 * N := by simp only [hN, termSize]; omega
  have hWd : AssembledBit.W C ≤ N := by simp only [hN, termSize]; omega
  have hDL : C.d₀ + C.L ≤ N := by simp only [hN, termSize]; omega
  have hK : 2 ^ idx.length ≤ 2 * N :=
    (Nat.pow_le_pow_right (by norm_num) hk).trans ((SelTwin.two_pow_clog_le _ (by omega)).trans (by omega))
  have hkK : idx.length ≤ 2 * N := (Nat.lt_two_pow_self (n := idx.length)).le.trans hK
  have hN2 : N ≤ N ^ 2 := by nlinarith
  have hN3 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hw : 2 * C.d₀ * (es 0 + 4) ≤ 10 * N ^ 2 := by
    calc 2 * C.d₀ * (es 0 + 4) ≤ 2 * N * (5 * N) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) he4
      _ = 10 * N ^ 2 := by ring
  have hdU : C.d₀ * (es 0 + 4) + 1 ≤ 6 * N ^ 2 := by
    have : C.d₀ * (es 0 + 4) ≤ N * (5 * N) := Nat.mul_le_mul hd he4
    have e : N * (5 * N) = 5 * N ^ 2 := by ring
    omega
  have a1 : C.d₀ * C.d₀ * (es 0 + 4) + 1 ≤ 6 * N ^ 3 := by
    have : C.d₀ * C.d₀ * (es 0 + 4) ≤ N * N * (5 * N) := Nat.mul_le_mul (Nat.mul_le_mul hd hd) he4
    have e : N * N * (5 * N) = 5 * N ^ 3 := by ring
    have : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have a2 : C.d₀ * (C.d₀ * (2 * (es 0 + 4))) ≤ 10 * N ^ 3 := by
    calc C.d₀ * (C.d₀ * (2 * (es 0 + 4))) ≤ N * (N * (2 * (5 * N))) :=
          Nat.mul_le_mul hd (Nat.mul_le_mul hd (Nat.mul_le_mul_left 2 he4))
      _ = 10 * N ^ 3 := by ring
  have a3 : 108 * 2 ^ idx.length * (C.d₀ * (es 0 + 4) + 1) ≤ 1296 * N ^ 3 := by
    calc 108 * 2 ^ idx.length * (C.d₀ * (es 0 + 4) + 1) ≤ 108 * (2 * N) * (6 * N ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 108 hK) hdU
      _ = 1296 * N ^ 3 := by ring
  have a4 : 2 ^ idx.length * (2 * C.d₀ * (es 0 + 4)) ≤ 20 * N ^ 3 := by
    calc 2 ^ idx.length * (2 * C.d₀ * (es 0 + 4)) ≤ (2 * N) * (10 * N ^ 2) := Nat.mul_le_mul hK hw
      _ = 20 * N ^ 3 := by ring
  have a5 : CT * 2 ^ idx.length * (idx.length + 2 * C.d₀ * (es 0 + 4) + 1) ≤ 26 * (CT * N ^ 3) := by
    have h1 : idx.length + 2 * C.d₀ * (es 0 + 4) + 1 ≤ 13 * N ^ 2 := by omega
    calc CT * 2 ^ idx.length * (idx.length + 2 * C.d₀ * (es 0 + 4) + 1) ≤ CT * (2 * N) * (13 * N ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left CT hK) h1
      _ = 26 * (CT * N ^ 3) := by ring
  have a6 : CA * (2 * C.d₀ * (es 0 + 4) + 1) ≤ 11 * (CA * N ^ 3) := by
    have h1 : 2 * C.d₀ * (es 0 + 4) + 1 ≤ 11 * N ^ 3 := by omega
    calc CA * (2 * C.d₀ * (es 0 + 4) + 1) ≤ CA * (11 * N ^ 3) := Nat.mul_le_mul_left CA h1
      _ = 11 * (CA * N ^ 3) := by ring
  have hcN3 : c * N ^ 3 = 2000 * N ^ 3 + 26 * (CT * N ^ 3) + 11 * (CA * N ^ 3) := by rw [hc]; ring
  have hcN : 2000 * N + CT + CA ≤ c * N := by
    have : CT + CA ≤ (26 * CT + 11 * CA) * N := by nlinarith
    have e : c * N = 2000 * N + (26 * CT + 11 * CA) * N := by rw [hc]; ring
    omega
  have hcap : RecordRoot.cap C.d₀ (AssembledBit.W C) (es 0) ≤ 14 * N ^ 3 := by
    rw [RecordRoot.length_formula]
    have : 2 * C.d₀ * C.d₀ * (es 0 + 4) = 2 * (C.d₀ * C.d₀ * (es 0 + 4)) := by ring
    omega
  have hsz : ∀ x, x ≤ base + c * N ^ 3 → x.size ≤ (base + c * N ^ 3).size := fun x hx => Nat.size_le_size hx
  have h3w : 3 * (2 * C.d₀ * (es 0 + 4)) * 2 ^ idx.length = 3 * (2 ^ idx.length * (2 * C.d₀ * (es 0 + 4))) := by
    ring
  have h3w' : 3 * (2 * C.d₀ * (es 0 + 4)) * (2 ^ idx.length - 2) ≤
      3 * (2 ^ idx.length * (2 * C.d₀ * (es 0 + 4))) := by
    rw [← h3w]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  refine IBC.LP.TW5.pt_mono (SelTwin.sel_pt_gen hT hA hO C.d₀ C.L C.Q C.K₁ C.K₂ C.prec C.Bbits (es 0)
    (AssembledBit.W C) base aJ ((base + c * N ^ 3).size + c * N) idx ?_ ?_ ?_ ?_ ?_) ?_ le_rfl
  · have := hsz _ (show RecordRoot.cap C.d₀ (AssembledBit.W C) (es 0) ≤ base + c * N ^ 3 by omega)
    omega
  · omega
  · have := hsz (base + 3 * (2 * C.d₀ * (es 0 + 4)) * 2 ^ idx.length + 2 ^ idx.length + idx.length)
      (by omega)
    omega
  · have := hsz (base + 3 * (2 * C.d₀ * (es 0 + 4)) * (2 ^ idx.length - 2) + 2 + 3 * (2 * C.d₀ * (es 0 + 4)))
      (by omega)
    omega
  · have h1 := Nat.lt_size_self (base + c * N ^ 3)
    have h2 : 2 ^ (base + c * N ^ 3).size ≤ 2 ^ ((base + c * N ^ 3).size + c * N) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · unfold SelTwin.selW
    omega

/-- **(e2) The column selection** at the first wire `base` with the selector wires `idx` (on the heap):
its gates, then the `2 d₀` selected column words of width `es 0 + 4`. In the terminal, `base = base₆`,
`idx = jP`, and the selection is `RecordTerminalLeaf.sel`, its words `RecordTerminalLeaf.cols`. -/
theorem sel_twin_W5aq : ∃ (T : LProg) (c j : ℕ), ∀ (C : OracleRecords.Config) (es : ℕ → ℕ) (base : ℕ)
    (idx : List ℕ) (aJ : ℕ), idx.length = RecordTerminalLeaf.colBits C →
    IsTwin T 12 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (aJ : ℤ), (idx.length : ℤ)] ∧
        HeapAt m aJ (encL idx))
      (fun _ _ => encGtL (RecordTerminalColumn.selection (RecordTerminalLeaf.mat C es) (es 0 + 4)
          (RecordTerminalLeaf.zP C es) base idx).code ++
        encWords (2 * C.d₀) (RecordTerminalColumn.coord (RecordTerminalColumn.selection
          (RecordTerminalLeaf.mat C es) (es 0 + 4) (RecordTerminalLeaf.zP C es) base idx).out (es 0 + 4)))
      (fun _ => c * (termSize C es + 1) ^ j)
      (fun _ => (base + c * (termSize C es + 1) ^ j).size + c * (termSize C es + 1)) := by
  obtain ⟨TT, CT, hT⟩ := GateTwin.table_twin
  obtain ⟨TA, CA, hA⟩ := GateTwin.affine_twin
  exact ⟨SelTwin.selProg TT TA, 2000 + 26 * CT + 11 * CA, 3,
    fun C es base idx aJ hk => sel_twin_of hT hA GateTwin.table_out C es base idx aJ hk.le⟩

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

