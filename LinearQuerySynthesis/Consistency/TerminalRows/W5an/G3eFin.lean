import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.Main
import LinearQuerySynthesis.Consistency.TerminalRows.W5aq.G3eSel
import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.Connector
import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eAsm
set_option autoImplicit false

/-!
# Assembled terminal-leaf twins (`terminal_twin_v3_pf`, `terminalC_machine_v3_pf`, `termSize_poly_pf`)

* `TermTwin.terminal_twin_v3_pf`: generic terminal-leaf twin under `C.Q = 2 ^ C.prec`, assembled via
  `TermAsm.core` from `pre_twin_W5ap`, `sel_twin_W5aq`, `stack_twin_joined`, `GateTwin.mask_twin`, and
  `GateTwin.affine_twin`;
* `SubcubicFile.terminalC_machine_v3_pf`: machine-level terminal-leaf writer at `final C₀ n p` via
  `comp_spec` and `final_Q_pow`;
* `SubcubicFile.termSize_poly_pf`: polynomial envelope for `termSize` from `final_Q_pow` and
  `final_d0_le` (`d₀ ≤ 2^30`, `PublicDepth.terminal`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP WiredChain

/-- **Generic terminal-leaf twin (`terminal_twin_v3_pf`)** under `C.Q = 2 ^ C.prec`. -/
theorem terminal_twin_v3_pf : ∃ (T : LProg) (c j : ℕ), ∀ (C : OracleRecords.Config) (es : ℕ → ℕ),
    C.Q = 2 ^ C.prec →
    IsTwin T 9 (fun xs _ => xs = termArgs C es) (fun _ _ => encCirc (RecordTerminalLeaf.circuit C es))
      (fun _ => c * (termSize C es + 1) ^ j) (fun _ => c * (termSize C es + 1)) := by
  obtain ⟨T1, c1, j1, h1⟩ := pre_twin_W5ap
  obtain ⟨T2, c2, j2, h2⟩ := sel_twin_W5aq
  obtain ⟨T3, c3, j3, h3⟩ := stack_twin_joined
  obtain ⟨TM, cM, hM⟩ := GateTwin.mask_twin
  obtain ⟨TA, cA, hA⟩ := GateTwin.affine_twin
  refine ⟨TermAsm.Pg T1 T2 T3 TM TA, (15 * c1 + 15 * c2 + 29 * c3 + cM + cA + 73) +
    (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1), j1 + j2 + j3 + 3, fun C es hQ => ?_⟩
  exact (TermAsm.core h1 h2 h3 hM hA C es hQ).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end TermTwin

namespace SubcubicFile

open IBC IBC.LP WiredChain TermTwin RecursiveSchedule

/--  **The cost of `terminalC` is a machine cost**. -/
theorem terminalC_machine_v3_pf : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p : ℕ)
    (R : RecordRoot.Recipe (final C₀ n p)) (Z : ℕ) (m : Mem) (s : St),
    c * (termSize (final C₀ n p) (RecordRoot.exponent C₀ n p) + 1) ≤ Z → T.lmax ≤ Z →
    3 + 9 + T.depth < 2 ^ Z → EnvB Z (termArgs (final C₀ n p) (RecordRoot.exponent C₀ n p)) → MemB Z m →
    m.buf.length + c * (termSize (final C₀ n p) (RecordRoot.exponent C₀ n p) + 1) ^ j < 2 ^ Z →
    m.heap.length + c * (termSize (final C₀ n p) (RecordRoot.exponent C₀ n p) + 1) ^ j < 2 ^ Z →
    Inv (termArgs (final C₀ n p) (RecordRoot.exponent C₀ n p)) m s →
    let xs := termArgs (final C₀ n p) (RecordRoot.exponent C₀ n p)
    Inv xs (T.run xs m) ((comp 9 T).run s).val ∧
      (T.run xs m).buf = m.buf ++ encCirc (terminalC R c j Z).val ∧
      ((comp 9 T).run s).val.out = s.out ∧ ((comp 9 T).run s).cost ≤ (terminalC R c j Z).cost := by
  obtain ⟨T, c, j, h⟩ := terminal_twin_v3_pf
  refine ⟨T, c, j, fun C₀ n p R Z m s hB hlit hd hE hM hb hh hI => ?_⟩
  intro xs
  have ht := h (final C₀ n p) (RecordRoot.exponent C₀ n p) (final_Q_pow C₀ n p)
  have hk : xs.length = 9 := rfl
  obtain ⟨hF, -⟩ := ht.fits Z xs m hk rfl hB hE hM hb hh
  obtain ⟨i1, -, i3, i4⟩ := comp_spec Z T 9 xs m s hk ht.ws
    (lit_of_lmax T (lt_of_le_of_lt hlit Nat.lt_two_pow_self)) hd hE hM hI hF
  refine ⟨i1, ht.run xs m hk rfl, i3, le_trans i4 ?_⟩
  exact Nat.mul_le_mul_right _ (ht.work xs m hk rfl)

/-- The terminal dimension is below the cutoff `2^30` (`PublicDepth.terminal`). -/
theorem final_d0_le (C₀ n p : ℕ) : (final C₀ n p).d₀ ≤ 2 ^ 30 := by
  show PublicDepth.d n 0 ≤ PublicDepth.cutoff
  simpa [PublicDepth.d] using PublicDepth.terminal n

/--  **The terminal's parameter size is polynomial**. -/
theorem termSize_poly_pf (C₀ : ℕ) : ∃ K c : ℕ, ∀ n p : ℕ,
    termSize (final C₀ n p) (RecordRoot.exponent C₀ n p) ≤ K * (1 + n + p) ^ c := by
  obtain ⟨hL, -, hK1, hBb, hpr, -, -⟩ := fields_polyN C₀
  obtain ⟨-, hK2, -, -, hW, -⟩ := words_polyN C₀
  obtain ⟨Ke, ce, he⟩ := exponent_polyN C₀
  have hE : PolyN (fun n p _ => RecordRoot.exponent C₀ n p 0) :=
    ⟨Ke, ce, fun n p r => he n p r 0 (Nat.zero_le _)⟩
  obtain ⟨K, c, hKc⟩ := ((((((((hL.add hK1).add hK2).add hpr).add hpr).add hBb).add hE).add hW).add
    (PolyN.const (2 ^ 30 + 1)))
  refine ⟨K, c, fun n p => ?_⟩
  have h := hKc n p 0
  simp only [Nat.add_zero] at h
  have hq : (final C₀ n p).Q.size = (final C₀ n p).prec + 1 := by rw [final_Q_pow, Nat.size_pow]
  have hd := final_d0_le C₀ n p
  unfold termSize
  linarith only [h, hq, hd]

end SubcubicFile

end RandomSubcubic

end LinearQuerySynthesis

