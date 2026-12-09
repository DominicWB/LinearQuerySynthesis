import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2PayA

set_option autoImplicit false

/-! Supporting definitions and lemmas (`callK`, `lit_ok`, `ws_id_lit`, `ws_id_var`, `lits_ok`, `size_mono_le`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload

/-- **A call with constant output, work and fit.** -/
theorem callK {T : LProg} {k' d : ℕ} {preT : List ℤ → Mem → Prop} {o : List ℤ} {WT BT : ℕ}
    {args : List Atom} (h : IsTwin T k' preT (fun _ _ => o) (fun _ => WT) (fun _ => BT))
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS d) (pre' : List ℤ → Mem → Prop)
    (hpre : ∀ ys m, ys.length = d → pre' ys m → preT (argVals ys args) m)
    (W B : ℕ) (hW : WT ≤ W) (hB : ∀ Z, B ≤ Z → BT ≤ Z ∧ ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k' d args) d pre' (fun _ _ => o) (fun _ => W) (fun _ => B) :=
  h.callT hk hargs pre' hpre _ _ (fun _ _ _ _ => hW) (fun Z _ _ _ _ hBZ => hB Z hBZ)

theorem lit_ok {Z : ℕ} {k : ℕ} (hk : k < 8) (hZ : 3 ≤ Z) : (Atom.lit (k : ℤ)).Lit Z := by
  show ((k : ℤ)).natAbs < 2 ^ Z
  have : 2 ^ 3 ≤ 2 ^ Z := Nat.pow_le_pow_right (by decide) hZ
  simp only [Int.natAbs_natCast]; omega

theorem ws_id_lit {a d k : ℕ} (h : a ≤ d) : ∀ x ∈ idArgs a ++ [Atom.lit (k : ℤ)], x.WS d := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · have := idArgs_ws (k := a) (e := d - a) x hx
    rwa [show a + (d - a) = d by omega] at this
  · simp at hx; subst hx; trivial

theorem ws_id_var {a d v : ℕ} (h : a ≤ d) (hv : v < d) (extra : List Atom)
    (he : ∀ x ∈ extra, x.WS d) : ∀ x ∈ idArgs a ++ (Atom.var v :: extra), x.WS d := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · have := idArgs_ws (k := a) (e := d - a) x hx
    rwa [show a + (d - a) = d by omega] at this
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hv
    · exact he x hx

theorem lits_ok {Z : ℕ} {a : ℕ} {extra : List Atom} (hx : ∀ x ∈ extra, x.Lit Z) :
    ∀ x ∈ idArgs a ++ extra, x.Lit Z := by
  intro x hx'
  rcases List.mem_append.1 hx' with h | h
  · simp only [idArgs, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; trivial
  · exact hx x h

theorem size_mono_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h


end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis

