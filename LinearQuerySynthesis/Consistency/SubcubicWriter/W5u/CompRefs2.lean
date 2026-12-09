import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivAll
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompRefs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`take_min_eq`, `qrP`, `qr_pt`, `quotRefs_twin_pf`, `rpP`, `rp_pt`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot

theorem take_min_eq {α : Type} (l : List α) (B : ℕ) : l.take (min l.length B) = l.take B := by
  apply List.ext_getElem (by simp; omega)
  intro t h1 h2
  simp

/-- The program of `quotRefs_twin_pf`: the primitive and its output word to the heap, then
`base + min x (width d + |prim|)` for the first `B` output wires. -/
def qrP (Tp To : LProg) : LProg :=
  matP 4 (shiftP (Tp.call 2 4 [.var 1, .var 2]) 4 1)
    (matP 7 (shiftP (To.call 2 7 [.var 1, .var 2]) 7 1)
      (.bind .mul (.var 1) (.lit 11) (.bind .add (.var 10) (.lit 1) (.bind .div (.var 4) (.lit 3)
        (.bind .add (.var 11) (.var 12) (.bind .monus (.var 7) (.var 3) (.bind .monus (.var 7) (.var 14)
          (.loop (.var 15) (portB 16 9 13 0)))))))))

/-- `qrP` at one argument list, the two twins and their outputs abstract. -/
theorem qr_pt (Tp To : LProg) (Cp Co base d m B g : ℕ) (v1 : List ℤ) (l : List ℕ)
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)]) (fun _ _ => v1)
      (fun _ => Cp * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + Cp))
    (ho : IsTwin To 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)]) (fun _ _ => encL l)
      (fun _ => Co * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + Co))
    (lv1 : v1.length = 3 * g) (lp : 3 * g ≤ Cp * (d + 1) ^ 2) (lo : l.length ≤ Co * (d + 1) ^ 3) :
    PT (qrP Tp To) [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)] (fun _ => True)
      (encL ((l.map (WiredProduct.port base (11 * d + 1 + g))).take B))
      ((8 * Cp + 22 * Co + 40) * (d + 1) ^ 3)
      ((base + 4 * m + B + (8 * Cp + 22 * Co + 40) * (d + 1) ^ 3).size + (8 * Cp + 22 * Co + 40)) := by
  set C := 8 * Cp + 22 * Co + 40 with hCdef
  set Bq := (base + 4 * m + B + C * (d + 1) ^ 3).size + C with hBq
  have d3 : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have d1 : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + 4 * m + B + C * (d + 1) ^ 3 → x < 2 ^ Z := fun Z x hZ hx =>
    lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) hZ)
  have lv2 : (encL l).length = l.length := by simp [encL]
  have c1 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)]) (Q := fun _ => True) hp
    [.var 1, .var 2] rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
  refine pt_mono (pt_mat_w5u (WB := Co * (d + 1) ^ 3 + 7 * (encL l).length +
      (1 + (1 + (1 + (1 + (1 + (1 + (2 + 14 * min l.length B))))))) + 10) (BB := Bq)
    hmono_true c1 (fun ag => ?_)) ?_ ?_
  · have c2 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)] ++
        [(v1.length : ℤ), ((ag + v1.length : ℕ) : ℤ), (ag : ℤ)])
      (Q := fun mm => True ∧ HeapAt mm ag v1) ho
      [.var 1, .var 2] rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
    refine pt_mono (pt_mat_w5u (WB := 1 + (1 + (1 + (1 + (1 + (1 + (2 + 14 * min l.length B))))))) (BB := Bq)
      (hmono_and hmono_true (hmono_heapAt _ _)) c2 (fun ao => ?_)) (le_of_eq rfl) ?_
    · have hQ : ∀ mm, ((True ∧ HeapAt mm ag v1) ∧ HeapAt mm ao (encL l)) → HeapAt mm ao (encL l) :=
        fun _ h => h.2
      refine pt_bind .mul (.var 1) (.lit 11) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((11 * d : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z (11 * d) hZ (by nlinarith); simp; omega)
      refine pt_bind .add (.var 10) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((11 * d + 1 : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z (11 * d + 1) hZ (by nlinarith); simp; omega)
      refine pt_bind .div (.var 4) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (g : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, lv1]; push_cast; omega) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z g hZ (by nlinarith); simp; omega)
      refine pt_bind .add (.var 11) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((11 * d + 1 + g : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z (11 * d + 1 + g) hZ (by nlinarith); simp; omega)
      refine pt_bind .monus (.var 7) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((l.length - B : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, lv2]; omega) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z l.length hZ (by nlinarith); simp; omega)
      refine pt_bind .monus (.var 7) (.var 14) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((min l.length B : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, lv2]; omega) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z l.length hZ (by nlinarith); simp; omega)
      refine pt_eq (portLoop_pt' _ 16 9 13 0 15 (by simp) (by simp) (by simp) (by simp) (by simp) ao
        (11 * d + 1 + g) base (min l.length B) (by simp) (by simp) (by simp) (by simp) l _
        (hmono_and (hmono_and hmono_true (hmono_heapAt _ _)) (hmono_heapAt _ _)).stableM hQ
        (Nat.min_le_left _ _) Bq (fun Z hZ => hsz Z _ hZ (by nlinarith))) ?_
      rw [show l.length = (l.map (WiredProduct.port base (11 * d + 1 + g))).length by simp, take_min_eq]
    · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      refine max_le (max_le (le_trans (Nat.add_le_add (size_mono (by nlinarith)) (by omega)) le_rfl)
        (Nat.zero_le _)) le_rfl
  · have h1 : Cp * (d + 1) ^ 2 ≤ Cp * (d + 1) ^ 3 := Nat.mul_le_mul_left _ d3
    have h2 : min l.length B ≤ Co * (d + 1) ^ 3 := (Nat.min_le_left _ _).trans lo
    have h3 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [lv1, lv2]
    nlinarith [h1, h2, h3, lp, lo]
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    refine max_le (max_le (le_trans (Nat.add_le_add (size_mono (by nlinarith)) (by omega)) le_rfl)
      (Nat.zero_le _)) le_rfl

theorem quotRefs_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (base d m B : ℕ) (ws : List ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
      (fun _ _ => encL (WiredPhaseQuot.refs base d m B ws))
      (fun _ => C * (d + 1) ^ 3)
      (fun _ => (base + 4 * m + B + C * (d + 1) ^ 3).size + C) := by
  obtain ⟨Tp, Cp, hp⟩ := DivZ.check_quotPrim_twin
  obtain ⟨To, Co, ho⟩ := DivZ.check_quotOut_twin
  refine ⟨qrP Tp To, 8 * Cp + 22 * Co + 40, fun base d m B ws => ?_⟩
  have lp := twin_out_len (hp d m) (xs := [(d : ℤ), (m : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  have lo := twin_out_len (ho d m) (xs := [(d : ℤ), (m : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  rw [encGtL_len] at lp
  simp only [encL, List.length_map] at lo
  have key := qr_pt Tp To Cp Co base d m B (WiredPhaseQuot.prim d m).length _ (WiredPhaseQuot.out d m)
    (hp d m) (ho d m) (encGtL_len _) lp lo
  have e : WiredPhaseQuot.refs base d m B ws =
      ((WiredPhaseQuot.out d m).map (WiredProduct.port base (11 * d + 1 + (WiredPhaseQuot.prim d m).length))).take B := by
    simp only [WiredPhaseQuot.refs, WiredPhaseQuot.pins, WiredScreen.resize_length, SignedDivision.width]
  rw [e]
  exact weaken key (fun xs _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

/-- The program of `remPins_twin_pf`: the address kernel and its output word to the heap, then
`base + min x (|r| + |kernel|)` for every output wire. -/
def rpP (Tp To : LProg) : LProg :=
  matP 4 (shiftP (Tp.call 2 4 [.var 1, .var 2]) 4 1)
    (matP 7 (shiftP (To.call 2 7 [.var 1, .var 2]) 7 1)
      (.bind .div (.var 4) (.lit 3) (.bind .add (.var 3) (.var 10) (.loop (.var 7) (portB 12 9 11 0)))))

theorem rp_pt (Tp To : LProg) (Cp Co base d m r g : ℕ) (v1 : List ℤ) (l : List ℕ)
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)]) (fun _ _ => v1)
      (fun _ => Cp * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + Cp))
    (ho : IsTwin To 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)]) (fun _ _ => encL l)
      (fun _ => Co * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + Co))
    (lv1 : v1.length = 3 * g) (lp : 3 * g ≤ Cp * (d + 1) ^ 2) (lo : l.length ≤ Co * (d + 1) ^ 3) :
    PT (rpP Tp To) [(base : ℤ), (d : ℤ), (m : ℤ), (r : ℤ)] (fun _ => True)
      (encL (l.map (WiredProduct.port base (r + g))))
      ((8 * Cp + 22 * Co + 40) * (d + 1) ^ 3)
      ((base + 4 * m + r + (8 * Cp + 22 * Co + 40) * (d + 1) ^ 3).size + (8 * Cp + 22 * Co + 40)) := by
  set C := 8 * Cp + 22 * Co + 40 with hCdef
  set Bq := (base + 4 * m + r + C * (d + 1) ^ 3).size + C with hBq
  have d3 : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have d1 : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + 4 * m + r + C * (d + 1) ^ 3 → x < 2 ^ Z := fun Z x hZ hx =>
    lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) hZ)
  have lv2 : (encL l).length = l.length := by simp [encL]
  have c1 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (r : ℤ)]) (Q := fun _ => True) hp
    [.var 1, .var 2] rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
  refine pt_mono (pt_mat_w5u (WB := Co * (d + 1) ^ 3 + 7 * (encL l).length +
      (1 + (1 + (2 + 14 * l.length))) + 10) (BB := Bq)
    hmono_true c1 (fun ag => ?_)) ?_ ?_
  · have c2 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (r : ℤ)] ++
        [(v1.length : ℤ), ((ag + v1.length : ℕ) : ℤ), (ag : ℤ)])
      (Q := fun mm => True ∧ HeapAt mm ag v1) ho
      [.var 1, .var 2] rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
    refine pt_mono (pt_mat_w5u (WB := 1 + (1 + (2 + 14 * l.length))) (BB := Bq)
      (hmono_and hmono_true (hmono_heapAt _ _)) c2 (fun ao => ?_)) (le_of_eq rfl) ?_
    · have hQ : ∀ mm, ((True ∧ HeapAt mm ag v1) ∧ HeapAt mm ao (encL l)) → HeapAt mm ao (encL l) :=
        fun _ h => h.2
      refine pt_bind .div (.var 4) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (g : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, lv1]; push_cast; omega) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z g hZ (by nlinarith); simp; omega)
      refine pt_bind .add (.var 3) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((r + g : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z (r + g) hZ (by nlinarith); simp; omega)
      refine pt_eq (portLoop_pt' _ 12 9 11 0 7 (by simp) (by simp) (by simp) (by simp) (by simp) ao
        (r + g) base l.length (by simp) (by simp) (by simp) (by simp [lv2]) l _
        (hmono_and (hmono_and hmono_true (hmono_heapAt _ _)) (hmono_heapAt _ _)).stableM hQ
        le_rfl Bq (fun Z hZ => hsz Z _ hZ (by nlinarith))) ?_
      rw [show l.length = (l.map (WiredProduct.port base (r + g))).length by simp, List.take_length]
    · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      refine max_le (max_le (le_trans (Nat.add_le_add (size_mono (by nlinarith)) (by omega)) le_rfl)
        (Nat.zero_le _)) le_rfl
  · have h1 : Cp * (d + 1) ^ 2 ≤ Cp * (d + 1) ^ 3 := Nat.mul_le_mul_left _ d3
    have h3 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [lv1, lv2]
    nlinarith [h1, h3, lp, lo]
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    refine max_le (max_le (le_trans (Nat.add_le_add (size_mono (by nlinarith)) (by omega)) le_rfl)
      (Nat.zero_le _)) le_rfl

theorem remPins_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (base d m : ℕ) (r : List ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (r.length : ℤ)])
      (fun _ _ => encL (remPins base d m r))
      (fun _ => C * (d + 1) ^ 3)
      (fun _ => (base + 4 * m + r.length + C * (d + 1) ^ 3).size + C) := by
  obtain ⟨Tp, Cp, hp⟩ := DivZ.check_remBody_twin
  obtain ⟨To, Co, ho⟩ := DivZ.check_remOut_twin
  refine ⟨rpP Tp To, 8 * Cp + 22 * Co + 40, fun base d m r => ?_⟩
  have lp := twin_out_len (hp d m) (xs := [(d : ℤ), (m : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  have lo := twin_out_len (ho d m) (xs := [(d : ℤ), (m : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  rw [encGtL_len] at lp
  simp only [encL, List.length_map] at lo
  have key := rp_pt Tp To Cp Co base d m r.length (remBody d m).length _ (AddressKernel.output d m m 1 3)
    (hp d m) (ho d m) (encGtL_len _) lp lo
  exact weaken key (fun xs _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

