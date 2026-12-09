import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Reloc
set_option autoImplicit false

/-! Supporting definitions and lemmas (`encGtL_flatMap`, `stable_heap1`, `mskB`, `mskP`, `mask_twin`, `muxW_flat`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (encGtL_append)

theorem encGtL_flatMap {α : Type} (g : α → List Gt) : ∀ l : List α,
    encGtL (l.flatMap g) = l.flatMap fun a => encGtL (g a)
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, encGtL_append, encGtL_flatMap g l, List.flatMap_cons]

theorem stable_heap1 (v : List ℤ) (a : ℕ) (l : List ℤ) :
    TW5.Stable (fun xs m => xs = v ∧ HeapAt m a l) :=
  fun _ _ P env h => ⟨h.1, TW5.heapAt_run h.2 P env⟩

/-! ## Masks -/

/-- One step (wire `i` at level 3) over `[flag, a, |ps|]`. -/
def mskB : LProg := .bind .add (.var 1) (.var 3) (.hget (.var 4) (TW5.outs [.lit 2, .var 0, .var 5]))

def mskP : LProg := .loop (.var 2) mskB

theorem mask_twin : ∃ (T : LProg) (C : ℕ), ∀ (flag : ℕ) (ps : List ℕ) (a : ℕ),
    IsTwin T 3 (fun xs m => xs = [(flag : ℤ), (a : ℤ), (ps.length : ℤ)] ∧ HeapAt m a (encL ps))
      (fun _ _ => encGtL (ps.map (Gt.and flag)))
      (fun _ => C * (ps.length + 1)) (fun _ => C) := by
  refine ⟨mskP, 16, fun flag ps a => ?_⟩
  let f : ℕ → List ℤ := fun i => encGt (Gt.and flag (ps.getD i 0))
  have hb : IsTwin mskB 4 (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 3 ∧
      i < ps.length ∧ (xs = [(flag : ℤ), (a : ℤ), (ps.length : ℤ)] ∧ HeapAt m a (encL ps)))
      (fun ys _ => f (ys.getD 3 0).toNat) (fun _ => 9) (fun _ => 16) := by
    refine TW5.ofFits (by simp [mskB, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [mskB, TW5.outs, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨xs, i, rfl, -, hi, rfl, hP⟩)
      | (rintro Z ys m - ⟨xs, i, rfl, -, hi, rfl, hP⟩ hB - hM h1 -)
    all_goals
      have hh := TW5.heapAt_encL hP hi
      have hl := TW5.heapAt_encL_lt hP hi
    · simp only [List.getD_eq_getElem?_getD] at hh
      simp [mskB, LProg.run, Atom.ev, Op.app, TW5.outs_run, hh, f, encGt]
    · simp [mskB, LProg.work, Atom.ev, Op.app, TW5.outs_work]
    · simp only [mskB, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add]
      refine ⟨by have := hM.2.2.2; omega, hl, TW5.outs_fits _ _ _ (by simp; omega)⟩
  have hl := loopF (stable_heap1 _ a _) ps.length (.var 2) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f 9 _ hb
  refine TW5.weaken hl (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => le_refl _)
  show (List.range ps.length).flatMap (fun i => (fun p => encGt (Gt.and flag p)) (ps.getD i 0)) = _
  rw [flatMap_range_getD' (fun p => encGt (Gt.and flag p)) 0 ps]
  simp [encGtL, List.flatMap_map]

/-! ## Multiplexers -/

theorem muxW_flat : ∀ (k c : ℕ) (xs ys : List ℕ), xs.length = ys.length →
    muxW k c xs ys = (List.range xs.length).flatMap fun j => muxW (k + 3 * j) c [xs.getD j 0] [ys.getD j 0]
  | k, c, x :: xs, y :: ys, h => by
    rw [muxW, muxW_flat (k + 3) c xs ys (by simpa using h), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.add_zero, muxW, List.append_nil]
    congr 1
    apply List.flatMap_congr
    intro j _
    rw [show k + 3 * (j + 1) = k + 3 + 3 * j by ring]
  | _, _, [], [], _ => by simp [muxW]
  | _, _, [], _ :: _, h => by simp at h
  | _, _, _ :: _, [], h => by simp at h


/-! ## Links -/

/-- **Constant writes** as a twin. -/
theorem outs_twin {k : ℕ} (as : List Atom) (has : ∀ a ∈ as, a.WS k) (pre : List ℤ → Mem → Prop) :
    IsTwin (TW5.outs as) k pre (fun xs _ => as.map (Atom.ev xs)) (fun _ => 2 * as.length)
      (fun _ => TW5.argsLmax as) :=
  TW5.ofFits (TW5.outs_ws as has) (fun xs m _ _ => by rw [TW5.outs_run])
    (fun xs m _ _ => by rw [TW5.outs_work]) (fun Z xs m _ _ _ _ _ h1 _ => TW5.outs_fits xs as m (by omega))
    (fun _ => by rw [TW5.outs_lmax])

theorem move_eq (b : ℕ) (g : Gt) : WiredProduct.move b g = g.reloc (relocT [] b) := by
  have h : ∀ i, relocT [] b i = b + i := fun i => by
    rw [relocT_ge (by simp)]; simp; omega
  cases g <;> simp [WiredProduct.move, Gt.reloc, h]

/-- One pin (`i` at level 5) over `[b, aP, |pins|, aG, |gs|]`: `copyPin`. -/
def cpB : LProg := .bind .add (.var 1) (.var 5) (.hget (.var 6) (TW5.outs [.lit 2, .var 7, .var 7]))

def linkP (TR : LProg) : LProg :=
  .seq (.loop (.var 2) cpB)
    (.seq (TR.call 5 5 [.lit 0, .lit 0, .var 0, .var 3, .var 4]) (TW5.outs [.lit 0, .lit 0, .lit 0]))

theorem link_twin : ∃ (T : LProg) (C : ℕ), ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ),
    (∀ g ∈ gs, g.Reads top) →
    IsTwin T 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
      (fun _ _ => encGtL (WiredProduct.link b pins gs))
      (fun _ => C * (pins.length + gs.length + 1)) (fun _ => (b + top).size + C) := by
  obtain ⟨TR, CR, hR⟩ := reloc_twin
  refine ⟨linkP TR, CR + 64, fun b top pins gs aP aG hgs => ?_⟩
  have hS := stable_heap2 [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] aP aG
    (encL pins) (encGtL gs)
  -- the pins
  let f : ℕ → List ℤ := fun i => encGt (WiredProduct.copyPin (pins.getD i 0))
  have hb : IsTwin cpB 6 (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 5 ∧
      i < pins.length ∧ (xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs)))
      (fun ys _ => f (ys.getD 5 0).toNat) (fun _ => 9) (fun _ => 16) := by
    refine TW5.ofFits (by simp [cpB, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [cpB, TW5.outs, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨xs, i, rfl, -, hi, rfl, hP, -⟩)
      | (rintro Z ys m - ⟨xs, i, rfl, -, hi, rfl, hP, -⟩ hB - hM h1 -)
    all_goals
      have hh := TW5.heapAt_encL hP hi
      have hl := TW5.heapAt_encL_lt hP hi
    · simp only [List.getD_eq_getElem?_getD] at hh
      simp [cpB, LProg.run, Atom.ev, Op.app, TW5.outs_run, hh, f, encGt, WiredProduct.copyPin]
    · simp [cpB, LProg.work, Atom.ev, Op.app, TW5.outs_work]
    · simp only [cpB, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add]
      refine ⟨by have := hM.2.2.2; omega, hl, TW5.outs_fits _ _ _ (by simp; omega)⟩
  have h1 := loopF hS pins.length (.var 2) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f 9 _ hb
  -- the relocated gates
  have hR' := hR [] b top gs 0 aG (by simpa using hgs)
  have h2 := TW5.callS (k := 5) (pre := fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ),
      (gs.length : ℤ)] ∧ HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
    (fT := fun _ => encGtL (gs.map (Gt.reloc (relocT [] b)))) hR'
    [.lit 0, .lit 0, .var 0, .var 3, .var 4] rfl (by simp [Atom.WS])
    (by rintro xs m - ⟨rfl, -, hG⟩; exact ⟨by simp [argVals, Atom.ev], ⟨by simp [encL], by simp [encL]⟩, hG⟩)
  have h3 := outs_twin (k := 5) [.lit 0, .lit 0, .lit 0] (by simp [Atom.WS])
    (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
      HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
  have h23 := TW5.seqS hS h2 h3
  have h123 := TW5.seqS hS h1 h23
  refine TW5.weaken h123 (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
  · show (List.range pins.length).flatMap (fun i => (fun p => encGt (WiredProduct.copyPin p)) (pins.getD i 0)) ++
      (encGtL (gs.map (Gt.reloc (relocT [] b))) ++ [Atom.ev _ (.lit 0), Atom.ev _ (.lit 0), Atom.ev _ (.lit 0)]) = _
    rw [flatMap_range_getD' (fun p => encGt (WiredProduct.copyPin p)) 0 pins]
    simp only [WiredProduct.link, encGtL_append, Atom.ev]
    have : gs.map (WiredProduct.move b) = gs.map (Gt.reloc (relocT [] b)) :=
      List.map_congr_left (fun g _ => move_eq b g)
    rw [this]
    simp [encGtL, encGt, List.flatMap_map]
  · simp only [List.length_cons, List.length_nil]
    nlinarith
  · simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    simp only [Int.natAbs_zero, max_self, Nat.max_def]
    split_ifs <;> omega

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
