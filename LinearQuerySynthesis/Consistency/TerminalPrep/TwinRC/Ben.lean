import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Fwd
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Pairs
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinComb
set_option autoImplicit false

/-!
* `benTw` (proved below): `benG` over `[k, aP, aG, len, aO, aT, s, L]` writes `encC (RCirc.lower (bennett pos k gs l))`
  for pairs `l` at `aO + s j`, `aT + s j` (forward pass, copies, reverse).
* `perm_twin` (proved in `TerminalPrep/TwinRC/D.lean:81`): supplies the thirteen-parameter program `permG`.
* `phaseTw` (proved in `TerminalPrep/TwinRC/D.lean:214`): `phaseG` over `[k, aP, aG, len, o, a]` writes `encC (phaseC pos k gs o a)`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC

theorem ws_V {d i : ℕ} (h : i < d) : (V i).WS d := h

theorem lit_V {Z i : ℕ} : (V i).Lit Z := trivial


theorem two_le_pow {Z : ℕ} (h : 3 ≤ Z) : 8 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

/-! ### Bennett's construction on pairs read from the heap -/

/-- **Bennett's construction**, over `[k, aP, aG, len, aO, aT, s, L]`. -/
def benG : LProg :=
  .seq ((fwdP false).call 4 8 [V 0, V 1, V 2, V 3])
    (.seq ((pairP .cpPos).call 5 8 [V 1, V 4, V 5, V 6, V 7]) ((fwdP true).call 4 8 [V 0, V 1, V 2, V 3]))

section Ben

variable (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (l : List (ℕ × ℕ)) (aP aG aO aT s : ℕ)

/-- The precondition of `benG`. -/
def preBen (xs : List ℤ) (m : Mem) : Prop :=
  xs = [(k : ℤ), aP, aG, gs.length, aO, aT, s, l.length] ∧ HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧
    WF k gs ∧ k + gs.length ≤ N ∧ PairsAt m aO aT s l ∧ ∀ q ∈ l, q.1 < N

theorem preBen_keep (P : LProg) (xs : List ℤ) (m : Mem) (h : preBen pos N k gs l aP aG aO aT s xs m) :
    preBen pos N k gs l aP aG aO aT s xs (P.run xs m) :=
  ⟨h.1, HeapAt.run h.2.1 _ _, HeapAt.run h.2.2.1 _ _, h.2.2.2.1, h.2.2.2.2.1,
    PairsAt.mono h.2.2.2.2.2.1 (run_hprefix _ _ _), h.2.2.2.2.2.2⟩

theorem benTw : IsTwin benG 8 (preBen pos N k gs l aP aG aO aT s)
    (fun _ _ => encC (RCirc.lower (bennett pos k gs l))) (fun _ => 436 * (gs.length + l.length + 1))
    (fun _ => 3) := by
  have h1 := (fwdTw false pos N k gs aP aG).callT (d := 8) (args := [V 0, V 1, V 2, V 3]) rfl
    (by simp [ws_V]) (preBen pos N k gs l aP aG aO aT s)
    (by rintro ys m - ⟨rfl, hP, hG, hw, hN, -⟩; exact ⟨by simp [argVals], hP, hG, hw, hN⟩)
    (fun _ => 204 * (gs.length + 1)) (fun _ => 3) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have h2 := (pairTw .cpPos pos N l aP aO aT s).callT (d := 8) (args := [V 1, V 4, V 5, V 6, V 7]) rfl
    (by simp [ws_V]) (preBen pos N k gs l aP aG aO aT s)
    (by rintro ys m - ⟨rfl, hP, -, -, -, hPr, hq⟩; exact ⟨by simp [argVals], hPr, fun _ => ⟨hP, hq⟩⟩)
    (fun _ => 28 * (l.length + 1)) (fun _ => 3) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have h3 := (fwdTw true pos N k gs aP aG).callT (d := 8) (args := [V 0, V 1, V 2, V 3]) rfl
    (by simp [ws_V]) (preBen pos N k gs l aP aG aO aT s)
    (by rintro ys m - ⟨rfl, hP, hG, hw, hN, -⟩; exact ⟨by simp [argVals], hP, hG, hw, hN⟩)
    (fun _ => 204 * (gs.length + 1)) (fun _ => 3) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  refine (h1.seq (h2.seq h3 (fun xs m _ h => preBen_keep pos N k gs l aP aG aO aT s _ xs m h))
    (fun xs m _ h => preBen_keep pos N k gs l aP aG aO aT s _ xs m h)).mono (fun _ _ _ h => h) ?_
    (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  intro xs m _ _
  simp only [bennett, lower_append, encC_append, fwdV, encC_copyPos, Bool.false_eq_true, ↓reduceIte,
    List.append_assoc]

end Ben

/-! ### The target forms (d) -/

/-- The heap list `encPr l` as pairs of stride `2`. -/
theorem pairsAt_encPr {m : Mem} {a : ℕ} {l : List (ℕ × ℕ)} (h : HeapAt m a (encPr l)) :
    PairsAt m a (a + 1) 2 l := by
  intro j hj
  have r0 := HeapAt.read h (j := 2 * j + 0) (by rw [length_encPr]; omega)
  have r1 := HeapAt.read h (j := 2 * j + 1) (by rw [length_encPr]; omega)
  rw [getD_encPr l hj (by norm_num)] at r0 r1
  simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at r0 r1
  refine ⟨r0.1, r0.2, by omega, ?_⟩
  rw [show a + 1 + 2 * j = a + (2 * j + 1) by ring]
  exact r1.2

/-- Two tables of length `w` as pairs of stride `1`. -/
theorem pairsAt_ofFn {m : Mem} {w aO aT : ℕ} {f g : Fin w → ℕ} (hf : HeapAt m aO (encL (List.ofFn f)))
    (hg : HeapAt m aT (encL (List.ofFn g))) : PairsAt m aO aT 1 (List.ofFn fun j => (f j, g j)) := by
  intro j hj
  simp only [List.length_ofFn] at hj
  have r0 := HeapAt.read hf (j := j) (by simp [encL, hj])
  have r1 := HeapAt.read hg (j := j) (by simp [encL, hj])
  have v0 : (encL (List.ofFn f)).getD j 0 = (f ⟨j, hj⟩ : ℤ) := by simp [encL, List.getD_eq_getElem?_getD, hj]
  have v1 : (encL (List.ofFn g)).getD j 0 = (g ⟨j, hj⟩ : ℤ) := by simp [encL, List.getD_eq_getElem?_getD, hj]
  have e : (List.ofFn fun j => (f j, g j)).getD j (0, 0) = (f ⟨j, hj⟩, g ⟨j, hj⟩) := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [e, Nat.one_mul]
  exact ⟨r0.1, r0.2.trans v0, r1.1, r1.2.trans v1⟩

end TwinRC

end LinearQuerySynthesis
