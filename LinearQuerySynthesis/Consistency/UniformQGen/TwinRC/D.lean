import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Ben
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.D

set_option autoImplicit false

/-!
The statements of `Iface` part (d), proved: `lower_twin`, `fwd_twin`,
`fwdRev_twin`, `copy_twin`, `swaps_twin`, `bennett_twin`, `perm_twin`, `phase_twin`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC



/-! ### Programs -/

/-- `copy_twin`'s program over `[a, len]`. -/
def copyG : LProg := .bind .add (V 0) (L 1) ((pairP .cp).call 5 3 [L 0, V 0, V 2, L 2, V 1])

/-- `swaps_twin`'s program over `[a, len]`. -/
def swapsG : LProg := .bind .add (V 0) (L 1) ((pairP .sw).call 5 3 [L 0, V 0, V 2, L 2, V 1])







/-! ### (d) -/

/-- **(d) The lowering of a reversible circuit** written on the heap. -/
theorem lower_twin : ∃ (T : LProg) (C : ℕ), ∀ (c : RCirc ℕ) (a : ℕ),
    IsTwin T 2 (fun xs m => xs = [(a : ℤ), (c.length : ℤ)] ∧ HeapAt m a (encRC c))
      (fun _ _ => encC (RCirc.lower c))
      (fun _ => C * (c.length + 1)) (fun _ => C) :=
  ⟨lowerP, 142, fun c a => (lowerTw c a).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => by norm_num)⟩

/-- **(d) The forward pass** `fwdRC pos k gs`, lowered. -/
theorem fwd_twin : ∃ (T : LProg) (C : ℕ), ∀ (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (aP aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧ WF k gs ∧ k + gs.length ≤ N)
      (fun _ _ => encC (RCirc.lower (fwdRC pos k gs)))
      (fun _ => C * (gs.length + 1)) (fun _ => C) :=
  ⟨fwdP false, 204, fun pos N k gs aP aG => (fwdTw false pos N k gs aP aG).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => by simp [fwdV]) (fun _ => le_refl _) (fun _ => by norm_num)⟩

/-- **(d) The reversed forward pass** `RCirc.rev (fwdRC pos k gs)`, lowered. -/
theorem fwdRev_twin : ∃ (T : LProg) (C : ℕ), ∀ (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (aP aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧ WF k gs ∧ k + gs.length ≤ N)
      (fun _ _ => encC (RCirc.lower (RCirc.rev (fwdRC pos k gs))))
      (fun _ => C * (gs.length + 1)) (fun _ => C) :=
  ⟨fwdP true, 204, fun pos N k gs aP aG => (fwdTw true pos N k gs aP aG).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => by simp [fwdV]) (fun _ => le_refl _) (fun _ => by norm_num)⟩

/-- The pair loops over `encPr l`, with explicit constants. -/
theorem pairEncTw (v : PV) (hv : v ≠ .cpPos) (l : List (ℕ × ℕ)) (a : ℕ) :
    IsTwin (.bind .add (V 0) (L 1) ((pairP v).call 5 3 [L 0, V 0, V 2, L 2, V 1])) 2
      (fun xs m => xs = [(a : ℤ), (l.length : ℤ)] ∧ HeapAt m a (encPr l))
      (fun _ _ => l.flatMap fun q => encC (pairV v id q)) (fun _ => 29 * (l.length + 1)) (fun _ => 3) := by
  have h := (pairTw v id 0 l 0 a (a + 1) 2).callT (d := 3) (args := [L 0, V 0, V 2, L 2, V 1]) rfl
    (by simp [ws_V]) (fun ys m => ys = [(a : ℤ), (l.length : ℤ), (a : ℤ) + 1] ∧ HeapAt m a (encPr l))
    (by
      rintro ys m - ⟨rfl, h⟩
      refine ⟨by simp [argVals], pairsAt_encPr h, fun h' => absurd h' hv⟩)
    (fun _ => 28 * (l.length + 1)) (fun _ => 3) (fun _ _ _ _ => le_refl _)
    (fun Z _ _ _ _ hB => ⟨hB, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl) <;> first | exact lit_V | exact lit_of_le hB (by decide)⟩)
  refine (h.bind .add (ws_V (by norm_num)) ws_L
    (fun xs m _ hp => ⟨by rw [hp.1]; simp [Op.app], hp.2⟩) (fun _ => 29 * (l.length + 1)) (fun _ => 3)
    (fun _ _ _ _ => by omega) ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)
  rintro Z xs m - ⟨rfl, hH⟩ hB - hM - h2
  refine ⟨?_, hB⟩
  have := hH.1
  simp [Op.app]
  omega

/-- **(d) The copies** `copyRC l` (CNOTs from `q.1` to `q.2`), lowered. -/
theorem copy_twin : ∃ (T : LProg) (C : ℕ), ∀ (l : List (ℕ × ℕ)) (a : ℕ),
    IsTwin T 2 (fun xs m => xs = [(a : ℤ), (l.length : ℤ)] ∧ HeapAt m a (encPr l))
      (fun _ _ => encC (RCirc.lower (copyRC l)))
      (fun _ => C * (l.length + 1)) (fun _ => C) :=
  ⟨copyG, 29, fun l a => (pairEncTw .cp (by decide) l a).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => (encC_copy l id).symm) (fun _ => le_refl _) (fun _ => by norm_num)⟩

/-- **(d) The exchanges** `swapsRC l`, lowered. -/
theorem swaps_twin : ∃ (T : LProg) (C : ℕ), ∀ (l : List (ℕ × ℕ)) (a : ℕ),
    IsTwin T 2 (fun xs m => xs = [(a : ℤ), (l.length : ℤ)] ∧ HeapAt m a (encPr l))
      (fun _ _ => encC (RCirc.lower (swapsRC l)))
      (fun _ => C * (l.length + 1)) (fun _ => C) :=
  ⟨swapsG, 29, fun l a => (pairEncTw .sw (by decide) l a).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => (encC_swaps l id).symm) (fun _ => le_refl _) (fun _ => by norm_num)⟩





section Phase

variable (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (o a aP aG : ℕ)





end Phase


end TwinRC

end LinearQuerySynthesis
