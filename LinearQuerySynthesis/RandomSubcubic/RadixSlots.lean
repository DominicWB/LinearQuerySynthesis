import LinearQuerySynthesis.RandomSubcubic.SlotInterpreter
import LinearQuerySynthesis.RandomSubcubic.GateFields

/-! Instantiate the fixed-slot interpreter for the actual mixed-radix payload
used by the row kernels. Idle instructions are retained as identities in the
quantum scan and omitted from the software decoder's list. -/
namespace LinearQuerySynthesis.RandomSubcubic.RadixSlots
open Matrix Elem LookupUndo GateFields SlotInterpreter
open scoped Matrix

variable {K : ℕ}

def selectors (r : ℕ) (hr : 0 < r) : ℕ → (Bits K → ℕ) → List (Bits K → Fin r)
  | 0, _ => []
  | j+1, f => (fun w => ⟨f w % r, Nat.mod_lt _ hr⟩) :: selectors r hr j (fun w => f w / r)

theorem length_selectors (r : ℕ) (hr : 0 < r) (g : ℕ) (f : Bits K → ℕ) :
    (selectors r hr g f).length = g := by
  induction g generalizing f <;> simp [selectors, *]

theorem selectors_digits (r : ℕ) (hr : 0 < r) (g : ℕ) (f : Bits K → ℕ) (w : Bits K) :
    ((selectors r hr g f).map (fun u => u w)).map Fin.val = Screen.wordDigits r g (f w) := by
  induction g generalizing f <;> simp only [selectors, List.map_nil, List.map_cons,
    Screen.wordDigits, *]

def slots (m g : ℕ) : List (Bits K → Fin (radix m)) :=
  selectors _ (by unfold radix; omega) g bitsNatFast

noncomputable def letter (m : ℕ) (a : Fin (radix m)) : Matrix (St (Fin m)) (St (Fin m)) ℂ :=
  match localGate m a.val with
  | none => 1
  | some u => u.mat

theorem expanded (m : ℕ) (xs : List (Fin (radix m))) :
    UndoBasis.eval (letter m) xs = UndoBasis.eval EG.mat ((xs.map Fin.val).filterMap (localGate m)) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    cases ha : localGate m a.val <;> simp [UndoBasis.eval, ih, letter, ha]

theorem physical_word {m t d : ℕ} (e : Fin d ≃ St (Fin m) ⊕ Fin t) (xs : List (EG (Fin m))) :
    UndoBasis.eval (GateRows.physical e) xs =
      (UndoBasis.active (B := Fin t) (UndoBasis.eval EG.mat xs)).submatrix e e := by
  induction xs with
  | nil => simp [UndoBasis.eval, active_one, Matrix.submatrix_one_equiv]
  | cons u l ih =>
    simp only [UndoBasis.eval, ih, GateRows.physical, ← active_mul, Matrix.submatrix_mul_equiv]

/-- Entrywise agreement after the same relabelling used by the sparse row
kernel. No per-word lookup into the entire code space occurs in the scan. -/
theorem actual_word {m t d : ℕ} (e : Fin d ≃ St (Fin m) ⊕ Fin t) (g : ℕ) (w : Bits K) :
    (UndoBasis.active (B := Fin t) (UndoBasis.eval (letter m)
      ((slots m g).map (fun f => f w)))).submatrix e e =
      UndoBasis.eval (GateRows.physical e) (GateFields.decode m g w) := by
  rw [physical_word, expanded, slots, selectors_digits]
  rfl

/-- Coherent action of the very circuit counted below. It uses the physical
matrix of every decoded instruction; `none` slots leave both sectors fixed. -/
theorem decoded_recovery {H T : Type} [Fintype H] [DecidableEq H] (tag : T)
    (m t g : ℕ) (G : T → S H (St (Fin m)) (Fin t) K → Bits K) (words : H → Bits K)
    (hw : G tag = table (D := St (Fin m) ⊕ Fin t) words ()) :
    let P : Matrix (St (Fin m) ⊕ Fin t) (St (Fin m) ⊕ Fin t) ℂ := 1
    let v := recovery (H := H) tag P (letter m) (List.finRange (radix m)) (slots (K := K) m g)
    let J := slot (D := St (Fin m) ⊕ Fin t) (fun _ : H => (0 : Bits K))
    v.evalW G * J = J * ctrl (fun h => (UndoBasis.active (B := Fin t)
      (UndoBasis.eval EG.mat (GateFields.decode m g (words h))))ᴴ) := by
  dsimp only
  rw [recovery_eval G tag _ (letter m) _ (List.nodup_finRange _) List.mem_finRange,
    QuantumAssembly.recover_clean G tag words hw]
  congr 1
  apply congrArg ctrl
  funext h
  rw [UndoBasis.undo_eq_adjoint, UndoBasis.mixer, Matrix.one_mul, expanded, slots, selectors_digits]
  rfl

/-- The inverse word interpreter uses a scan of the 9(m-1) local symbols at
each of g positions, including idles/padding. This counts *controlled local
matrix operations* (before decomposing the radix decoder and controls into
elementary gates). -/
theorem cost {H T : Type} [Fintype H] [DecidableEq H] (tag : T)
    (m t g : ℕ) :
    let P : Matrix (St (Fin m) ⊕ Fin t) (St (Fin m) ⊕ Fin t) ℂ := 1
    let v := recovery (H := H) tag P (letter m) (List.finRange (radix m)) (slots (K := K) m g)
    v.queries = 2 ∧ fixed v = g*(radix m+1)+2 := by
  dsimp only
  simpa only [slots, length_selectors, List.length_finRange] using
    (recovery_counts (H := H) tag (1 : Matrix (St (Fin m) ⊕ Fin t) _ ℂ)
      (letter m) (List.finRange (radix m)) (slots (K := K) m g))

end LinearQuerySynthesis.RandomSubcubic.RadixSlots
