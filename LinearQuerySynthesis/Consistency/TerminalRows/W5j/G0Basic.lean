import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lib
set_option autoImplicit false

/-! Supporting definitions and lemmas (`flatMap_single`, `stable_eq`, `affB`, `affP`, `affine_twin`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

theorem flatMap_single {α β : Type} (g : α → β) : ∀ l : List α, l.flatMap (fun x => [g x]) = l.map g
  | [] => rfl
  | x :: l => by simp [flatMap_single g l]

theorem stable_eq (v : List ℤ) : TW5.Stable (fun xs (_ : Mem) => xs = v) := fun _ _ _ _ h => h

/-! ## Arithmetic progressions -/

/-- Parameters `[a, s, m]`: write `a + s i` for `i < m`. -/
def affB : LProg := .bind .mul (.var 1) (.var 3) (.bind .add (.var 0) (.var 4) (.out (.var 5)))

def affP : LProg := .loop (.var 2) affB

theorem affine_twin : ∃ (T : LProg) (C : ℕ), ∀ (a s m : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => C * (m + 1)) (fun _ => (a + s * m).size + C) := by
  refine ⟨affP, 8, fun a s m => ?_⟩
  let f : ℕ → List ℤ := fun i => [((a + s * i : ℕ) : ℤ)]
  have hb : IsTwin affB 4 (fun ys mm => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 3 ∧
      i < m ∧ (fun xs (_ : Mem) => xs = [(a : ℤ), (s : ℤ), (m : ℤ)]) xs mm)
      (fun ys _ => f (ys.getD 3 0).toNat) (fun _ => 4) (fun _ => (a + s * m).size + 8) := by
    refine TW5.ofFits (by simp [affB, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [affB, LProg.lmax, Atom.lmax])
    · rintro ys mm - ⟨xs, i, rfl, -, -, rfl⟩
      simp [affB, LProg.run, Atom.ev, Op.app, f]
    · rintro ys mm - ⟨xs, i, rfl, -, -, rfl⟩
      simp [affB, LProg.work]
    · rintro Z ys mm - ⟨xs, i, rfl, -, hi, rfl⟩ hB _ _ h1 _
      have hc := lt_of_size_le hB
      have hsi : s * i ≤ s * m := Nat.mul_le_mul_left _ hi.le
      simp [affB, LProg.Fits, Atom.ev, Op.app]
      refine ⟨?_, ?_, by omega⟩ <;> omega
  have hl := loopF (stable_eq _) m (.var 2) (by simp [Atom.WS]) rfl
    (by rintro xs mm - rfl; simp [Atom.ev]) f 4 _ hb
  refine TW5.weaken hl (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => le_refl _)
  simp only [f, encL, List.map_map, flatMap_single]
  rfl

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
