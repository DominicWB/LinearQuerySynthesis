import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.D
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E1

set_option autoImplicit false

/-!
* `ztTw`: `ztP` over `[m, i]` writes `encGtL (ztG m i)`.
* `hWTw`: `hWP` over `[r, aG]` writes the Hadamard layer `hW` on numbered wires.
* `onWsTw`: `onWsP` over `[k, aT, aW, |w|]` writes `onWs (fun _ => w)` on numbered wires.
* `selTw`: `selP` over `[r, pkN k, aC, aG]` writes `selW cw k` on numbered wires.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-! ### Tools -/








theorem pow_ge_of {Z s c : ℕ} (h : c + s ≤ Z) : 2 ^ c * 2 ^ s ≤ 2 ^ Z := by
  rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### The zero test -/



/-- One input of the zero test, over `[m, i, j]`. -/
def ztB : LProg :=
  .bind .mul (L 2) (V 2) (.bind .add (V 0) (V 3) (.bind .add (V 4) (L 1) (emit [L 1, V 2, L 0, L 2, V 4, V 5])))

/-- **The zero test** `ztG m i`, over `[m, i]`. -/
def ztP : LProg := .seq (emit [L 0, L 1, L 0]) (.loop (V 1) ztB)

theorem ztBTw (m i : ℕ) : IsTwin ztB 3 (fun ys _ => ∃ j < i, ys = [(m : ℤ), (i : ℤ), (j : ℤ)])
    (fun ys _ => encGtL (ztStep m (ys.getD 2 0).toNat)) (fun _ => 15) (fun _ => 3 + (m + i).size) := by
  refine isTwin_of (by simp [ztB, LProg.WS, Atom.WS, emit]) ?_ ?_ ?_
    (fun _ => by simp [ztB, LProg.lmax, Atom.lmax, emit]; omega)
  · rintro _ mm - ⟨j, -, rfl⟩
    simp [ztB, LProg.run, Op.app, ztStep, encGtL, encGt]
  · rintro _ mm - ⟨j, -, rfl⟩
    simp [ztB, LProg.work]
  · rintro Z _ mm - ⟨j, hj, rfl⟩ hB - - hb -
    have hs := Nat.lt_size_self (m + i)
    have hp := pow_ge_of (c := 3) hB
    simp [ztB, LProg.Fits, Op.app, fits_emit_iff]
    omega

theorem ztTw (m i : ℕ) : IsTwin ztP 2 (fun xs _ => xs = [(m : ℤ), (i : ℤ)]) (fun _ _ => encGtL (ztG m i))
    (fun _ => 17 * (i + 1)) (fun _ => 3 + (m + i).size) := by
  have hL := IsTwin.loop (ztBTw m i) (V 1) (show 1 < 2 by omega) (fun _ => i) (fun _ => 15)
    (pre := fun xs _ => xs = [(m : ℤ), (i : ℤ)]) (fun xs _ _ hp => by rw [hp]; simp) (fun xs _ j _ hp hj => ⟨j, hj, by rw [hp]; simp⟩)
    (fun _ _ _ _ hp _ => hp) (fun _ _ _ _ _ _ => le_refl _) (fun _ => 3 + (m + i).size)
    (fun _ _ _ _ _ _ => le_refl _)
  have hE := emitTw (k := 2) (fun xs (_ : Mem) => xs = [(m : ℤ), (i : ℤ)]) [L 0, L 1, L 0] (by simp [Atom.WS])
    (3 + (m + i).size) (by simp [lmaxL, Atom.lmax]; omega)
  refine (hE.seq hL (fun _ _ _ hp => hp)).mono (fun _ _ _ h => h) ?_ (fun _ => by simp; omega)
    (fun _ => le_refl _)
  rintro _ mm - rfl
  rw [ztG_eq, encGtL, List.flatMap_append, List.flatMap_assoc]
  congr 1

/-- **(e) The zero test** `ztG m i` (the straight-line gates). -/
theorem ztG_twin : ∃ (T : LProg) (C : ℕ), ∀ (m i : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(m : ℤ), (i : ℤ)])
      (fun _ _ => encGtL (ztG m i))
      (fun _ => C * (i + 1)) (fun _ => C + (m + i).size) :=
  ⟨ztP, 17, fun m i => (ztTw m i).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => by omega)⟩




section HW

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (ρ : Wg X r → ℕ) (aG : ℕ)




end HW

/-! ### A one-qubit word on every wire -/





section OnWs

variable (k : ℕ) (w : List OG) (ρ : Fin k → ℕ) (aT aW : ℕ)

theorem encG_toEG (g : OG) (t : ℕ) : IBC.LP.encG (OG.toEG t g) = ogE g t := by
  cases g <;> rfl




end OnWs

end TwinRC

end LinearQuerySynthesis
