import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ai.TestE

set_option autoImplicit false

/-!  # Remainder: the word width `WiredScreen.width s e u v` as a twin -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC

section
variable (s e u v : ℕ) (buf H : List ℤ)

theorem halves_self : (halves s s).length = s.log2 := by
  rw [halves_length, min_eq_right (Nat.log2_le_self s)]

theorem widthP_run :
    (widthP.run [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ)] ⟨buf, H⟩).buf = buf ++ [(WiredScreen.width s e u v : ℤ)] := by
  have I := halfS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (H.length : ℤ), (i : ℤ)]) 6
    (fun _ => rfl)
  simp only [widthP, wTail, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, I]
  simp only [List.length_append, List.length_cons, List.length_nil, halves_self, WiredScreen.width]
  push_cast
  ring_nf

theorem widthP_work :
    widthP.work [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ)] ⟨buf, H⟩ = 14 + 8 * s + 2 * s.log2 := by
  have Wk := halfS_work (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (H.length : ℤ), (i : ℤ)]) 6
    (fun _ => rfl)
  simp only [widthP, wTail, LProg.work, LProg.run, Atom.ev, List.cons_append, List.nil_append,
    List.getD_cons_zero, Int.toNat_natCast, Wk, halves_self]
  ring

theorem widthP_fits (Z : ℕ) (hB : (WiredScreen.width s e u v).size ≤ Z)
    (h1 : buf.length + (14 + 10 * s) < 2 ^ Z) (h2 : H.length + (14 + 10 * s) < 2 ^ Z) :
    widthP.Fits Z [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ)] ⟨buf, H⟩ := by
  have I := halfS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (H.length : ℤ), (i : ℤ)]) 6
    (fun _ => rfl)
  have F := halfS_fits (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (H.length : ℤ), (i : ℤ)]) 6
    (fun _ => rfl) Z s 0 s buf H (by omega) (by omega)
  have hW : WiredScreen.width s e u v < 2 ^ Z := lt_of_size_le hB
  have hl := Nat.log2_le_self s
  simp only [WiredScreen.width] at hW
  simp only [widthP, wTail, LProg.Fits, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, I]
  refine ⟨by omega, F, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, halves_self]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **The word width as a twin** (params `s e u v`): work `14 + 10 s`, width `(width s e u v).size + 6`. -/
theorem width_prog : IsTwin widthP 4 (PE [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ)] (fun _ => True))
    (fun _ _ => [(WiredScreen.width s e u v : ℤ)]) (fun _ => 14 + 10 * s)
    (fun _ => (WiredScreen.width s e u v).size + 6) := by
  refine TW5.ofFits (by simp [widthP, wTail, halfS, LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => ?_)
  · rintro xs ⟨buf, H⟩ - ⟨rfl, -⟩
    rw [widthP_run]
  · rintro xs ⟨buf, H⟩ - ⟨rfl, -⟩
    rw [widthP_work]
    have := Nat.log2_le_self s
    omega
  · rintro Z xs ⟨buf, H⟩ - ⟨rfl, -⟩ hB - - h1 h2
    exact widthP_fits s e u v buf H Z (by omega) h1 h2
  · have : widthP.lmax = 6 := by decide
    omega

end

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
