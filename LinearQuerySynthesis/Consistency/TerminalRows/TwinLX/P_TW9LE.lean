import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Circ
set_option autoImplicit false

/-! Supporting definitions and lemmas (`length_encWE`, `size_le_encLE`, `lletsSize_le`, `lletsProg_facts`, `lcircLE_twin_of`). -/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

theorem length_encWE : ∀ x : WExp, (encWE x).length = 4 * x.size
  | .var _ => rfl
  | .cst _ => rfl
  | .add a b => by simp [encWE, WExp.size, length_encWE a, length_encWE b]; ring
  | .sub a b => by simp [encWE, WExp.size, length_encWE a, length_encWE b]; ring
  | .mul a b => by simp [encWE, WExp.size, length_encWE a, length_encWE b]; ring
  | .sar a c => by simp [encWE, WExp.size, length_encWE a]; ring

theorem size_le_encLE (x : LE) : 4 * x.size ≤ (encLE x).length := by
  rcases x with x | ⟨c, i, j⟩ | ⟨i, s⟩
  · simp [encLE, LE.size, length_encWE]
  · simp [encLE, LE.size]
  · simp [encLE, LE.size]

/-- **The compiled program is at most a quarter of the encoding.** -/
theorem lletsSize_le : ∀ xs : List LE, 4 * lletsSize xs ≤ (encLEs xs).length
  | [] => by simp [lletsSize, encLEs]
  | x :: xs => by
    have := lletsSize_le xs
    have := size_le_encLE x
    simp only [lletsSize, encLEs, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at *
    omega

theorem lletsProg_facts {nIn : ℕ} {xs : List LE} (hok : LLetsOK xs nIn) :
    LWWF nIn (lletsProg nIn xs) ∧ (lletsProg nIn xs).length = lletsSize xs := by
  have henv : WExp.EnvOK id nIn nIn (fun _ => 0) (fun _ => 0) := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h2, -⟩ := lletsComp_spec xs id nIn nIn (fun _ => 0) (fun _ => 0) hok henv
  exact ⟨h1, h2⟩

/-- **The circuit of a let-program** from any twin of the let-program compiler. -/
theorem lcircLE_twin_of (hLP : lletsProg_twin_statement) : ∃ (T : LProg) (C : ℕ), ∀ (W nIn : ℕ) (xs : List LE) (a : ℕ),
    IsTwin T 4 (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧
        HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn ∧ 1 ≤ W)
      (fun _ _ => encGtL (lwcirc W nIn (lletsProg nIn xs)))
      (fun _ => C * (nIn + (encLEs xs).length + 1) * (W + 1) ^ 2) (fun _ => C) := by
  obtain ⟨T1, C1, h1⟩ := hLP
  obtain ⟨T2, C2, h2⟩ := TW9.lwcirc_twin
  refine ⟨matP 4 (shiftP (T1.call 3 4 [V 1, V 2, V 3]) 4 1)
    (.bind .div (V 4) (L 4) (T2.call 4 8 [V 0, V 1, V 6, V 7])), C1 + C2 + 40, fun W nIn xs a => ?_⟩
  -- the top precondition and the compiled program
  set prog := lletsProg nIn xs with hprog
  set v := encLIs prog with hv
  have hvl : v.length = 4 * prog.length := length_encLIs prog
  -- the compiler, called on `[nIn, a, L]`
  have hA : IsTwin (T1.call 3 4 [V 1, V 2, V 3]) 4
      (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧ HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn ∧ 1 ≤ W)
      (fun _ _ => v) (fun _ => C1 * (nIn + (encLEs xs).length + 1)) (fun _ => C1 + C2 + 40) :=
    (h1 nIn xs a).callT rfl (by simp [Atom.WS]) _
      (by rintro ys m - ⟨rfl, hH, hok, -⟩; exact ⟨by simp [argVals, Atom.ev], hH, hok⟩) _ _
      (fun _ _ _ _ => le_refl _) (fun Z ys m _ _ hZ => ⟨by omega, by simp [Atom.Lit]⟩)
  -- the word circuit, called on `[W, nIn, aP, len]`
  have hB : ∀ H : ℕ, IsTwin (T2.call 4 8 [V 0, V 1, V 6, V 7]) 8
      (fun ys m => (ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (v.length : ℤ), ((H + v.length : ℕ) : ℤ), (H : ℤ),
          (prog.length : ℤ)] ∧ HeapAt m H v) ∧ LWWF nIn prog ∧ 1 ≤ W)
      (fun _ _ => encGtL (lwcirc W nIn prog)) (fun _ => C2 * (nIn + prog.length + 1) * (W + 1) ^ 2)
      (fun _ => C1 + C2 + 40) := fun H =>
    (h2 W nIn prog H).callT rfl (by simp [Atom.WS]) _
      (by rintro ys m - ⟨⟨rfl, hH⟩, hwf, hW⟩; exact ⟨by simp [argVals, Atom.ev], hH, hwf, hW⟩) _ _
      (fun _ _ _ _ => le_refl _) (fun Z ys m _ _ hZ => ⟨by omega, by simp [Atom.Lit]⟩)
  have hB' := isTwin_exists hB
  -- the instruction count from the copy length
  have hBody : IsTwin (.bind .div (V 4) (L 4) (T2.call 4 8 [V 0, V 1, V 6, V 7])) 7
      (fun ys m => ∃ H : ℕ, (ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (v.length : ℤ),
          ((H + v.length : ℕ) : ℤ), (H : ℤ)] ∧ HeapAt m H v) ∧ LWWF nIn prog ∧ 1 ≤ W ∧ prog.length ≤ (encLEs xs).length)
      (fun _ _ => encGtL (lwcirc W nIn prog)) (fun _ => 1 + C2 * (nIn + prog.length + 1) * (W + 1) ^ 2)
      (fun _ => C1 + C2 + 40) := by
    refine (hB'.bind .div (a := V 4) (b := L 4) (by simp [Atom.WS]) trivial ?_ _ _ ?_ ?_).mono
      (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)
    · rintro xs' m - ⟨H, ⟨rfl, hH⟩, hwf, hW, -⟩
      refine ⟨H, ⟨?_, hH⟩, hwf, hW⟩
      simp [Atom.ev, Op.app, hvl]
    · intro _ _ _ _; exact le_refl _
    · rintro Z xs' m - ⟨H, ⟨rfl, hH⟩, hwf, hW, hle⟩ hZ hE hM h1' h2'
      refine ⟨?_, le_refl _ |>.trans hZ⟩
      have hLZ := hE ((encLEs xs).length : ℤ) (by simp)
      simp only [Int.natAbs_natCast] at hLZ
      simp [Atom.ev, Op.app, hvl]
      omega
  refine IsTwin.mat hA hBody ?_ _ _ ?_ ?_
  · rintro ys m - ⟨rfl, hH, hok, hW⟩
    obtain ⟨hwf, hl⟩ := lletsProg_facts hok
    rw [← hprog] at hwf hl
    have := lletsSize_le xs
    refine ⟨((T1.call 3 4 [V 1, V 2, V 3]).run [(W : ℤ), (nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] m).heap.length,
      ⟨by simp [matEnv], heapAt_append_self _ _ _⟩, hwf, hW, by omega⟩
  · rintro ys m - ⟨rfl, hH, hok, hW⟩
    obtain ⟨-, hl⟩ := lletsProg_facts hok
    rw [← hprog] at hl
    have h4 := lletsSize_le xs
    obtain ⟨P, hP⟩ : ∃ P, (W + 1) ^ 2 = P := ⟨_, rfl⟩
    have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_pow _ _ (by omega)
    obtain ⟨X, hX⟩ : ∃ X, nIn + (encLEs xs).length + 1 = X := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by omega
    have e1 : C1 * (nIn + (encLEs xs).length + 1) ≤ C1 * X * P := by
      rw [hX]; exact Nat.le_mul_of_pos_right _ hP1
    have e2 : C2 * (nIn + prog.length + 1) * (W + 1) ^ 2 ≤ C2 * X * P := by
      rw [hP]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have e3 : (encLEs xs).length + 1 ≤ X * P := by
      have : X ≤ X * P := Nat.le_mul_of_pos_right _ hP1
      omega
    have e4 : (C1 + C2 + 40) * (nIn + (encLEs xs).length + 1) * (W + 1) ^ 2 =
        C1 * X * P + C2 * X * P + 40 * (X * P) := by rw [hX, hP]; ring
    rw [e4, hvl]
    omega
  · rintro ys m - -
    exact ⟨by omega, le_refl _⟩


end TW9

end TwinLX

end LinearQuerySynthesis

