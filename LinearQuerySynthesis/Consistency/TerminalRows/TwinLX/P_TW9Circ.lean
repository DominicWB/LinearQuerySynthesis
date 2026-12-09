import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircC
set_option autoImplicit false

/-!
`lwP_twin`: `lwP` writes `encGtL (lwcirc W nIn prog)`: the first free wires (`kP`) and the words
(`rP`) are each copied to the heap (`IsTwin.mat`), then the two constants and the gates (`cP`).
`TW9.lwcirc_twin` is the interface statement (`C = 2000`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

section Top

variable (W nIn : ℕ) (prog : List LIns) (a : ℕ)

/-- The table of first free wires. -/
def Klist : List ℤ := encL ((List.range (prog.length + 1)).map (kk W nIn prog))

/-- The table of words. -/
def Rlist : List ℤ := encL ((List.range ((nIn + prog.length) * W)).map (RT W nIn prog))

theorem length_Klist : (Klist W nIn prog).length = prog.length + 1 := by simp [Klist, encL]

theorem length_Rlist : (Rlist W nIn prog).length = (nIn + prog.length) * W := by simp [Rlist, encL]

/-- The parameters after the first copy. -/
def env7 (H : ℕ) : List ℤ :=
  [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), ((prog.length + 1 : ℕ) : ℤ),
    ((H + (prog.length + 1) : ℕ) : ℤ), (H : ℤ)]

/-- The parameters after the second copy. -/
def env10 (H H' : ℕ) : List ℤ :=
  env7 W nIn prog a H ++ [(((nIn + prog.length) * W : ℕ) : ℤ), ((H' + (nIn + prog.length) * W : ℕ) : ℤ), (H' : ℤ)]

theorem heapAt_append_self (b L v : List ℤ) : HeapAt ⟨b, L ++ v⟩ L.length v := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5aeK.heapAt_append_self, *]

theorem heapAt_matMem {m m1 : Mem} {b : ℕ} {l : List ℤ} (h : HeapAt m b l) (P : LProg) (env : List ℤ)
    (hm1 : m1 = P.run env m) (v : List ℤ) : HeapAt (matMem m m1 v) b l := by
  obtain ⟨t, ht⟩ := run_hprefix P env m
  refine HeapAt.mono' h ⟨t ++ v, ?_⟩
  simp [matMem, hm1, ht]

theorem outs6_twin : IsTwin (outs [L 0, L 0, L 0, L 0, L 1, L 0]) 10 (fun _ _ => True)
    (fun _ _ => [0, 0, 0, 0, 1, 0]) (fun _ => 12) (fun _ => 8) := by
  refine isTwin_of (by simp [outs, LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [outs, LProg.lmax, Atom.lmax])
  · intro xs m _ _; simp [outs, LProg.run, Atom.ev]
  · intro xs m _ _; simp [outs, LProg.work]
  · intro Z xs m _ _ _ _ _ h1 _
    simp [outs, LProg.Fits, LProg.run]
    omega

theorem body2_twin (hW : 1 ≤ W) (hwf : LWWF nIn prog) :
    IsTwin (.seq (outs [L 0, L 0, L 0, L 0, L 1, L 0]) (cP.call 6 10 [V 0, V 1, V 2, V 3, V 6, V 9])) 10
      (fun ys m => ∃ HH : ℕ × ℕ, ys = env10 W nIn prog a HH.1 HH.2 ∧ CHeap W nIn prog a HH.1 HH.2 m)
      (fun _ _ => [0, 0, 0, 0, 1, 0] ++ encGtL (lcG W nIn prog).1) (fun _ => 12 + cWk W nIn prog)
      (fun _ => 8) := by
  have hC : ∀ HH : ℕ × ℕ, IsTwin (cP.call 6 10 [V 0, V 1, V 2, V 3, V 6, V 9]) 10
      (fun ys m => ys = env10 W nIn prog a HH.1 HH.2 ∧ CHeap W nIn prog a HH.1 HH.2 m)
      (fun _ _ => encGtL (lcG W nIn prog).1) (fun _ => cWk W nIn prog) (fun _ => 8) := fun HH =>
    (cP_twin W nIn prog a HH.1 HH.2 hW hwf).callT rfl (by simp [Atom.WS]) _
      (by rintro ys m - ⟨rfl, hm⟩; exact ⟨by simp [argVals, env10, env7, Atom.ev], hm⟩) _ _
      (fun _ _ _ _ => le_refl _) (fun Z ys m _ _ hZ => ⟨hZ, by simp [Atom.Lit]⟩)
  have h2 := isTwin_exists hC
  have h1 := outs6_twin.mono (pre' := fun ys m => ∃ HH : ℕ × ℕ, ys = env10 W nIn prog a HH.1 HH.2 ∧
      CHeap W nIn prog a HH.1 HH.2 m) (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
      (fun _ => le_refl _)
  exact IsTwin.seq h1 h2 (by
    rintro xs m - ⟨HH, rfl, hm⟩
    exact ⟨HH, rfl, hm.run W nIn prog a HH.1 HH.2 _ _⟩)

/-- The pre-condition after the first copy. -/
def Pre7 (ys : List ℤ) (m : Mem) : Prop :=
  ∃ H : ℕ, ys = env7 W nIn prog a H ∧ HeapAt m a (encLIs prog) ∧ HeapAt m H (Klist W nIn prog)

theorem body1_twin (hW : 1 ≤ W) (hwf : LWWF nIn prog) :
    IsTwin (matP 7 (shiftP (rP.call 5 7 [V 0, V 1, V 2, V 3, V 6]) 7 1)
        (.seq (outs [L 0, L 0, L 0, L 0, L 1, L 0]) (cP.call 6 10 [V 0, V 1, V 2, V 3, V 6, V 9]))) 7
      (Pre7 W nIn prog a)
      (fun _ _ => [0, 0, 0, 0, 1, 0] ++ encGtL (lcG W nIn prog).1)
      (fun _ => rWk W nIn prog + 7 * ((nIn + prog.length) * W) + (12 + cWk W nIn prog) + 10) (fun _ => 8) := by
  have hR : ∀ H : ℕ, IsTwin (rP.call 5 7 [V 0, V 1, V 2, V 3, V 6]) 7
      (fun ys m => ys = env7 W nIn prog a H ∧ HeapAt m a (encLIs prog) ∧ HeapAt m H (Klist W nIn prog))
      (fun _ _ => Rlist W nIn prog) (fun _ => rWk W nIn prog) (fun _ => 8) := fun H =>
    (rP_twin W nIn prog a H hW hwf).callT rfl (by simp [Atom.WS]) _
      (by rintro ys m - ⟨rfl, hA, hK⟩; exact ⟨by simp [argVals, env7, Atom.ev], hA, hK⟩) _ _
      (fun _ _ _ _ => le_refl _) (fun Z ys m _ _ hZ => ⟨hZ, by simp [Atom.Lit]⟩)
  have hT : IsTwin (rP.call 5 7 [V 0, V 1, V 2, V 3, V 6]) 7 (Pre7 W nIn prog a) (fun _ _ => Rlist W nIn prog)
      (fun _ => rWk W nIn prog) (fun _ => 8) := isTwin_exists hR
  refine (IsTwin.mat hT (body2_twin W nIn prog a hW hwf) ?_ _ _ ?_ ?_).mono
    (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - ⟨H, rfl, hA, hK⟩
    refine ⟨(H, ((rP.call 5 7 [V 0, V 1, V 2, V 3, V 6]).run (env7 W nIn prog a H) m).heap.length), ?_, ?_⟩
    · simp [env10, env7, matEnv, length_Rlist]
    · refine ⟨⟨heapAt_matMem hA _ _ rfl _, heapAt_matMem hK _ _ rfl _⟩, ?_⟩
      exact heapAt_append_self _ _ _
  · rintro xs m - -
    simp [length_Rlist]
  · rintro xs m - -
    exact ⟨le_refl _, le_refl _⟩

/-- **The circuit of a word program**, explicit bounds. -/
theorem lwP_twin (hW : 1 ≤ W) (hwf : LWWF nIn prog) :
    IsTwin lwP 4 (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ)] ∧ HeapAt m a (encLIs prog))
      (fun _ _ => encGtL (lwcirc W nIn prog))
      (fun _ => kWk W nIn prog + 7 * (prog.length + 1) +
        (rWk W nIn prog + 7 * ((nIn + prog.length) * W) + (12 + cWk W nIn prog) + 10) + 10) (fun _ => 8) := by
  refine (IsTwin.mat (kP_twin W nIn prog a hW) (body1_twin W nIn prog a hW hwf) ?_ _ _ ?_ ?_).mono
    (fun _ _ _ hp => hp) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - ⟨rfl, hA⟩
    refine ⟨(kP.run [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ)] m).heap.length, ?_, ?_, ?_⟩
    · simp [env7, matEnv, encL]
    · exact heapAt_matMem hA _ _ rfl _
    · exact heapAt_append_self _ _ _
  · rintro xs m - -
    simp [encL]
  · rintro xs m - -
    exact ⟨le_refl _, le_refl _⟩
  · rintro xs m - -
    have v1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
    have v0 : ((0 : ZMod 2).val : ℤ) = 0 := rfl
    simp only [lwcirc_eq, encGtL, List.flatMap_cons, encGt, v0, v1]
    rfl

/-- **The bound**: every part is at most a constant times `(nIn + len + 1)(W + 1)²`. -/
theorem lwP_bound (hW : 1 ≤ W) :
    kWk W nIn prog + 7 * (prog.length + 1) +
        (rWk W nIn prog + 7 * ((nIn + prog.length) * W) + (12 + cWk W nIn prog) + 10) + 10 ≤
      2000 * (nIn + prog.length + 1) * (W + 1) ^ 2 := by
  have hk : kWk W nIn prog = 60 * (KB W nIn prog + 6 * (W * W) + 1) := rfl
  have hKB : KB W nIn prog = nIn * W + 2 + prog.length * (6 * (W * W)) := rfl
  have hr : rWk W nIn prog = 80 * ((nIn + prog.length) * W + 1) := rfl
  have hc : cWk W nIn prog = kE W nIn prog + 20 + prog.length * (cWb W + 20) := rfl
  have hkE : kE W nIn prog = kk W nIn prog prog.length + kk W nIn prog prog.length + 8 := rfl
  have hkl := kk_le W nIn prog prog.length le_rfl
  obtain ⟨P, hP⟩ : ∃ P, (W + 1) * (W + 1) = P := ⟨_, rfl⟩
  have hcb : cWb W = 140 * P := by rw [← hP]; rfl
  have hX : 2000 * (nIn + prog.length + 1) * (W + 1) ^ 2 = 2000 * (nIn * P) + 2000 * (prog.length * P) + 2000 * P := by
    rw [← hP]; ring
  have h1 : W * W ≤ P := by rw [← hP]; nlinarith
  have h2 : 1 ≤ P := by rw [← hP]; nlinarith
  have h3 : nIn * W ≤ nIn * P := Nat.mul_le_mul_left _ (by rw [← hP]; nlinarith)
  have h4 : prog.length * (W * W) ≤ prog.length * P := Nat.mul_le_mul_left _ h1
  have h5 : (nIn + prog.length) * W ≤ nIn * P + prog.length * P := by
    rw [Nat.add_mul]; have := Nat.mul_le_mul_left prog.length (show W ≤ P by rw [← hP]; nlinarith); omega
  have h6 : prog.length * (cWb W + 20) = 140 * (prog.length * P) + 20 * prog.length := by rw [hcb]; ring
  have h7 : prog.length * (6 * (W * W)) = 6 * (prog.length * (W * W)) := by ring
  have h8 : prog.length ≤ prog.length * P := Nat.le_mul_of_pos_right _ h2
  rw [hX, hk, hr, hc, hkE, h6, hKB]
  omega

theorem lwwf_nil (n : ℕ) : LWWF n [] := fun j hj => absurd hj (by simp)

end Top

/--  **The circuit of a word program** `lwcirc W nIn prog`. -/
theorem lwcirc_twin : ∃ (T : LProg) (C : ℕ), ∀ (W nIn : ℕ) (prog : List LIns) (a : ℕ),
    IsTwin T 4 (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ)] ∧
        HeapAt m a (encLIs prog) ∧ LWWF nIn prog ∧ 1 ≤ W)
      (fun _ _ => encGtL (lwcirc W nIn prog))
      (fun _ => C * (nIn + prog.length + 1) * (W + 1) ^ 2) (fun _ => C) := by
  refine ⟨lwP, 2000, fun W nIn prog a => ?_⟩
  have hws : lwP.WS 4 := (lwP_twin 1 0 [] 0 le_rfl (lwwf_nil 0)).ws
  refine (isTwin_guard (Q := LWWF nIn prog ∧ 1 ≤ W) hws fun ⟨hwf, hW⟩ =>
    (lwP_twin W nIn prog a hW hwf).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
      (fun _ => lwP_bound W nIn prog hW) (fun _ => by norm_num)).mono ?_ (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - ⟨h1, h2, h3, h4⟩
  exact ⟨⟨h3, h4⟩, h1, h2⟩

end TW9

end TwinLX

end LinearQuerySynthesis

