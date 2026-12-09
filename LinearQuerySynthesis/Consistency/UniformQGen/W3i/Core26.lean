import LinearQuerySynthesis.Consistency.UniformQGen.W3j.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-!
`gate₂`'s core is the adjoint of `gate₅`'s (`c2X_eq_adj`) and `gate₆`'s is `gate₂`'s twice. So:

`Core5S` is the hypothesis supplied to `core5_twin_of_s` and `core2_twin_of_s` (discharged by
`core5_twin_s` in `UniformQGen/TW17/Final.lean`), and `core6_twin_of_core2` builds the `gate₆` core
twin from a `core2` twin.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen Exec IBC IBC.LP

/-! ### The cores, numbered -/

theorem length_encC (c : List (EG ℕ)) : (encC c).length = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    rw [show encC (g :: c) = IBC.LP.encG g ++ encC c from rfl, List.length_append, IBC.LP.length_encG, ih,
      List.length_cons]
    ring

theorem encC_append (c d : List (EG ℕ)) : encC (c ++ d) = encC c ++ encC d := by
  simp [encC, List.flatMap_append]

theorem num_c2E (n p i : ℕ) :
    ECirc.map num (c2E n p i) = ECirc.adj (ECirc.map num (c5E n p i)) := by
  have e : c2E n p i = ECirc.adj (c5E n p i) := c2X_eq_adj ..
  rw [e]
  exact adj_map num _

theorem num_c6E (n p i : ℕ) :
    ECirc.map num (c6E n p i) = ECirc.map num (c2E n p i) ++ ECirc.map num (c2E n p i) :=
  List.map_append ..

theorem length_num_c2E (n p i : ℕ) :
    (ECirc.map num (c2E n p i)).length = (ECirc.map num (c5E n p i)).length := by
  rw [num_c2E]
  simp [ECirc.adj]

/-! ### The adjoint of a fixed circuit at any address -/

theorem adjC_twinU (c : List (EG ℕ)) :
    IsTwin adjCP 2 (fun xs m => ∃ a : ℕ, xs = [(a : ℤ), (c.length : ℤ)] ∧ HeapAt m a (encC c))
      (fun _ _ => encC (ECirc.adj c)) (fun _ => 36 * c.length + 4) (fun _ => 2) where
  ws := (adjC_twin c 0).ws
  run xs m _ hp := by
    obtain ⟨a, rfl, hH⟩ := hp
    exact (adjC_twin c a).run _ m rfl ⟨rfl, hH⟩
  work xs m _ hp := by
    obtain ⟨a, rfl, hH⟩ := hp
    exact (adjC_twin c a).work _ m rfl ⟨rfl, hH⟩
  fits Z xs m _ hp hB hE hM h1 h2 := by
    obtain ⟨a, rfl, hH⟩ := hp
    exact (adjC_twin c a).fits Z _ m rfl ⟨rfl, hH⟩ hB hE hM h1 h2

/-- **The heap-held adjoint after a copy** (level `6`: `n, p, i, len, h + len, h`): `len / 3` gates,
then `adjCP` on the address `h` and the number of gates. -/
theorem adjAfterMat_twin (c : List (EG ℕ)) :
    IsTwin (.bind .div (.var 3) (.lit 3) (adjCP.call 2 7 [.var 5, .var 6])) 6
      (fun ys m => ys.getD 3 0 = ((encC c).length : ℤ) ∧ ∃ a : ℕ, ys.getD 5 0 = a ∧ HeapAt m a (encC c))
      (fun _ _ => encC (ECirc.adj c)) (fun _ => 36 * c.length + 5) (fun _ => 2) := by
  have TC : IsTwin (adjCP.call 2 7 [.var 5, .var 6]) 7
      (fun Y m => ∃ a : ℕ, Y.getD 5 0 = a ∧ Y.getD 6 0 = (c.length : ℤ) ∧ HeapAt m a (encC c))
      (fun _ _ => encC (ECirc.adj c)) (fun _ => 36 * c.length + 4) (fun _ => 2) := by
    refine IsTwin.callT (adjC_twinU c) rfl ?_ _ ?_ _ _ (fun _ _ _ _ => le_refl _) ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp only [Atom.WS] <;> omega
    · rintro Y m _ ⟨a, e5, e6, hH⟩
      exact ⟨a, by show [Y.getD 5 0, Y.getD 6 0] = _; rw [e5, e6], hH⟩
    · intro Z Y m _ _ hBZ
      refine ⟨hBZ, ?_⟩
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> trivial
  refine TW5.bind .div (.var 3) (.lit 3) (show 3 < 6 by omega) trivial TC ?_ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _) ?_
  · rintro ys m hl ⟨e3, a, e5, hH⟩
    refine ⟨a, ?_, ?_, hH⟩
    · rw [getD_append_lt (l := ys) (show 5 < ys.length by omega)]
      exact e5
    · rw [getD_snoc_len (l := ys) (show 6 = ys.length by omega)]
      show Op.div.app (ys.getD 3 0) 3 = _
      rw [e3, length_encC]
      show ((3 * c.length : ℕ) : ℤ) / 3 = _
      omega
  · rintro Z ys m hl ⟨e3, a, e5, hH⟩ - - - - h2
    have hlen := hH.1
    have h2' : m.heap.length + (36 * c.length + 5) < 2 ^ Z := h2
    rw [length_encC] at hlen e3
    show (Op.div.app (ys.getD 3 0) 3).natAbs < 2 ^ Z
    rw [e3]
    show (((3 * c.length : ℕ) : ℤ) / 3).natAbs < 2 ^ Z
    omega

/-! ### The rows -/

/-- Auxiliary specification `Core5S`. -/
def Core5S : Prop := ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c5E n p i)))
      (fun _ => 135 * (ECirc.map num (c5E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- **The `gate₅` core twin** derived from `Core5S` (`core5_twin_s` in `UniformQGen/TW17/Final.lean`). -/
theorem core5_twin_of_s (h : Core5S) : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c5E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c5E n p i)).length + C * (n + p + 1) ^ j)
      (fun _ => C * (n + p + 1)) := by
  obtain ⟨T, C, j, hT⟩ := h
  exact ⟨T, C, j, fun n p i => (hT n p i).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => by omega) (fun _ => le_refl _)⟩

/-- **The `gate₂` core twin** derived from `Core5S` (`core5_twin_s` in `UniformQGen/TW17/Final.lean`). -/
theorem core2_twin_of_s (h : Core5S) : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c2E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c2E n p i)).length + C * (n + p + 1) ^ j)
      (fun _ => C * (n + p + 1)) := by
  obtain ⟨T, C, j, hT⟩ := h
  refine ⟨matP 3 (shiftP T 3 1) (.bind .div (.var 3) (.lit 3) (adjCP.call 2 7 [.var 5, .var 6])), C + 16, j,
    fun n p i => ?_⟩
  have hpow : 1 ≤ (n + p + 1) ^ j := Nat.one_le_pow _ _ (by omega)
  have hlen := length_num_c2E n p i
  refine TW5.weaken (IsTwin.mat (hT n p i) (adjAfterMat_twin (ECirc.map num (c5E n p i))) ?_
    (fun _ => 64 * 3 * (ECirc.map num (c2E n p i)).length + (C + 16) * (n + p + 1) ^ j)
    (fun _ => (C + 16) * (n + p + 1)) ?_ ?_) (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)
  · intro xs m hl _
    refine ⟨?_, (T.run xs m).heap.length, ?_, (topAt_append m.buf _ _).1⟩
    · have h := getD_len_add xs (matEnv (T.run xs m) (encC (ECirc.map num (c5E n p i)))) 0
      rw [hl] at h
      exact h
    · have h := getD_len_add xs (matEnv (T.run xs m) (encC (ECirc.map num (c5E n p i)))) 2
      rw [hl] at h
      exact h
  · intro xs m _ _
    rw [length_encC, hlen]
    have e : (C + 16) * (n + p + 1) ^ j = C * (n + p + 1) ^ j + 16 * (n + p + 1) ^ j := by ring
    rw [e]
    omega
  · intro xs m _ _
    refine ⟨Nat.mul_le_mul_right _ (by omega), ?_⟩
    show 2 ≤ (C + 16) * (n + p + 1)
    have : 1 ≤ n + p + 1 := by omega
    nlinarith
  · intro xs m _ _
    show encC (ECirc.adj (ECirc.map num (c5E n p i))) = encC (ECirc.map num (c2E n p i))
    rw [num_c2E]

/-- **The `gate₆` core twin** derived from a `gate₂` core twin (`core2_twin_of_s`). -/
theorem core6_twin_of_core2 (h : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c2E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c2E n p i)).length + C * (n + p + 1) ^ j)
      (fun _ => C * (n + p + 1))) :
    ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c6E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c6E n p i)).length + C * (n + p + 1) ^ j)
      (fun _ => C * (n + p + 1)) := by
  obtain ⟨T, C, j, hT⟩ := h
  refine ⟨.seq T T, 2 * C, j, fun n p i => ?_⟩
  refine ((hT n p i).seq (hT n p i) (fun _ _ _ hp => hp)).mono (fun _ _ _ h => h) ?_ ?_ ?_
  · intro xs m _ _
    rw [num_c6E, encC_append]
  · intro xs
    rw [num_c6E, List.length_append]
    exact le_of_eq (by ring)
  · intro xs
    show C * (n + p + 1) ≤ 2 * C * (n + p + 1)
    nlinarith

end GenA2

end RS

end Refined

end LinearQuerySynthesis

