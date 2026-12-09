import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafGlue
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceB
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface3

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`dtAtoms`, `decAtoms`, `dtPar`, `dtAtoms_ev_m`, `dtAtoms_ev_p`, `decAtoms_ev`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-! ### Templates -/

def dtAtoms (t : ℤ) : List Atom :=
  [.lit 5, .lit 0, .var 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 1, .var 0,
    .lit 0, .lit 3, .lit 0, .lit 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 1,
    .var 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 4, .var 1, .lit 0, .lit 3,
    .lit 1, .lit 5, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 3, .lit 0, .lit 0,
    .lit 3, .lit (-1), .lit 3, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 7, .var 0,
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 8, .var 0, .lit 0, .lit 3, .lit 7,
    .lit 9, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1,
    .var 2, .lit 0, .lit 0, .lit 3, .lit (-1), .lit 10, .lit 0, .lit 5, .lit (-1), .var 5, .lit 0,
    .lit 2, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 0,
    .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 7, .lit 11, .lit 10, .lit 12, .lit t,
    .lit 6, .lit 13, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 5, .lit 14, .var 5, .lit 0, .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1),
    .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .var 4, .lit 0, .lit 0, .lit 3,
    .lit 14, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 5, .lit 0, .lit 2, .lit (-4), .lit (-1),
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 4, .lit 0, .lit 0, .lit 6, .lit (-1),
    .lit 0, .lit 0, .lit 7, .lit 15, .lit 17, .lit 12, .lit 7, .lit 16, .lit 17, .lit 12, .lit 2,
    .lit 14, .lit 18, .lit 0, .lit 3, .lit (-1), .lit 19, .lit 0, .lit 6, .lit (-1), .lit 0,
    .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit (-1), .lit 4, .lit 0, .lit 6, .lit (-1),
    .lit 0, .lit 0, .lit 7, .lit 11, .lit 4, .lit 21]

def decAtoms : List Atom :=
  [.lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .var 1, .lit 0, .lit 0, .lit 3, .lit 1, .lit (-1),
    .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 3, .lit (-4), .lit (-1), .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 7, .lit 2, .lit 1, .lit 0, .lit 7, .lit 2, .lit 0, .lit 1]

/-- The parameters of the degree test's templates. -/
def dtPar (k mb L : ℕ) : List ℤ :=
  [(k : ℤ), (mb : ℤ), (L : ℤ), ((2 ^ k : ℕ) : ℤ), ((L + 1 : ℕ) : ℤ), ((k + mb + 1 : ℕ) : ℤ)]

set_option maxRecDepth 20000 in
theorem dtAtoms_ev_m (k mb L : ℕ) :
    (dtAtoms 3).map (Atom.ev (dtPar k mb L)) = encLEs (ldtProg k mb L (-1)) := by
  simp [dtAtoms, dtPar, Atom.ev, encLEs, ldtProg, encLE, encWE, opd, WExp.size]

set_option maxRecDepth 20000 in
theorem dtAtoms_ev_p (k mb L : ℕ) :
    (dtAtoms 2).map (Atom.ev (dtPar k mb L)) = encLEs (ldtProg k mb L 1) := by
  simp [dtAtoms, dtPar, Atom.ev, encLEs, ldtProg, encLE, encWE, opd, WExp.size]

set_option maxRecDepth 20000 in
theorem decAtoms_ev (K D : ℕ) :
    decAtoms.map (Atom.ev [(K : ℤ), (D : ℤ)]) = encLEs (ldecProg K D) := by
  simp [decAtoms, Atom.ev, encLEs, ldecProg, encLE, encWE, opd, WExp.size]

set_option maxRecDepth 20000 in
theorem dtAtoms_length (t : ℤ) : (dtAtoms t).length = 200 := rfl

theorem decAtoms_length : decAtoms.length = 32 := rfl

/-! ### Output maps -/

theorem ofFn_eq_range {N : ℕ} (f : Fin N → ℕ × ℕ) (g : ℕ → ℕ × ℕ) (h : ∀ q : Fin N, f q = g q) :
    List.ofFn f = (List.range N).map g := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun q _ => h q

theorem encPr_append (l₁ l₂ : List (ℕ × ℕ)) : TwinRC.encPr (l₁ ++ l₂) = TwinRC.encPr l₁ ++ TwinRC.encPr l₂ := by
  simp [TwinRC.encPr, List.flatMap_append]

/-- **The degree test's output map, encoded.** -/
theorem encPr_ldtO (k mb : ℕ) :
    TwinRC.encPr (List.ofFn (ldtO k mb)) =
      ((List.range k).flatMap fun j : ℕ => [(0 : ℤ), (j : ℤ)]) ++
        (((List.range mb).flatMap fun j : ℕ => [(20 : ℤ), (j : ℤ)]) ++ [22, 0]) := by
  rw [ofFn_eq_range (ldtO k mb)
      (fun x : ℕ => if x < k then (0, x) else if x < k + mb then (20, x - k) else (22, 0)) (fun _ => rfl),
    show 1 * (k + mb + 1) = k + mb + 1 by ring, List.range_succ, List.range_add,
    List.map_append, List.map_append, encPr_append, encPr_append, List.append_assoc]
  congr 1
  · rw [List.map_congr_left (g := fun x : ℕ => ((0 : ℕ), x)) (fun x hx => by
      simp [List.mem_range.1 hx])]
    simp [TwinRC.encPr, List.flatMap_map]
  · congr 1
    · rw [List.map_map, List.map_congr_left (g := fun x : ℕ => ((20 : ℕ), x)) (fun x hx => by
        have := List.mem_range.1 hx
        simp [show ¬ k + x < k by omega, show k + x < k + mb by omega])]
      simp [TwinRC.encPr, List.flatMap_map]
    · simp [TwinRC.encPr]

/-! ### The numbered degree test -/

theorem tw3_encCz_zero (c : ECirc ℕ) : encCz 0 c = encC c := by
  simp [encCz, encC]

theorem ecirc_map_map {α β γ : Type*} (f : β → γ) (g : α → β) (c : ECirc α) :
    ECirc.map f (ECirc.map g c) = ECirc.map (f ∘ g) c := by
  simp only [ECirc.map, List.map_map]
  congr 1
  funext e
  cases e <;> rfl

end GenA2

end RS

end Refined

end LinearQuerySynthesis
