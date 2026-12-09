import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafDecV

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* **`mixE_eq`**: the numbered mixed exchange of stage `i + 1` is the canonical permutation circuit
  numbered by TwinNum Iface3's `nuMxT` (`lpMixC_eq`);
* `clog_succ_eq`: `⌈log₂(L+1)⌉ + 1 = e_*(L)` for `L ≥ 1`;
* the program `lmixProg K K K ℓ c D` encoded: the head, `ℓ` multiplication steps, the exchange, `ℓ`
  division steps, each a template over a few values (`headAtoms`, `mulAtoms`, `midAtoms`, `divAtoms`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- The numbered mixed exchange of stage `i + 1` (the tail of `colE`). -/
noncomputable def mixEx (n p i : ℕ) : ECirc ℕ :=
  mixXN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) (Prm.K₁ n p)
    (Nat.clog 2 (Prm.L n p + 1)) (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i)))
    (Enum.card (TgC (Prm.L n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))))
    (nuMx (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl))

theorem cardTgC (L k : ℕ) : Enum.card (TgC L (Fin k)) = (L + 1) * k * 2 := rfl

theorem cardFin (k : ℕ) : Enum.card (Fin k) = k := rfl

theorem clog_succ_eq {L : ℕ} (hL : 1 ≤ L) : Nat.clog 2 (L + 1) + 1 = estar L := by
  unfold estar
  rw [Nat.clog_of_two_le (n := 2 * L + 1) (by norm_num) (by omega)]
  have e : (2 * L + 1 + 2 - 1) / 2 = L + 1 := by omega
  rw [e]

/-- The default wire of the mixed exchange (`K` the label width). -/
def mixDflt (K ℓ : ℕ) : LocW (K + K + K + 4) (K + K + 1 + K) 1 (2 + (55 + 42 * ℓ) * (K + K + K + 4)) :=
  .inr (.inr (.inr ⟨0, by omega⟩))

theorem mix_dflt (K ℓ : ℕ) :
    ((Enum.equiv (mixDflt K ℓ) : Fin (Enum.card (LocW (K + K + K + 4) (K + K + 1 + K) 1
      (2 + (55 + 42 * ℓ) * (K + K + K + 4))))) : ℕ) = 2 * (3 * K + 1) + 3 := by
  simp [mixDflt, Enum.equiv, Enum.card]
  omega

theorem mixE_eq (n p i : ℕ) :
    mixEx n p i = ECirc.map
      (nuMx (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
        (Sum.elim (lpMixIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (Prm.K₁ n p) (Prm.K₁ n p)) Sum.inr :
          LocW (Prm.K₁ n p + Prm.K₁ n p + Prm.K₁ n p + 4) (Prm.K₁ n p + Prm.K₁ n p + 1 + Prm.K₁ n p) 1
            (2 + (55 + 42 * Nat.clog 2 (Prm.L n p + 1)) * (Prm.K₁ n p + Prm.K₁ n p + Prm.K₁ n p + 4)) → _))
      (lpermCan (Prm.K₁ n p + Prm.K₁ n p + Prm.K₁ n p + 4) (Prm.K₁ n p + Prm.K₁ n p + 1 + Prm.K₁ n p) 1
        (2 + (55 + 42 * Nat.clog 2 (Prm.L n p + 1)) * (Prm.K₁ n p + Prm.K₁ n p + Prm.K₁ n p + 4))
        (mixDflt (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1)))
        (lmixProg (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))
          (dimR (Prm.d₀ n) (Prm.s n) i) ((Prm.L n p + 1) * dimR (Prm.d₀ n) (Prm.s n) i * 2))
        (lmixProg (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))
          (dimR (Prm.d₀ n) (Prm.s n) i) ((Prm.L n p + 1) * dimR (Prm.d₀ n) (Prm.s n) i * 2))
        (lmixO (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1)))
        (lmixO (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1)))) := by
  unfold mixEx mixXN
  rw [lpMixC_eq, ecirc_map_map]
  rfl

/-! ### The program, piece by piece -/

theorem encLEs_append (a b : List LE) : encLEs (a ++ b) = encLEs a ++ encLEs b := by
  simp [encLEs, List.flatMap_append]

/-- The multiplication steps in closed form: step `j` at base `t + 6 j`. -/
theorem mulSteps_succ (Z c : ℕ) : ∀ (s t xi acc i : ℕ),
    mulSteps Z c t xi acc i (s + 1) = LX.mulStep t xi acc Z c i ++
      (List.range s).flatMap fun j => LX.mulStep (t + 6 + 6 * j) (t + 6 * j) (t + 6 * j + 5) Z c (i + 1 + j)
  | 0, t, xi, acc, i => by simp [mulSteps]
  | s + 1, t, xi, acc, i => by
    rw [mulSteps, mulSteps_succ Z c s (t + 6) t (t + 5) (i + 1), List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [mul_zero, add_zero]
    congr 2
    apply List.flatMap_congr
    intro j _
    congr 1 <;> simp only [Nat.succ_eq_add_one] <;> omega

/-- The division steps in closed form: step `j` at base `t + 7 j`, quotient bit `i - j`. -/
theorem divSteps_succ (Z c S : ℕ) : ∀ (i t r qv : ℕ),
    divSteps Z c S t r qv (i + 1) = divStep t r qv Z c S i ++
      (List.range i).flatMap fun j => divStep (t + 7 + 7 * j) (t + 4 + 7 * j) (t + 6 + 7 * j) Z c S (i - 1 - j)
  | 0, t, r, qv => by simp [divSteps]
  | i + 1, t, r, qv => by
    rw [divSteps, divSteps_succ Z c S i (t + 7) (t + 4) (t + 6), List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [mul_zero, add_zero, Nat.add_sub_cancel]
    congr 2
    apply List.flatMap_congr
    intro j hj
    have := List.mem_range.1 hj
    congr 1 <;> simp only [Nat.succ_eq_add_one] <;> omega

/-! ### Templates -/

/-- `lmixHead K K` encoded, over `[K]`. -/
def headAtoms : List Atom :=
  [.lit 5, .lit 0, .var 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .lit 1, .var 0, .lit 0,
    .lit 3, .lit 0, .lit 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 5, .lit 1, .var 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .lit 4, .var 0, .lit 0,
    .lit 3, .lit 1, .lit 5, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 5, .lit 4, .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .lit 7, .lit 1, .lit 0,
    .lit 3, .lit 4, .lit 8, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

theorem headAtoms_ev (K : ℕ) : headAtoms.map (Atom.ev [(K : ℤ)]) = encLEs (lmixHead K K) := by
  simp [headAtoms, Atom.ev, encLEs, lmixHead, encLE, encWE, opd]

/-- One multiplication step `LX.mulStep t xi acc 10 c i` encoded, over
`[t, t + 1, t + 2, t + 3, t + 4, xi, acc, c 2^i]` (variables `d … d + 7`). -/
def mulAtoms (d : ℕ) : List Atom :=
  [.lit 5, .var (d + 5), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .var d, .lit 1, .lit 0,
    .lit 3, .var (d + 5), .var (d + 1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .var (d + 7), .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 7, .var (d + 2), .var (d + 3), .lit 10,
    .lit 2, .var (d + 6), .var (d + 4), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

theorem mulAtoms_ev (pre : List ℤ) (t xi acc c i : ℕ) :
    (mulAtoms pre.length).map (Atom.ev (pre ++ [(t : ℤ), ((t + 1 : ℕ) : ℤ), ((t + 2 : ℕ) : ℤ),
      ((t + 3 : ℕ) : ℤ), ((t + 4 : ℕ) : ℤ), (xi : ℤ), (acc : ℤ), ((c * 2 ^ i : ℕ) : ℤ)])) =
      encLEs (LX.mulStep t xi acc 10 c i) := by
  simp [mulAtoms, Atom.ev, encLEs, LX.mulStep, encLE, encWE, opd]

/-- The exchange `lmixMid K D P t` encoded, over
`[K, D, P, t, t + 1, t + 2, t + 3, t + 4, t + 6, t + 7]` (variables `d … d + 9`). -/
def midAtoms (d : ℕ) : List Atom :=
  [.lit 2, .lit 6, .var (d + 2), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .var (d + 3), .lit 1, .lit 0,
    .lit 2, .lit 9, .var (d + 4), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .var (d + 1), .lit 0, .lit 0, .lit 3, .lit 7, .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var d, .lit 0, .lit 3, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 7, .var (d + 6), .lit 7, .var (d + 5),
    .lit 7, .var (d + 6), .var (d + 5), .lit 7,
    .lit 5, .var (d + 7), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .var (d + 8), .lit 1, .lit 0,
    .lit 3, .var (d + 7), .var (d + 9), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

theorem midAtoms_ev (pre : List ℤ) (K D P t : ℕ) :
    (midAtoms pre.length).map (Atom.ev (pre ++ [(K : ℤ), (D : ℤ), (P : ℤ), (t : ℤ), ((t + 1 : ℕ) : ℤ),
      ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), ((t + 4 : ℕ) : ℤ), ((t + 6 : ℕ) : ℤ), ((t + 7 : ℕ) : ℤ)])) =
      encLEs (lmixMid K D P t) := by
  simp [midAtoms, Atom.ev, encLEs, lmixMid, encLE, encWE, opd, WExp.size]

/-- One division step `divStep t r qv 10 c S i` encoded, over
`[t, t + 1, t + 2, t + 3, t + 5, r, qv, c 2^i, S, i]` (variables `d … d + 9`). -/
def divAtoms (d : ℕ) : List Atom :=
  [.lit 1, .var (d + 7), .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 3, .var (d + 5), .var d, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 5, .var (d + 1), .var (d + 8), .lit 0, .lit 2, .lit (-2), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 7, .var (d + 2), .var d, .lit 10,
    .lit 3, .var (d + 5), .var (d + 3), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .var (d + 2), .var (d + 9), .lit 0,
    .lit 2, .var (d + 6), .var (d + 4), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

theorem divAtoms_ev (pre : List ℤ) (t r qv c S i : ℕ) :
    (divAtoms pre.length).map (Atom.ev (pre ++ [(t : ℤ), ((t + 1 : ℕ) : ℤ), ((t + 2 : ℕ) : ℤ),
      ((t + 3 : ℕ) : ℤ), ((t + 5 : ℕ) : ℤ), (r : ℤ), (qv : ℤ), ((c * 2 ^ i : ℕ) : ℤ), (S : ℤ), (i : ℤ)])) =
      encLEs (divStep t r qv 10 c S i) := by
  simp [divAtoms, Atom.ev, encLEs, divStep, encLE, encWE, opd, WExp.size]

end GenA2

end RS

end Refined

end LinearQuerySynthesis
