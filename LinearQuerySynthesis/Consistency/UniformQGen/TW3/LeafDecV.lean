import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafG4T

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* **`decE_eq`**: the numbered label exchange of stage `i + 1` is the canonical permutation circuit
  numbered by TwinNum Iface3's `nuDcT` (`lpDecC_eq`);
* `dec_dflt`: its default wire's index `4 K + 4`; `cardTgR`: `D = dimR + s + L`;
* **`decT_twin`** (the let-program, a 32-atom template), **`decO_twin`** (the output map, two loops).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- The numbered label exchange of stage `i + 1` (the tail of `rowE`). -/
noncomputable def decEx (n p i : ℕ) : ECirc ℕ :=
  decXN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (Enum.card (TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))))
    (nuDc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl))

theorem cardTgR (L s k : ℕ) : Enum.card (TgR L s (Fin k)) = k + s + L := rfl

/-- The default wire of the label exchange. -/
def decDflt (K : ℕ) : LocW (K + 2) K 2 (2 + 20 * (K + 2)) := .inr (.inr (.inr ⟨0, by omega⟩))

theorem dec_dflt (K : ℕ) :
    ((Enum.equiv (decDflt K) : Fin (Enum.card (LocW (K + 2) K 2 (2 + 20 * (K + 2))))) : ℕ) = 4 * K + 4 := by
  simp [decDflt, Enum.equiv, Enum.card]
  omega

theorem decE_eq (n p i : ℕ) :
    decEx n p i = ECirc.map
      (nuDc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
        (Sum.elim (lpDecIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) Sum.inr :
          LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (2 + 20 * (Prm.K₁ n p + 2)) → _))
      (lpermCan (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (2 + 20 * (Prm.K₁ n p + 2)) (decDflt (Prm.K₁ n p))
        (ldecProg (Prm.K₁ n p) (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p))
        (ldecProg (Prm.K₁ n p) (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p))
        (ldecO (Prm.K₁ n p)) (ldecO (Prm.K₁ n p))) := by
  unfold decEx decXN
  rw [lpDecC_eq, ecirc_map_map]
  rfl

/-- **The label exchange's output map, encoded.** -/
theorem tw3_encPr_ldecO (K : ℕ) :
    TwinRC.encPr (List.ofFn (ldecO K)) =
      ((List.range K).flatMap fun j : ℕ => [(3 : ℤ), (j : ℤ)]) ++
        ((List.range K).flatMap fun j : ℕ => [(4 : ℤ), (j : ℤ)]) := by
  rw [ofFn_eq_range (ldecO K) (fun x : ℕ => if x < K then (3, x) else (4, x - K)) (fun _ => rfl),
    two_mul, List.range_add, List.map_append, encPr_append]
  congr 1
  · rw [List.map_congr_left (g := fun x : ℕ => ((3 : ℕ), x)) (fun x hx => by
      simp [List.mem_range.1 hx])]
    simp [TwinRC.encPr, List.flatMap_map]
  · rw [List.map_map, List.map_congr_left (g := fun x : ℕ => ((4 : ℕ), x)) (fun x hx => by
      simp)]
    simp [TwinRC.encPr, List.flatMap_map]

/-- The writer of the label exchange's output map over `[K, D]`. -/
def decOP : LProg :=
  .seq (.loop (.var 0) (outsP [.lit 3, .var 2])) (.loop (.var 0) (outsP [.lit 4, .var 2]))

theorem decO_twin (K D B : ℕ) (hB : 5 ≤ B) :
    IsTwin decOP 2 (fun xs _ => xs = [(K : ℤ), (D : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (ldecO K))) (fun _ => 2 + K * (4 + 2) + (2 + K * (4 + 2)))
      (fun _ => B) := by
  have h0 := pairLoop_twin 3 (by norm_num) (v := 0) (by norm_num) [(K : ℤ), (D : ℤ)] rfl K rfl B hB
  have h1 := pairLoop_twin 4 (by norm_num) (v := 0) (by norm_num) [(K : ℤ), (D : ℤ)] rfl K rfl B hB
  refine (h0.seq h1 (fun xs m _ hp => hp)).mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _)
    (fun _ => le_refl _)
  intro xs m _ _
  rw [tw3_encPr_ldecO]

theorem decT_twin (K D B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP decAtoms) 2 (fun xs _ => xs = [(K : ℤ), (D : ℤ)] ∧ True)
      (fun _ _ => encLEs (ldecProg K D)) (fun _ => 64) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) decAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact decAtoms_ev K D) (fun _ => by rw [decAtoms_length])
    (fun _ => le_refl _)

theorem encLEs_dec_len (K D : ℕ) : (encLEs (ldecProg K D)).length = 32 := by
  rw [← decAtoms_ev, List.length_map, decAtoms_length]

theorem decO_ok (K D : ℕ) (q : Fin (2 * K)) :
    (ldecO K q).1 < 2 + (ldecProg K D).length ∧ (ldecO K q).2 < K + 2 := by
  have hq := q.2
  unfold ldecO ldecProg
  split_ifs <;> simp <;> omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
