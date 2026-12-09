import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcNum

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
* `codeS`, `gateSN_eq`: an address-bit source as a code (`0` nothing, `1` an `X`, `w + 2` a CNOT from
  `w`).
* `codeN`: the code of the address bit `a` of a tag `(j, k)` in arithmetic (`apE n p`: the depth field
  width, `J`, `card EWX`, `K₁`, `qQ`, `KW`, `rCh`, the card of the grid wires); `srcAN_code`.
* `rowN`, `convAN_eq`: the address computation of a tag is `convR (cW + KE)` of its full row.
* Full encoded-output twin **`ec_twin`** is proved in `UniformQGen/TW5/EcTwin.lean`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ NumL IBC IBC.LP IBC.LP.TW5

/-- **The code of an address-bit source.** -/
def codeS : ZMod 2 ⊕ ℕ → ℕ
  | .inl b => b.val
  | .inr w => w + 2

theorem gateSN_eq (aN : ℕ) (s : ZMod 2 ⊕ ℕ) : gateSN aN s = srcG aN (codeS s) := by
  rcases s with b | w
  · fin_cases b <;> rfl
  · simp [gateSN, srcG, codeS]

/-- The parameters of the address codes. -/
structure AP where
  jW : ℕ
  J : ℕ
  cE : ℕ
  K : ℕ
  q : ℕ
  KW : ℕ
  r : ℕ
  G : ℕ

/-- **The code of the address bit `a` of the tag `(j, k)`.** -/
def codeN (P : AP) (j k a : ℕ) : ℕ :=
  if a < P.jW then j / 2 ^ a % 2
  else if a < P.jW + 3 then k / 2 ^ (a - P.jW) % 2
  else if j = 0 then (tw5_trmN P.K P.q P.KW (a - (P.jW + 3))).elim 0 (fun w => w + P.J * P.cE + 2)
  else stN P.K P.q P.KW P.r P.G k (a - (P.jW + 3)) + (P.J - j) * P.cE + 2

/-- The parameters of the chain. -/
noncomputable def apE (n p : ℕ) : AP :=
  ⟨OW.jW n, Prm.J n, Enum.card (EWXE n p), Prm.K₁ n p, Prm.qQ n p,
    CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3), rCh n p,
    Enum.card (GridQ.GW (Prm.L n p) (fieldDeg n))⟩

/-- The local-field wires of level `J`, numbered in the compiled circuit. -/
noncomputable def lwNE (n p : ℕ) : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option ℕ :=
  fun t u => (lwE n p (Prm.J n) t u).map fun w => num (Sum.inl (Sum.inl w) : CTop n p)

theorem nbit_val (x i : ℕ) : (nbit x i).val = x / 2 ^ i % 2 := by
  rw [nbit, ZMod.val_natCast, Nat.mod_mod]

theorem codeN_apE (n p j k a : ℕ) : codeN (apE n p) j k a =
    if a < OW.jW n then j / 2 ^ a % 2
    else if a < OW.jW n + 3 then k / 2 ^ (a - OW.jW n) % 2
    else if j = 0 then (tw5_trmN (Prm.K₁ n p) (Prm.qQ n p)
        (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (a - (OW.jW n + 3))).elim 0
        (fun w => w + Prm.J n * Enum.card (EWXE n p) + 2)
    else stN (Prm.K₁ n p) (Prm.qQ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (rCh n p) (Enum.card (GridQ.GW (Prm.L n p) (fieldDeg n))) k (a - (OW.jW n + 3)) +
        (Prm.J n - j) * Enum.card (EWXE n p) + 2 := rfl

/-- **The code of an address source** from the shifted local-field wires (any numbering `lwN`
with the shifts of `lwE_num`). -/
theorem srcAN_code' (n p : ℕ) {lwN : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option ℕ}
    (t : Fin (Prm.J n + 1) × Fin 8)
    (hlw : ∀ u : Fin (OW.locW n p), lwN t u = (lwShift n p t u).map (· + (Prm.J n - t.1) * Enum.card (EWXE n p)))
    (a : AW n p) : codeS (srcAN lwN t a) = codeN (apE n p) t.1 t.2 a := by
  rw [codeN_apE]
  unfold srcAN
  by_cases h1 : (a : ℕ) < OW.jW n
  · rw [ite_eq_left h1, ite_eq_left h1, codeS, nbit_val]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (a : ℕ) < OW.jW n + 3
  · rw [dite_eq_left h2, ite_eq_left h2, codeS, nbit_val]
  rw [dite_eq_right h2, ite_eq_right h2, hlw]
  unfold lwShift
  by_cases h0 : (t.1 : ℕ) = 0
  · rw [ite_eq_left h0, ite_eq_left h0, h0, Nat.sub_zero]
    cases tw5_trmN (Prm.K₁ n p) (Prm.qQ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (a - (OW.jW n + 3)) with
    | none => rfl
    | some w => rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    rfl

theorem lwNE_eq (n p : ℕ) (t : Fin (Prm.J n + 1) × Fin 8) (u : Fin (OW.locW n p)) :
    lwNE n p t u = (lwShift n p t u).map (· + (Prm.J n - t.1) * Enum.card (EWXE n p)) := by
  have hl := lwE_num n p t u (Prm.J n) (by have := t.1.2; omega)
  have e : (fun w : WRE n p (Prm.J n) => num (Sum.inl (Sum.inl w) : CTop n p)) = num := by
    funext w; rw [num_inl, num_inl]
  rw [lwNE, e]
  exact hl

theorem srcAN_code (n p : ℕ) (t : Fin (Prm.J n + 1) × Fin 8) (a : AW n p) :
    codeS (srcAN (lwNE n p) t a) = codeN (apE n p) t.1 t.2 a :=
  srcAN_code' n p t (lwNE_eq n p t) a

/-- **The full row of a tag `(j, k)`**: every address bit with its code. -/
def rowN (P : AP) (A j k : ℕ) : List (ℕ × ℕ) := (List.range A).map fun a => (a, codeN P j k a)

theorem card_fin' (k : ℕ) : Enum.card (Fin k) = k := rfl

theorem card_sum' (α β : Type) [Enum α] [Enum β] : Enum.card (α ⊕ β) = Enum.card α + Enum.card β := rfl

theorem num_unit' (u : Unit) : num u = 0 := rfl

theorem num_auxW (n p : ℕ) (a : AW n p) :
    num (auxW (W := WL n p (Prm.J n)) (OW.KM n p (rCh n p)) a : CTop n p) =
      Enum.card (WL n p (Prm.J n)) + OW.KM n p (rCh n p) + a := by
  simp only [auxW, num_inr, num_inl, num_fin, card_fin']
  omega

theorem num_bufW (n p : ℕ) (k : Fin (OW.KM n p (rCh n p))) :
    num (bufW (W := WL n p (Prm.J n)) (OW.KM n p (rCh n p)) (AW n p) k : CTop n p) =
      Enum.card (WL n p (Prm.J n)) + k := by
  simp only [bufW, num_inr, num_inl, num_fin]

theorem num_respW (n p : ℕ) :
    num (respW (WL n p (Prm.J n)) (OW.KM n p (rCh n p)) (AW n p) : CTop n p) =
      Enum.card (WL n p (Prm.J n)) + OW.KM n p (rCh n p) + (OW.jW n + 3 + OW.locW n p) := by
  simp only [respW, num_inr, num_unit', card_sum', card_fin']
  omega

/-- **The address computation as `convR` of a full row** (any address numbering `auxN a = cWK + a`). -/
theorem convAN_eq' (n p : ℕ) {lwN : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option ℕ}
    {auxN : AW n p → ℕ} {cWK : ℕ} (haux : ∀ a, auxN a = cWK + a) (t : Fin (Prm.J n + 1) × Fin 8)
    {code : ℕ → ℕ} (hcode : ∀ a : AW n p, codeS (srcAN lwN t a) = code a) :
    convAN n p lwN auxN t = convR cWK ((List.range (OW.jW n + 3 + OW.locW n p)).map fun a => (a, code a)) := by
  unfold convAN convR
  rw [List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun a _ => ?_
  rw [gateSN_eq, hcode, haux]

theorem convAN_eq (n p : ℕ) (t : Fin (Prm.J n + 1) × Fin 8) :
    convAN n p (lwNE n p) (fun a => num (auxW (W := WL n p (Prm.J n)) (OW.KM n p (rCh n p)) a : CTop n p)) t =
      convR (Enum.card (WL n p (Prm.J n)) + OW.KM n p (rCh n p))
        (rowN (apE n p) (OW.jW n + 3 + OW.locW n p) t.1 t.2) :=
  convAN_eq' n p (num_auxW n p) t (srcAN_code n p t)

end GenA2

end RS

end Refined

end LinearQuerySynthesis

