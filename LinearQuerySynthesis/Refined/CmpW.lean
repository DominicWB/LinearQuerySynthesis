/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ChnW

/-!
# The circuit of Appendix H.4 compiled to queries of `OW.oracleBitWire`

The elementary word circuit of `levelSpecXE_top` reads its words by lookups. Each lookup is
compiled (`Elem.ecompile`) to one query of a Boolean function of the word buffer (the mask), the
address wires and the register wires. Here that function is **`OW.oracleBitWire`** itself, on the
address `selA`: the mask from the buffer, the depth, kind and local field from the address wires,
and the retained phase history read in place from the register wires that hold it.

* `wordAt_mask`, **`oracleBitWire_append`**: the oracle is linear in the mask: the parity of the
  mask with the word read under unit masks.
* `valS`, `setRC`, **`perm_setRC_off`**, **`perm_setRC_on`**, **`setRC_spec`**: a reversible circuit writing constants and copies of register
  wires on clean address wires.
* `AW`, `srcA`, `alphaA`, `convA`, **`convA_spec`**: the address computation of a lookup: the depth
  and kind of its tag (constants) and its local field (copies of the wires `lw`).
* `histW`, `selA`, **`selA_eq`**: on the codes of the register the address is `WireA.addrAt`.
* `gatesW`, `qubitsW`: the elementary gates and the wires of the compiled circuit: those of the
  word circuit (`gCX`, `wRX + wPX`) plus, per query, the address computation and its inverse, and
  the word buffer, the address wires and the response wire.
* **`refined_wire_compiled`**: one elementary circuit with `26 J + 106` queries of
  `OW.oracleBitWire n p r U_in` at the addresses `selA`, at most `gatesW n p r` elementary gates on
  at most `qubitsW n p r` wires, and `n` data wires `dW` (the clean codes hold the data on `dW` and
  `0` on every other wire, from the property of `LevelSpecXE` that the data port `0` is all-zero),
  whose block between the clean data inputs is within
  `2^{-(p+1)}/8 + (32 L_{26} + 4096 J) 2^{-r} + (53 d₀ + 48 e_* J)·8·2^{-r}` of `U`.
* `ecompile_impl_ref`: the compiled circuit of `P`, `o`, `P†`, for `o` the circuit with the
  references of its transforms removed (`RefC.RefRel P e o`), has the error of `e`, for words that
  ignore the wires of `P`; `gatesWR`: twice the gates of the preparation of the reference, `gOX`
  and the compiled queries; **`refined_wire_compiled_ref`**: `refined_wire_compiled` with the
  reference prepared once, at most `gatesWR n p r` gates.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-! ### The oracle is linear in the mask -/

section Mask

variable {n p r : ℕ}

theorem append_val {α : Type*} {m k : ℕ} (a : Fin m → α) (b : Fin k → α) (u : Fin (m + k)) :
    Fin.append a b u = if h : (u : ℕ) < m then a ⟨u, h⟩ else b ⟨u - m, by omega⟩ := by
  obtain ⟨u, hu⟩ := u
  by_cases h : u < m
  · rw [dite_eq_left h]
    exact Fin.append_left a b ⟨u, h⟩
  · rw [dite_eq_right h]
    have e : (⟨u, hu⟩ : Fin (m + k)) = Fin.natAdd m ⟨u - m, by omega⟩ := Fin.ext (by simp; omega)
    show Fin.append a b ⟨u, hu⟩ = b ⟨u - m, by omega⟩
    conv_lhs => rw [e]
    exact Fin.append_right a b _

/-- The fields of an address beyond the mask do not depend on the mask. -/
theorem bitAt_append (m m' : Fin (OW.KM n p r) → ZMod 2)
    (rest : Fin (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) → ZMod 2) {t : ℕ}
    (ht : OW.KM n p r ≤ t) :
    OW.bitAt (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) t =
      OW.bitAt (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) t := by
  unfold OW.bitAt
  split_ifs with h
  · rw [append_val, append_val, dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]
  · rfl

theorem fieldV_append (m m' : Fin (OW.KM n p r) → ZMod 2)
    (rest : Fin (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) → ZMod 2) {o k : ℕ}
    (ho : OW.KM n p r ≤ o) :
    OW.fieldV (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) o k =
      OW.fieldV (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) o k :=
  OW.fieldV_congr fun t h1 _ => bitAt_append m m' rest (by omega)

/-- **The word and the depth of an address do not depend on its mask.** -/
theorem wordAt_mask (o : PrmB.Tree n p) (m m' : Fin (OW.KM n p r) → ZMod 2)
    (rest : Fin (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) → ZMod 2) :
    OW.wordAt n p r o (Fin.append m rest) = OW.wordAt n p r o (Fin.append m' rest) ∧
      OW.depthW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
        OW.depthW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) := by
  have hf : ∀ o k, OW.KM n p r ≤ o →
      OW.fieldV (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) o k =
        OW.fieldV (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) o k :=
    fun o k ho => fieldV_append m m' rest ho
  have hKH := KM_lt_width (n := n) (p := p) (r := r)
  have hz : OW.zAt (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.zAt (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) := by
    funext l
    unfold OW.zAt OW.blk
    rw [hf _ _ (by omega)]
    congr 1
    funext u h
    rw [hf _ _ (by omega)]
  have hlab : OW.labW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.labW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) := by
    funext i
    exact bitAt_append m m' rest (by simp only [OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ]; omega)
  have hoff : OW.offW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.offW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) :=
    Fin.ext (hf _ _ (by simp only [OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ]; omega))
  have hkind : OW.kindW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.kindW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) :=
    Fin.ext (hf _ _ (by simp only [OW.pC, OW.pJ]; omega))
  have hdep : OW.depthW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) =
      OW.depthW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) :=
    hf _ _ (by simp only [OW.pJ]; omega)
  refine ⟨?_, hdep⟩
  unfold OW.wordAt
  rw [hz, hlab, hoff, hkind, hdep, hf (OW.pX n p r) _ (by simp only [OW.pX, OW.pC, OW.pJ]; omega),
    hf (OW.pM n p r) _ (by simp only [OW.pM, OW.pX, OW.pC, OW.pJ]; omega),
    hf (OW.pA n p r) _ (by simp only [OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ]; omega)]

theorem maskW_append (m : Fin (OW.KM n p r) → ZMod 2)
    (rest : Fin (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) → ZMod 2) :
    OW.maskW (Fin.append m rest : Fin (OW.width n p r) → ZMod 2) = m := by
  funext i
  exact Fin.append_left m rest i

/-- **The wire oracle is linear in the mask**: the parity of the mask with the word read under the
unit masks. -/
theorem oracleBitWire_append (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (m : Fin (OW.KM n p r) → ZMod 2)
    (rest : Fin (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) → ZMod 2) :
    OW.oracleBitWire n p r Uin (Fin.append m rest) =
      dot (fun j => OW.oracleBitWire n p r Uin (Fin.append (Pi.single j 1) rest)) m := by
  have hw : ∀ m', OW.wordAt n p r (PrmB.qEval n p (Prm.inQC n p Uin)) (Fin.append m' rest) =
      OW.wordAt n p r (PrmB.qEval n p (Prm.inQC n p Uin)) (Fin.append 0 rest) :=
    fun m' => (wordAt_mask _ m' 0 rest).1
  have hd : ∀ m', OW.depthW (Fin.append m' rest : Fin (OW.width n p r) → ZMod 2) =
      OW.depthW (Fin.append (0 : Fin (OW.KM n p r) → ZMod 2) rest : Fin (OW.width n p r) → ZMod 2) :=
    fun m' => (wordAt_mask (PrmB.qEval n p (Prm.inQC n p Uin)) m' 0 rest).2
  unfold OW.oracleBitWire
  simp only [hd, maskW_append]
  by_cases hJ : OW.depthW (Fin.append (0 : Fin (OW.KM n p r) → ZMod 2) rest :
      Fin (OW.width n p r) → ZMod 2) ≤ Prm.J n
  · simp only [hJ, ite_true, dot_single]
    rw [hw m]
    congr 1
    funext j
    rw [hw (Pi.single j 1)]
  · simp only [hJ, ite_false]
    unfold dot
    simp

end Mask

/-! ### Writing constants and copies on clean wires -/

section SetRC

variable {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {A : Type*} [DecidableEq A] [Fintype A]

/-- The value of a source: a constant bit or the bit of a register wire. -/
def valS (s : ZMod 2 ⊕ W) (x : St W) : ZMod 2 := Sum.elim id x s

/-- The gate writing a source on the address wire `a`. -/
def gateS (a : A) : ZMod 2 ⊕ W → RCirc (CW W K A)
  | .inl b => if b = 1 then [RG.X (auxW K a)] else []
  | .inr w => [RG.CNOT (Sum.inl w) (auxW K a)]

/-- **Write the sources** `s a` on the address wires of the list. -/
def setRC (s : A → ZMod 2 ⊕ W) (l : List A) : RCirc (CW W K A) := l.flatMap fun a => gateS a (s a)

theorem perm_gateS (a : A) (s : ZMod 2 ⊕ W) (x : St (CW W K A)) :
    RCirc.perm (gateS (K := K) a s) x =
      Function.update x (auxW K a) (x (auxW K a) + valS s (fun w => x (Sum.inl w))) := by
  rcases s with b | w
  · rcases zmod_two_cases b with rfl | rfl
    · simp only [gateS, valS, Sum.elim_inl, id, zero_ne_one, ite_false, RCirc.perm_nil,
        Equiv.Perm.coe_one, add_zero]
      exact (Function.update_eq_self _ _).symm
    · simp only [gateS, valS, Sum.elim_inl, id, ite_true, RCirc.perm_cons, RCirc.perm_nil,
        one_mul, RG.perm_X]
  · have hne : (Sum.inl w : CW W K A) ≠ auxW K a := by simp [auxW]
    simp only [gateS, valS, Sum.elim_inr, RCirc.perm_cons, RCirc.perm_nil, one_mul,
      RG.perm_CNOT hne]

theorem update_reg (x : St (CW W K A)) (a : A) (v : ZMod 2) :
    (fun w => Function.update x (auxW K a) v (Sum.inl w)) = fun w => x (Sum.inl w) := by
  funext w
  rw [Function.update_of_ne (by simp [auxW])]

/-- **The wires off the list are unchanged.** -/
theorem perm_setRC_off (s : A → ZMod 2 ⊕ W) :
    ∀ (l : List A) (x : St (CW W K A)) (v : CW W K A), (∀ a ∈ l, v ≠ auxW K a) →
      RCirc.perm (setRC (K := K) s l) x v = x v
  | [], x, v, _ => rfl
  | a :: l, x, v, hv => by
    rw [setRC, List.flatMap_cons, RCirc.perm_append, Equiv.Perm.mul_apply, ← setRC,
      perm_setRC_off s l _ v fun b hb => hv b (List.mem_cons_of_mem a hb), perm_gateS,
      Function.update_of_ne (hv a List.mem_cons_self)]

/-- **Each address wire of the list gets its source added.** -/
theorem perm_setRC_on (s : A → ZMod 2 ⊕ W) :
    ∀ l : List A, l.Nodup → ∀ (x : St (CW W K A)) (a : A), a ∈ l →
      RCirc.perm (setRC (K := K) s l) x (auxW K a) =
        x (auxW K a) + valS (s a) (fun w => x (Sum.inl w))
  | [], _, x, a, ha => absurd ha List.not_mem_nil
  | b :: l, hnd, x, a, ha => by
    have hnd' := List.nodup_cons.1 hnd
    rw [setRC, List.flatMap_cons, RCirc.perm_append, Equiv.Perm.mul_apply, ← setRC, perm_gateS]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [perm_setRC_off s l _ _ fun c hc e => hnd'.1 (by
        have : a = c := by simpa [auxW] using e
        exact this ▸ hc), Function.update_self]
    · have hab : a ≠ b := fun e => hnd'.1 (e ▸ ha)
      rw [perm_setRC_on s l hnd'.2 _ a ha, update_reg,
        Function.update_of_ne (by simpa [auxW] using hab)]

/-- **The written sources on clean address wires**: the address `valS (s a) x` is written, the
buffer, the register and the response are unchanged. -/
theorem setRC_spec (s : A → ZMod 2 ⊕ W) (w : Fin K → ZMod 2) (x : St W) :
    RCirc.perm (setRC (K := K) s (Finset.univ : Finset A).toList) (phiE.symm ((w, (0, x)), 0)) =
      phiE.symm ((w, (fun a => valS (s a) x, x)), 0) := by
  have hoff : ∀ v : CW W K A, (∀ a, v ≠ auxW K a) →
      RCirc.perm (setRC (K := K) s (Finset.univ : Finset A).toList) (phiE.symm ((w, (0, x)), 0)) v =
        phiE.symm ((w, (0, x)), 0) v :=
    fun v hv => perm_setRC_off s _ _ v fun a _ => hv a
  funext v
  rcases v with v | (k | a) | u
  · rw [hoff _ fun a e => by simp [auxW] at e]; rfl
  · rw [hoff _ fun a e => by simp [auxW] at e]; rfl
  · rw [show (Sum.inr (Sum.inl (Sum.inr a)) : CW W K A) = auxW K a from rfl,
      perm_setRC_on s _ (Finset.nodup_toList _) _ a (Finset.mem_toList.2 (Finset.mem_univ a))]
    show (0 : ZMod 2) + valS (s a) (fun w => x w) = valS (s a) x
    rw [zero_add]
  · rw [hoff _ fun a e => by simp [auxW] at e]; rfl

theorem length_gateS_le (a : A) (s : ZMod 2 ⊕ W) : (gateS (K := K) a s).length ≤ 1 := by
  rcases s with b | w
  · by_cases h : b = 1 <;> simp [gateS, h]
  · simp [gateS]

theorem length_setRC_le (s : A → ZMod 2 ⊕ W) :
    ∀ l : List A, (setRC (K := K) s l).length ≤ l.length
  | [] => by simp [setRC]
  | a :: l => by
    have h1 := length_gateS_le (K := K) a (s a)
    have h2 := length_setRC_le s l
    unfold setRC at h2 ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

end SetRC

/-! ### The address of a lookup -/

section Addr

variable {n p r : ℕ}

theorem pos_eqs : OW.pJ n p r = OW.KM n p r ∧ OW.pC n p r = OW.KM n p r + OW.jW n ∧
    OW.pX n p r = OW.pC n p r + 3 ∧ OW.pM n p r = OW.pX n p r + Prm.K₁ n p ∧
    OW.pA n p r = OW.pM n p r + Prm.K₁ n p ∧ OW.pO n p r = OW.pA n p r + Prm.K₁ n p ∧
    OW.pLb n p r = OW.pO n p r + Prm.qQ n p ∧ OW.pH n p r = OW.pLb n p r + Prm.K₁ n p ∧
    OW.locW n p = 4 * Prm.K₁ n p + Prm.qQ n p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The address in three parts**: the mask, the depth and kind, the local field (`locBit`), the
history. -/
theorem addrW_split (msk : Fin (OW.KM n p r) → ZMod 2) (j : ℕ) (c : Fin 8) (x mm aa : ℕ)
    (off : Fin (Prm.Q n p)) (lab : Fin (Prm.K₁ n p) → ZMod 2)
    (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n)) (u : Fin (OW.width n p r)) :
    WireA.addrW n p r msk j c x mm aa off lab zs u =
      if h0 : (u : ℕ) < OW.KM n p r then msk ⟨u, h0⟩
      else if (u : ℕ) < OW.pC n p r then nbit j (u - OW.KM n p r)
      else if h3 : (u : ℕ) < OW.pX n p r then nbit c (u - OW.pC n p r)
      else if h7 : (u : ℕ) < OW.pH n p r then
        locBit (Prm.K₁ n p) (Prm.qQ n p) (x, mm, aa, off, lab)
          ⟨u - OW.pX n p r, by obtain ⟨_, _, _, _, _, _, _, _, _⟩ := pos_eqs (n := n) (p := p) (r := r)
                               omega⟩
      else histBit n p zs (u - OW.pH n p r) := by
  unfold WireA.addrW locBit
  simp only [OW.pH, OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)
    | (congr 1; apply Fin.ext; simp only; omega)

variable {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]

variable (n p) in
/-- The address wires: the depth, the kind and the local field. -/
abbrev AW := Fin (OW.jW n + 3 + OW.locW n p)

/-- **The source of an address bit**: the bits of the depth and of the kind of the tag
(constants), the bits of the local field (copies of the wires `lw`, or `0`). -/
def srcA (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) (i : AW n p) : ZMod 2 ⊕ (WR ⊕ WP) :=
  if (i : ℕ) < OW.jW n then .inl (nbit t.1 i)
  else if h2 : (i : ℕ) < OW.jW n + 3 then .inl (nbit t.2 (i - OW.jW n))
  else (lw t ⟨i - (OW.jW n + 3), by have := i.2; omega⟩).elim (.inl 0) (fun w => .inr (.inl w))

/-- The address of a lookup at a register state. -/
def alphaA (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) (x : St (WR ⊕ WP)) : St (AW n p) :=
  fun i => valS (srcA (WP := WP) lw t i) x

/-- **The address computation of a lookup.** -/
noncomputable def convA (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) : RCirc (CW (WR ⊕ WP) (OW.KM n p r) (AW n p)) :=
  setRC (srcA (WP := WP) lw t) (Finset.univ : Finset (AW n p)).toList

/-- The address computation has at most one gate per address wire. -/
theorem length_convA_le (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) :
    (convA (r := r) (WP := WP) lw t).length ≤ OW.jW n + 3 + OW.locW n p := by
  unfold convA
  refine (length_setRC_le _ _).trans (le_of_eq ?_)
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]

theorem convA_spec (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) :
    ConvSpec (convA (r := r) (WP := WP) lw t) (alphaA lw t) := fun w x =>
  setRC_spec _ w x

theorem gW_pos_of {v J g : ℕ} (hv : v < J * g) : 0 < g :=
  Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hv; exact Nat.not_lt_zero _ hv

/-- The bits of the history, read in place from the register wires `hw`. -/
noncomputable def histW (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR) (x : St (WR ⊕ WP)) :
    Fin (Prm.J n * OW.gW n p) → ZMod 2 := fun v =>
  x (.inl (hw (Prm.J n - v / OW.gW n p)
    ((σG (Prm.L n p) (fieldDeg n)).symm ⟨v % OW.gW n p, Nat.mod_lt _ (gW_pos_of v.2)⟩)))

variable (r) in
/-- **The address of a query**: the mask, the address wires, the history read in place. -/
noncomputable def selA (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR)
    (z : (Fin (OW.KM n p r) → ZMod 2) × (St (AW n p) × St (WR ⊕ WP))) :
    Fin (OW.width n p r) → ZMod 2 :=
  Fin.append z.1 (Fin.append z.2.1 (histW hw z.2.2))

theorem valS_elim (o : Option WR) (x : St (WR ⊕ WP)) :
    valS (o.elim (.inl 0) (fun w => .inr (.inl w))) x = o.elim 0 (fun w => x (.inl w)) := by
  cases o <;> rfl

/-- **The history read in place is the history of the register.** -/
theorem histW_enc {R : Type} {E : Enc R WR} (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
    (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR)
    (hhw : ∀ y l g, 1 ≤ l → l ≤ Prm.J n →
      E.enc y (hw l g) = (GridQ.bgEnc (Prm.L n p) (fieldDeg n)).enc (hist y l) g)
    (y : R) (v : Fin (Prm.J n * OW.gW n p)) :
    histW hw ((encPool E WP).enc y) v = histBit n p (hist y) v := by
  have hg := gW_pos_of v.2
  unfold histW histBit
  rw [dite_eq_left (Nat.mod_lt _ hg)]
  have hq : (v : ℕ) / OW.gW n p < Prm.J n := (Nat.div_lt_iff_lt_mul hg).2 v.2
  exact hhw y _ _ (by omega) (Nat.sub_le _ _)

/-- **On the codes of the register the address of a query is `WireA.addrAt`.** -/
theorem selA_eq {R : Type} {E : Enc R WR} (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
    (loc : Fin (Prm.J n + 1) × Fin 8 → R → LocX (Prm.K₁ n p) (Prm.Q n p))
    (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR)
    (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (hhw : ∀ y l g, 1 ≤ l → l ≤ Prm.J n →
      E.enc y (hw l g) = (GridQ.bgEnc (Prm.L n p) (fieldDeg n)).enc (hist y l) g)
    (hlw : ∀ t y u, locBit (Prm.K₁ n p) (Prm.qQ n p) (loc t y) u = (lw t u).elim 0 (E.enc y))
    (t : Fin (Prm.J n + 1) × Fin 8) (y : R) (m : Fin (OW.KM n p r) → ZMod 2) :
    selA r hw (m, (alphaA (WP := WP) lw t ((encPool E WP).enc y), (encPool E WP).enc y)) =
      addrAt n p r hist loc t y m := by
  have hwid : OW.width n p r = OW.KM n p r + (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) :=
    rfl
  have hpH : OW.pH n p r = OW.KM n p r + (OW.jW n + 3 + OW.locW n p) := by
    simp only [OW.pH, OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ, OW.locW]; ring
  have hpX : OW.pX n p r = OW.KM n p r + (OW.jW n + 3) := by
    simp only [OW.pX, OW.pC, OW.pJ]; ring
  have hpC : OW.pC n p r = OW.KM n p r + OW.jW n := rfl
  funext u
  have hu := u.2
  rw [addrAt, addrW_split]
  unfold selA
  rw [append_val]
  by_cases h0 : (u : ℕ) < OW.KM n p r
  · rw [dite_eq_left h0, dite_eq_left h0]
  rw [dite_eq_right h0, dite_eq_right h0, append_val]
  by_cases h1 : (u : ℕ) - OW.KM n p r < OW.jW n + 3 + OW.locW n p
  · rw [dite_eq_left h1]
    show valS (srcA lw t ⟨(u : ℕ) - OW.KM n p r, h1⟩) ((encPool E WP).enc y) = _
    unfold srcA
    by_cases hj : (u : ℕ) - OW.KM n p r < OW.jW n
    · rw [ite_eq_left hj, ite_eq_left (show (u : ℕ) < OW.pC n p r by omega)]
      rfl
    · rw [ite_eq_right hj, ite_eq_right (show ¬ (u : ℕ) < OW.pC n p r by omega)]
      by_cases hk : (u : ℕ) - OW.KM n p r < OW.jW n + 3
      · rw [dite_eq_left hk, dite_eq_left (show (u : ℕ) < OW.pX n p r by omega)]
        show nbit t.2 ((u : ℕ) - OW.KM n p r - OW.jW n) = nbit t.2 ((u : ℕ) - OW.pC n p r)
        congr 1
        omega
      · rw [dite_eq_right hk, dite_eq_right (show ¬ (u : ℕ) < OW.pX n p r by omega),
          dite_eq_left (show (u : ℕ) < OW.pH n p r by omega), valS_elim]
        have hidx : (⟨(u : ℕ) - OW.KM n p r - (OW.jW n + 3), by omega⟩ : Fin (OW.locW n p)) =
            ⟨(u : ℕ) - OW.pX n p r, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hidx]
        exact (hlw t y _).symm
  · rw [dite_eq_right h1, ite_eq_right (show ¬ (u : ℕ) < OW.pC n p r by omega),
      dite_eq_right (show ¬ (u : ℕ) < OW.pX n p r by omega),
      dite_eq_right (show ¬ (u : ℕ) < OW.pH n p r by omega)]
    show histW hw ((encPool E WP).enc y) _ = _
    rw [histW_enc hist hw hhw]
    congr 1
    simp only
    omega

end Addr

/-! ### Blocks of implementations -/

section Block

/-- **The block of an implementation**: between the codes of an injective family of states, the
circuit is within `ε` of the gate. -/
theorem Impl.block_le {Y W D : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] {E : Enc Y W} {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ}
    {ε : ℝ} (h : Impl E M G ε) (ι : D → Y) (hι : Function.Injective ι) :
    ‖(Matrix.of fun a a' => M (E.enc (ι a)) (E.enc (ι a'))) -
        Matrix.of fun a a' => G (ι a) (ι a')‖ ≤ ε := by
  have hP : (basisEmb ι)ᴴ * basisEmb ι = (1 : Matrix D D ℂ) := basisEmb_isometry hι
  have hE : E.embᴴ * E.emb = 1 := E.emb_isometry
  have e1 : (Matrix.of fun a a' => M (E.enc (ι a)) (E.enc (ι a'))) =
      (basisEmb ι)ᴴ * E.embᴴ * M * E.emb * basisEmb ι := by
    rw [← basisEmb_compress (fun a => E.enc (ι a)) (fun a => E.enc (ι a)) M, Enc.emb,
      ← basisEmb_mul_basisEmb E.enc ι, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : (Matrix.of fun a a' => G (ι a) (ι a')) = (basisEmb ι)ᴴ * G * basisEmb ι :=
    (basisEmb_compress ι ι G).symm
  have e3 : (basisEmb ι)ᴴ * E.embᴴ * M * E.emb * basisEmb ι - (basisEmb ι)ᴴ * G * basisEmb ι =
      (basisEmb ι)ᴴ * (E.embᴴ * (M * E.emb - E.emb * G)) * basisEmb ι := by
    rw [Matrix.mul_sub E.embᴴ, ← Matrix.mul_assoc E.embᴴ E.emb, hE, Matrix.one_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, e3]
  have hPn : ‖basisEmb ι‖ ≤ 1 := norm_le_one_of_isometry hP
  have hPh : ‖(basisEmb ι)ᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact hPn
  have hEh : ‖E.embᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact norm_le_one_of_isometry hE
  have h0 : ‖M * E.emb - E.emb * G‖ ≤ ε := h
  have h1 : ‖E.embᴴ * (M * E.emb - E.emb * G)‖ ≤ ε :=
    (norm_mul_le' _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hEh).trans h0)
  have h2 : ‖(basisEmb ι)ᴴ * (E.embᴴ * (M * E.emb - E.emb * G))‖ ≤ ε :=
    (norm_mul_le' _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hPh).trans h1)
  exact (norm_mul_le' _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hPn).trans h2)

end Block



/-! ### The compiled circuit with the reference prepared once -/

section RefOnce

variable {Y W A T : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype A]
  [DecidableEq A] {K : ℕ}

/-- **The compiled circuit with the reference prepared once implements the word circuit**: for
an elementary word circuit `os` implementing `c` and `o` with the references of its transforms
removed (`RefC.RefRel P os o`), the compiled circuit of `P`, `o`, `P†` has the error of `os`, for
an oracle whose words ignore the wires of `P`. -/
theorem ecompile_impl_ref {E : Enc Y W} {os : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ}
    (h : WImpl E os c ε) (hc : c.IsUnitary) {P : ECirc W} {o : List (EOp T K W)}
    (hR : RefC.RefRel P os o) {conv : T → RCirc (CW W K A)} {α : T → St W → St A}
    (hconv : ∀ t, ConvSpec (conv t) (α t)) (g : St A × St W → Fin K → ZMod 2)
    (G : T → Y → Fin K → ZMod 2) (hG : ∀ t y, g (α t (E.enc y), E.enc y) = G t y)
    (hP : ∀ t (x x' : St W), (∀ w, ¬ RefC.wiresC P w → x w = x' w) →
      g (α t x, x) = g (α t x', x')) :
    Impl (E.clean (K := K) (A := A))
      (EOps.eval (qWord (wordFn g)) (ecompile conv (EOps.ofCirc P ++ (o ++ EOps.ofCirc (ECirc.adj P)))))
      (c.evalW G) ε := by
  have hb := h.bound' hc G (G' := fun t x => g (α t x, x)) hG
  have he := hR.eval_once (fun t x => g (α t x, x)) hP
  unfold Impl at hb ⊢
  rw [Enc.clean_emb, ← Matrix.mul_assoc, ecompile_correct hconv g, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_sub, ← cleanEnc_emb, norm_isometry_mul cleanEnc.emb_isometry, he]
  exact hb

end RefOnce

/-! ### The compiled circuit -/

section Compiled

variable (n p r : ℕ)

/-- **The elementary gates of the compiled circuit**: those of the word circuit of level `J`, and
per query (`26 J + 106` of them) the gates of `Elem.ecompile` with an address computation of at
most `j_W + 3 + loc_W` gates. -/
noncomputable abbrev gatesW : ℕ :=
  gCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
      (Prm.J n) +
    (26 * Prm.J n + 106) *
      (2 * (19 * (3 * OW.KM n p r + (OW.jW n + 3 + OW.locW n p)) + 7 + OW.KM n p r))

/-- **The wires of the compiled circuit**: the register and pool wires of level `J`, the `K_M`-bit
word buffer, the `j_W + 3 + loc_W` address wires and the response wire. -/
noncomputable abbrev qubitsW : ℕ :=
  wRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.J n) +
    wPX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.J n) +
    (OW.KM n p r + (OW.jW n + 3 + OW.locW n p) + 1)

/-- In the clean encoding of a top-level input, precisely the selected data
wires carry the computational-basis bits. The auxiliary wires carry zero. -/
theorem cleanSt_top_data (n p r : ℕ)
    {R RW WR WP : Type} [Fintype R] [DecidableEq R] [Fintype WR] [DecidableEq WR]
    [Fintype WP] [DecidableEq WP]
    {idxEq : R ≃ (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) ⊕ Fin (Prm.L n p)) × RW}
    {rw₀ : RW} {E : Enc R WR} (ci : ChildIdxE E idxEq (Prm.K₁ n p))
    {hnK : n ≤ Prm.K₁ n p}
    (dW : Fin n ↪ CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))
    (hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))))
    (hz : ∀ a : Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)), (a : ℕ) = 0 →
      E.enc (idxEq.symm (Sum.inl a, rw₀)) = 0) :
    ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (idxEq.symm (Sum.inl ((Prm.topEquiv n).symm a), rw₀))) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0 := by
  let eT := Prm.topEquiv n
  let idxEq' := idxEq.trans (Equiv.prodCongr (Equiv.sumCongr eT (Equiv.refl _)) (Equiv.refl _))
  let ι : Fin (2 ^ n) → R := fun a => idxEq'.symm (Sum.inl a, rw₀)
  change ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0
  intro a x
  have hu : (a : ℕ) < 2 ^ n := a.2
  have hval : ((Enum.equiv (idxEq (ι a)).1 : Fin _) : ℕ) = (a : ℕ) := by
    show ((Enum.equiv (idxEq (idxEq.symm (Sum.inl (eT.symm a), rw₀))).1 : Fin _) : ℕ) = a
    rw [Equiv.apply_symm_apply]
    rfl
  have h2K : 2 ^ n ≤ 2 ^ Prm.K₁ n p := Nat.pow_le_pow_right (by norm_num) hnK
  rcases x with (w | q) | rr
  · show E.enc (ι a) w = _
    by_cases hw : ∃ i, ci.ι i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [ci.idx (ι a) i, hval]
      by_cases hi : (i : ℕ) < n
      · have hex : ∃ j, dW j = Sum.inl (Sum.inl (ci.ι i)) :=
          ⟨⟨i, hi⟩, by rw [hdWa]; rfl⟩
        rw [dite_eq_left hex]
        have hch : hex.choose = ⟨i, hi⟩ := by
          have h1 := hex.choose_spec
          rw [hdWa] at h1
          have h2 := ci.ι.injective (Sum.inl_injective (Sum.inl_injective h1))
          exact Fin.ext (by simpa using congrArg Fin.val h2)
        rw [hch]
        apply ZMod.val_injective
        rw [natBits_apply, natBits_apply]
        rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (lt_of_lt_of_le hu h2K)]
      · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inl (ci.ι i)) := by
          rintro ⟨j, hj⟩
          rw [hdWa] at hj
          have h2 := congrArg Fin.val
            (ci.ι.injective (Sum.inl_injective (Sum.inl_injective hj)))
          simp at h2
          omega
        rw [dite_eq_right hnex]
        apply ZMod.val_injective
        rw [natBits_apply]
        have h2i : 2 ^ n ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hu h2K), Nat.div_eq_of_lt (lt_of_lt_of_le hu h2i)]
        rfl
    · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inl w) := by
        rintro ⟨j, hj⟩
        rw [hdWa] at hj
        exact hw ⟨_, Sum.inl_injective (Sum.inl_injective hj)⟩
      rw [dite_eq_right hnex]
      have h0 : ((eT.symm ⟨0, Nat.two_pow_pos n⟩ : Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) :
          ℕ) = 0 := rfl
      have hrest := ci.rest (ι a) (idxEq.symm (Sum.inl (eT.symm ⟨0, Nat.two_pow_pos n⟩), rw₀))
        (by
          show (idxEq (idxEq.symm (Sum.inl (eT.symm a), rw₀))).2 =
            (idxEq (idxEq.symm (Sum.inl (eT.symm ⟨0, Nat.two_pow_pos n⟩), rw₀))).2
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
        w (fun j hj => hw ⟨j, hj⟩)
      rw [hrest, hz _ h0]
      rfl
  · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inr q) := by
      rintro ⟨j, hj⟩
      rw [hdWa] at hj
      simp at hj
    rw [dite_eq_right hnex]
    rfl
  · have hnex : ¬ ∃ j, dW j = Sum.inr rr := by
      rintro ⟨j, hj⟩
      rw [hdWa] at hj
      simp at hj
    rw [dite_eq_right hnex]
    rcases rr with (k | aa) | v <;> rfl

/-- **The circuit of Appendix H.4 in elementary gates with queries of `OW.oracleBitWire`.** For all
`n`, `p` and `r` there are wires `W`, address wires `A`, an elementary circuit `os` on the
compiled wires `CW W K_M A` (the register, the `K_M`-bit word buffer, `A` and the response) with
`26 J + 106` queries, at most `gatesW n p r` elementary gates and at most `qubitsW n p r` wires,
an address map `sel` from the buffer, `A` and `W` to the wire addresses of `OW.oracleBitWire`, and
data inputs `inp : Fin (2^n) → St W` (injective) with `n` data wires `dW`: the clean code
`cleanSt (inp a)` holds the binary digits of `a` on the data wires (the low `n` index wires of the
top level) and `0` on every other wire; such that for every
unitary `U` and every input `U_in` within `2^{-800(n+p+1)}` of `U` entrywise, when every query is
answered by `OW.oracleBitWire n p r U_in` at the address `sel`, the block of the circuit between
the clean data inputs is within
`2^{-(p+1)}/8 + (32 L_{26} + 4096 J) 2^{-r} + (53 d₀ + 48 e_* J)·8·2^{-r}` of `U`. -/
theorem refined_wire_compiled :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, -, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, hgC, -, hz⟩ :=
    levelSpecXE_top n p r
  have hl : ∀ (t : Fin (Prm.J n + 1) × Fin 8) (y : R), (loc t y).1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.2.1 < 2 ^ Prm.K₁ n p :=
    fun t y => hrg t y (Nat.lt_succ_iff.1 t.1.2)
  have hlw' : ∀ t y u, locBit (Prm.K₁ n p) (Prm.qQ n p) (loc t y) u = (lw t u).elim 0 (E.enc y) :=
    fun t y u => hlw t y u (Nat.lt_succ_iff.1 t.1.2)
  let eT := Prm.topEquiv n
  let idxEq' := idxEq.trans (Equiv.prodCongr (Equiv.sumCongr eT (Equiv.refl _)) (Equiv.refl _))
  let ι : Fin (2 ^ n) → R := fun a => idxEq'.symm (Sum.inl a, rw₀)
  have hι : Function.Injective ι := by
    intro a a' h
    have := congrArg (fun y => (idxEq' y).1) h
    simpa [ι] using this
  -- the data wires: the low `n` index wires of the top level
  have hok := Prm.ok n p
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  set dW : Fin n ↪ CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p) :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  have hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))) := fun j => rfl
  -- the clean codes: the data on the data wires, every other wire `0`
  have hcode : ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0 :=
    cleanSt_top_data n p r ci dW hdWa hz
  refine ⟨WR ⊕ (WP ⊕ QA r (Prm.L n p)), AW n p, inferInstance, inferInstance, inferInstance, inferInstance,
    ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e, selA r hw, fun a => (encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a), dW,
    ?_, ?_, ?_, fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode, fun U Uin hU' => ?_⟩
  · rw [looks_ecompile, hce.looks_eq, hcq]
  · have h := gates_ecompile_le (c := OW.jW n + 3 + OW.locW n p)
      (fun t => length_convA_le (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) e
    rw [hce.looks_eq, hcq] at h
    unfold gatesW
    omega
  · simp only [CW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    simp only [Fintype.card_sum, Fintype.card_fin] at hwP
    unfold qubitsW
    omega
  -- the words read from the oracle
  have hg := PrmB.qEval_goodTop n p U (Prm.inQC n p Uin) hU'
  have hwd : wordsOf n p r Uin hist loc = wd (PrmB.qEval n p (Prm.inQC n p Uin)) := by
    funext t y
    rw [wordsOf_eq Uin hist loc t y (hl t y), hW _ t y (Nat.lt_succ_iff.1 t.1.2)]
    rfl
  -- the oracle words of the compiled sites
  set g : St (AW n p) × St (WR ⊕ (WP ⊕ QA r (Prm.L n p))) → Fin (OW.KM n p r) → ZMod 2 := fun z j =>
    OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, z)) with hgdef
  have hG : ∀ t y, g (alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t ((encPool E (WP ⊕ QA r (Prm.L n p))).enc y), (encPool E (WP ⊕ QA r (Prm.L n p))).enc y) =
      wordsOf n p r Uin hist loc t y := by
    intro t y
    funext j
    show OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, _)) = _
    rw [selA_eq hist loc hw lw hhw hlw' t y]
    rfl
  have hq : wordFn g = fun z => OW.oracleBitWire n p r Uin (selA r hw z) := by
    funext z
    obtain ⟨m, a, x⟩ := z
    show dot (g (a, x)) m = OW.oracleBitWire n p r Uin (Fin.append m (Fin.append a (histW hw x)))
    rw [oracleBitWire_append]
    rfl
  have hI := ecompile_impl (K := OW.KM n p r) (A := AW n p) hce hcU
    (fun t => convA_spec (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) g (wordsOf n p r Uin hist loc) hG
  rw [hq] at hI
  have hblk := Impl.block_le hI ι hι
  -- the logical block
  have hU : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 eT
  have hb := hcb _ hU _ hg
  have hlog : ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
        (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
    rw [hwd]
    refine le_trans (le_trans (le_of_eq ?_) ((norm_submatrix_le _ eT.symm.injective
      eT.symm.injective).trans hb)) (top_err_le n p r)
    congr 1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (selA r hw z))
      (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a'))))
    (Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a'))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hblk' : ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin
      (selA r hw z)) (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a')))) -
      Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')‖ ≤ ε' := hblk
  linarith

/-- **The elementary gates of the compiled circuit with the reference prepared once**: the
preparation and the unpreparation of the reference (`e_*` rotations each), the word circuit of
level `J` with the cores of the grid transforms (`gOX`), and per query (`26 J + 106` of them) the
gates of `Elem.ecompile` with an address computation of at most `j_W + 3 + loc_W` gates. -/
noncomputable abbrev gatesWR : ℕ :=
  2 * (estar (Prm.L n p) * (2742 * r + 4587)) +
    gOX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.d₀ n) (Prm.J n) +
    (26 * Prm.J n + 106) *
      (2 * (19 * (3 * OW.KM n p r + (OW.jW n + 3 + OW.locW n p)) + 7 + OW.KM n p r))

/-- **The circuit of Appendix H.4 in elementary gates with queries of `OW.oracleBitWire`, with
the reference of the grid transforms prepared once** (H.4, "Fourier phase from a reusable
register"): as `refined_wire_compiled`, with at most `gatesWR n p r` elementary gates. -/
theorem refined_wire_compiled_ref :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, -, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, -,
    ⟨eo, hRO, hgO⟩, hz⟩ :=
    levelSpecXE_top n p r
  set Pc : ECirc (WR ⊕ (WP ⊕ QA r (Prm.L n p))) :=
    prefX r (Prm.L n p) (RefP.abR r (estar (Prm.L n p))) WR WP with hPc
  have hl : ∀ (t : Fin (Prm.J n + 1) × Fin 8) (y : R), (loc t y).1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.2.1 < 2 ^ Prm.K₁ n p :=
    fun t y => hrg t y (Nat.lt_succ_iff.1 t.1.2)
  have hlw' : ∀ t y u, locBit (Prm.K₁ n p) (Prm.qQ n p) (loc t y) u = (lw t u).elim 0 (E.enc y) :=
    fun t y u => hlw t y u (Nat.lt_succ_iff.1 t.1.2)
  let eT := Prm.topEquiv n
  let idxEq' := idxEq.trans (Equiv.prodCongr (Equiv.sumCongr eT (Equiv.refl _)) (Equiv.refl _))
  let ι : Fin (2 ^ n) → R := fun a => idxEq'.symm (Sum.inl a, rw₀)
  have hι : Function.Injective ι := by
    intro a a' h
    have := congrArg (fun y => (idxEq' y).1) h
    simpa [ι] using this
  -- the data wires: the low `n` index wires of the top level
  have hok := Prm.ok n p
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  set dW : Fin n ↪ CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p) :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  have hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))) := fun j => rfl
  -- the clean codes: the data on the data wires, every other wire `0`
  have hcode : ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0 :=
    cleanSt_top_data n p r ci dW hdWa hz
  refine ⟨WR ⊕ (WP ⊕ QA r (Prm.L n p)), AW n p, inferInstance, inferInstance, inferInstance, inferInstance,
    ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
      (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc))), selA r hw, fun a => (encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a), dW,
    ?_, ?_, ?_, fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode, fun U Uin hU' => ?_⟩
  · rw [looks_ecompile, EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc,
      EOps.looks_ofCirc, ← hRO.looks_eq, hce.looks_eq, hcq]
    omega
  · have h := gates_ecompile_le (c := OW.jW n + 3 + OW.locW n p)
      (fun t => length_convA_le (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t)
      (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))
    rw [EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc, EOps.looks_ofCirc,
      ← hRO.looks_eq, hce.looks_eq, hcq, EOps.gates_append, EOps.gates_append, EOps.gates_ofCirc,
      EOps.gates_ofCirc, ECirc.length_adj] at h
    have hP : Pc.length ≤ estar (Prm.L n p) * (2742 * r + 4587) :=
      length_prefX_le (r := r) (L := Prm.L n p) (RefP.abR r (estar (Prm.L n p))) WR WP
    simp only [Nat.zero_add, Nat.add_zero] at h
    unfold gatesWR
    omega
  · simp only [CW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    simp only [Fintype.card_sum, Fintype.card_fin] at hwP
    unfold qubitsW
    omega
  -- the words read from the oracle
  have hg := PrmB.qEval_goodTop n p U (Prm.inQC n p Uin) hU'
  have hwd : wordsOf n p r Uin hist loc = wd (PrmB.qEval n p (Prm.inQC n p Uin)) := by
    funext t y
    rw [wordsOf_eq Uin hist loc t y (hl t y), hW _ t y (Nat.lt_succ_iff.1 t.1.2)]
    rfl
  -- the oracle words of the compiled sites
  set g : St (AW n p) × St (WR ⊕ (WP ⊕ QA r (Prm.L n p))) → Fin (OW.KM n p r) → ZMod 2 := fun z j =>
    OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, z)) with hgdef
  have hG : ∀ t y, g (alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t ((encPool E (WP ⊕ QA r (Prm.L n p))).enc y), (encPool E (WP ⊕ QA r (Prm.L n p))).enc y) =
      wordsOf n p r Uin hist loc t y := by
    intro t y
    funext j
    show OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, _)) = _
    rw [selA_eq hist loc hw lw hhw hlw' t y]
    rfl
  have hq : wordFn g = fun z => OW.oracleBitWire n p r Uin (selA r hw z) := by
    funext z
    obtain ⟨m, a, x⟩ := z
    show dot (g (a, x)) m = OW.oracleBitWire n p r Uin (Fin.append m (Fin.append a (histW hw x)))
    rw [oracleBitWire_append]
    rfl
  have hI := ecompile_impl_ref (K := OW.KM n p r) (A := AW n p) hce hcU hRO
    (fun t => convA_spec (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) g (wordsOf n p r Uin hist loc) hG
    (fun t x x' hxx => by
      have hreg : ∀ w : WR, x (.inl w) = x' (.inl w) := fun w => hxx _ fun hw => by
        obtain ⟨a, ha⟩ := wiresC_prefX hw
        exact Sum.inl_ne_inr ha
      have h1 : alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t x =
          alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t x' := by
        funext i
        unfold alphaA srcA
        split_ifs
        · rfl
        · rfl
        · rcases lw t _ with _ | w
          · rfl
          · exact hreg w
      have h2 : histW hw x = histW hw x' := by
        funext v
        exact hreg _
      simp only [hgdef, selA, h1, h2])
  rw [hq] at hI
  have hblk := Impl.block_le hI ι hι
  -- the logical block
  have hU : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 eT
  have hb := hcb _ hU _ hg
  have hlog : ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
        (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
    rw [hwd]
    refine le_trans (le_trans (le_of_eq ?_) ((norm_submatrix_le _ eT.symm.injective
      eT.symm.injective).trans hb)) (top_err_le n p r)
    congr 1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (selA r hw z))
      (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a'))))
    (Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a'))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hblk' : ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin
      (selA r hw z)) (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a')))) -
      Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')‖ ≤ ε' := hblk
  linarith

end Compiled

end RS

end Refined

end LinearQuerySynthesis
