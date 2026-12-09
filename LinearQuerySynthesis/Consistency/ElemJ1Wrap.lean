import LinearQuerySynthesis.Consistency.ElemJ1SlotR
import LinearQuerySynthesis.Consistency.ElemJ1KillWrap
import LinearQuerySynthesis.SLLen

/-! # Theorem J.1 in elementary gates: the elementary implementation of `RecursiveBuffer.wrap` -/

/-!
`RecursiveBuffer.wrap t E F c` is the child circuit `c` (lifted next to a fresh `k`-bit word
buffer), a lookup of the undo word, the fixed gate `ctrl fun w => embed E (F w)ᴴ`, and the lookup
again. Here `F w` is the decoded physical word of the bits `w ∘ ρ` (`rdW ρ w`, a reader of `k'` of
the `k` bits; the flagged recursion reads the first `K₁ + K₂` bits, `ungW`). Given an elementary
implementation `WImpl EY eC c ε` of the child, `WImpl.of_wrap` gives one of the wrap with the same
error `ε`:

* the child's elementary ops relabelled onto the child wires, the two lookups on the word wires;
* the fixed gate, exactly (`Impl.of_wrapGate`): the port flag `[y ∈ port, qubit sector]` computed
  by the package's reversible port test (`portProg`, compiled by `wordActC`: compute, act,
  uncompute), then the slots `(j, a)` (digit `j`, code `a`) in order, each the controlled adjoint
  letter of `Impl.of_slotR` (word-controlled slot gate through the reader; the digit test `digProg` on the `k'` read bits,
  compiled the same way), then the flag uncomputed.

`wrapGate_eq_slots` is the algebra behind it: the fixed gate is the product of the slot matrices
(`UndoBasis.eval_reverse_adjoint`, `embed_eval`, the decoder's digits `wordDigits_eq_map`).

The child's interface (`PortIface`): the port is injective; the active qubits of the port lie on
wires `q` (changing the qubits changes only those wires); the port flag is "the scratch wires `ιz`
are clean and the index on `ιb` is below `2^m`". The port-membership comparison uses the existing reversible port test `portProg`.

Wires (`card_WW`, `card_WAnc`): `k + |WC| + 3 + (nz+K)(nz+K+1) + ptG nz K (nz+K+2) + (k'+1)(3k'+R+1)
+ Gi` with `R = GateFields.radix m`, `Gi = 2 + 6 (3k'+R+2)² (3k'+30)`. Gates (`length_gateC_le`): at
most `2·(19·(4·(2 + 6 (nz+K+2)² (3nz+3K+15)) + 1)) + g·R·(2·(19·(4·Gi + 1)) + 39)` for the fixed gate,
plus the child's; two lookups more than the child (`counts_wrap`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
open Matrix Elem RecursiveBuffer

/-! ### Algebra of the slots -/

section Product

variable {A α β : Type*} [Fintype A] [DecidableEq A]

theorem undo_eval_map (gate : α → Matrix A A ℂ) (f : β → α) (L : List β) :
    UndoBasis.eval gate (L.map f) = UndoBasis.eval (gate ∘ f) L := by
  induction L with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, UndoBasis.eval, ih, Function.comp_apply]

theorem undo_eval_flatMap (gate : α → Matrix A A ℂ) (h : β → List α) (L : List β) :
    UndoBasis.eval gate (L.flatMap h) =
      UndoBasis.eval (fun b => UndoBasis.eval gate (h b)) L := by
  induction L with
  | nil => rfl
  | cons x t ih => rw [List.flatMap_cons, UndoBasis.eval_append, ih]; rfl

theorem undo_eval_single (B : ℕ → Matrix A A ℂ) (d : ℕ) : ∀ {L : List ℕ}, L.Nodup →
    UndoBasis.eval (fun a => if d = a then B a else 1) L = if d ∈ L then B d else 1
  | [], _ => by simp [UndoBasis.eval]
  | x :: t, h => by
    rw [List.nodup_cons] at h
    simp only [UndoBasis.eval]
    rw [undo_eval_single B d h.2]
    by_cases hx : d = x
    · subst hx
      simp [h.1]
    · by_cases ht : d ∈ t <;> simp [hx, ht]

theorem undo_eval_ctrl {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (G : α → Γ → Matrix A A ℂ)
    (L : List α) :
    UndoBasis.eval (fun x => ctrl (G x)) L = ctrl fun w => UndoBasis.eval (fun x => G x w) L := by
  induction L with
  | nil => exact ctrl_one.symm
  | cons x t ih =>
    simp only [UndoBasis.eval]
    rw [ih, ctrl_mul_ctrl]

theorem undo_eval_filterMap (G : β → Matrix A A ℂ) (f : α → Option β) (L : List α) :
    UndoBasis.eval G (L.filterMap f).reverse =
      UndoBasis.eval (fun a => (f a).elim 1 G) L.reverse := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    rw [List.reverse_cons, UndoBasis.eval_append]
    rcases hx : f x with _ | b
    · rw [List.filterMap_cons_none hx, ih]
      simp [UndoBasis.eval, hx]
    · rw [List.filterMap_cons_some hx, List.reverse_cons, UndoBasis.eval_append, ih]
      simp [UndoBasis.eval, hx]

end Product

/-- **The slots** `(j, a)`: digits from the last to the first, codes in increasing order. -/
def slots (g R : ℕ) : List (ℕ × ℕ) :=
  (List.range g).reverse.flatMap fun j => (List.range R).map fun a => (j, a)

theorem length_slots (g R : ℕ) : (slots g R).length = g * R := by
  rw [slots, List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
    List.length_reverse, smul_eq_mul]

/-- **The reader of `k'` of the `k` word bits** along `ρ`. -/
def rdW {k k' : ℕ} (ρ : Fin k' ↪ Fin k) (w : Word k) : Word k' := fun i => w (ρ i)

section Wrap

variable {Y : Type} [Fintype Y] [DecidableEq Y] {d m t k k' : ℕ}
  (e : Fin d ≃ St (Fin m) ⊕ Fin t) (port : Fin d → Y)

/-- **The fixed gate of the wrap is the product of the slot matrices.** -/
theorem wrapGate_eq_slots (rd : Word k → Word k') (hp : Function.Injective port) (g : ℕ) :
    (ctrl fun w : Word k =>
        embed (basisEmb port)
          (UndoBasis.eval (GateRows.physical e) (GateFields.decode m g (rd w)))ᴴ) =
      UndoBasis.eval (fun ja : ℕ × ℕ => slotMR e port rd ja.1 ja.2)
        (slots g (GateFields.radix m)) := by
  simp only [slotMR]
  rw [undo_eval_ctrl]
  congr 1
  funext w
  have he : (basisEmb port)ᴴ * basisEmb port = 1 := basisEmb_isometry hp
  rw [← UndoBasis.eval_reverse_adjoint, embed_eval he, GateFields.decode, ← bitsNat_eq_fast,
    wordDigits_eq_map, undo_eval_filterMap, ← List.map_reverse, undo_eval_map, slots,
    undo_eval_flatMap]
  congr 1
  funext j
  rw [undo_eval_map]
  have hs := undo_eval_single (fun a => embed (basisEmb port) (letM e a))
    (digitR (GateFields.radix m) j (bitsNat (rd w))) (List.nodup_range (n := GateFields.radix m))
  have hm : digitR (GateFields.radix m) j (bitsNat (rd w)) ∈ List.range (GateFields.radix m) :=
    List.mem_range.2 (digitR_lt (lt_max_of_lt_left Nat.one_pos) _ _)
  rw [ite_eq_left hm] at hs
  refine Eq.trans ?_ hs.symm
  simp only [Function.comp_apply]
  rcases hg : GateFields.localGate m (digitR (GateFields.radix m) j (bitsNat (rd w))) with _ | x
  · rw [letM_none e hg, embed_one]; rfl
  · have : letM e (digitR (GateFields.radix m) j (bitsNat (rd w))) = (GateRows.physical e x)ᴴ := by
      rw [letM, hg]; rfl
    rw [this]; rfl

/-! ### Exact composition -/

theorem Impl.comp0 {Z W : Type*} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    {E : Enc Z W} {M₁ M₂ : Matrix (St W) (St W) ℂ} {G₁ G₂ : Matrix Z Z ℂ}
    (h₁ : Impl E M₁ G₁ 0) (h₂ : Impl E M₂ G₂ 0) : Impl E (M₂ * M₁) (G₂ * G₁) 0 := by
  unfold Impl at h₁ h₂
  have e₁ : M₁ * E.emb = E.emb * G₁ := sub_eq_zero.1 (norm_le_zero_iff.1 h₁)
  have e₂ : M₂ * E.emb = E.emb * G₂ := sub_eq_zero.1 (norm_le_zero_iff.1 h₂)
  refine Impl.of_eq ?_
  rw [Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc]

/-! ### The child interface and the wires -/

variable {WC : Type} [Fintype WC] [DecidableEq WC]

/-- **The child's port interface**: the port is injective, its active qubits lie on wires `q`, and
the port flag is "scratch `ιz` clean and the index `fb` on `ιb` below `2^m`". -/
structure PortIface (EY : Enc Y WC) (nz K : ℕ) where
  inj : Function.Injective port
  q : Fin m ↪ WC
  move : ∀ s s', EY.enc (aSt e port s') = (wireLens q).set (EY.enc (aSt e port s)) s'
  ιz : Fin nz ↪ WC
  ιb : Fin K ↪ WC
  hzb : ∀ i j, ιz i ≠ ιb j
  fb : Y → ℕ
  hfb : ∀ y, fb y < 2 ^ K
  hb : ∀ y j, EY.enc y (ιb j) = natBits K (fb y) j
  hmK : m ≤ K
  act : ∀ y, IsAct e port y ↔ (∀ i, EY.enc y (ιz i) = 0) ∧ fb y < 2 ^ m

/-- The width of the port test. -/
abbrev wf (nz K : ℕ) : ℕ := nz + K + 2

/-- The width of the digit test on `k'` bits. -/
abbrev wi (k' m : ℕ) : ℕ := 3 * k' + GateFields.radix m + 2

/-- The work wires of the digit test. -/
abbrev gi (k' m : ℕ) : ℕ := 2 + 6 * wi k' m ^ 2 * (3 * k' + 30)

/-- The ancillas of the wrap: flag, control, target; port-test padding and work; digit-test
padding and work. -/
abbrev WAnc (nz K k' m : ℕ) :=
  Fin 3 ⊕ ((Fin (nz + K) × Fin (wf nz K - 1)) ⊕ (Fin (ptG nz K (wf nz K)) ⊕
    ((Fin (k' + 1) × Fin (wi k' m - 1)) ⊕ Fin (gi k' m))))

/-- The wires of the wrap: the word, the child, the ancillas. -/
abbrev WW (WC : Type) (nz K k k' m : ℕ) := Fin k ⊕ (WC ⊕ WAnc nz K k' m)

/-- **The ancilla count.** -/
theorem card_WAnc (nz K k' m : ℕ) :
    Fintype.card (WAnc nz K k' m) = 3 + (nz + K) * (nz + K + 1) + ptG nz K (nz + K + 2) +
      (k' + 1) * (3 * k' + GateFields.radix m + 1) + gi k' m := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 : nz + K + 2 - 1 = nz + K + 1 := by omega
  have h2 : 3 * k' + GateFields.radix m + 2 - 1 = 3 * k' + GateFields.radix m + 1 := by omega
  rw [h1, h2]
  ring

omit [DecidableEq WC] in
/-- **The wire count.** -/
theorem card_WW (nz K : ℕ) :
    Fintype.card (WW WC nz K k k' m) = k + Fintype.card WC + 3 + (nz + K) * (nz + K + 1) +
      ptG nz K (nz + K + 2) + (k' + 1) * (3 * k' + GateFields.radix m + 1) + gi k' m := by
  show Fintype.card (Fin k ⊕ (WC ⊕ WAnc nz K k' m)) = _
  rw [Fintype.card_sum, Fintype.card_sum, card_WAnc, Fintype.card_fin]
  ring

/-- **The encoding of the wrap level**: the word on its wires, the child by `EY`, ancillas clean. -/
def encW (EY : Enc Y WC) (nz K : ℕ) : Enc (Word k × Y) (WW WC nz K k k' m) where
  enc z := Sum.elim z.1 (Sum.elim (EY.enc z.2) 0)
  dec x := (fun i => x (.inl i), EY.dec fun w => x (.inr (.inl w)))
  dec_enc z := Prod.ext rfl (EY.dec_enc z.2)

variable {nz K : ℕ}

/-- The word wires. -/
def wordW : Fin k ↪ WW WC nz K k k' m := Function.Embedding.inl

/-- The child wires. -/
def childW : WC ↪ WW WC nz K k k' m :=
  ⟨fun w => .inr (.inl w), fun a b h => by simpa using h⟩

/-- Flag, control and target. -/
def fwW : WW WC nz K k k' m := .inr (.inr (.inl 0))
def cwW : WW WC nz K k k' m := .inr (.inr (.inl 1))
def taW : WW WC nz K k k' m := .inr (.inr (.inl 2))

def padF : Fin (nz + K) × Fin (wf nz K - 1) → WW WC nz K k k' m :=
  fun p => .inr (.inr (.inr (.inl p)))
def workF : Fin (ptG nz K (wf nz K)) → WW WC nz K k k' m :=
  fun g => .inr (.inr (.inr (.inr (.inl g))))
def padI : Fin (k' + 1) × Fin (wi k' m - 1) → WW WC nz K k k' m :=
  fun p => .inr (.inr (.inr (.inr (.inr (.inl p)))))
def workI : Fin (gi k' m) → WW WC nz K k k' m :=
  fun g => .inr (.inr (.inr (.inr (.inr (.inr g)))))

omit [Fintype WC] [DecidableEq WC] in
theorem fw_ne_word (i : Fin k) : (fwW : WW WC nz K k k' m) ≠ wordW i := by simp [fwW, wordW]

/-- The inputs of the digit test: the read word bits, then the flag. -/
def digIn (ρ : Fin k' ↪ Fin k) : Fin (k' + 1) ↪ WW WC nz K k k' m :=
  appEmb (ρ.trans wordW) (oneEmb fwW) (fun i _ => (fw_ne_word (ρ i)).symm)

omit [Fintype WC] [DecidableEq WC] in
theorem digIn_cast (ρ : Fin k' ↪ Fin k) (i : Fin k') :
    (digIn ρ : Fin (k' + 1) ↪ WW WC nz K k k' m) (Fin.castSucc i) = wordW (ρ i) := by
  show appF _ _ _ = _
  rw [appF_lo _ _ (show ((Fin.castSucc i : Fin (k' + 1)) : ℕ) < k' from i.2)]
  rfl

omit [Fintype WC] [DecidableEq WC] in
theorem digIn_last (ρ : Fin k' ↪ Fin k) :
    (digIn ρ : Fin (k' + 1) ↪ WW WC nz K k k' m) (Fin.last k') = fwW := by
  show appF _ _ _ = _
  rw [appF_hi _ _ (show ¬ ((Fin.last k' : Fin (k' + 1)) : ℕ) < k' by simp)]
  rfl

omit [Fintype WC] [DecidableEq WC] in
theorem digIn_cases (ρ : Fin k' ↪ Fin k) (i : Fin (k' + 1)) :
    (∃ j, (digIn ρ : Fin (k' + 1) ↪ WW WC nz K k k' m) i = .inl j) ∨
      (digIn ρ : Fin (k' + 1) ↪ WW WC nz K k k' m) i = fwW := by
  by_cases h : (i : ℕ) < k'
  · left
    refine ⟨ρ ⟨i, h⟩, ?_⟩
    have e : Fin.castSucc (⟨i, h⟩ : Fin k') = i := Fin.ext rfl
    exact (congrArg (⇑(digIn ρ : Fin (k' + 1) ↪ WW WC nz K k k' m)) e.symm).trans
      (digIn_cast ρ _)
  · right
    have : i = Fin.last k' := Fin.ext (by have := i.2; simp; omega)
    rw [this, digIn_last]

end Wrap

/-! ### The circuit of the fixed gate -/

section Circ

variable {Y : Type} [Fintype Y] [DecidableEq Y] {d m t k k' : ℕ}
  {e : Fin d ≃ St (Fin m) ⊕ Fin t} {port : Fin d → Y}
  {WC : Type} [Fintype WC] [DecidableEq WC] {EY : Enc Y WC} {nz K : ℕ}

/-- The port-test inputs: the scratch wires, then the index wires of the child. -/
def flagIn (P : PortIface e port EY nz K) : Fin (nz + K) ↪ WW WC nz K k k' m :=
  appEmb (P.ιz.trans childW) (P.ιb.trans childW) (fun i j h => P.hzb i j (childW.injective h))

/-- **The circuit of the fixed gate**: port flag on `fwW` (port test, Bennett), the slots in order,
the flag uncomputed. -/
def gateC (P : PortIface e port EY nz K) (ρ : Fin k' ↪ Fin k) (g : ℕ) :
    ECirc (WW WC nz K k k' m) :=
  wordActC (wf nz K) (flagIn P) (oneEmb fwW) padF workF fwW (portProg nz K nz (2 ^ m))
    (fun _ => (nz + K + 4, 0))
    ((slots g (GateFields.radix m)).flatMap fun ja =>
      slotC (wi k' m) (gi k' m) (digIn ρ) cwW taW padI workI (P.q.trans childW) ja.1 ja.2)

theorem setOut_of_ne {Z : Type*} {E : Enc Z (WW WC nz K k k' m)} {cv : Z → Fin 1 → ZMod 2}
    {h0 : ∀ z j, E.enc z ((oneEmb fwW) j) = 0} {w : WW WC nz K k k' m} (hw : fwW ≠ w) (z : Z) :
    (Enc.setOut E (oneEmb fwW) cv h0).enc z w = E.enc z w :=
  wireLens_set_of_not (fun (_ : Fin 1) (h : (oneEmb fwW : Fin 1 ↪ WW WC nz K k k' m) _ = w) =>
    hw h) _ _

omit [Fintype Y] [DecidableEq Y] [Fintype WC] [DecidableEq WC] in
theorem encW_anc (z : Word k × Y) (a : WAnc nz K k' m) :
    (encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc z (.inr (.inr a)) = 0 := rfl

omit [Fintype Y] [DecidableEq Y] [Fintype WC] [DecidableEq WC] in
theorem childW_ne_inl (c : WC) (i : Fin k) :
    (childW c : WW WC nz K k k' m) ≠ .inl i := fun h => by
  have h' : (Sum.inr (Sum.inl c) : WW WC nz K k k' m) = Sum.inl i := h
  simp at h'

omit [Fintype Y] [DecidableEq Y] [Fintype WC] [DecidableEq WC] in
theorem childW_ne_anc (c : WC) (a : WAnc nz K k' m) :
    (childW c : WW WC nz K k k' m) ≠ .inr (.inr a) := fun h => by
  have h' : (Sum.inr (Sum.inl c) : WW WC nz K k k' m) = Sum.inr (Sum.inr a) := h
  simp at h'

omit [Fintype Y] [DecidableEq Y] in
theorem encW_move {q : Fin m ↪ WC} {y y' : Y} {s' : St (Fin m)}
    (h : EY.enc y' = (wireLens q).set (EY.enc y) s') (w : Word k) :
    (encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc (w, y') =
      (wireLens (q.trans childW)).set
        ((encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc (w, y)) s' := by
  funext x
  rcases x with i | c | a
  · exact (wireLens_set_of_not (tgt := q.trans childW)
      (fun j (hj : (q.trans childW) j = Sum.inl i) => childW_ne_inl (q j) i hj) _ _).symm
  · show EY.enc y' c = _
    rw [h]
    by_cases hc : ∃ j, q j = c
    · obtain ⟨j, rfl⟩ := hc
      rw [wireLens_set_tgt]
      exact (wireLens_set_tgt (q.trans childW) _ s' j).symm
    · simp only [not_exists] at hc
      rw [wireLens_set_of_not hc]
      exact (wireLens_set_of_not (tgt := q.trans childW)
        (fun j (hj : (q.trans childW) j = Sum.inr (Sum.inl c)) => hc j (childW.injective hj))
        ((encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc (w, y)) s').symm
  · exact (wireLens_set_of_not (tgt := q.trans childW)
      (fun j (hj : (q.trans childW) j = Sum.inr (Sum.inr a)) => childW_ne_anc (q j) a hj)
      _ _).symm

/-- The encoding with the port flag written on `fwW`. -/
def encF (EY : Enc Y WC) (nz K : ℕ) : Enc (Word k × Y) (WW WC nz K k k' m) :=
  Enc.setOut (encW EY nz K) (oneEmb fwW) (fun z _ => if IsAct e port z.2 then 1 else 0)
    (fun z _ => encW_anc z _)

omit [Fintype Y] in
theorem encF_enc (z : Word k × Y) :
    (encF (e := e) (port := port) EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc z =
      (wireLens (oneEmb fwW)).set ((encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc z)
        (fun _ => if IsAct e port z.2 then 1 else 0) := rfl

/-- **The slots, in order, implement the product of the slot matrices exactly** on the encoding
with the port flag written on `fwW`. -/
theorem Impl.of_slots (P : PortIface e port EY nz K) (ρ : Fin k' ↪ Fin k) (L : List (ℕ × ℕ)) :
    Impl (encF (e := e) (port := port) EY nz K : Enc (Word k × Y) (WW WC nz K k k' m))
      (ECirc.eval (L.flatMap fun ja =>
        slotC (wi k' m) (gi k' m) (digIn ρ) cwW taW padI workI (P.q.trans childW) ja.1 ja.2))
      (UndoBasis.eval (fun ja : ℕ × ℕ => slotMR e port (rdW ρ) ja.1 ja.2) L) 0 := by
  have hinj : Function.Injective
      (Sum.elim (digIn ρ : Fin (k' + 1) ↪ WW WC nz K k k' m) (Sum.elim padI workI)) := by
    rintro (i | p | g) (i' | p' | g') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(digIn ρ).injective h]
    · rcases digIn_cases (WC := WC) (nz := nz) (K := K) (m := m) ρ i with ⟨j, hj⟩ | hj <;>
        rw [hj] at h <;> simp [padI, fwW] at h
    · rcases digIn_cases (WC := WC) (nz := nz) (K := K) (m := m) ρ i with ⟨j, hj⟩ | hj <;>
        rw [hj] at h <;> simp [workI, fwW] at h
    · rcases digIn_cases (WC := WC) (nz := nz) (K := K) (m := m) ρ i' with ⟨j, hj⟩ | hj <;>
        rw [hj] at h <;> simp [padI, fwW] at h
    · simp only [padI, Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
    · simp [padI, workI] at h
    · rcases digIn_cases (WC := WC) (nz := nz) (K := K) (m := m) ρ i' with ⟨j, hj⟩ | hj <;>
        rw [hj] at h <;> simp [workI, fwW] at h
    · simp [padI, workI] at h
    · simp only [workI, Sum.inr.injEq] at h; rw [h]
  have hout : ∀ x, Sum.elim (digIn ρ : Fin (k' + 1) ↪ WW WC nz K k k' m) (Sum.elim padI workI) x ≠
      cwW := by
    rintro (i | p | g) h
    · rcases digIn_cases (WC := WC) (nz := nz) (K := K) (m := m) ρ i with ⟨j, hj⟩ | hj <;>
        simp only [Sum.elim_inl] at h <;> rw [hj] at h <;> simp [cwW, fwW] at h
    · simp [padI, cwW] at h
    · simp [workI, cwW] at h
  have hfw : ∀ w : WW WC nz K k k' m, w = cwW ∨ w = taW → fwW ≠ w := by
    rintro w (rfl | rfl) <;> simp [fwW, cwW, taW]
  have hq : ∀ (w : Word k) (s s' : St (Fin m)),
      (encF (e := e) (port := port) EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc
          (w, aSt e port s') =
        (wireLens (P.q.trans childW)).set
          ((encF (e := e) (port := port) EY nz K).enc (w, aSt e port s)) s' := by
    intro w s s'
    rw [encF_enc, encF_enc]
    dsimp only
    rw [ite_eq_left (isAct_aSt e port s'), ite_eq_left (isAct_aSt e port s),
      encW_move (P.move s s') w,
      wireLens_set_comm (oneEmb fwW) (P.q.trans childW) (fun _ j h => childW_ne_anc _ _ h.symm)]
  induction L with
  | nil => exact Impl.one
  | cons x t ih =>
    rw [List.flatMap_cons, ECirc.eval_append]
    refine Impl.comp0 (Impl.of_slotR e port (rdW ρ) (by simp only [wi]; omega)
      (by simp only [wi]; omega) le_rfl (P.q.trans childW) hinj hout (by simp [cwW])
      (fun i h => childW_ne_anc _ _ h) (fun i h => childW_ne_anc _ _ h)
      (fun z p => (setOut_of_ne (by simp [fwW, padI]) z).trans rfl)
      (fun z g => (setOut_of_ne (by simp [fwW, workI]) z).trans rfl)
      (fun z => (setOut_of_ne (hfw _ (Or.inl rfl)) z).trans rfl)
      (fun z => (setOut_of_ne (hfw _ (Or.inr rfl)) z).trans rfl)
      (fun z i => by rw [digIn_cast]; exact (setOut_of_ne (fw_ne_word (ρ i)) z).trans rfl)
      (fun z => by
        rw [digIn_last]
        exact wireLens_set_tgt (oneEmb fwW)
          ((encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc z)
          (fun _ => if IsAct e port z.2 then 1 else 0) 0)
      P.inj hq x.1 x.2) ih

/-- **The fixed gate of the wrap, exactly.** -/
theorem Impl.of_wrapGate (P : PortIface e port EY nz K) (ρ : Fin k' ↪ Fin k) (g : ℕ) :
    Impl (encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)) (gateC P ρ g).eval
      (ctrl fun w : Word k =>
        embed (basisEmb port)
          (UndoBasis.eval (GateRows.physical e) (GateFields.decode m g (rdW ρ w)))ᴴ)
      0 := by
  rw [wrapGate_eq_slots e port (rdW ρ) P.inj g]
  have hzb : ∀ i j, (P.ιz.trans childW) i ≠
      (P.ιb.trans (childW (nz := nz) (K := K) (k := k) (k' := k') (m := m))) j :=
    fun i j h => P.hzb i j (childW.injective h)
  have hfl : ∀ i, ∃ c, (flagIn P : Fin (nz + K) ↪ WW WC nz K k k' m) i = .inr (.inl c) := by
    intro i
    show ∃ c, appF _ _ i = _
    by_cases h : (i : ℕ) < nz
    · rw [appF_lo _ _ h]; exact ⟨_, rfl⟩
    · rw [appF_hi _ _ h]; exact ⟨_, rfl⟩
  have hinj : Function.Injective (Sum.elim (flagIn P : Fin (nz + K) ↪ WW WC nz K k k' m)
      (Sum.elim padF workF)) := by
    rintro (i | p | g) (i' | p' | g') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(flagIn P).injective h]
    · obtain ⟨c, hc⟩ := hfl i; rw [hc] at h; simp [padF] at h
    · obtain ⟨c, hc⟩ := hfl i; rw [hc] at h; simp [workF] at h
    · obtain ⟨c, hc⟩ := hfl i'; rw [hc] at h; simp [padF] at h
    · simp only [padF, Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
    · simp [padF, workF] at h
    · obtain ⟨c, hc⟩ := hfl i'; rw [hc] at h; simp [workF] at h
    · simp [padF, workF] at h
    · simp only [workF, Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
  have hout : ∀ x j, Sum.elim (flagIn P : Fin (nz + K) ↪ WW WC nz K k k' m)
      (Sum.elim padF workF) x ≠ (oneEmb fwW) j := by
    rintro (i | p | g) j h
    · obtain ⟨c, hc⟩ := hfl i
      simp only [Sum.elim_inl] at h
      rw [hc] at h
      simp [oneEmb, fwW] at h
    · simp [padF, oneEmb, fwW] at h
    · simp [workF, oneEmb, fwW] at h
  refine Impl.of_wordAct (by simp only [wf]; omega) hinj hout (portProg_ok _ _ _ _)
    (by rw [letsSize_portProg]; exact le_refl _) (fun z _ => encW_anc z _) (fun z _ => encW_anc z _)
    (fun z _ => encW_anc z _) (fun z _ => if IsAct e port z.2 then 1 else 0) (fun z => ?_)
    (fun _ => rfl) (Impl.of_slots P ρ _)
  exact portBits (ιz := P.ιz.trans childW) (ιb := P.ιb.trans childW) (hzb := hzb)
    (E := (encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m))) Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) P.hmK) (by simp only [wf]; omega)
    (by simp only [wf]; omega) (fb := fun z => P.fb z.2) (fun z => P.hfb z.2)
    (fun z j => P.hb z.2 j) (fun z => IsAct e port z.2) (fun z => P.act z.2) z false

/-! ### The wrap -/

omit [Fintype Y] [DecidableEq Y] in
/-- The word buffer is a lens encoding. -/
theorem lensEnc_word :
    LensEnc (encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)) lens wordW where
  get_enc _ := rfl
  enc_set y v := by
    funext x
    rcases x with i | c
    · exact (wireLens_set_tgt wordW _ v i).symm
    · exact (wireLens_set_of_not (fun j h => by simp [wordW] at h) _ v).symm

/-- **Elementary implementation of `RecursiveBuffer.wrap`.** From an elementary
implementation of the child with error `ε`, the wrap with the decoded physical words of the read
bits `rdW ρ w` as its fixed matrices is implemented with the same error: the child's ops on the
child wires, the two lookups on the word wires, the fixed gate exactly by `gateC`. -/
theorem WImpl.of_wrap {T : Type} (P : PortIface e port EY nz K) (ρ : Fin k' ↪ Fin k) (g : ℕ)
    (tg : T) {eC : List (EOp T k WC)} {c : WCirc T k Y} {ε : ℝ} (hc : WImpl EY eC c ε) :
    WImpl (encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m))
      (eC.map (EOp.map childW) ++ ([.look tg wordW] ++ (EOps.ofCirc (gateC P ρ g) ++
        [.look tg wordW])))
      (wrap tg (basisEmb port)
        (fun w => UndoBasis.eval (GateRows.physical e) (GateFields.decode m g (rdW ρ w))) c) ε := by
  have h2 : ∀ y y' : Word k × Y, ((Equiv.refl _) y).1 = ((Equiv.refl _) y').1 →
      ∀ w, w ∉ Set.range (childW : WC ↪ WW WC nz K k k' m) →
        (encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc y w =
          (encW EY nz K : Enc (Word k × Y) (WW WC nz K k k' m)).enc y' w := by
    intro y y' h w hw
    simp only [Equiv.refl_apply] at h
    rcases w with i | c | a
    · show y.1 i = y'.1 i
      rw [h]
    · exact absurd ⟨c, rfl⟩ hw
    · rfl
  have h := WImpl.seq (WImpl.liftPart (Equiv.refl _) childW (aSt e port 0) (0 : Word k)
      (fun _ _ => rfl) h2 hc)
    (WImpl.seq (WImpl.look (t := tg) lensEnc_word)
      (WImpl.seq (WImpl.gate (Impl.of_wrapGate P ρ g)) (WImpl.look (t := tg) lensEnc_word)))
  have hε : ε + (0 + (0 + 0)) = ε := by ring
  rw [hε] at h
  exact h

/-! ### Counts -/

theorem length_flatMap_le {α β : Type*} (f : α → List β) (B : ℕ) (hf : ∀ x, (f x).length ≤ B) :
    ∀ L : List α, (L.flatMap f).length ≤ L.length * B
  | [] => by simp
  | x :: t => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := length_flatMap_le f B hf t
    have := hf x
    omega

omit [Fintype Y] [DecidableEq Y] in
/-- **Gates of one slot.** -/
theorem length_slotC_le {W : Type*} [DecidableEq W] [Fintype W] (Wi Gi : ℕ)
    (inW : Fin (k' + 1) ↪ W) (cw ta : W) (pad : Fin (k' + 1) × Fin (Wi - 1) → W)
    (work : Fin Gi → W) (q : Fin m ↪ W) (j a : ℕ) :
    (slotC Wi Gi inW cw ta pad work q j a).length ≤
      2 * (19 * (4 * (2 + 6 * Wi ^ 2 * (3 * k' + 30)) + 1)) + 39 := by
  unfold slotC
  split
  · rename_i g _
    have h1 := length_wordActC_le Wi inW (oneEmb cw) pad work cw
      (digProg k' (GateFields.radix m) (GateFields.radix m) j a) (fun _ => (k' + 1 + 6, 0))
      (cEG cw ta (g.adj.map q))
    have h2 := SLC.length_letsCirc_le Wi (k' + 1)
      (digProg k' (GateFields.radix m) (GateFields.radix m) j a)
    rw [letsSize_digProg] at h2
    have h3 := length_cEG_le cw ta (g.adj.map q)
    generalize 6 * Wi ^ 2 * (3 * k' + 30) = M at h2 ⊢
    omega
  · simp

omit [Fintype Y] [DecidableEq Y] in
/-- **Gates of the fixed gate.** -/
theorem length_gateC_le (P : PortIface e port EY nz K) (ρ : Fin k' ↪ Fin k) (g : ℕ) :
    (gateC P ρ g : ECirc (WW WC nz K k k' m)).length ≤
      2 * (19 * (4 * (2 + 6 * wf nz K ^ 2 * (3 * nz + 3 * K + 15)) + 1)) +
        g * GateFields.radix m *
          (2 * (19 * (4 * (2 + 6 * wi k' m ^ 2 * (3 * k' + 30)) + 1)) + 39) := by
  have h1 := length_wordActC_le (wf nz K) (flagIn P : Fin (nz + K) ↪ WW WC nz K k k' m)
    (oneEmb fwW) padF workF fwW (portProg nz K nz (2 ^ m)) (fun _ => (nz + K + 4, 0))
    ((slots g (GateFields.radix m)).flatMap fun ja =>
      slotC (wi k' m) (gi k' m) (digIn ρ) cwW taW padI workI (P.q.trans childW) ja.1 ja.2)
  have h2 := SLC.length_letsCirc_le (wf nz K) (nz + K) (portProg nz K nz (2 ^ m))
  rw [letsSize_portProg] at h2
  have h3 := length_flatMap_le (fun ja : ℕ × ℕ =>
      slotC (wi k' m) (gi k' m) (digIn ρ : Fin (k' + 1) ↪ WW WC nz K k k' m) cwW taW padI workI
        (P.q.trans childW) ja.1 ja.2) _
    (fun ja => length_slotC_le _ _ _ _ _ _ _ _ ja.1 ja.2) (slots g (GateFields.radix m))
  rw [length_slots] at h3
  unfold gateC
  generalize 6 * wf nz K ^ 2 * (3 * nz + 3 * K + 15) = M at h2 ⊢
  generalize 2 * (19 * (4 * (2 + 6 * wi k' m ^ 2 * (3 * k' + 30)) + 1)) + 39 = S at h3 ⊢
  generalize g * GateFields.radix m * S = N at h3 ⊢
  omega

omit [Fintype Y] [DecidableEq Y] in
/-- **Gates and lookups of the wrap**: the child's, plus the fixed gate's, plus two lookups. -/
theorem counts_wrap {T : Type} (eC : List (EOp T k WC)) (tg : T) (c : ECirc (WW WC nz K k k' m)) :
    EOps.gates (eC.map (EOp.map (childW : WC ↪ WW WC nz K k k' m)) ++ ([.look tg wordW] ++
        (EOps.ofCirc c ++ [.look tg wordW]))) = EOps.gates eC + c.length ∧
    EOps.looks (eC.map (EOp.map (childW : WC ↪ WW WC nz K k k' m)) ++ ([.look tg wordW] ++
        (EOps.ofCirc c ++ [.look tg wordW]))) = EOps.looks eC + 2 := by
  rw [EOps.gates_append, EOps.gates_append, EOps.gates_append, EOps.gates_map, EOps.gates_ofCirc,
    EOps.looks_append, EOps.looks_append, EOps.looks_append, EOps.looks_map, EOps.looks_ofCirc]
  exact ⟨by simp only [EOps.gates]; omega, by simp only [EOps.looks]⟩

end Circ

end LinearQuerySynthesis.RandomSubcubic.ElemJ1
