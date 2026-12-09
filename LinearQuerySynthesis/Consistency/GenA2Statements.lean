import LinearQuerySynthesis.Consistency.GenA2KillC5X
import LinearQuerySynthesis.Consistency.GenA2U2Att
import LinearQuerySynthesis.Consistency.AddressWires
import LinearQuerySynthesis.Consistency.AddressBuffer
import LinearQuerySynthesis.MainTheorem

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.GenA2Statements` (`NOp`, `EOp.num`, `NOp.code`, `codeL`, `QOut`, `QOut.code`, ...). -/

/-!
Manuscript clauses (oracle_synthesis_10-12-26.tex):
* l.849 (Theorem A.1): "There is a uniform family of quantum circuits, one for each $n$ and $p$,
 generated in time polynomial in $n+p$ and independent of $U$."
* l.873 (Theorem A.2): "For each $n,p$ we can generate in polynomial time, independently of the
 target, a quantum oracle circuit".
* l.2629: "All loop bounds, qubit assignments, phases of the shared reference state and target-independent attenuation constants are
 computable in polynomial time in $n+p$; only the contents of the oracle depend on $U$."
oracle_synthesis_10-12-26.tex:2742: "The quantum circuit can be generated in time
polynomial in $n+p$ and uses polynomially many qubits and elementary gates outside the oracle."
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-!  ### Gate-list entries, the output, and its tape format -/

/-- **An entry of a written gate list**: an elementary gate on wire numbers, or the lookup of the
word of tag `t` XORed into the wires numbered `tgt` (in order). -/
inductive NOp (T : Type) where
  | g (e : EG ℕ)
  | look (t : T) (tgt : List ℕ)

/-- The entry of an operation in the wire numbering `f`. -/
def EOp.num {T : Type} {K : ℕ} {W : Type*} (f : W → ℕ) : EOp T K W → NOp T
  | .g e => .g (e.map f)
  | .look t tgt => .look t (List.ofFn fun i => f (tgt i))

/-- **The numbers of an entry**: `H i ↦ [0, i]`, `T i ↦ [1, i]`, `T† i ↦ [2, i]`,
`CNOT c t ↦ [3, c, t]` (`CNOT c c` is interpreted as the identity gate in `Elem/Basic.lean:289-294`),
a lookup into `tgt ↦ 4 :: |tgt| :: tgt`. -/
def NOp.code : NOp Unit → List ℕ
  | .g (.H i) => [0, i]
  | .g (.T i) => [1, i]
  | .g (.Tdg i) => [2, i]
  | .g (.CNOT c t) => [3, c, t]
  | .look _ tgt => 4 :: tgt.length :: tgt

/-- A list with its length in front. -/
def codeL (l : List ℕ) : List ℕ := l.length :: l

/-- **The output of the generator**: the gate list `ops` on the wires `0, …, width - 1`, the
three-call circuit `ops3` on `0, …, width3 - 1` (the wires of `ops` first), the numbers of the data
wires (bit `j` of the data at `data[j]`), of the wires read by a query in the order of the oracle
input (`addrIn`), and of the response wire. -/
structure QOut where
  ops : List (NOp Unit)
  ops3 : List (NOp Unit)
  width : ℕ
  width3 : ℕ
  data : List ℕ
  addrIn : List ℕ
  resp : ℕ

/-- **The numbers written for an output**: the widths and the response wire, then the data wires,
the address wires and the two gate lists, each list with its length in front. -/
def QOut.code (o : QOut) : List ℕ :=
  [o.width, o.width3, o.resp] ++ codeL o.data ++ codeL o.addrIn ++
    codeL (o.ops.flatMap NOp.code) ++ codeL (o.ops3.flatMap NOp.code)

/-- The width of every written number: `128 (n + p + 1)` bits. -/
def wQ (n p : ℕ) : ℕ := 128 * (n + p + 1)



/-- **An entry is a prefix code**: its numbers followed by more numbers determine the entry and the
rest (the tag fixes the length; a lookup carries the number of its targets). -/
theorem NOp.code_append_inj {a b : NOp Unit} {s s' : List ℕ} (h : a.code ++ s = b.code ++ s') :
    a = b ∧ s = s' := by
  rcases a with (e | ⟨⟨⟩, tgt⟩) <;> rcases b with (e' | ⟨⟨⟩, tgt'⟩)
  · rcases e with i | i | i | ⟨c, t⟩ <;> rcases e' with j | j | j | ⟨c', t'⟩ <;>
      simp_all [NOp.code]
  · rcases e with i | i | i | ⟨c, t⟩ <;> simp [NOp.code] at h
  · rcases e' with j | j | j | ⟨c', t'⟩ <;> simp [NOp.code] at h
  · simp only [NOp.code, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hl, h⟩ := h
    obtain ⟨rfl, h2⟩ := List.append_inj h hl
    exact ⟨rfl, h2⟩

theorem NOp.code_ne_nil (a : NOp Unit) : a.code ≠ [] := by
  rcases a with (e | ⟨⟨⟩, tgt⟩)
  · rcases e with i | i | i | ⟨c, t⟩ <;> simp [NOp.code]
  · simp [NOp.code]

/-- **The numbers of a gate list determine it.** -/
theorem flatMap_code_inj : ∀ {l l' : List (NOp Unit)},
    l.flatMap NOp.code = l'.flatMap NOp.code → l = l'
  | [], [], _ => rfl
  | [], b :: l', h => by
    rw [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h.symm).1 (NOp.code_ne_nil b)
  | a :: l, [], h => by
    rw [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h).1 (NOp.code_ne_nil a)
  | a :: l, b :: l', h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨rfl, h2⟩ := NOp.code_append_inj h
    rw [flatMap_code_inj h2]

/-- **A list with its length in front is a prefix code.** -/
theorem codeL_append_inj {l l' s s' : List ℕ} (h : codeL l ++ s = codeL l' ++ s') :
    l = l' ∧ s = s' := by
  simp only [codeL, List.cons_append, List.cons.injEq] at h
  exact List.append_inj h.2 h.1

theorem codeL_inj {l l' : List ℕ} (h : codeL l = codeL l') : l = l' := by
  simp only [codeL, List.cons.injEq] at h
  exact h.2

/-- **Injectivity of `QOut.code`**: the natural-number list `QOut.code` uniquely determines the `QOut` record (implying fixed-width `v`-bit tape injectivity under the field-fit bound `< 2^v` of `UniformQGen`). -/
theorem QOut.code_inj {o o' : QOut} (h : o.code = o'.code) : o = o' := by
  obtain ⟨ops, ops3, w, w3, d, a, r⟩ := o
  obtain ⟨ops', ops3', w', w3', d', a', r'⟩ := o'
  simp only [QOut.code, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq]
    at h
  obtain ⟨hw, hw3, hr, h⟩ := h
  obtain ⟨hd, h⟩ := codeL_append_inj h
  obtain ⟨ha, h⟩ := codeL_append_inj h
  obtain ⟨h1, h⟩ := codeL_append_inj h
  rw [QOut.mk.injEq]
  exact ⟨flatMap_code_inj h1, flatMap_code_inj (codeL_inj h), hw, hw3, hd, ha, hr⟩

/-! ### The three-call circuit with an explicit order of its clean-test wires -/

section Amp

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (dW : Fin n ↪ X)
  (eR : RIn dW ≃ Fin (rk dW))

/-- The positions of the reflection circuits, for the order `eR` of the clean-test wires
(`Elem.rPos` with `eR` in place of `Fintype.equivFin`). -/
def rPosP (i : ℕ) : X ⊕ Sc dW :=
  if h : i < rk dW then Elem.inW dW (eR.symm ⟨i, h⟩)
  else if h' : i - rk dW < 2 * rk dW + 3 then .inr (.inr ⟨i - rk dW, h'⟩) else .inr (.inl 0)

/-- The reflection about the clean subspace (`Elem.refl0` with the order `eR`). -/
def refl0P : ECirc (X ⊕ Sc dW) :=
  phaseC (rPosP dW eR) (rk dW) (ztG (rk dW) (rk dW)) (rk dW + 2 * rk dW) (rTgt dW)

/-- The negated reflection (`Elem.refl1` with the order `eR`). -/
def refl1P : ECirc (X ⊕ Sc dW) :=
  phaseC (rPosP dW eR) (rk dW) (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)])
    (rk dW + (2 * rk dW + 1)) (rTgt dW)

/-- **The three-call circuit** for the order `eR` (`Elem.amp3Ops` with `eR`). -/
def amp3OpsP {T : Type*} {K : ℕ} (ops : List (EOp T K X)) : List (EOp T K (X ⊕ Sc dW)) :=
  amp3Call dW ops ++ EOps.ofCirc (refl0P dW eR) ++ EOps.adj (amp3Call dW ops) ++
    EOps.ofCirc (refl1P dW eR) ++ amp3Call dW ops

/-- **The package's three-call circuit is the instance with the order `Fintype.equivFin`.** -/
theorem amp3Ops_eq {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    amp3Ops dW ops = amp3OpsP dW (Fintype.equivFin (RIn dW)) ops := rfl

end Amp

/-! ### The clauses of Theorem A.2 for a written output -/

/-- Auxiliary specification `ClausesA2`. -/
def ClausesA2 (n p : ℕ) (W A : Type) [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
    (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
    (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
      Fin (OW.width n p (rCh n p)) → ZMod 2)
    (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
    (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
    (eR : RIn dW ≃ Fin (rk dW)) : Prop :=
    EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
    EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
      5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
    Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
      2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
    EOps.looks (amp3OpsP dW eR os) = 78 * Prm.J n + 318 ∧
    EOps.looks (amp3OpsP dW eR os) ≤ 3 * (4680 * n + 106) ∧
    EOps.gates (amp3OpsP dW eR os) ≤
      2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
    Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
      2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
    (∀ o ∈ amp3OpsP dW eR os, (∃ e, o = EOp.g e) ∨
      ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
    (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
      sel (addrOf x) u = x (aw u)) ∧
    (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
    (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
      o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
    ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
      (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
        (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
      (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
        OW.oracleBitWire n p (rCh n p) Uin a) ∧
      (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
        Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
      (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
        (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) ∧
      Channels.HasDiscardedWorkspaceError
        (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
      ‖cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
              (y ∘ Sum.inl)) (amp3OpsP dW eR os)) -
          cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
      Channels.DiamondNormLE
        (Channels.conjMap (cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
              (y ∘ Sum.inl)) (amp3OpsP dW eR os))) -
          Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        ((1 / 2 : ℝ) ^ p)

/-- **The output `o` is a circuit with every clause of `refined_wire_sharp_channel_addr`**
(`ClausesA2`), written in an injective wire numbering `ν`; the three-call circuit is
`amp3OpsP dW eR os` for an order `eR` of its clean-test wires (the package's `amp3Ops dW os` is the
order `Fintype.equivFin`, `amp3Ops_eq`). -/
def GoodA2 (n p : ℕ) (o : QOut) : Prop :=
  ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
    (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
    (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
      Fin (OW.width n p (rCh n p)) → ZMod 2)
    (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
    (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
    (eR : RIn dW ≃ Fin (rk dW)) (ν : CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW → ℕ),
    -- the output is the circuit on numbered wires
    Function.Injective ν ∧ (∀ x, ν x < o.width3) ∧ (∀ x, ν (Sum.inl x) < o.width) ∧
    o.width = Fintype.card (CW W (OW.KM n p (rCh n p)) A) ∧
    o.width3 = Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ∧
    o.ops = os.map (EOp.num (ν ∘ Sum.inl)) ∧ o.ops3 = (amp3OpsP dW eR os).map (EOp.num ν) ∧
    o.data = List.ofFn (fun j => ν (Sum.inl (dW j))) ∧
    o.addrIn = List.ofFn (fun u => ν (Sum.inl (aw u))) ∧
    o.resp = ν (Sum.inl (respW W (OW.KM n p (rCh n p)) A)) ∧
    ClausesA2 n p W A os sel dW aw eR

/-- **`GoodA2` asks for the clauses of the existing endpoint and nothing stronger**: an output of the
existing circuit satisfies it (non-constructively, from `refined_wire_sharp_channel_addr` with the
orders `Fintype.equivFin`). Only the generation (proved as `refined_wire_gen_pf` in
`Consistency/UniformQGen/D3/D3Final.lean`) is new. -/
theorem goodA2_exists (n p : ℕ) : ∃ o, GoodA2 n p o := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    hU⟩ := refined_wire_sharp_channel_addr n p
  let eC := Fintype.equivFin (CW W (OW.KM n p (rCh n p)) A)
  let eS := Fintype.equivFin (Sc dW)
  let ν : CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW → ℕ := Sum.elim (fun x => (eC x : ℕ))
    (fun s => Fintype.card (CW W (OW.KM n p (rCh n p)) A) + (eS s : ℕ))
  have hν : Function.Injective ν := by
    rintro (x | s) (y | t) h <;> simp only [ν, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (eC.injective (Fin.ext h))
    · have := (eC x).2; omega
    · have := (eC y).2; omega
    · exact congrArg Sum.inr (eS.injective (Fin.ext (by omega)))
  refine ⟨⟨os.map (EOp.num (ν ∘ Sum.inl)), (amp3Ops dW os).map (EOp.num ν),
    Fintype.card (CW W (OW.KM n p (rCh n p)) A),
    Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW),
    List.ofFn (fun j => ν (Sum.inl (dW j))), List.ofFn (fun u => ν (Sum.inl (aw u))),
    ν (Sum.inl (respW W (OW.KM n p (rCh n p)) A))⟩, ?_⟩
  unfold GoodA2
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, Fintype.equivFin _, ν, hν, ?_, ?_, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  rotate_left 2
  · unfold ClausesA2
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hU⟩
  · have hc : Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) =
        Fintype.card (CW W (OW.KM n p (rCh n p)) A) + Fintype.card (Sc dW) := Fintype.card_sum
    rintro (x | s)
    · simp only [ν, Sum.elim_inl]; have := (eC x).2; omega
    · simp only [ν, Sum.elim_inr]; have := (eS s).2; omega
  · intro x; simp only [ν, Sum.elim_inl]; exact (eC x).2


/-! ### Theorem A.1 clauses for a written output (`goodA2_goodA1_pf`, `thm_main_gen_pf` in `UniformQGen/D3/D3Final.lean`) -/

/--
**The qubit bound of Theorem A.1**:
`(n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)`, `ℓ = 1 + p + ⌈log₂(n + 1)⌉` (tex:856-860).
-/
def qA1 (n p : ℕ) : ℕ := (n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))

/-- **The clauses of Theorem A.1 for a written output**. -/
def GoodA1 (n p : ℕ) (o : QOut) : Prop :=
  ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
    (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
    (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
      Fin (OW.width n p (rCh n p)) → ZMod 2)
    (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
    (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
    (eR : RIn dW ≃ Fin (rk dW)) (ν : CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW → ℕ),
    Function.Injective ν ∧ (∀ x, ν x < o.width3) ∧ (∀ x, ν (Sum.inl x) < o.width) ∧
    o.width = Fintype.card (CW W (OW.KM n p (rCh n p)) A) ∧
    o.width3 = Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ∧
    o.ops = os.map (EOp.num (ν ∘ Sum.inl)) ∧ o.ops3 = (amp3OpsP dW eR os).map (EOp.num ν) ∧
    o.data = List.ofFn (fun j => ν (Sum.inl (dW j))) ∧
    o.addrIn = List.ofFn (fun u => ν (Sum.inl (aw u))) ∧
    o.resp = ν (Sum.inl (respW W (OW.KM n p (rCh n p)) A)) ∧
    EOps.looks os ≤ 4680 * n + 106 ∧
    EOps.looks (amp3OpsP dW eR os) = 3 * EOps.looks os ∧
    EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
    EOps.gates (amp3OpsP dW eR os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
    Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * qA1 n p ∧
    Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * qA1 n p ∧
    OW.width n p (rCh n p) ≤ 2 ^ 45 * qA1 n p ∧
    (∀ o ∈ amp3OpsP dW eR os, (∃ e, o = EOp.g e) ∨
      ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
    (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
      sel (addrOf x) u = x (aw u)) ∧
    (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
    (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
      o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
    ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
      (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
        (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
      (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
        OW.oracleBitWire n p (rCh n p) Uin a) ∧
      (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
        Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
      Channels.HasDiscardedWorkspaceError
        (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
      ‖cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
              (y ∘ Sum.inl)) (amp3OpsP dW eR os)) -
          cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
      Channels.DiamondNormLE
        (Channels.conjMap (cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
              (y ∘ Sum.inl)) (amp3OpsP dW eR os))) -
          Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        ((1 / 2 : ℝ) ^ p)







/-!  ### Unit interfaces -/

/-! #### Numbering of the grid wires (a `Σ` over `Fin L`) -/

/-- **Enumeration of a `Σ` over `Fin L`** (the grid wires `GridQ.GW` are
`Fin e_* ⊕ Σ u : Fin L, Fin nR × Fin (e_{u+1})`): the summands in the order of `u`. -/
instance instEnumSigmaFin {L : ℕ} (F : Fin L → Type) [∀ u, Enum (F u)] : Enum (Σ u : Fin L, F u) :=
  ⟨∑ u, Enum.card (F u), (Equiv.sigmaCongrRight fun _ => Enum.equiv).trans finSigmaFinEquiv⟩

/-- `∑_{i < u} g i`, as a sum over `Fin u` and as a sum over the `v < u` of `Fin L`. -/
theorem sum_fin_castLE_eq {L : ℕ} (u : Fin L) (g : Fin L → ℕ) :
    ∑ i : Fin (u : ℕ), g (Fin.castLE u.2.le i) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin L => v < u), g v := by
  refine Finset.sum_bij (fun i _ => Fin.castLE u.2.le i) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castLE]
    exact i.2
  · intro i _ j _ h
    exact Fin.castLE_injective _ h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hv
    exact ⟨⟨v, hv⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    rfl

/-- **Canonical numbering of a dependent pair `⟨u, x⟩`**: sum of earlier summand cardinalities plus `num x`. -/
theorem num_sigma {L : ℕ} (F : Fin L → Type) [∀ u, Enum (F u)] (u : Fin L) (x : F u) :
    Elem.GenQ.num (⟨u, x⟩ : Σ v : Fin L, F v) =
      (∑ v ∈ Finset.univ.filter (fun v : Fin L => v < u), Enum.card (F v)) + Elem.GenQ.num x := by
  show ((finSigmaFinEquiv (⟨u, Enum.equiv x⟩ : Σ v : Fin L, Fin (Enum.card (F v))) :
    Fin (∑ v, Enum.card (F v))) : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  exact congrArg (· + Elem.GenQ.num x) (sum_fin_castLE_eq u fun v => Enum.card (F v))

/-! ### Counted decoding and encoding of a `Σ` over `Fin L` -/

section CEnumSigma

variable {L : ℕ} (F : Fin L → Type) [∀ u, Enum (F u)]

/-- **The number of the first value of the summand `u`**: the sizes of the earlier summands. -/
def sigPre (u : Fin L) : ℕ := ∑ v ∈ Finset.univ.filter (fun v : Fin L => v < u), Enum.card (F v)

theorem sigPre_add_card_le (u : Fin L) : sigPre F u + Enum.card (F u) ≤ ∑ v, Enum.card (F v) := by
  have hu : u ∉ Finset.univ.filter (fun v : Fin L => v < u) := by simp
  have h1 := Finset.sum_insert (f := fun v => Enum.card (F v)) hu
  have h2 := Finset.sum_le_sum_of_subset (f := fun v => Enum.card (F v))
    (Finset.subset_univ (insert u (Finset.univ.filter (fun v : Fin L => v < u))))
  unfold sigPre
  omega

theorem card_le_sigma (u : Fin L) : Enum.card (F u) ≤ ∑ v, Enum.card (F v) :=
  (Nat.le_add_left _ _).trans (sigPre_add_card_le F u)

/-- The summand that contains the number `x` (read off the enumeration). -/
def sigIdx (x : ℕ) (h : x < ∑ u, Enum.card (F u)) : Fin L :=
  ((Enum.equiv (α := Σ u : Fin L, F u)).symm ⟨x, h⟩).1

/-- **The decoding**: `x` is the first number of its summand plus the number of its value there. -/
theorem sigIdx_spec (x : ℕ) (h : x < ∑ u, Enum.card (F u)) :
    sigPre F (sigIdx F x h) ≤ x ∧ x - sigPre F (sigIdx F x h) < Enum.card (F (sigIdx F x h)) := by
  set k := (Enum.equiv (α := Σ u : Fin L, F u)).symm ⟨x, h⟩ with hk
  have e1 : Elem.GenQ.num k = x := by
    show ((Enum.equiv (α := Σ u : Fin L, F u) k : Fin _) : ℕ) = x
    rw [hk, Equiv.apply_symm_apply]
  have e2 : Elem.GenQ.num k = sigPre F k.1 + Elem.GenQ.num k.2 := num_sigma F k.1 k.2
  have e3 := Elem.GenQ.num_lt k.2
  have e4 : sigIdx F x h = k.1 := rfl
  rw [e4]
  omega

variable [∀ u, Exec.CEnum (F u)]

/-- **The cost of decoding `x`**: the comparisons of `x` with the ends `sigPre v + card (F v)` of the
summands `v` up to the summand that contains `x` (all of them when `x` is out of range), the
subtraction of the first number of that summand, and the decoding of the rest in it. -/
def sigDcost (x : ℕ) : ℕ :=
  if h : x < ∑ u, Enum.card (F u) then
    (∑ v ∈ Finset.univ.filter (fun v : Fin L => v ≤ sigIdx F x h),
        Exec.cN x (sigPre F v + Enum.card (F v))) +
      Exec.cN x (sigPre F (sigIdx F x h)) +
      Exec.CEnum.dcost (α := F (sigIdx F x h)) (x - sigPre F (sigIdx F x h))
  else ∑ v : Fin L, Exec.cN x (sigPre F v + Enum.card (F v))

/-- **The cost of encoding `⟨u, a⟩`**: the encoding of `a` and one addition of `sigPre u`. -/
def sigEcost (k : Σ u : Fin L, F u) : ℕ :=
  Exec.CEnum.ecost k.2 + Exec.cN (sigPre F k.1) (Enum.card (F k.1))

/-- The number of steps: the most steps of a summand, at most `L` comparisons and one subtraction. -/
def sigSteps : ℕ := (Finset.univ.sup fun u => Exec.CEnum.dsteps (α := F u)) + L + 1

theorem sigDcost_le (x : ℕ) (hx : x < Enum.card (Σ u : Fin L, F u)) :
    sigDcost F x ≤ sigSteps F *
      Exec.cN (Enum.card (Σ u : Fin L, F u)) (Enum.card (Σ u : Fin L, F u)) := by
  have hx' : x < ∑ u, Enum.card (F u) := hx
  have hc : Enum.card (Σ u : Fin L, F u) = ∑ u, Enum.card (F u) := rfl
  rw [hc]
  unfold sigDcost sigSteps
  rw [dite_eq_left hx']
  set c := ∑ u, Enum.card (F u) with hcdef
  set u := sigIdx F x hx' with hu
  set M := Finset.univ.sup fun u => Exec.CEnum.dsteps (α := F u) with hM
  set K := Exec.cN c c with hK
  obtain ⟨hs1, hs2⟩ := sigIdx_spec F x hx'
  rw [← hu] at hs1 hs2
  -- the comparisons
  have b1 : (∑ v ∈ Finset.univ.filter (fun v : Fin L => v ≤ u),
      Exec.cN x (sigPre F v + Enum.card (F v))) ≤ L * K := by
    have h := Finset.sum_le_card_nsmul (Finset.univ.filter (fun v : Fin L => v ≤ u))
      (fun v => Exec.cN x (sigPre F v + Enum.card (F v))) K
      (fun v _ => Exec.cN_mono hx'.le (sigPre_add_card_le F v))
    have hcard : (Finset.univ.filter (fun v : Fin L => v ≤ u)).card ≤ L := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun v : Fin L => v ≤ u)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    rw [smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right K hcard)
  -- the subtraction
  have b2 : Exec.cN x (sigPre F u) ≤ K :=
    Exec.cN_mono hx'.le ((Nat.le_add_right _ _).trans (sigPre_add_card_le F u))
  -- the decoding in the summand
  have b3 : Exec.CEnum.dcost (α := F u) (x - sigPre F u) ≤ M * K := by
    have h := Exec.CEnum.dcost_le (α := F u) _ hs2
    have hm : Exec.CEnum.dsteps (α := F u) ≤ M :=
      Finset.le_sup (f := fun u => Exec.CEnum.dsteps (α := F u)) (Finset.mem_univ u)
    exact h.trans (Nat.mul_le_mul hm (Exec.cN_mono (card_le_sigma F u) (card_le_sigma F u)))
  have e : (M + L + 1) * K = M * K + L * K + K := by ring
  rw [e]
  omega

theorem sigEcost_le (k : Σ u : Fin L, F u) :
    sigEcost F k ≤ sigSteps F *
      Exec.cN (Enum.card (Σ u : Fin L, F u)) (Enum.card (Σ u : Fin L, F u)) := by
  have hc : Enum.card (Σ u : Fin L, F u) = ∑ u, Enum.card (F u) := rfl
  rw [hc]
  unfold sigEcost sigSteps
  set c := ∑ u, Enum.card (F u) with hcdef
  set M := Finset.univ.sup fun u => Exec.CEnum.dsteps (α := F u) with hM
  set K := Exec.cN c c with hK
  have b1 : Exec.CEnum.ecost k.2 ≤ M * K := by
    have h := Exec.CEnum.ecost_le k.2
    have hm : Exec.CEnum.dsteps (α := F k.1) ≤ M :=
      Finset.le_sup (f := fun u => Exec.CEnum.dsteps (α := F u)) (Finset.mem_univ k.1)
    exact h.trans (Nat.mul_le_mul hm (Exec.cN_mono (card_le_sigma F k.1) (card_le_sigma F k.1)))
  have b2 : Exec.cN (sigPre F k.1) (Enum.card (F k.1)) ≤ K :=
    Exec.cN_mono ((Nat.le_add_right _ _).trans (sigPre_add_card_le F k.1)) (card_le_sigma F k.1)
  have e : (M + L + 1) * K = M * K + L * K + K := by ring
  rw [e]
  omega

/-- **Counted decoding and encoding of a `Σ` over `Fin L`** (NEW): `dsteps` is the most steps of a
summand plus `L + 1` (at most `L` comparisons to find the summand, one subtraction). -/
instance instCEnumSigmaFin : Exec.CEnum (Σ u : Fin L, F u) where
  dcost := sigDcost F
  ecost := sigEcost F
  dsteps := sigSteps F
  dcost_le := sigDcost_le F
  ecost_le := sigEcost_le F

theorem instCEnumSigmaFin_dsteps :
    Exec.CEnum.dsteps (α := Σ u : Fin L, F u) =
      (Finset.univ.sup fun u => Exec.CEnum.dsteps (α := F u)) + L + 1 := rfl

end CEnumSigma

/-! #### Computed constants of the terminal

Definitions and theorems for the polynomial-time computable terminal attenuation and Givens constants
(`oracle_synthesis_10-12-26.tex:2629`) are in `Consistency/GenA2U2Acc.lean` and
`Consistency/GenA2U2Att.lean`, imported here. -/













/-! #### The three-call circuit for every order of its clean-test wires -/

section AmpU3

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (dW : Fin n ↪ X)
  (eR : RIn dW ≃ Fin (rk dW))

theorem looks_amp3OpsP {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    EOps.looks (amp3OpsP dW eR ops) = 3 * EOps.looks ops := by
  simp only [amp3OpsP, amp3Call, EOps.looks_append, EOps.looks_adj, EOps.looks_map,
    EOps.looks_ofCirc]
  ring

/-! #### Helpers (package lemmas of `Elem/AmpEG.lean` with the order `eR`) -/

theorem length_refl0P_le : (refl0P dW eR).length ≤ 304 * rk dW + 194 := by
  have h := length_phaseC_le (rPosP dW eR) (rk dW) (ztG (rk dW) (rk dW)) (rk dW + 2 * rk dW) (rTgt dW)
  rw [length_ztG] at h
  rw [refl0P]; omega

theorem length_refl1P_le : (refl1P dW eR).length ≤ 304 * rk dW + 346 := by
  have h := length_phaseC_le (rPosP dW eR) (rk dW) (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)])
    (rk dW + (2 * rk dW + 1)) (rTgt dW)
  rw [List.length_append, length_ztG, List.length_singleton] at h
  rw [refl1P]; omega

/-- **One call on the clean states**: the circuit `M` on `X` with `had2` on the ancillas. -/
theorem amp3Call_mul_e0 {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X)) :
    EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Call dW ops) * basisEmb (e0 dW) =
      basisEmb (e0 dW) * (EOps.eval G ops ⊗ₖ had2) := by
  rw [amp3Call, EOps.eval_append, EOps.eval_ofCirc, EOps.eval_map_inl, Matrix.mul_assoc,
    kron_inl_mul_e0, ← Matrix.mul_assoc, hAnc_mul_e0, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-! #### The reflections on the clean states -/

theorem rPosP_lt {i : ℕ} (h : i < rk dW) :
    rPosP dW eR i = inW dW (eR.symm ⟨i, h⟩) := dite_eq_left h

theorem rPosP_ge {i : ℕ} (h1 : rk dW ≤ i) (h2 : i - rk dW < 2 * rk dW + 3) :
    rPosP dW eR i = .inr (.inr ⟨i - rk dW, h2⟩) := by
  rw [rPosP, dite_eq_right (by omega), dite_eq_left h2]

theorem rPosP_injBelow : InjBelow (rPosP dW eR) (rk dW + (2 * rk dW + 2)) := by
  intro i j hi hj h
  by_cases hik : i < rk dW <;> by_cases hjk : j < rk dW
  · rw [rPosP_lt dW eR hik, rPosP_lt dW eR hjk] at h
    have := eR.symm.injective (inW_injective dW h)
    simpa using congrArg Fin.val this
  · rw [rPosP_lt dW eR hik, rPosP_ge dW eR (by omega) (by omega)] at h
    exact absurd h (inW_ne_scratch dW _ _)
  · rw [rPosP_ge dW eR (by omega) (by omega), rPosP_lt dW eR hjk] at h
    exact absurd h.symm (inW_ne_scratch dW _ _)
  · rw [rPosP_ge dW eR (by omega) (by omega), rPosP_ge dW eR (by omega) (by omega)] at h
    simp only [Sum.inr.injEq, Fin.mk.injEq] at h
    omega

theorem rPosP_ne_rTgt {m : ℕ} (hm : m < rk dW + (2 * rk dW + 2)) : rPosP dW eR m ≠ rTgt dW := by
  by_cases h : m < rk dW
  · rw [rPosP_lt dW eR h]; exact inW_ne_scratch dW _ _
  · rw [rPosP_ge dW eR (by omega) (by omega), Elem.rTgt]
    simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
    omega

theorem e0_rPosP_ge (q : St X × (Bool × Bool)) {m : ℕ} (h1 : rk dW ≤ m)
    (h2 : m - rk dW < 2 * rk dW + 3) : e0 dW q (rPosP dW eR m) = 0 := by
  rw [rPosP_ge dW eR h1 h2]; rfl

/-- **A phase oracle on the clean states** (`phaseC_mul_basisEmb`). -/
theorem phaseP_mul_e0 {gs : List Gt} {o : ℕ} (hlen : gs.length ≤ 2 * rk dW + 2)
    (hwf : WF (rk dW) gs) (ho : o < rk dW + gs.length) :
    (phaseC (rPosP dW eR) (rk dW) gs o (rTgt dW)).eval * basisEmb (e0 dW) =
      basisEmb (e0 dW) * diagonal fun q => sgn (run (fun i => e0 dW q (rPosP dW eR i)) (rk dW) gs o) :=
  phaseC_mul_basisEmb ((rPosP_injBelow dW eR).mono (by omega)) hwf ho
    (fun _ hm => rPosP_ne_rTgt dW eR (by omega)) (e0 dW)
    (fun q _ h1 h2 => e0_rPosP_ge dW eR q h1 (by omega)) (fun _ => rfl)

theorem ztP_iff (q : St X × (Bool × Bool)) :
    (∀ j < rk dW, e0 dW q (rPosP dW eR j) = 0) ↔ Scl dW q := by
  have hall : (∀ j < rk dW, e0 dW q (rPosP dW eR j) = 0) ↔ ∀ r : RIn dW, e0 dW q (inW dW r) = 0 := by
    constructor
    · intro h r
      have := h _ (eR r).2
      rwa [rPosP_lt dW eR (eR r).2, Fin.eta, Equiv.symm_apply_apply] at this
    · intro h j hj
      rw [rPosP_lt dW eR hj]; exact h _
  rw [hall]
  obtain ⟨z, b₀, b₁⟩ := q
  constructor
  · intro h
    refine ⟨fun x => h (.inl x), ?_⟩
    have h0 := h (.inr 0)
    have h1 := h (.inr 1)
    simp only [inW, e0, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h0 h1
    cases b₀ <;> cases b₁ <;> simp_all [boolZ]
  · rintro ⟨h1, h2⟩ r
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rcases r with x | b
    · exact h1 x
    · fin_cases b <;> simp [inW, e0, boolZ]

/-- **The reflection on the clean states** is `1 - 2ΠΠ†`, `Π` the clean embedding with the
ancillas. -/
theorem refl0P_mul_e0 : (refl0P dW eR).eval * basisEmb (e0 dW) =
    basisEmb (e0 dW) * (1 - (2 : ℂ) • (withAncillas (cleanX dW) * (withAncillas (cleanX dW))ᴴ)) := by
  have hrun : ∀ q, run (fun i => e0 dW q (rPosP dW eR i)) (rk dW) (ztG (rk dW) (rk dW))
      (rk dW + 2 * rk dW) = if (∀ j < rk dW, e0 dW q (rPosP dW eR j) = 0) then 1 else 0 :=
    fun q => run_ztG _ _ _ le_rfl
  rw [refl0P, phaseP_mul_e0 dW eR (by rw [length_ztG]; omega) (ztG_WF _ _) (by rw [length_ztG]; omega),
    ancProj_eq]
  simp only [hrun]
  rw [diag_sgn_ind _ _ (ztP_iff dW eR)]

/-- **The negated reflection on the clean states** is `-(1 - 2ΠΠ†)`. -/
theorem refl1P_mul_e0 : (refl1P dW eR).eval * basisEmb (e0 dW) =
    basisEmb (e0 dW) *
      -(1 - (2 : ℂ) • (withAncillas (cleanX dW) * (withAncillas (cleanX dW))ᴴ)) := by
  have hl : (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)]).length = 2 * rk dW + 2 := by
    rw [List.length_append, length_ztG]; rfl
  have hwf : WF (rk dW) (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)]) := by
    refine WF_append (ztG_WF _ _) ?_
    intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    show rk dW + 2 * rk dW < rk dW + (ztG (rk dW) (rk dW)).length + 0
    rw [length_ztG]; omega
  have hrun : ∀ q, run (fun i => e0 dW q (rPosP dW eR i)) (rk dW)
      (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)]) (rk dW + (2 * rk dW + 1)) =
      1 + if (∀ j < rk dW, e0 dW q (rPosP dW eR j) = 0) then 1 else 0 := by
    intro q
    have e : rk dW + (2 * rk dW + 1) = rk dW + (ztG (rk dW) (rk dW)).length := by rw [length_ztG]
    rw [e, show ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)] =
      ztG (rk dW) (rk dW) ++ Gt.not (rk dW + 2 * rk dW) :: [] from rfl, run_get]
    simp only [Gt.val]
    rw [run_ztG _ _ _ le_rfl]
  rw [refl1P, phaseP_mul_e0 dW eR (by rw [hl]) hwf (by rw [hl]; omega), ancProj_eq]
  simp only [hrun]
  rw [diag_sgn_ind_neg _ _ (ztP_iff dW eR)]

/-- Gate-count bound for `amp3OpsP` (counterpart of `Elem.gates_amp3Ops` with explicit clean-test order `eR`). -/
theorem gates_amp3OpsP {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    EOps.gates (amp3OpsP dW eR ops) ≤ 3 * EOps.gates ops + 608 * Fintype.card X + 1762 := by
  have h0 := length_refl0P_le dW eR
  have h1 := length_refl1P_le dW eR
  have h2 := rk_le dW
  simp only [amp3OpsP, amp3Call, EOps.gates_append, EOps.gates_adj, EOps.gates_map, EOps.gates_ofCirc,
    hAnc, List.length_cons, List.length_nil]
  omega

/-- Operation membership for `amp3OpsP` (counterpart of `Elem.mem_amp3Ops`). -/
theorem mem_amp3OpsP {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    ∀ o ∈ amp3OpsP dW eR ops, (∃ e, o = EOp.g e) ∨
      ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb) := by
  have hc : ∀ o ∈ amp3Call dW ops, (∃ e, o = EOp.g e) ∨
      ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb) := by
    intro o ho
    simp only [amp3Call, List.mem_append, List.mem_map, EOps.ofCirc] at ho
    rcases ho with ⟨o', ho', rfl⟩ | ⟨e, _, rfl⟩
    · cases o' with
      | g e => exact Or.inl ⟨_, rfl⟩
      | look t tgt => exact Or.inr ⟨t, tgt, ho', rfl⟩
    · exact Or.inl ⟨e, rfl⟩
  intro o ho
  simp only [amp3OpsP, List.mem_append] at ho
  rcases ho with (((h | h) | h) | h) | h
  · exact hc o h
  · simp only [EOps.ofCirc, List.mem_map] at h
    obtain ⟨e, _, rfl⟩ := h
    exact Or.inl ⟨e, rfl⟩
  · simp only [EOps.adj, List.mem_reverse, List.mem_map] at h
    obtain ⟨o', ho', rfl⟩ := h
    rcases hc o' ho' with ⟨e, rfl⟩ | ⟨t, tgt, hm, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨t, tgt, hm, rfl⟩
  · simp only [EOps.ofCirc, List.mem_map] at h
    obtain ⟨e, _, rfl⟩ := h
    exact Or.inl ⟨e, rfl⟩
  · exact hc o h

/-- **Three-call oblivious amplitude amplification (`amp3OpsP_mul_e0`)**: on clean reflection work
wires, `amp3OpsP` implements one round of oblivious amplitude amplification for every bijection `eR`
(via `rPos_lt`, `rPos_injBelow`, `refl0_mul_e0`, and `refl1_mul_e0`). -/
theorem amp3OpsP_mul_e0 {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X)) :
    EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3OpsP dW eR ops) * basisEmb (e0 dW) =
      basisEmb (e0 dW) * oaaRound (Matrix.kronecker (EOps.eval G ops) had2)
        (withAncillas (cleanX dW)) (withAncillas (cleanX dW)) := by
  have hA := amp3Call_mul_e0 dW G ops
  have hC : EOps.eval G ops ⊗ₖ had2 ∈ unitaryGroup (St X × (Bool × Bool)) ℂ :=
    Matrix.kronecker_mem_unitary (EOps.eval_mem_unitaryGroup G ops) had2_mem_unitaryGroup
  have hA' : EOps.eval (fun t y => G t (y ∘ Sum.inl)) (EOps.adj (amp3Call dW ops)) *
      basisEmb (e0 dW) = basisEmb (e0 dW) * (EOps.eval G ops ⊗ₖ had2)ᴴ := by
    rw [EOps.eval_adj]
    exact intertwine_adj (EOps.eval_mem_unitaryGroup _ _) hC hA
  simp only [amp3OpsP, EOps.eval_append, EOps.eval_ofCirc]
  rw [intertwine5 hA (refl0P_mul_e0 dW eR) hA' (refl1P_mul_e0 dW eR) hA, oaaRound]
  congr 1
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  rfl

/-! #### Clean isometry and joint channel interface -/

/-- **The three-call circuit is a clean isometry**: if the clean block of the circuit `ops` is
within `α` of a unitary `U`, the isometry of the three-call circuit on the clean data (with every
lookup reading the same words `G` on the wires `X`) is within `2√2 α` of `J U`
(`clean_isometry_error`). -/
theorem amp3P_clean {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2) (ops : List (EOp T K X))
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) {α : ℝ}
    (hα : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G ops) - U‖ ≤ α) :
    ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3OpsP dW eR ops)) -
        cleanJ (dWA dW) * U‖ ≤ 2 * Real.sqrt 2 * α := by
  have hblk : (cleanX dW)ᴴ * EOps.eval G ops * cleanX dW =
      (cleanJ dW)ᴴ * cleanV dW (EOps.eval G ops) := by
    rw [cleanJ_mul_cleanV, cleanX, basisEmb_compress]
  have h := clean_isometry_error (α := α) (EOps.eval_mem_unitaryGroup G ops) (cleanX_isometry dW)
    (cleanX_isometry dW) hU (by rw [hblk]; exact hα)
  refine (cleanV_sub_le (dWA dW) _ U).trans ?_
  rw [← e0_mul_cleanX dW, ← Matrix.mul_assoc, amp3OpsP_mul_e0, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_sub]
  refine (norm_mul_le' _ _).trans ?_
  calc ‖basisEmb (e0 dW)‖ * ‖_‖ ≤ 1 * ‖_‖ :=
        mul_le_mul_of_nonneg_right (norm_basisEmb_le (e0_injective dW)) (norm_nonneg _)
    _ ≤ 2 * Real.sqrt 2 * α := by rw [one_mul]; exact h

/-- **Three calls**: a clean block of `ops` within `2^{-p}/8` of `U` gives the three-call circuit
a clean isometry within `2^{-p}/2` of `J U` and a joint channel within diamond norm `2^{-p}`. -/
theorem amp3P_clean_joint {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X)) (U : unitaryGroup (Fin (2 ^ n)) ℂ) {p : ℕ}
    (hB : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G ops) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8) :
    ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3OpsP dW eR ops)) -
        cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
      Channels.DiamondNormLE
        (Channels.conjMap (cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl))
            (amp3OpsP dW eR ops))) -
          Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        ((1 / 2 : ℝ) ^ p) := by
  have hcl0 := amp3P_clean dW eR G ops U.2 hB
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3OpsP dW eR ops)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    have := mul_le_mul_of_nonneg_right hs2 hp0
    linarith
  have h := cleanV_joint (dWA dW) (cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3OpsP dW eR ops))) U hcl
  rw [show 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p by ring] at h
  exact ⟨hcl, h⟩

/-! #### The package's statements are the instances with the order `Fintype.equivFin` -/

theorem gates_amp3Ops_of_P {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    EOps.gates (amp3Ops dW ops) ≤ 3 * EOps.gates ops + 608 * Fintype.card X + 1762 :=
  gates_amp3OpsP dW (Fintype.equivFin (RIn dW)) ops

theorem mem_amp3Ops_of_P {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    ∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
      ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb) :=
  mem_amp3OpsP dW (Fintype.equivFin (RIn dW)) ops

theorem amp3Ops_mul_e0_of_P {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X)) :
    EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW ops) * basisEmb (e0 dW) =
      basisEmb (e0 dW) * oaaRound (Matrix.kronecker (EOps.eval G ops) had2)
        (withAncillas (cleanX dW)) (withAncillas (cleanX dW)) :=
  amp3OpsP_mul_e0 dW (Fintype.equivFin (RIn dW)) G ops

theorem amp3_clean_of_P {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X))
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) {α : ℝ}
    (hα : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G ops) - U‖ ≤ α) :
    ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW ops)) -
        cleanJ (dWA dW) * U‖ ≤ 2 * Real.sqrt 2 * α :=
  amp3P_clean dW (Fintype.equivFin (RIn dW)) G ops hU hα

theorem amp3_clean_joint_of_P {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X)) (U : unitaryGroup (Fin (2 ^ n)) ℂ) {p : ℕ}
    (hB : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G ops) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8) :
    ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW ops)) -
        cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
      Channels.DiamondNormLE
        (Channels.conjMap (cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl))
            (amp3Ops dW ops))) -
          Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        ((1 / 2 : ℝ) ^ p) :=
  amp3P_clean_joint dW (Fintype.equivFin (RIn dW)) G ops U hB

end AmpU3


end GenA2

end RS

end Refined

end LinearQuerySynthesis
