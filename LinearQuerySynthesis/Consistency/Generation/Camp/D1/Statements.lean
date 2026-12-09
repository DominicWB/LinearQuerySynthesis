import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.KillAddW
import LinearQuerySynthesis.Consistency.BitEvaluationCost
import LinearQuerySynthesis.Consistency.WireEvaluation

set_option autoImplicit false

/-!
* l.861 (Theorem A.1): "The time to compile $f$, its Boolean circuit size and the cost of evaluating one
 bit are each bounded by $N^4\poly(n+p)$ bit operations or gates, as appropriate."
* l.1947 (the model): "Charging indexing, reads and writes by the lengths of the indices and values, as
 well as the time to write the gate identifiers (we call this the indexed bit-cost model), adds only a
 polynomial in $n+p$ to the cost per scalar operation."
* l.880 (Theorem A.2): "In the indexed bit-cost model, evaluating its explicit gate list at one input
 takes $\mathcal{O}(Sv)$ bit operations and generating the list takes $\mathcal{O}(Sv^2)$, where
 $v=\Theta\bigl(\log(N\log(1/\eps))\bigr)$."
* l.55 (abstract, Table 1): "our deterministic classical compiler constructs a Boolean circuit for the
 oracle and writes its gate list in $\mathcal{O}(N^3 n^4)$ bit operations at fixed accuracy."
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC RandomSubcubic

/-! ## The interface: encodings of inputs and outputs -/

/-- **The tape format of a Boolean gate list** at field width `v`: per gate a three-bit tag and two
`v`-bit fields, least significant bit first (`ProductSerial.emit`, the format read by the indexed evaluator
`BitEval.evalBits`). -/
def serial (v : ℕ) (gs : List Gt) : List Bool := (ProductSerial.emit v gs).val

/-- **The tape format of a list of numbers** at width `w`: the `w` low bits of each, least significant
first. -/
def serN (w : ℕ) (xs : List ℕ) : List Bool := xs.flatMap (bitsN w)

/-- **An input from lists**: register `j` holds `regs[j]`, cell `i` of array `A` holds `arrs[A][i]`, all
else is `0`. -/
def Input.ofLists (regs : List ℤ) (arrs : List (List ℤ)) : Input where
  reg := fun j => regs.getD j 0
  arr := fun A i => (arrs.getD A []).getD i 0

/-- The numerators of a dyadic matrix, row by row; in each entry the real numerator before the imaginary
one (cell `2 (i N + j)` and `2 (i N + j) + 1`). -/
def matCells {n E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) : List ℤ :=
  (List.finRange (2 ^ n)).flatMap fun i => (List.finRange (2 ^ n)).flatMap fun j => [(Uin i j).re, (Uin i j).im]

/-- **The input of the deterministic compilers**: `n` and `p` in registers `0` and `1`; the signed
integer numerators of the supplied dyadic matrix in array `0` (`matCells Uin`, real then imaginary part
per entry). Every numerator occupies one `ℤ` cell, charged by its bit-length when read. -/
def inU (n p : ℕ) {E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) : Input :=
  Input.ofLists [(n : ℤ), (p : ℤ)] [matCells Uin]

/-! ## The interface: transfer of the package's counted costs -/

/-- **Simulation with additive traffic.** From every state satisfying `pre`, the program `P` reaches a
state related by `post` to the value of the counted computation `c`, at a cost of at most the package's
counted cost of `c` plus the traffic `X s` (the reads, writes, indices, tape bits, loop counters and data
movement that `Exec.Cnt` leaves free). A machine twin of a counted program is proved in this form, so that
the package's cost bounds transfer unchanged and only the traffic is bounded anew. -/
def Sim {α : Type} (pre : St → Prop) (P : Prog) (c : Cnt α) (post : α → St → St → Prop) (X : St → ℕ) :
    Prop :=
  ∀ s, pre s → post c.val s (P.run s).val ∧ (P.run s).cost ≤ c.cost + X s

theorem Sim.mono {α : Type} {pre : St → Prop} {P : Prog} {c : Cnt α} {post : α → St → St → Prop}
    {X Y : St → ℕ} (h : Sim pre P c post X) (hXY : ∀ s, pre s → X s ≤ Y s) : Sim pre P c post Y :=
  fun s hs => ⟨(h s hs).1, (h s hs).2.trans (by have := hXY s hs; omega)⟩

/-- **Sequencing simulates binding.** -/
theorem Sim.seq {α β : Type} {pre mid : St → Prop} {P Q : Prog} {c : Cnt α} {f : α → Cnt β}
    {post₁ : α → St → St → Prop} {post₂ post : β → St → St → Prop} {X Y : St → ℕ}
    (h₁ : Sim pre P c post₁ X) (hm : ∀ s s', pre s → post₁ c.val s s' → mid s')
    (h₂ : Sim mid Q (f c.val) post₂ Y)
    (hp : ∀ s s' s'', pre s → post₁ c.val s s' → post₂ (f c.val).val s' s'' → post (f c.val).val s s'') :
    Sim pre (.seq P Q) (c >>= f) post (fun s => X s + Y (P.run s).val) := by
  intro s hs
  obtain ⟨a1, a2⟩ := h₁ s hs
  obtain ⟨b1, b2⟩ := h₂ _ (hm s _ hs a1)
  refine ⟨?_, ?_⟩
  · rw [val_bind, run_seq_val]
    exact hp s _ _ hs a1 b1
  · rw [run_seq_cost, cost_bind]
    show _ ≤ _ + (X s + Y (P.run s).val)
    omega

/-- **One instruction is one counted operation**: an arithmetic operation on two registers costs the
package's charge `cI` of its operands plus the three accesses. -/
theorem sim_op (o : Op) (d x y : ℕ) (a b : ℤ) :
    Sim (fun s => s.reg x = a ∧ s.reg y = b) (.ins (.op o (.reg d) (.reg x) (.reg y)))
      (⟨o.app a b, cI a b⟩ : Cnt ℤ) (fun r s s' => s' = s.setReg d r)
      (fun _ => acc x a + acc y b + acc d (o.app a b)) := by
  rintro s ⟨hx, hy⟩
  refine ⟨?_, ?_⟩
  · simp only [Prog.run, Ins.run, Arg.val, Dst.put, hx, hy]
  · simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.cost, hx, hy]
    omega



/-! ## The manuscript's parameters of Theorem A.2 -/

/-- **The size bound `S` of Theorem A.2** (Eq. (refined-table-size)) with `log(1/ε) ≤ p` and
`log(N/ε) ≤ n + p`: `N² (N + p) (n + p + 1)²`. -/
def SA2 (n p : ℕ) : ℕ := (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2

/-- **The identifier length `v` of Theorem A.2** (Eq. (refined-count-parameters)):
`v = 1 + n + ⌈log₂(b + 2)⌉`, `b = n + p + 1`. -/
def vA2 (n p : ℕ) : ℕ := 1 + n + Nat.clog 2 (n + p + 3)

/-! ## Targets -/

/--
**The circuit of Theorems A.1 and A.2**: the input wires and the gate list of the queried wire circuit
`WireM.oracleCircW` at the precision `RS.rCh n p` of the channel theorems.
-/
abbrev Aw (n p : ℕ) : ℕ := Refined.Bin.OW.width n p (Refined.RS.rCh n p)

/-- The gate list of `WireM.oracleCircW n p (RS.rCh n p) U_in`. -/
noncomputable abbrev Gw (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : List Gt :=
  (Refined.WireM.oracleCircW n p (Refined.RS.rCh n p) Uin).gates

/-- **Compile time `N⁴ poly(n + p)`** (Theorem A.1, l.861), for a family `G` of gate lists with `A n p` input
wires: one fixed program writes the serialised list at the evaluator's field width within `C N⁴ T^k`,
`T = 2000 (n + p + 1)`. -/
def GenTimeA1 (A : ℕ → ℕ → ℕ)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → List Gt) : Prop :=
  ∃ P : Prog, ∃ C k : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    Refined.AddrP.Adm n p Uin →
    Writes P (inU n p Uin) (serial (EvaluateBit.width (A n p) (G n p Uin).length) (G n p Uin))
      (C * ((2 ^ n) ^ 4 * Prm.Tb n p ^ k))


/-- **Generation time at fixed accuracy** (Table 1, abstract l.55: `O(N³ n⁴)`), for a family `G` of gate
lists with `A n p` input wires: one fixed program writes the serialised list at the evaluator's field width
within `C_p N³ (n + 1)⁴`. -/
def GenTimeA2Fixed (A : ℕ → ℕ → ℕ)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → List Gt) : Prop :=
  ∃ P : Prog, ∀ p : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    Refined.AddrP.Adm n p Uin →
    Writes P (inU n p Uin) (serial (EvaluateBit.width (A n p) (G n p Uin).length) (G n p Uin))
      (C * ((2 ^ n) ^ 3 * (n + 1) ^ 4))

/-- **Generation time at every accuracy** (Theorem A.2, l.880: `O(S v²)`), for a family `G` of gate lists
with `A n p` input wires. -/
def GenTimeA2At
    (eligible : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop) (A : ℕ → ℕ → ℕ)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → List Gt) : Prop :=
  ∃ P : Prog, ∃ C : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    1 ≤ n → eligible n p Uin →
    Writes P (inU n p Uin) (serial (EvaluateBit.width (A n p) (G n p Uin).length) (G n p Uin))
      (C * (SA2 n p * vA2 n p ^ 2))

/-- Uniform indexed generation under the original one-ulp entry promise. -/
abbrev GenTimeA2 := GenTimeA2At Refined.AddrP.Adm

/-- Uniform indexed generation under the operator-norm promise. -/
abbrev GenTimeA2W := GenTimeA2At Refined.AddrP.AdmW

theorem GenTimeA2W.toEntry {A G} (h : GenTimeA2W A G) : GenTimeA2 A G := by
  obtain ⟨P,C,run⟩ := h
  exact ⟨P,C,fun n p Uin hn hA => run n p Uin hn hA.admW⟩



/-- The list written in `compileA1_time` and `genA2_time_fixed` is the list `BitEval.wireEval` evaluates. -/
theorem genW_list (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    serial (EvaluateBit.width (Aw n p) (Gw n p Uin).length) (Gw n p Uin) =
    (ProductSerial.emit (Refined.BitEval.wireWidth n p (Refined.RS.rCh n p) Uin)
      (Refined.WireM.oracleCircW n p (Refined.RS.rCh n p) Uin).gates).val := by
  simp only [serial, Refined.BitEval.wireWidth]

/-- **Every executed instruction is charged**: every executed instruction, test and
loop iteration costs at least one unit, every bit written to the tape is charged, and a program that writes
`bits` takes at least `bits.length`. -/
theorem nothing_is_free (P : Prog) (s : St) :
    P.steps s ≤ (P.run s).cost ∧
      ∃ w : List Bool, (P.run s).val.out = s.out ++ w ∧ w.length ≤ (P.run s).cost :=
  ⟨Prog.steps_le_cost P s, Prog.out_le_cost P s⟩

end IBC

end LinearQuerySynthesis
