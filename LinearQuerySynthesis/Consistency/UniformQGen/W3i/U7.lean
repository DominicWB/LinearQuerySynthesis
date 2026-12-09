import LinearQuerySynthesis.Consistency.UniformQGen.W3i.LPTop
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.UQG
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.EmitA

set_option autoImplicit false

/-! Supporting definitions and lemmas (`kc_mono`, `cmD1`, `cmD1_arith`, `cmD1_emit`, `cmD1_poly'`, `cmD1_poly`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Exec Gen Elem.GenQ IBC.LP

/-!  ### The cost interface of the machine -/

theorem kc_mono : Monotone Kc := fun a b h => by
  have := cB_mono h
  unfold Kc
  omega

/--  **the machine as a cost interface.** -/
def cmD1 : CostIface where
  arith := Kc
  emit b := 3 * Kc b + b
  arith_mono := kc_mono
  emit_mono := fun a b h => by
    have := kc_mono h
    show 3 * Kc a + a ≤ 3 * Kc b + b
    omega
  cB_le b := by unfold Kc; omega

theorem cmD1_arith (b : ℕ) : cmD1.arith b = cB b + 16 * b + 16 := rfl

theorem cmD1_emit (b : ℕ) : cmD1.emit b = 3 * (cB b + 16 * b + 16) + b := rfl

/-- **Explicit polynomial charges**: `arith b + emit b ≤ 129 (b + 1)^2`. -/
theorem cmD1_poly' (b : ℕ) : cmD1.arith b + cmD1.emit b ≤ 129 * (b + 1) ^ 2 := by
  show Kc b + (3 * Kc b + b) ≤ 129 * (b + 1) ^ 2
  unfold Kc cB
  nlinarith

theorem cmD1_poly : cmD1.Poly := ⟨129, 2, cmD1_poly'⟩

/-- **One operation of the machine costs at most `cmD1.arith`** (operands, result and registers below
`2^b`). -/
theorem cmD1_op {b : ℕ} {s : IBC.St} {o : IBC.Op} {d : IBC.Dst} {x y : IBC.Arg}
    (h : (IBC.Ins.op o d x y).Small b s) : ((IBC.Ins.op o d x y).run s).cost ≤ cmD1.arith b :=
  op_cost_le h

theorem cmD1_mov {b : ℕ} {s : IBC.St} {d : IBC.Dst} {x : IBC.Arg} (h : (IBC.Ins.mov d x).Small b s) :
    ((IBC.Ins.mov d x).run s).cost ≤ cmD1.arith b :=
  mov_cost_le h

/-- **One unit of work of a list program costs at most `cmD1.arith`** on the machine. -/
theorem cmD1_lp (Z : ℕ) (P : LProg) {env : List ℤ} {m : Mem} {s : IBC.St} (hWS : P.WS env.length)
    (hL : P.Lit Z) (hR : 3 + env.length + P.depth < 2 ^ Z) (hE : EnvB Z env) (hM : MemB Z m)
    (hI : Inv env m s) (hF : P.Fits Z env m) :
    ((comp env.length P).run s).cost ≤ P.work env m * cmD1.arith Z :=
  (comp_spec Z P env.length env m s rfl hWS hL hR hE hM hI hF).2.2.2

/-- **The writer**: writing `r` entries of width `w` costs at most `r · cmD1.emit b` (`Z, w ≤ b`). -/
theorem cmD1_writer {Z w b : ℕ} (code : List ℕ) (hZ : Z ≤ b) (hwb : w ≤ b) (hw : w < 2 ^ Z)
    (hc : ∀ x ∈ code, x < 2 ^ Z) (hl : code.length < 2 ^ Z) (h8 : 8 < 2 ^ Z) (s : IBC.St)
    (h5 : s.reg 5 = w) (h2 : s.reg 2 = ((0 : ℕ) : ℤ))
    (harr : ∀ j < code.length, s.arr 0 j = (code.getD j 0 : ℤ)) :
    (IBC.iter wBody.run (cN code.length 1) code.length s).val.out = s.out ++ IBC.serN w code ∧
      (IBC.iter wBody.run (cN code.length 1) code.length s).cost ≤ code.length * cmD1.emit b := by
  obtain ⟨h1, h2'⟩ := wloop code hw hc hl h8 code.length 0 s (by omega) h5 h2 harr
  refine ⟨by simpa using h1, h2'.trans (Nat.mul_le_mul_left _ ?_)⟩
  have := kc_mono hZ
  show 3 * Kc Z + w ≤ 3 * Kc b + b
  omega

/-! ### The charge of `emitA` -/

/--
 **`emitA`'s charge covers the machine** (covering the per-entry charges `c0Pref`, `c0Grid`): if a
list program computes the entries `c` with work at most `c₀` per entry, then running it on the machine
and writing the entries at width `w ≤ b` (`cmD1_writer`) costs at most `(emitA cmD1 b c₀ c).cost`.
-/
theorem emitA_machine {α : Type} (P : LProg) {Z b c₀ w : ℕ} {env : List ℤ} {m : Mem} {s : IBC.St}
    (c : List α) (hZ : Z ≤ b) (hw : w ≤ b) (hWS : P.WS env.length) (hL : P.Lit Z)
    (hR : 3 + env.length + P.depth < 2 ^ Z) (hE : EnvB Z env) (hM : MemB Z m) (hI : Inv env m s)
    (hF : P.Fits Z env m) (hwork : P.work env m ≤ c.length * c₀) :
    ((comp env.length P).run s).cost + c.length * (3 * Kc Z + w) ≤ (emitA cmD1 b c₀ c).cost := by
  have h1 := cmD1_lp Z P hWS hL hR hE hM hI hF
  have hk := kc_mono hZ
  have h2 : P.work env m * cmD1.arith Z ≤ c.length * c₀ * cmD1.arith b :=
    Nat.mul_le_mul hwork hk
  have h3 : c.length * (3 * Kc Z + w) ≤ c.length * cmD1.emit b :=
    Nat.mul_le_mul_left _ (by show 3 * Kc Z + w ≤ 3 * Kc b + b; omega)
  rw [emitA_cost]
  have e : c.length * (cmD1.emit b + c₀ * cmD1.arith b) =
      c.length * cmD1.emit b + c.length * c₀ * cmD1.arith b := by ring
  omega

/-! ### Twins and the generating program -/

/-- **A list-program twin** of a code function: one list program, from the variables `n`, `p`, writes
`code n p`, with values of at most `c (n + p + 1)` bits and work at most `c (n + p + 1)^k`. -/
def LPTwin (code : ℕ → ℕ → List ℕ) : Prop :=
  ∃ (T : LProg) (c k : ℕ), T.WS 2 ∧
    (∀ n p : ℕ, (T.run [(n : ℤ), (p : ℤ)] ⟨[], []⟩).buf = (code n p).map (fun x : ℕ => (x : ℤ))) ∧
    (∀ n p : ℕ, T.Fits (c * (n + p + 1)) [(n : ℤ), (p : ℤ)] ⟨[], []⟩) ∧
    (∀ n p : ℕ, T.work [(n : ℤ), (p : ℤ)] ⟨[], []⟩ ≤ c * (n + p + 1) ^ k)

/--  **A twin runs on the machine in polynomial time.** -/
theorem machine_of_twin {code : ℕ → ℕ → List ℕ} (h : LPTwin code) :
    ∃ (P : IBC.Prog) (C k : ℕ), ∀ n p : ℕ,
      IBC.Writes P (IBC.Input.ofLists [(n : ℤ), (p : ℤ)] []) (IBC.serN (wQ n p) (code n p))
        (C * (n + p + 1) ^ k) := by
  obtain ⟨T, c, k, hWS, hrun, hfit, hwork⟩ := h
  exact ⟨prog T, (4 * c + 9) * Cw c (T.depth + T.lmax), k + 2, writes_of_lp T code c k hWS hrun hfit hwork⟩

/-- **Conditional machine-generation theorem (`genA2_machine_of_twin`)**: derives polynomial-time
`IBC.Writes` for any `gen` whose output code at `cmD1` has a list-program twin (instantiated to the
closed endpoint `genA2_machine_final` in `UniformQGen/D3/D3Final.lean`). -/
theorem genA2_machine_of_twin (gen : CostIface → ℕ → ℕ → Cnt QOut)
    (h : LPTwin (fun n p => (gen cmD1 n p).val.code)) :
    ∃ (P : IBC.Prog) (C k : ℕ), ∀ n p : ℕ,
      IBC.Writes P (IBC.Input.ofLists [(n : ℤ), (p : ℤ)] []) (IBC.serN (wQ n p) (gen cmD1 n p).val.code)
        (C * (n + p + 1) ^ k) :=
  machine_of_twin h

/-- **The interface `UniformQGen` from a twin.** -/
theorem uniformQGen_of_twin {Good : ℕ → ℕ → QOut → Prop} (o : ℕ → ℕ → QOut) (hG : ∀ n p, Good n p (o n p))
    (hlt : ∀ n p, ∀ x ∈ (o n p).code, x < 2 ^ wQ n p) (h : LPTwin (fun n p => (o n p).code)) :
    UniformQGen Good := by
  obtain ⟨P, C, k, hP⟩ := machine_of_twin h
  exact ⟨P, C, k, fun n p => ⟨o n p, hG n p, hlt n p, hP n p⟩⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis

