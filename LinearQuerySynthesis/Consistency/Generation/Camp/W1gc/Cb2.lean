import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb1

set_option autoImplicit false

/-!
One pass over the levels `k < J n` writes the level atoms into seven arrays (`kL k`, `sL k`, `s n (k+2)`,
`kL (k+1)`, `eS (k+1)`, `iB k`, and `ocR k = oc k - oc 0`), from the dimension table (`dims_spec`): the
dimensions are read at `J - k - 1`, `J - k - 2`, `eS`, `nB`, `nE` are evaluated by `evP_spec` on the
atoms in registers `B + 20, …`, and `kL`, `iB`, `ocR` are accumulated.

* `ocR`, `oc_eq`: `oc n p r i = nC + 2 + ocR i`;
* Atom lemmas `atomsQ_of`, `atomsP_of` for pass 1 (`p1Body_spec` and `pass1_spec` are proved downstream
 in `W1gc/Cb3.lean` and `W1gc/Cb4.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- The offsets of the entries relative to `oc 0`. -/
def ocR (n p r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ocR n p r i + WireC.nE n p r i

theorem oc_eq (n p r : ℕ) : ∀ i, WireC.oc n p r i = WireC.iB n p r (Prm.J n) + 2 + ocR n p r i
  | 0 => rfl
  | i + 1 => by
    show WireC.oc n p r i + WireC.nE n p r i = _
    rw [oc_eq n p r i]; show _ = _ + (ocR n p r i + WireC.nE n p r i); omega

theorem ocR_le (n p r i : ℕ) : ocR n p r i ≤ WireC.oc n p r i := by rw [oc_eq]; omega

/-- A scratch window for every evaluation of the column stage. -/
def ScC : ℕ := 4 * (AE.opsL cbE + AE.opsL czE + AE.opsL cpE + AE.opsL cnE + AE.opsL cgE + AE.opsL c0E) + 8

theorem scr_le_of_mem {es : List AE} {e : AE} (h : e ∈ es) : scr e ≤ 4 * AE.opsL es + 8 := by
  have := _root_.LinearQuerySynthesis.IBC.W12m.ops_le_opsL h; unfold scr; omega

theorem lt_Z (n p x c : ℕ) (hx : x ≤ 2 ^ (c * (n + p + 1))) (hc : c ≤ 1048576) : x < 2 ^ ZT n p :=
  lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by norm_num) (by unfold ZT; simp only [pow_one]; nlinarith))

theorem asQ_eq (n p k : ℕ) : asQ n p k = [n, p, RS.rCh n p, Prm.J n, k, AddrC.kL n k, AddrC.sL n k,
    Prm.s n (k + 1 + 1), AddrC.kL n (k + 1)] := rfl

theorem asP_eq (n p k : ℕ) : asP n p k = [n, p, RS.rCh n p, Prm.J n, k, AddrC.kL n k, AddrC.sL n k,
    Prm.s n (k + 1 + 1), AddrC.kL n (k + 1), Bin.PrmB.eS n p (k + 1)] := rfl

theorem cp0_eval (n p k : ℕ) : (ge cpE 0).eval (asQ n p k) = Bin.PrmB.eS n p (k + 1) := by
  rw [ge_eval _ _ (by decide), asQ_eq, cpE_val]; rfl

theorem cn0_eval (n p k : ℕ) : (ge cnE 0).eval (asP n p k) = WireC.nB n p k := by
  rw [ge_eval _ _ (by decide), asP_eq, cnE_val]; rfl

theorem cn1_eval (n p k : ℕ) : (ge cnE 1).eval (asP n p k) = WireC.nE n p (RS.rCh n p) k := by
  rw [ge_eval _ _ (by decide), asP_eq, cnE_val]; rfl

/-! ### One level -/

/-- **One level of pass 1** (registers: `jr = B+12`, `IB = B+15`, `KL = B+16`, `OC = B+17`, `U = B+18`,
`V = B+19`, `NB = B+34`, `NE = B+35`; atoms `B+20 … B+29`, width `B+33`; arrays `Ad = a`, `a+1 … a+7`). -/
def p1Body (B a : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg (B + 24)) (.reg (B + 12))),
  .ins (.mov (.reg (B + 25)) (.reg (B + 16))),
  .ins (.op .monus (.reg (B + 18)) (.reg (B + 23)) (.reg (B + 12))),
  .ins (.op .monus (.reg (B + 18)) (.reg (B + 18)) (.imm 1)),
  .ins (.mov (.reg (B + 19)) (.idx a (B + 18))),
  .ins (.op .div (.reg (B + 26)) (.reg (B + 19)) (.imm 128)),
  .ins (.op .monus (.reg (B + 18)) (.reg (B + 18)) (.imm 1)),
  .ins (.mov (.reg (B + 19)) (.idx a (B + 18))),
  .ins (.op .div (.reg (B + 27)) (.reg (B + 19)) (.imm 128)),
  .ins (.op .add (.reg (B + 28)) (.reg (B + 25)) (.reg (B + 26))),
  evP (B + 20) 9 (B + 33) (B + 128) (B + 29) (ge cpE 0),
  evP (B + 20) 10 (B + 33) (B + 128) (B + 34) (ge cnE 0),
  evP (B + 20) 10 (B + 33) (B + 128) (B + 35) (ge cnE 1),
  .ins (.mov (.idx (a + 1) (B + 12)) (.reg (B + 25))),
  .ins (.mov (.idx (a + 2) (B + 12)) (.reg (B + 26))),
  .ins (.mov (.idx (a + 3) (B + 12)) (.reg (B + 27))),
  .ins (.mov (.idx (a + 4) (B + 12)) (.reg (B + 28))),
  .ins (.mov (.idx (a + 5) (B + 12)) (.reg (B + 29))),
  .ins (.mov (.idx (a + 6) (B + 12)) (.reg (B + 15))),
  .ins (.mov (.idx (a + 7) (B + 12)) (.reg (B + 17))),
  .ins (.mov (.reg (B + 16)) (.reg (B + 28))),
  .ins (.op .add (.reg (B + 15)) (.reg (B + 15)) (.reg (B + 34))),
  .ins (.op .add (.reg (B + 17)) (.reg (B + 17)) (.reg (B + 35))),
  .ins (.op .add (.reg (B + 12)) (.reg (B + 12)) (.imm 1))]

/-- The level-`i` contents of the seven arrays. -/
def lvA (n p i : ℕ) : ℕ → ℤ
  | 1 => AddrC.kL n i
  | 2 => AddrC.sL n i
  | 3 => Prm.s n (i + 1 + 1)
  | 4 => AddrC.kL n (i + 1)
  | 5 => Bin.PrmB.eS n p (i + 1)
  | 6 => WireC.iB n p (RS.rCh n p) i
  | _ => ocR n p (RS.rCh n p) i

/-- The time of one level. -/
def cp1 (n p Y Yw : ℕ) : ℕ :=
  3 * (2 * (Yw + ZT n p + 1)) + 9 * (3 * (Yw + ZT n p + 1) + cB (ZT n p)) + 2 * (5 * (Yw + ZT n p + 1)) +
    3 * (8 * (AE.opsL cpE + AE.opsL cnE + 1) * AE.opC (ZT n p) * cB Y) + 7 * (5 * (Yw + ZT n p + 1))

theorem monus_nat (x y : ℕ) : max ((x : ℤ) - (y : ℤ)) 0 = ((x - y : ℕ) : ℤ)  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1x.max_sub_zero, *]

theorem monus_one (x : ℕ) : max ((x : ℤ) - 1) 0 = ((x - 1 : ℕ) : ℤ) := by
  have := monus_nat x 1; simpa using this

theorem atomsQ_of (u : St) (c zr Z n p k : ℕ) (h0 : u.reg c = n) (h1 : u.reg (c + 1) = p)
    (h2 : u.reg (c + 2) = RS.rCh n p) (h3 : u.reg (c + 3) = Prm.J n) (h4 : u.reg (c + 4) = k)
    (h5 : u.reg (c + 5) = AddrC.kL n k) (h6 : u.reg (c + 6) = AddrC.sL n k)
    (h7 : u.reg (c + 7) = Prm.s n (k + 1 + 1)) (h8 : u.reg (c + 8) = AddrC.kL n (k + 1))
    (hz : u.reg zr = Z) : AtomsAt u c (asQ n p k) zr Z := by
  refine ⟨fun i hi => ?_, hz⟩
  rw [asQ_eq] at hi ⊢
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5
  · simpa using h6
  · simpa using h7
  · simpa using h8
  · simp at hi; omega

theorem atomsP_of (u : St) (c zr Z n p k : ℕ) (hq : AtomsAt u c (asQ n p k) zr Z)
    (h9 : u.reg (c + 9) = Bin.PrmB.eS n p (k + 1)) : AtomsAt u c (asP n p k) zr Z := by
  refine ⟨fun i hi => ?_, hq.2⟩
  by_cases h : i < 9
  · have := hq.1 i (by rw [asQ_eq]; simpa using h)
    rw [this, asQ_eq, asP_eq]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
  · have : i = 9 := by rw [asP_eq] at hi; simp at hi; omega
    subst this; simpa [asP_eq] using h9

end W1gc

end IBC

end LinearQuerySynthesis
