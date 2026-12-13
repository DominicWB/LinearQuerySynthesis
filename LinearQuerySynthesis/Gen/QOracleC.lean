/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.CompileAll
import LinearQuerySynthesis.Elem.MainEG

/-!
# Counted generation of the queried Boolean function: the address adapter and the oracle circuit

The elementary circuit of the equal-register construction queries the function `qOracle`: the **address adapter** (the
Boolean circuit `convGs` of the linear form `∑ c_w x_w` of the register wires, whose binary digits
are the oracle's address bits) followed by the compiled oracle circuit `Prm.bitCirc U_in`. This
file composes the two on the classical side, as one Boolean circuit, and generates it with the
counted compiler `Gen.compileC`:

* `Gt.shift`, **`run_shift`**: relabelling every wire of a circuit by `+ b` relabels its run
  (for every wire, with no well-formedness assumption).
* `run_flat`: gates that read only inputs are evaluated on the inputs.
* `qcomp`: the composed circuit on the mask bits and the register words: the adapter (shifted past
  the mask), a zero wire, the input words of the oracle circuit (copies of the mask and adapter
  bits, `0` on the padding wires), the oracle circuit (shifted past them). **`run_qcomp`**: its
  output wire computes the oracle circuit on the words of the mask and the adapter's address bits.
* **`qcomp_qOracle`**: with the adapter `convGs` and `Prm.bitCirc`, the composed circuit computes
  `qOracle` exactly, on every input.
* `adapterC`: the counted adapter generator from the list of its coefficients (`adapterC_val`:
  it returns `convGs` and its output words). `qcompC`: the counted composition.
  **`qOracleC`**: the counted generator of the composed circuit from `n`, `p`, `U_in` and the
  adapter's coefficients; `qOracleC_val`, and the cost conjunct of **`qOracleC_spec_of_bounds`**
  and **`qOracleC_spec`**: under the input and adapter bounds, its cost is the cost of
  `compileC` plus the cost of the adapter plus `O((|adC| + |bitCirc| + X W) · cB Z)` for numbers
  below `2^Z`.
-/

namespace LinearQuerySynthesis

namespace SLC

/-! ### Relabelled circuits -/

/-- **Relabel the wires of a gate** by `+ b`. -/
def Gt.shift (b : ℕ) : Gt → Gt
  | .const c => .const c
  | .not i => .not (b + i)
  | .and i j => .and (b + i) (b + j)
  | .xor i j => .xor (b + i) (b + j)

theorem Gt.val_shift (b : ℕ) (w : ℕ → ZMod 2) : ∀ g : Gt,
    (g.shift b).val w = g.val (fun i => w (b + i))
  | .const _ => rfl
  | .not _ => rfl
  | .and _ _ => rfl
  | .xor _ _ => rfl

/-- **The run of a relabelled circuit is the relabelled run**, on every wire. -/
theorem run_shift (b : ℕ) : ∀ (gs : List Gt) (k : ℕ) (w w' : ℕ → ZMod 2),
    (fun i => w' (b + i)) = w →
      (fun i => run w' (b + k) (gs.map (Gt.shift b)) (b + i)) = run w k gs
  | [], _, _, _, h => h
  | g :: gs, k, w, w', h => by
    simp only [List.map_cons, run_cons]
    have hv : (g.shift b).val w' = g.val w := by rw [Gt.val_shift, h]
    rw [hv, show b + k + 1 = b + (k + 1) by omega]
    refine run_shift b gs (k + 1) _ _ ?_
    funext i
    simp only [Function.update_apply]
    by_cases hi : i = k
    · subst hi; simp
    · rw [ite_eq_right (by omega), ite_eq_right hi]; exact congrFun h i

theorem Gt.reads_mono' {g : Gt} {N N' : ℕ} (h : g.Reads N) (hN : N ≤ N') : g.Reads N' := by
  cases g with
  | const _ => trivial
  | not i => exact lt_of_lt_of_le h hN
  | and i j => exact ⟨lt_of_lt_of_le h.1 hN, lt_of_lt_of_le h.2 hN⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hN, lt_of_lt_of_le h.2 hN⟩

/-- **Gates reading only inputs** are evaluated on the inputs. -/
theorem run_flat (w : ℕ → ZMod 2) (k : ℕ) (gs : List Gt) (h : ∀ g ∈ gs, g.Reads k) :
    ∀ j (hj : j < gs.length), run w k gs (k + j) = (gs[j]).val w := by
  have hwf : WF k gs := fun j hj => Gt.reads_mono' (h _ (List.getElem_mem hj)) (by omega)
  intro j hj
  rw [run_spec w k gs hwf j hj]
  exact Gt.val_congr (h _ (List.getElem_mem hj)) (fun i hi => run_lt w k gs hi)

/-- **Wires past the gates are unchanged.** -/
theorem run_ge (w : ℕ → ZMod 2) : ∀ (k : ℕ) (gs : List Gt) (i : ℕ), k + gs.length ≤ i →
    run w k gs i = w i := by
  intro k gs
  induction gs generalizing w k with
  | nil => intro i _; rfl
  | cons g gs ih =>
    intro i hi
    simp only [List.length_cons] at hi
    rw [run_cons, ih _ _ i (by omega), Function.update_of_ne (by omega)]

/-! ### The composed circuit -/

section Comp

variable (Kq nIn Wd : ℕ) (adC : List Gt) (adO : List ℕ) (X W : ℕ) (bc : List Gt)

/-- The zero wire of the composed circuit. -/
def qZ : ℕ := Kq + nIn * Wd + adC.length

/-- The first input wire of the oracle circuit in the composed circuit. -/
def qBase : ℕ := qZ Kq nIn Wd adC + 1

/-- **The copy gate** of wire `t` of input word `u` of the oracle circuit: the mask bit `u`
(`u < K`) or the adapter's bit `u - K` on wire `0`, the constant `0` on the padding wires. -/
def qCp (u t : ℕ) : Gt :=
  if t = 0 then
    (if u < Kq then Gt.xor u (qZ Kq nIn Wd adC)
      else Gt.xor (Kq + adO.getD (u - Kq) 0) (qZ Kq nIn Wd adC))
  else Gt.const 0

/-- The copy gates of all input words of the oracle circuit. -/
def qCps : List Gt := List.ofFn fun j : Fin (X * W) => qCp Kq nIn Wd adC adO (j / W) (j % W)

/-- **The composed circuit** on the `K` mask bits and the `n_In` register words of `W_d` bits: the
adapter, the zero wire, the input words of the oracle circuit, the oracle circuit. -/
def qcomp : List Gt :=
  adC.map (Gt.shift Kq) ++ (Gt.const 0 :: qCps Kq nIn Wd adC adO X W) ++
    bc.map (Gt.shift (qBase Kq nIn Wd adC))

/-- The input of the composed circuit: the mask bits, then the register words. -/
def qIn (mask xin : ℕ → ZMod 2) (i : ℕ) : ZMod 2 :=
  if i < Kq then mask i else if i < Kq + nIn * Wd then xin (i - Kq) else 0

theorem length_qCps : (qCps Kq nIn Wd adC adO X W).length = X * W := List.length_ofFn

theorem length_qcomp :
    (qcomp Kq nIn Wd adC adO X W bc).length = adC.length + 1 + X * W + bc.length := by
  simp only [qcomp, List.length_append, List.length_map, List.length_cons, length_qCps]
  ring

/-- **The composed circuit is correct.** For register words `xin` vanishing past `n_In W_d`,
adapter outputs among the adapter's wires, and any input `v` of the oracle circuit carrying, on wire
`0` of word `u`, the mask bit `u` (`u < K`) or the adapter's bit `u - K`, `0` on the other wires and
past `X W`: the composed circuit's wire `qBase + b_o` is the oracle circuit's wire `b_o` on `v`. -/
theorem run_qcomp (mask xin : ℕ → ZMod 2) (hx : ∀ i, nIn * Wd ≤ i → xin i = 0)
    (hO : ∀ j, Kq + j < X → adO.getD j 0 < nIn * Wd + adC.length) (hW : 0 < W)
    (v : ℕ → ZMod 2)
    (hv : ∀ u t, u < X → t < W → v (u * W + t) = if t = 0 then
      (if u < Kq then mask u else run xin (nIn * Wd) adC (adO.getD (u - Kq) 0)) else 0)
    (hv0 : ∀ i, X * W ≤ i → v i = 0) (bo : ℕ) :
    run (qIn Kq nIn Wd mask xin) (Kq + nIn * Wd) (qcomp Kq nIn Wd adC adO X W bc)
      (qBase Kq nIn Wd adC + bo) = run v (X * W) bc bo := by
  set w0 := qIn Kq nIn Wd mask xin with hw0
  set z := qZ Kq nIn Wd adC with hz
  set B := qBase Kq nIn Wd adC with hB
  have hzB : B = z + 1 := rfl
  have hzdef : z = Kq + nIn * Wd + adC.length := rfl
  set cps := qCps Kq nIn Wd adC adO X W with hcps
  -- the stages
  set w1 := run w0 (Kq + nIn * Wd) (adC.map (Gt.shift Kq)) with hw1
  set w2 := Function.update w1 z 0 with hw2
  set w3 := run w2 B cps with hw3
  have hrun : run w0 (Kq + nIn * Wd) (qcomp Kq nIn Wd adC adO X W bc) =
      run w3 (B + X * W) (bc.map (Gt.shift B)) := by
    rw [qcomp, run_append, run_append, run_cons]
    simp only [List.length_map, List.length_append, List.length_cons, length_qCps]
    have e1 : Kq + nIn * Wd + adC.length = z := rfl
    have e2 : z + 1 = B := rfl
    have e3 : Kq + nIn * Wd + (adC.length + (X * W + 1)) = B + X * W := by rw [hzB, hzdef]; ring
    rw [e1, e3]
    rfl
  rw [hrun]
  -- the register words
  have hF1 : (fun i => w0 (Kq + i)) = xin := by
    funext i
    simp only [hw0, qIn]
    rw [ite_eq_right (by omega)]
    by_cases hi : i < nIn * Wd
    · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), hx i (by omega)]
  -- the adapter
  have hF2 := run_shift Kq adC (nIn * Wd) xin w0 hF1
  have hw1lt : ∀ i, i < Kq + nIn * Wd → w1 i = w0 i := fun i hi => run_lt _ _ _ hi
  have hw1ge : ∀ i, z ≤ i → w1 i = w0 i := fun i hi =>
    run_ge _ _ _ _ (by rw [List.length_map]; omega)
  have hw0ge : ∀ i, Kq + nIn * Wd ≤ i → w0 i = 0 := by
    intro i hi
    simp only [hw0, qIn]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  -- the copies
  have hreads : ∀ g ∈ cps, g.Reads B := by
    intro g hg
    simp only [hcps, qCps, List.mem_ofFn] at hg
    obtain ⟨j, rfl⟩ := hg
    simp only [qCp]
    split_ifs with h1 h2
    · exact ⟨by omega, by omega⟩
    · have hj : j / W < X := by
        have := j.2
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq this (Nat.mul_comm X W))
      have := hO (j / W - Kq) (by omega)
      exact ⟨by omega, by omega⟩
    · trivial
  have hcp : ∀ u t, u < X → t < W → w3 (B + (u * W + t)) = v (u * W + t) := by
    intro u t hu ht
    have hj : u * W + t < cps.length := by
      rw [hcps, length_qCps]
      have : (u + 1) * W ≤ X * W := Nat.mul_le_mul_right _ hu
      rw [Nat.add_mul, one_mul] at this; omega
    rw [hw3, run_flat w2 B cps hreads _ hj, hv u t hu ht]
    have e1 : (u * W + t) / W = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt ht, zero_add]
    have e2 : (u * W + t) % W = t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
    simp only [hcps, qCps, List.getElem_ofFn, e1, e2, qCp]
    have hz0 : w2 z = 0 := by rw [hw2]; exact Function.update_self _ _ _
    by_cases ht0 : t = 0
    · rw [ite_eq_left ht0, ite_eq_left ht0]
      by_cases hu0 : u < Kq
      · rw [ite_eq_left hu0, ite_eq_left hu0]
        show w2 u + w2 z = mask u
        rw [hz0, add_zero, hw2, Function.update_of_ne (by omega), hw1lt u (by omega)]
        simp only [hw0, qIn, ite_eq_left hu0]
      · rw [ite_eq_right hu0, ite_eq_right hu0]
        show w2 (Kq + adO.getD (u - Kq) 0) + w2 z = _
        have hlt := hO (u - Kq) (by omega)
        rw [hz0, add_zero, hw2, Function.update_of_ne (by omega)]
        exact congrFun hF2 (adO.getD (u - Kq) 0)
    · rw [ite_eq_right ht0, ite_eq_right ht0]
      rfl
  -- the input of the oracle circuit
  have hF3 : (fun i => w3 (B + i)) = v := by
    funext i
    by_cases hi : i < X * W
    · have hu : i / W < X := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hi (Nat.mul_comm X W))
      have ht : i % W < W := Nat.mod_lt _ hW
      have e : i / W * W + i % W = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i W
      have := hcp (i / W) (i % W) hu ht
      rw [e] at this
      exact this
    · show w3 (B + i) = v i
      rw [hv0 i (by omega), hw3, run_ge _ _ _ _ (by rw [length_qCps]; omega), hw2,
        Function.update_of_ne (by omega), hw1ge _ (by omega), hw0ge _ (by omega)]
  exact congrFun (run_shift B bc (X * W) v w3 hF3) bo

end Comp

end SLC

/-! ### The composed circuit computes the queried function -/

namespace Elem

open SLC

/-- The mask bits as wire values. -/
def qMask {K : ℕ} (m : Fin K → ZMod 2) (i : ℕ) : ZMod 2 := if h : i < K then m ⟨i, h⟩ else 0

theorem fin_append_val {α : Type*} {m k : ℕ} (a : Fin m → α) (b : Fin k → α) (u : ℕ)
    (hu : u < m + k) :
    Fin.append a b ⟨u, hu⟩ = if h : u < m then a ⟨u, h⟩ else b ⟨u - m, by omega⟩ := by
  split_ifs with h
  · have : (⟨u, hu⟩ : Fin (m + k)) = Fin.castAdd k ⟨u, h⟩ := rfl
    rw [this, Fin.append_left]
  · have : (⟨u, hu⟩ : Fin (m + k)) = Fin.natAdd m ⟨u - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, Fin.append_right]

theorem inBits_ge {W nIn : ℕ} (x : ℕ → ℤ) {i : ℕ} (hi : nIn * W ≤ i) : inBits W nIn x i = 0 := by
  unfold inBits; rw [ite_eq_right (by omega)]

/-- **The composed circuit computes the queried function exactly**: with the address adapter
`convGs` of the coefficients `cf` and the compiled oracle circuit `Prm.bitCirc U_in`, on the mask
bits and the register words of every query `q`, the output wire of `qcomp` is `qOracle q`. -/
theorem qcomp_qOracle (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    run (qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
        (Kq n p + nIn * Wd)
        (qcomp (Kq n p) nIn Wd (convGs Wd eIn cf 0) (convOut Wd eIn cf 0) (Prm.widthX n p)
          (Prm.wJ4 n p) (Prm.bitCirc n p Uin))
        (qBase (Kq n p) nIn Wd (convGs Wd eIn cf 0) + Prm.bitOut n p Uin) =
      qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q := by
  have hC0 : ((0 : ℕ) : ℤ) < 2 ^ (Wd - 1) := by exact_mod_cast Nat.two_pow_pos _
  obtain ⟨-, -, hbel, -⟩ := convGs_facts eIn cf 0 hWd hcf hC0
  have hlen2 : 2 ≤ (convGs Wd eIn cf 0).length := by
    simp [convGs, wcirc]
  have hW : 0 < Prm.wJ4 n p := by unfold Prm.wJ4; omega
  set xin := inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2)) with hxin
  set bits : Fin (awq n p) → ZMod 2 := fun j =>
    run xin (nIn * Wd) (convGs Wd eIn cf 0) ((convOut Wd eIn cf 0).getD j 0) with hbits
  set a : Fin (Prm.widthX n p) → ZMod 2 := Fin.append q.1 bits with ha
  have hO : ∀ j, Kq n p + j < Prm.widthX n p →
      (convOut Wd eIn cf 0).getD j 0 < nIn * Wd + (convGs Wd eIn cf 0).length := by
    intro j _
    by_cases hj : j < (convOut Wd eIn cf 0).length
    · rw [List.getD_eq_getElem _ _ hj]
      exact hbel _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  have h := run_qcomp (Kq n p) nIn Wd (convGs Wd eIn cf 0) (convOut Wd eIn cf 0) (Prm.widthX n p)
    (Prm.wJ4 n p) (Prm.bitCirc n p Uin) (qMask q.1) xin
    (fun i hi => inBits_ge _ hi) hO hW (Prm.bitIn n p a)
    (fun u t hu ht => by
      rw [Prm.bitIn, Prm.inBits_inOf_W n p _ a hu ht]
      by_cases ht0 : t = 0
      · rw [ite_eq_left ht0, ite_eq_left ht0]
        have hu' : u < Kq n p + awq n p := hu
        show Fin.append q.1 bits ⟨u, hu'⟩ = _
        rw [fin_append_val]
        by_cases hk : u < Kq n p
        · rw [dite_eq_left hk, ite_eq_left hk, qMask, dite_eq_left hk]
        · rw [dite_eq_right hk, ite_eq_right hk]
      · rw [ite_eq_right ht0, ite_eq_right ht0])
    (fun i hi => inBits_ge _ hi) (Prm.bitOut n p Uin)
  rw [h]
  rfl

end Elem

/-! ### Counted generation -/

namespace Gen

open Exec SLC SLC.WExp Elem

/-! #### The adapter -/

/-- The counted linear expression `∑_j cs_j · var (i + j) + C`. -/
def linExpC (C : ℤ) : List ℤ → ℕ → Cnt WExp
  | [], _ => pure (.cst C)
  | c :: cs, i => do
    let i1 ← addN i 1
    let r ← linExpC C cs i1
    pure (.add (.mul (.cst c) (.var i)) r)

theorem linExpC_val (C : ℤ) : ∀ (cs : List ℤ) (i : ℕ), (linExpC C cs i).val = linExp C cs i
  | [], _ => rfl
  | c :: cs, i => by
    simp only [linExpC, val_bind, addN_val, val_pure, linExpC_val C cs (i + 1)]
    rfl

theorem linExpC_cost_le {Z : ℕ} (C : ℤ) : ∀ (cs : List ℤ) (i : ℕ), i + cs.length < 2 ^ Z →
    (linExpC C cs i).cost ≤ cs.length * cB Z
  | [], _, _ => by simp [linExpC]
  | c :: cs, i, h => by
    simp only [List.length_cons] at h
    simp only [linExpC, cost_bind, addN_cost, addN_val, cost_pure, List.length_cons]
    have h1 := cN_le_cB (a := i) (b := 1) (Z := Z) (by omega) (by omega)
    have h2 := linExpC_cost_le (Z := Z) C cs (i + 1) (by omega)
    rw [Nat.succ_mul]; omega

theorem linExp_small {Z : ℕ} (C : ℤ) (hC : C.natAbs < 2 ^ Z) :
    ∀ (cs : List ℤ) (i : ℕ), (∀ c ∈ cs, c.natAbs < 2 ^ Z) → WSmall Z (linExp C cs i)
  | [], _, _ => hC
  | c :: cs, i, h => ⟨⟨h c (by simp), trivial⟩,
      linExp_small C hC cs (i + 1) (fun c' hc' => h c' (by simp [hc']))⟩

/-- **The counted address adapter** from the list of its coefficients: the linear expression, its
word program and its Boolean circuit, with the output word of the address. -/
def adapterC (Wd nIn : ℕ) (cs : List ℤ) : Cnt (List Gt × List ℕ) := do
  let e ← linExpC ((0 : ℕ) : ℤ) cs 0
  let r ← letsCompC [e] id nIn nIn
  let g ← wcircRC Wd nIn r.1
  pure (g.1, g.2 (r.2.1 nIn))

/-- **The counted adapter is the adapter.** -/
theorem adapterC_val (Wd : ℕ) {W : Type*} [Fintype W] [DecidableEq W] {nIn : ℕ} (eW : Fin nIn ≃ W)
    (c : W → ℕ) :
    (adapterC Wd nIn (List.ofFn fun i => (c (eW i) : ℤ))).val =
      (convGs Wd eW c 0, convOut Wd eW c 0) := by
  simp only [adapterC, val_bind, val_pure, linExpC_val]
  obtain ⟨h1, h2⟩ := letsCompC_val [linExp ((0 : ℕ) : ℤ) (List.ofFn fun i => (c (eW i) : ℤ)) 0]
    id nIn nIn
  rw [h1, h2, wcircRC_val]
  rfl

/-- **The cost of the counted adapter**: at most `100 (n_In + 1)(W_d + 1)² cB(Z)` bit operations
when the numbers of the adapter are below `2^Z`. -/
theorem adapterC_cost_le (Wd : ℕ) {W : Type*} [Fintype W] [DecidableEq W] {nIn : ℕ}
    (eW : Fin nIn ≃ W) (c : W → ℕ) (hWd : 2 ≤ Wd) (hcf : ∀ w, (c w : ℤ) < 2 ^ (Wd - 1)) {Z : ℕ}
    (hWZ : Wd + 2 ≤ Z) (hZ : nIn * Wd + convG nIn Wd + 4 * nIn + Wd + 4 < 2 ^ Z) :
    (adapterC Wd nIn (List.ofFn fun i => (c (eW i) : ℤ))).cost ≤
      100 * (nIn + 1) * (Wd + 1) ^ 2 * cB Z := by
  set cs : List ℤ := List.ofFn fun i => (c (eW i) : ℤ) with hcs
  have hlen : cs.length = nIn := List.length_ofFn
  set e := linExp ((0 : ℕ) : ℤ) cs 0 with he
  have hsize : e.size = 3 * nIn + 1 := by rw [he, linExp_size, hlen]
  have hC0 : ((0 : ℕ) : ℤ) < 2 ^ (Wd - 1) := by exact_mod_cast Nat.two_pow_pos _
  obtain ⟨-, hgl, -, -⟩ := convGs_facts eW c 0 hWd hcf hC0
  -- the three stages
  have c1 := linExpC_cost_le (Z := Z) ((0 : ℕ) : ℤ) cs 0 (by rw [hlen]; omega)
  have hls : letsSize [e] = 3 * nIn + 1 := by simp [letsSize, hsize]
  have c2 := letsCompC_cost_le (Z := Z) [e] id nIn nIn (by rw [hls]; omega) (by simp; omega)
  have hprog : (letsCompC [e] id nIn nIn).val.1 = letsProg nIn [e] := (letsCompC_val [e] id nIn nIn).1
  have hplen : (letsProg nIn [e]).length = 3 * nIn + 1 := by rw [letsProg_length, hls]
  have hcomp : (comp Wd (nIn * Wd) (nIn * Wd + 1) (nIn * Wd + 2) (inWords Wd) nIn
      (letsProg nIn [e])).1.length + 2 = (convGs Wd eW c 0).length := by
    simp [convGs, wcirc, convProg, he, hcs]
  have hWc : Wd + 1 < 2 ^ Z := lt_of_lt_of_le (by omega : Wd + 1 < Z) (Nat.lt_two_pow_self).le
  have hsmall : ∀ ins ∈ letsProg nIn [e], insSmall Z Z ins := by
    refine letsProg_small nIn [e] fun e' he' => ?_
    rw [List.mem_singleton] at he'
    rw [he']
    refine linExp_small _ (by simp) cs 0 fun x hx => ?_
    rw [hcs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have h1 := hcf (eW i)
    have h2 : (2 : ℤ) ^ (Wd - 1) ≤ 2 ^ Z := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (c (eW i) : ℤ).natAbs = c (eW i) := Int.natAbs_natCast _
    rw [h3]
    exact_mod_cast lt_of_lt_of_le h1 h2
  have c3 := wcircC_cost_le (Z := Z) (Zc := Z) (W := Wd) (nIn := nIn) (letsProg nIn [e]) le_rfl
    (by omega) hWc (by omega) (by rw [hplen]; omega) hsmall
  have hc3 : (wcircRC Wd nIn (letsCompC [e] id nIn nIn).val.1).cost =
      (wcircC Wd nIn (letsProg nIn [e])).cost := by rw [wcircRC_cost, hprog]
  simp only [adapterC, cost_bind, cost_pure, linExpC_val]
  rw [← he, hc3]
  rw [hlen] at c1
  rw [hls] at c2
  rw [hplen] at c3
  simp only [List.length_singleton] at c2
  -- the arithmetic
  have hW1 : 1 ≤ (Wd + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hW2 : Wd + 1 ≤ (Wd + 1) ^ 2 := by nlinarith
  have hb : (nIn + (3 * nIn + 1 + 1) + (Wd + 1 + nIn * (Wd + 1) + (3 * nIn + 1) * (25 * (Wd + 1) ^ 2) + 4))
      ≤ 100 * (nIn + 1) * (Wd + 1) ^ 2 := by nlinarith
  have := Nat.mul_le_mul_right (cB Z) hb
  nlinarith

/-! #### Relabelling and the composition -/

/-- The counted relabelling of a gate. -/
def shiftGC (b : ℕ) : Gt → Cnt Gt
  | .const c => pure (.const c)
  | .not i => do let i' ← addN b i; pure (.not i')
  | .and i j => do let i' ← addN b i; let j' ← addN b j; pure (.and i' j')
  | .xor i j => do let i' ← addN b i; let j' ← addN b j; pure (.xor i' j')

/-- The counted relabelling of a circuit. -/
def shiftC (b : ℕ) : List Gt → Cnt (List Gt)
  | [] => pure []
  | g :: gs => do
    let g' ← shiftGC b g
    let r ← shiftC b gs
    pure (g' :: r)

theorem shiftGC_val (b : ℕ) : ∀ g : Gt, (shiftGC b g).val = g.shift b
  | .const _ => rfl
  | .not _ => rfl
  | .and _ _ => rfl
  | .xor _ _ => rfl

theorem shiftC_val (b : ℕ) : ∀ gs : List Gt, (shiftC b gs).val = gs.map (Gt.shift b)
  | [] => rfl
  | g :: gs => by simp only [shiftC, val_bind, val_pure, shiftGC_val, shiftC_val b gs, List.map_cons]

theorem shiftGC_cost_le {b M Z : ℕ} (hb : b < 2 ^ Z) (hM : M < 2 ^ Z) :
    ∀ g : Gt, g.Reads M → (shiftGC b g).cost ≤ 2 * cB Z
  | .const _, _ => by simp [shiftGC]
  | .not i, h => by
    simp only [shiftGC, cost_bind, addN_cost, cost_pure]
    have := cN_le_cB hb (lt_of_lt_of_le h hM.le |>.trans_le le_rfl)
    omega
  | .and i j, h => by
    simp only [shiftGC, cost_bind, addN_cost, addN_val, cost_pure]
    have h1 := cN_le_cB hb (lt_trans h.1 hM)
    have h2 := cN_le_cB hb (lt_trans h.2 hM)
    omega
  | .xor i j, h => by
    simp only [shiftGC, cost_bind, addN_cost, addN_val, cost_pure]
    have h1 := cN_le_cB hb (lt_trans h.1 hM)
    have h2 := cN_le_cB hb (lt_trans h.2 hM)
    omega

theorem shiftC_cost_le {b M Z : ℕ} (hb : b < 2 ^ Z) (hM : M < 2 ^ Z) :
    ∀ gs : List Gt, (∀ g ∈ gs, g.Reads M) → (shiftC b gs).cost ≤ gs.length * (2 * cB Z)
  | [], _ => by simp [shiftC]
  | g :: gs, h => by
    simp only [shiftC, cost_bind, cost_pure, List.length_cons]
    have h1 := shiftGC_cost_le hb hM g (h g (by simp))
    have h2 := shiftC_cost_le hb hM gs (fun g' hg' => h g' (by simp [hg']))
    rw [Nat.succ_mul]; omega

/-- The counted copy gate `j` (word `j / W`, wire `j % W`). -/
def qCpC (Kq z W : ℕ) (adO : List ℕ) (j : ℕ) : Cnt Gt := do
  let u ← divN j W
  let t ← modN j W
  let t0 ← eqN t 0
  let lt ← ltN u Kq
  let d ← subN u Kq
  let o ← getDC adO d 0
  let s ← addN Kq o
  pure (if t0 then (if lt then Gt.xor u z else Gt.xor s z) else Gt.const 0)

/-- **The counted composition.** -/
def qcompC (Kq nIn Wd : ℕ) (adC : List Gt) (adO : List ℕ) (X W : ℕ) (bc : List Gt) :
    Cnt (List Gt) := do
  let a ← shiftC Kq adC
  let k0 ← mulN nIn Wd
  let k1 ← addN Kq k0
  let z ← addN k1 adC.length
  let B ← addN z 1
  let XW ← mulN X W
  let cps ← PrmC.mapC (qCpC Kq z W adO) 0 XW
  let d ← shiftC B bc
  pure (a ++ (Gt.const 0 :: cps) ++ d)

theorem qCpC_val (Kq nIn Wd : ℕ) (adC : List Gt) (adO : List ℕ) (W j : ℕ) :
    (qCpC Kq (qZ Kq nIn Wd adC) W adO j).val = qCp Kq nIn Wd adC adO (j / W) (j % W) := by
  simp only [qCpC, val_bind, val_pure, divN_val, modN_val, eqN_val, ltN_val, subN_val, getDC_val,
    addN_val, qCp]
  by_cases h1 : j % W = 0 <;> by_cases h2 : j / W < Kq <;> simp [h1, h2]

theorem qcompC_val (Kq nIn Wd : ℕ) (adC : List Gt) (adO : List ℕ) (X W : ℕ) (bc : List Gt) :
    (qcompC Kq nIn Wd adC adO X W bc).val = qcomp Kq nIn Wd adC adO X W bc := by
  simp only [qcompC, val_bind, val_pure, shiftC_val, mulN_val, addN_val, PrmC.mapC_val0]
  have hz : Kq + nIn * Wd + adC.length = qZ Kq nIn Wd adC := rfl
  rw [hz]
  have hc : (List.range (X * W)).map (fun j => (qCpC Kq (qZ Kq nIn Wd adC) W adO j).val) =
      qCps Kq nIn Wd adC adO X W := by
    rw [qCps, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    exact qCpC_val Kq nIn Wd adC adO W j
  rw [hc]
  rfl

theorem qCpC_cost_le {Kq z W : ℕ} {adO : List ℕ} {j Z : ℕ} (hZ : 1 ≤ Z) (hj : j < 2 ^ Z)
    (hK : Kq < 2 ^ Z) (hW : W < 2 ^ Z) (hO : ∀ i, adO.getD i 0 < 2 ^ Z)
    (hd : j / W - Kq ≤ adO.length + j) :
    (qCpC Kq z W adO j).cost ≤ (adO.length + j + 6) * cB Z := by
  simp only [qCpC, cost_bind, cost_pure, divN_cost, modN_cost, eqN_cost, ltN_cost, subN_cost,
    getDC, divN_val, modN_val, subN_val, addN_cost]
  have hu : j / W < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hj
  have ht : j % W < 2 ^ Z := lt_of_le_of_lt (Nat.mod_le _ _) hj
  have hd' : j / W - Kq < 2 ^ Z := lt_of_le_of_lt (Nat.sub_le _ _) hu
  have h1 := cN_le_cB hj hW
  have h2 := cN_le_cB hj hW
  have h3 := cN_le_cB ht (show 0 < 2 ^ Z from Nat.two_pow_pos Z)
  have h4 := cN_le_cB hu hK
  have h5 := cN_le_cB hu hK
  have h6 := cN_le_cB hd' (show 1 < 2 ^ Z from Nat.one_lt_two_pow (by omega))
  have h7 := cN_le_cB hK (hO (j / W - Kq))
  have h8 : (j / W - Kq) * cN (j / W - Kq) 1 ≤ (adO.length + j) * cB Z :=
    Nat.mul_le_mul hd h6
  have e : (adO.length + j + 6) * cB Z = (adO.length + j) * cB Z + 6 * cB Z := by ring
  omega

theorem reads_of_WF {k : ℕ} {gs : List Gt} (h : WF k gs) : ∀ g ∈ gs, g.Reads (k + gs.length) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact Gt.reads_mono' (h j hj) (by omega)

/-- **The cost of the counted composition**, for numbers below `2^Z`. -/
theorem qcompC_cost_le {Kq nIn Wd : ℕ} {adC : List Gt} {adO : List ℕ} {X W : ℕ} {bc : List Gt}
    {Z : ℕ} (hZ : 1 ≤ Z) (hA : ∀ g ∈ adC, g.Reads (nIn * Wd + adC.length))
    (hB : ∀ g ∈ bc, g.Reads (X * W + bc.length)) (hO : ∀ i, adO.getD i 0 < 2 ^ Z)
    (hbig : Kq + nIn + nIn * Wd + adC.length + 1 + X + X * W + bc.length + adO.length + W + Wd <
      2 ^ Z) :
    (qcompC Kq nIn Wd adC adO X W bc).cost ≤
      (2 * adC.length + 2 * bc.length + X * W * (adO.length + X * W + 7) + 6) * cB Z := by
  simp only [qcompC, cost_bind, cost_pure, mulN_cost, mulN_val, addN_cost, addN_val]
  have c1 := shiftC_cost_le (b := Kq) (M := nIn * Wd + adC.length) (Z := Z) (by omega) (by omega)
    adC hA
  have c2 := cN_le_cB (a := nIn) (b := Wd) (Z := Z) (by omega) (by omega)
  have c3 := cN_le_cB (a := Kq) (b := nIn * Wd) (Z := Z) (by omega) (by omega)
  have c4 := cN_le_cB (a := Kq + nIn * Wd) (b := adC.length) (Z := Z) (by omega) (by omega)
  have c5 := cN_le_cB (a := Kq + nIn * Wd + adC.length) (b := 1) (Z := Z) (by omega) (by omega)
  have c6 := cN_le_cB (a := X) (b := W) (Z := Z) (by omega) (by omega)
  have c7 := PrmC.mapC_cost_le (qCpC Kq (Kq + nIn * Wd + adC.length) W adO)
    (c := (adO.length + X * W + 6) * cB Z) hZ 0 (X * W) (by omega) (fun j _ hj => by
      refine (qCpC_cost_le hZ (by omega) (by omega) (by omega) hO ?_).trans ?_
      · have : j / W ≤ j := Nat.div_le_self _ _
        omega
      · exact Nat.mul_le_mul_right _ (by omega))
  have c8 := shiftC_cost_le (b := Kq + nIn * Wd + adC.length + 1) (M := X * W + bc.length) (Z := Z)
    (by omega) (by omega) bc hB
  have e : (2 * adC.length + 2 * bc.length + X * W * (adO.length + X * W + 7) + 6) * cB Z =
      adC.length * (2 * cB Z) + bc.length * (2 * cB Z) +
        X * W * ((adO.length + X * W + 6) * cB Z + cB Z) + 6 * cB Z := by ring
  rw [e]
  omega

/-! #### The generator of the queried function -/

/-- **The counted generator of the queried function**: the address adapter from the list of its
coefficients, the oracle circuit from `n`, `p` and `U_in` (`compileC`), and their composition,
with the output wire. -/
def qOracleC (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (Wd nIn : ℕ) (cs : List ℤ) : Cnt (List Gt × ℕ) := do
  let ad ← adapterC Wd nIn cs
  let oc ← compileC n p Uin
  let c ← qcompC (Kq n p) nIn Wd ad.1 ad.2 (Prm.widthX n p) (Prm.wJ4 n p) oc.1
  let k0 ← mulN nIn Wd
  let k1 ← addN (Kq n p) k0
  let z ← addN k1 ad.1.length
  let B ← addN z 1
  let o ← addN B oc.2
  pure (c, o)

/-- **The generator returns the composed circuit and its output wire.** -/
theorem qOracleC_val (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (Wd : ℕ) {W : Type*} [Fintype W] [DecidableEq W] {nIn : ℕ} (eW : Fin nIn ≃ W) (c : W → ℕ) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (c (eW i) : ℤ))).val =
      (qcomp (Kq n p) nIn Wd (convGs Wd eW c 0) (convOut Wd eW c 0) (Prm.widthX n p) (Prm.wJ4 n p)
          (Prm.bitCirc n p Uin),
        qBase (Kq n p) nIn Wd (convGs Wd eW c 0) + Prm.bitOut n p Uin) := by
  simp only [qOracleC, val_bind, val_pure, mulN_val, addN_val, adapterC_val, compileC_val,
    qcompC_val]
  rfl

/-- The numbers of the generator lie below `2^{qZb}`. -/
def qSz (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (Wd nIn : ℕ) :
    ℕ :=
  Kq n p + nIn + nIn * Wd + convG nIn Wd + 4 * nIn + 2 * Wd + Prm.widthX n p +
    Prm.widthX n p * Prm.wJ4 n p + Prm.wJ4 n p + (Prm.bitCirc n p Uin).length +
      Prm.bitOut n p Uin + 10

/-- The bit size of the numbers of the generator. -/
def qZb (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (Wd nIn : ℕ) :
    ℕ :=
  (qSz n p Uin Wd nIn).size + Wd + 2

theorem qOracleC_spec_of_bounds (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hwfB : WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin))
    (hlenB : (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13)
    (c2 : (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23)) :
    (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
      run (qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
          (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1
          (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.2 =
        qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q) ∧
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).cost ≤
      2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
        (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
          2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
          Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
          cB (qZb n p Uin Wd nIn) := by
  refine ⟨fun q => ?_, ?_⟩
  · rw [qOracleC_val]
    exact qcomp_qOracle n p Wd eIn cf hWd hcf Uin q
  -- the facts of the parts
  have hC0 : ((0 : ℕ) : ℤ) < 2 ^ (Wd - 1) := by exact_mod_cast Nat.two_pow_pos _
  obtain ⟨hwfA, hlenA, hbelA, hlenO⟩ := convGs_facts eIn cf 0 hWd hcf hC0
  have hZd : qZb n p Uin Wd nIn = (qSz n p Uin Wd nIn).size + Wd + 2 := rfl
  have hSZ : qSz n p Uin Wd nIn < 2 ^ qZb n p Uin Wd nIn := lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hSd : qSz n p Uin Wd nIn = Kq n p + nIn + nIn * Wd + convG nIn Wd + 4 * nIn + 2 * Wd +
      Prm.widthX n p + Prm.widthX n p * Prm.wJ4 n p + Prm.wJ4 n p + (Prm.bitCirc n p Uin).length +
        Prm.bitOut n p Uin + 10 := rfl
  generalize qZb n p Uin Wd nIn = Z at hZd hSZ ⊢
  generalize qSz n p Uin Wd nIn = S at hZd hSZ hSd
  have hZ1 : 1 ≤ Z := by omega
  -- the adapter
  have c1 := adapterC_cost_le Wd eIn cf hWd hcf (Z := Z) (by omega) (by omega)
  -- the compiler
  -- the composition
  have hO : ∀ i, (convOut Wd eIn cf 0).getD i 0 < 2 ^ Z := by
    intro i
    by_cases hi : i < (convOut Wd eIn cf 0).length
    · rw [List.getD_eq_getElem _ _ hi]
      have := hbelA _ (List.getElem_mem hi)
      omega
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.two_pow_pos Z
  have c3 := qcompC_cost_le (Kq := Kq n p) (nIn := nIn) (Wd := Wd) (adC := convGs Wd eIn cf 0)
    (adO := convOut Wd eIn cf 0) (X := Prm.widthX n p) (W := Prm.wJ4 n p)
    (bc := Prm.bitCirc n p Uin) hZ1 (reads_of_WF hwfA) (reads_of_WF hwfB) hO (by omega)
  -- the generator
  simp only [qOracleC, cost_bind, cost_pure, mulN_cost, mulN_val, addN_cost, addN_val,
    adapterC_val, compileC_val]
  have d1 := cN_le_cB (a := nIn) (b := Wd) (Z := Z) (by omega) (by omega)
  have d2 := cN_le_cB (a := Kq n p) (b := nIn * Wd) (Z := Z) (by omega) (by omega)
  have d3 := cN_le_cB (a := Kq n p + nIn * Wd) (b := (convGs Wd eIn cf 0).length) (Z := Z)
    (by omega) (by omega)
  have d4 := cN_le_cB (a := Kq n p + nIn * Wd + (convGs Wd eIn cf 0).length) (b := 1) (Z := Z)
    (by omega) (by omega)
  have d5 := cN_le_cB (a := Kq n p + nIn * Wd + (convGs Wd eIn cf 0).length + 1)
    (b := Prm.bitOut n p Uin) (Z := Z) (by omega) (by omega)
  rw [hlenO] at c3
  have h3 : (2 * (convGs Wd eIn cf 0).length + 2 * (Prm.bitCirc n p Uin).length +
      Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 6) * cB Z ≤
      (2 * convG nIn Wd + 2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
        Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 6) * cB Z :=
    Nat.mul_le_mul_right _ (by omega)
  have e : (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
      2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
      Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) * cB Z =
      100 * (nIn + 1) * (Wd + 1) ^ 2 * cB Z + (2 * convG nIn Wd +
        2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
        Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 6) * cB Z +
        5 * cB Z := by ring
  rw [e]
  omega

/-- **The counted generator of the queried function is correct and polynomial.** For the address
adapter of coefficients `cf` (in the order `eIn`, below `2^{W_d - 1}`) and every input `U_in`
within `2^{-800(n+p+1)}` of a unitary: on the mask bits and the register words of every query `q`,
the generated circuit computes `qOracle q` exactly on its output wire, and the generator costs at
most `2^101 N⁴ T²³` bit operations (the compiler `compileC`) plus
`(100 (n_In + 1)(W_d + 1)² + 2 convG + 2 · 2^35 N⁴ T^13 + X W (W_d + X W + 7) + 11)` operations on
numbers of `qZb` bits (`X = widthX`, `W = W₄`). -/
theorem qOracleC_spec (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
      run (qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
          (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1
          (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.2 =
        qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q) ∧
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).cost ≤
      2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
        (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
          2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
          Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
          cB (qZb n p Uin Wd nIn) := by
  obtain ⟨hwf, hlen, _, _⟩ := Prm.bitCirc_spec n p Uin U hU
  exact qOracleC_spec_of_bounds n p Wd eIn cf hWd hcf Uin hwf hlen (compileC_cost_le n p Uin U hU)

end Gen

end LinearQuerySynthesis
