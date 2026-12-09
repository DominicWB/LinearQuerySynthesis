/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenReloc

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the assembly of the four stages

From the four extended let-programs, their word lengths and numbers of inputs, the positions of
their outputs and counted maps of the sources of the appended stages, `GenX.asmC` compiles the
four stages, renumbers their wires and joins them with the three `XOR`s.

* `GenX.srcTabC_val`: the counted table of source wires of an appended stage;
* **`GenX.asmC_val`**: for the programs of the refined oracle, the counted assembly emits the gate
  list of `AddrM.oracleCircR n p U_in`;
* `GenX.srcEntC_cost_le`, `GenX.stageC_cost_le`: the cost of one source wire, and of one appended
  stage, given a bound on the source map at the indices `q < n₂` that the stage reads;
* **`GenX.asmC_cost_reached`**, **`GenX.asmC_cost_stages`**: the cost of the assembly, with the
  three appended stages bounded at the wire offsets and previous outputs that the assembly
  actually reaches.

`GenX.asmC_cost_le` is kept as stated, but its hypotheses ask for one bound on an appended stage
at every wire offset. The cost of `stageC` grows with the bit length of its offset, so no constant
satisfies them; use `asmC_cost_reached` or `asmC_cost_stages` instead.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenX

open Exec SLC Gen XC

/-- The counted source wire of input wire `t` of an appended stage of word length `W`: bit
`min (t mod W) (W_h - 1)` of the word of variable `srcV ⌊t / W⌋` of the first stage. -/
def srcEntC (srcVC : ℕ → Cnt ℕ) (W Wh kIn nIn : ℕ) (reg1 : ℕ → ℕ) (out1 : ℕ → List ℕ) (t : ℕ) :
    Cnt ℕ := do
  let q ← divN t W
  let r ← modN t W
  let wh1 ← subN Wh 1
  let _ ← ltN r wh1
  let u ← srcVC q
  let x ← getDC (out1 (reg1 u)) (min r wh1) 0
  relocWC Wh kIn nIn x

/-- The counted table of the source wires `t < k`. -/
def srcTabC (srcVC : ℕ → Cnt ℕ) (W Wh kIn nIn : ℕ) (reg1 : ℕ → ℕ) (out1 : ℕ → List ℕ) :
    ℕ → Cnt (ℕ → ℕ)
  | 0 => pure fun _ => 0
  | t + 1 => do
    let tab ← srcTabC srcVC W Wh kIn nIn reg1 out1 t
    let v ← srcEntC srcVC W Wh kIn nIn reg1 out1 t
    pure (Function.update tab t v)

theorem srcEntC_val {srcVC : ℕ → Cnt ℕ} {srcV : ℕ → ℕ} (hs : ∀ q, (srcVC q).val = srcV q)
    (W Wh kIn nIn : ℕ) (reg1 : ℕ → ℕ) (out1 : ℕ → List ℕ) (t : ℕ) :
    (srcEntC srcVC W Wh kIn nIn reg1 out1 t).val =
      relocW Wh kIn nIn ((out1 (reg1 (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0) := by
  simp only [srcEntC, val_bind, divN_val, modN_val, subN_val, hs, getDC_val, relocWC_val]

theorem srcTabC_val {srcVC : ℕ → Cnt ℕ} {srcV : ℕ → ℕ} (hs : ∀ q, (srcVC q).val = srcV q)
    (W Wh kIn nIn : ℕ) (reg1 : ℕ → ℕ) (out1 : ℕ → List ℕ) :
    ∀ k t, t < k → (srcTabC srcVC W Wh kIn nIn reg1 out1 k).val t =
      relocW Wh kIn nIn ((out1 (reg1 (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0)
  | 0, t, h => absurd h (Nat.not_lt_zero t)
  | k + 1, t, h => by
    simp only [srcTabC, val_bind, val_pure]
    by_cases ht : t = k
    · subst ht; rw [Function.update_self, srcEntC_val hs]
    · rw [Function.update_of_ne ht, srcTabC_val hs W Wh kIn nIn reg1 out1 k t (by omega)]

/-- **An appended stage, counted**: the compiled program, its wires renumbered from `base` onto the
source table, and the `XOR` of the previous output `o0` with its output; also the wire of that
`XOR` and the next free wire. -/
def stageC (srcVC : ℕ → Cnt ℕ) (Wh nIn W n2 base o2 o0 : ℕ) (reg1 : ℕ → ℕ)
    (out1 : ℕ → List ℕ) (P : List XE) : Cnt (List Gt × ℕ × ℕ) := do
  let r ← xletsProgC n2 P
  let c ← xwcircC W n2 r.1
  let k ← mulN n2 W
  let kIn ← mulN nIn Wh
  let tab ← srcTabC srcVC W Wh kIn nIn reg1 out1 k
  let gs ← mapRelocC (relocSC tab k base) c.1
  let ow ← relocSC tab k base ((c.2 (r.2 o2)).headD 0)
  let l ← lenC c.1
  let o ← addN base l
  let b ← addN o 1
  pure (gs ++ [Gt.xor o0 ow], o, b)

/-- **The counted assembly of the four stages.** -/
def asmC (srcTC srcCC srcRC : ℕ → Cnt ℕ) (Wh nIn WT nT WC nC WR nR o1 oT oC oR : ℕ)
    (P1 PT PC PR : List XE) : Cnt (List Gt) := do
  let r1 ← xletsProgC nIn P1
  let c1 ← xwcircC Wh nIn r1.1
  let kIn ← mulN nIn Wh
  let g1 ← mapRelocC (relocWC Wh kIn nIn) c1.1
  let w1 ← relocWC Wh kIn nIn ((c1.2 (r1.2 o1)).headD 0)
  let l1 ← lenC c1.1
  let base2 ← addN nIn l1
  let sT ← stageC srcTC Wh nIn WT nT base2 oT w1 r1.2 c1.2 PT
  let sC ← stageC srcCC Wh nIn WC nC sT.2.2 oC sT.2.1 r1.2 c1.2 PC
  let sR ← stageC srcRC Wh nIn WR nR sC.2.2 oR sC.2.1 r1.2 c1.2 PR
  pure (((g1 ++ sT.1) ++ sC.1) ++ sR.1)

/-! ### The value -/

theorem relocS_congr {src src' : ℕ → ℕ} {k base : ℕ} (h : ∀ t < k, src t = src' t) :
    relocS src k base = relocS src' k base := by
  funext t
  unfold relocS
  split_ifs with ht
  · exact h t ht
  · rfl

theorem stageC_val {srcVC : ℕ → Cnt ℕ} {srcV : ℕ → ℕ} (hs : ∀ q, (srcVC q).val = srcV q)
    (Wh nIn W n2 base o2 o0 : ℕ) (reg1 : ℕ → ℕ) (out1 : ℕ → List ℕ) (P : List XE) :
    (stageC srcVC Wh nIn W n2 base o2 o0 reg1 out1 P).val =
      ((xwcirc W n2 (xletsProg n2 P)).map (Gt.reloc (relocS (fun t => relocW Wh (nIn * Wh) nIn
          ((out1 (reg1 (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0)) (n2 * W) base)) ++
        [Gt.xor o0 (relocS (fun t => relocW Wh (nIn * Wh) nIn
          ((out1 (reg1 (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0)) (n2 * W) base
            ((xwout W n2 (xletsProg n2 P) (xletsReg n2 P o2)).headD 0))],
        base + (xwcirc W n2 (xletsProg n2 P)).length,
        base + (xwcirc W n2 (xletsProg n2 P)).length + 1) := by
  have htab := srcTabC_val hs W Wh (nIn * Wh) nIn reg1 out1 (n2 * W)
  have hrel : relocS ((srcTabC srcVC W Wh (nIn * Wh) nIn reg1 out1 (n2 * W)).val) (n2 * W) base =
      relocS (fun t => relocW Wh (nIn * Wh) nIn
        ((out1 (reg1 (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0)) (n2 * W) base :=
    relocS_congr htab
  simp only [stageC, val_bind, xletsProgC_val, xwcircC_val, mulN_val, lenC_val, addN_val, val_pure]
  rw [mapRelocC_val (fun t => relocSC_val _ _ _ t), relocSC_val, hrel]

/-- **The counted assembly emits the refined oracle circuit**: with the programs, word lengths,
numbers of inputs, output positions and (counted) source maps of the four stages of
`AddrM.oracleCircR n p U_in`, the value of `asmC` is its gate list. -/
theorem asmC_val {n p : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    {srcTC srcCC srcRC : ℕ → Cnt ℕ} (hT : ∀ q, (srcTC q).val = AddrT.src1 n p q)
    (hC : ∀ q, (srcCC q).val = AddrC.srcC n p q) (hR : ∀ q, (srcRC q).val = AddrR.srcR n p q) :
    (asmC srcTC srcCC srcRC (Bin.PrmB.Wh n p) (AddrP.nIn n p) (AddrT.WT n p) (AddrT.nT n p)
      (AddrC.WC n p) (AddrC.nC n p) (AddrR.WR n p) (AddrR.nIn n p) (AddrP.outPos n p)
      (AddrT.outT n p) (AddrC.outC n p) (AddrR.outR n p) (AddrP.prog n p (AddrP.Mtop n p Uin))
      (AddrT.progT n p) (AddrC.progC n p) (AddrR.progR n p)).val =
      (AddrM.oracleCircR n p Uin).gates := by
  simp only [asmC, val_bind, xletsProgC_val, xwcircC_val, mulN_val, lenC_val, addN_val, val_pure,
    mapRelocC_val (fun t => relocWC_val _ _ _ t), relocWC_val, stageC_val hT, stageC_val hC,
    stageC_val hR]
  simp only [AddrM.oracleCircR, AddrM.oracleCircC, AddrM.oracleCircT, AddrP.oracleCirc,
    AddrM.relR, AddrM.relC, AddrM.relT, AddrM.base4, AddrM.base3,
    AddrM.base2, AddrM.outR2, AddrM.outC2, AddrM.outT2, AddrP.wordCirc, AddrP.wordOut,
    AddrT.circT, AddrT.outW, AddrC.circC, AddrC.outWC, AddrR.circR, AddrR.outWR, List.length_map,
    Bin.PrmB.width]
  rfl

/-! ### The cost -/

theorem xletsComp_length : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ),
    (xletsComp xs env t n).1.length = xletsSize xs
  | [], _, _, _ => rfl
  | x :: xs, env, t, n => by
    rw [xletsComp, List.length_append, XE.comp_length, xletsComp_length xs]
    simp [xletsSize]

theorem xletsProg_length (nIn : ℕ) (xs : List XE) : (xletsProg nIn xs).length = xletsSize xs :=
  xletsComp_length xs id nIn nIn

theorem srcEntC_cost_le {Z : ℕ} {srcVC : ℕ → Cnt ℕ} {srcV : ℕ → ℕ} {cs : ℕ}
    (hsv : ∀ q, (srcVC q).val = srcV q)
    {W Wh kIn nIn : ℕ} {reg1 : ℕ → ℕ} {out1 : ℕ → List ℕ} {t : ℕ}
    (hcs : (srcVC (t / W)).cost ≤ cs) (h16 : 16 < 2 ^ Z)
    (ht : t < 2 ^ Z) (hW : W < 2 ^ Z) (hWh : Wh < 2 ^ Z) (hkIn : kIn < 2 ^ Z)
    (hx : ∀ x ∈ out1 (reg1 (srcV (t / W))), x + nIn < 2 ^ Z) (hnIn : nIn < 2 ^ Z) :
    (srcEntC srcVC W Wh kIn nIn reg1 out1 t).cost ≤ (Wh + 8) * cB Z + cs := by
  have h1 := cN_le_cB (a := t) (b := W) (Z := Z) ht hW
  have h3 := cN_le_cB (a := Wh) (b := 1) (Z := Z) hWh (by omega)
  have h4 := cN_le_cB (a := t % W) (b := Wh - 1) (Z := Z)
    (lt_of_le_of_lt (Nat.mod_le _ _) ht) (by omega)
  have h5 : min (t % W) (Wh - 1) * cN (min (t % W) (Wh - 1)) 1 ≤ Wh * cB Z :=
    calc _ ≤ min (t % W) (Wh - 1) * cB Z := mul_cN_le (by omega)
      _ ≤ Wh * cB Z := Nat.mul_le_mul_right _ (by omega)
  have hxlt : (out1 (reg1 (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0 + nIn < 2 ^ Z := by
    by_cases hi : min (t % W) (Wh - 1) < (out1 (reg1 (srcV (t / W)))).length
    · rw [List.getD_eq_getElem _ _ hi]; exact hx _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have h6 := relocWC_cost_le (Z := Z) (W := Wh) (k := kIn) (K := nIn)
    (t := (out1 (reg1 (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0) hWh hkIn (by omega) hxlt
  have h7 := hcs
  have e : (srcEntC srcVC W Wh kIn nIn reg1 out1 t).cost =
      cN t W + (cN t W + (cN Wh 1 + (cN (t % W) (Wh - 1) + ((srcVC (t / W)).cost +
        (min (t % W) (Wh - 1) * cN (min (t % W) (Wh - 1)) 1 +
          (relocWC Wh kIn nIn ((out1 (reg1 (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0)).cost))))) := by
    simp only [srcEntC, cost_bind, divN_cost, divN_val, modN_cost, modN_val, subN_cost, subN_val,
      ltN_cost, hsv, getDC]
  rw [e, show (Wh + 8) * cB Z = Wh * cB Z + 8 * cB Z by ring]
  omega

theorem srcTabC_cost_le {c : ℕ} {srcVC : ℕ → Cnt ℕ} {W Wh kIn nIn : ℕ} {reg1 : ℕ → ℕ}
    {out1 : ℕ → List ℕ} :
    ∀ k, (∀ t < k, (srcEntC srcVC W Wh kIn nIn reg1 out1 t).cost ≤ c) →
      (srcTabC srcVC W Wh kIn nIn reg1 out1 k).cost ≤ k * c
  | 0, _ => by simp [srcTabC]
  | k + 1, h => by
    have ih := srcTabC_cost_le k (fun t ht => h t (by omega))
    have := h k (by omega)
    simp only [srcTabC, cost_bind, cost_pure, add_one_mul]
    omega

theorem xwcirc_length (W nIn : ℕ) (prog : List XIns) :
    (xwcirc W nIn prog).length =
      2 + (xcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).1.length := by
  rw [xwcirc, List.length_cons, List.length_cons]; omega

/-- **The cost of an appended stage.** -/
theorem stageC_cost_le {Z : ℕ} {srcVC : ℕ → Cnt ℕ} {srcV : ℕ → ℕ} {cs : ℕ}
    (hsv : ∀ q, (srcVC q).val = srcV q) {Wh nIn W n2 base o2 o0 : ℕ}
    (hcs : ∀ q < n2, (srcVC q).cost ≤ cs) {reg1 : ℕ → ℕ} {out1 : ℕ → List ℕ} {P : List XE}
    (hZ : W + 2 ≤ Z) (h16 : 16 < 2 ^ Z)
    (hB : n2 + xletsSize P + P.length + n2 * W + (xwcirc W n2 (xletsProg n2 P)).length + base +
      nIn * Wh + Wh + W + nIn + 2 < 2 ^ Z)
    (hs : ∀ ins ∈ xletsProg n2 P, xinsSmall Z Z ins)
    (hrd : ∀ g ∈ xwcirc W n2 (xletsProg n2 P), ∀ i, readsW i g →
      i < n2 * W + (xwcirc W n2 (xletsProg n2 P)).length)
    (hout : (xwout W n2 (xletsProg n2 P) (xletsReg n2 P o2)).headD 0 <
      n2 * W + (xwcirc W n2 (xletsProg n2 P)).length)
    (hx : ∀ t < n2 * W, ∀ x ∈ out1 (reg1 (srcV (t / W))), x + nIn < 2 ^ Z) :
    (stageC srcVC Wh nIn W n2 base o2 o0 reg1 out1 P).cost ≤
      (xletsSize P + P.length + (W + 1 + n2 * (W + 1) + xletsSize P * (60 * (W + 1) ^ 2) + 4) +
        2 + n2 * W * (Wh + 8) + 7 * (xwcirc W n2 (xletsProg n2 P)).length + 5) * cB Z +
        n2 * W * cs := by
  have hxl := xwcirc_length W n2 (xletsProg n2 P)
  set C := xwcirc W n2 (xletsProg n2 P) with hCd
  have hlenP := xletsProg_length n2 P
  have c1 := xletsProgC_cost_le (Z := Z) (nIn := n2) P (by omega) (by omega)
  have c2 := xwcircC_cost_le (Z := Z) (Zc := Z) (W := W) (nIn := n2) (xletsProg n2 P) le_rfl hZ
    (by omega) h16 (by omega) (by omega) hs
  have c3 := cN_le_cB (a := n2) (b := W) (Z := Z) (by omega) (by omega)
  have c4 := cN_le_cB (a := nIn) (b := Wh) (Z := Z) (by omega) (by omega)
  have c5 := srcTabC_cost_le (srcVC := srcVC) (W := W) (Wh := Wh) (kIn := nIn * Wh) (nIn := nIn)
    (reg1 := reg1) (out1 := out1) (c := (Wh + 8) * cB Z + cs) (n2 * W) (fun t ht =>
      srcEntC_cost_le hsv (hcs _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht))) h16
        (by omega) (by omega) (by omega) (by omega) (hx t ht) (by omega))
  have c6 := mapRelocC_cost_le (σ := relocSC ((srcTabC srcVC W Wh (nIn * Wh) nIn reg1 out1
    (n2 * W)).val) (n2 * W) base) (c := 3 * cB Z) C (fun g hg i hi =>
      relocSC_cost_le (by omega) (by have := hrd g hg i hi; omega) (by have := hrd g hg i hi; omega))
  have c7 := relocSC_cost_le (Z := Z) (src := (srcTabC srcVC W Wh (nIn * Wh) nIn reg1 out1
    (n2 * W)).val) (k := n2 * W) (base := base)
    (t := (xwout W n2 (xletsProg n2 P) (xletsReg n2 P o2)).headD 0) (by omega) (by omega) (by omega)
  have c8 := lenC_cost_le (Z := Z) (l := C) (by omega)
  have c9 := cN_le_cB (a := base) (b := C.length) (Z := Z) (by omega) (by omega)
  have c10 := cN_le_cB (a := base + C.length) (b := 1) (Z := Z) (by omega) (by omega)
  rw [hlenP] at c2
  simp only [stageC, cost_bind, xletsProgC_val, xwcircC_val, mulN_cost, mulN_val, lenC_val, addN_cost,
    addN_val, cost_pure, ← hCd]
  have e : (xletsSize P + P.length + (W + 1 + n2 * (W + 1) + xletsSize P * (60 * (W + 1) ^ 2) + 4) +
        2 + n2 * W * (Wh + 8) + 7 * C.length + 5) * cB Z + n2 * W * cs =
      (xletsSize P + P.length) * cB Z + (W + 1 + n2 * (W + 1) + xletsSize P * (60 * (W + 1) ^ 2) + 4) *
        cB Z + cB Z + cB Z + n2 * W * ((Wh + 8) * cB Z + cs) + C.length * (2 * (3 * cB Z)) +
        3 * cB Z + C.length * cB Z + cB Z + cB Z := by ring
  rw [e]
  omega

/-- The bound of `stageC_cost_le`. -/
def stageB (W n2 Wh cs : ℕ) (P : List XE) (L Z : ℕ) : ℕ :=
  (xletsSize P + P.length + (W + 1 + n2 * (W + 1) + xletsSize P * (60 * (W + 1) ^ 2) + 4) +
    2 + n2 * W * (Wh + 8) + 7 * L + 5) * cB Z + n2 * W * cs

/-- **Compatibility stub for the cost of the counted assembly** (deprecated; retained for signature compatibility only: its universal-offset premises `hT`, `hC`, `hR` are unsatisfiable because `stageC` charges `addN base l` at `:89`, whose cost grows with `base.size`; use `asmC_cost_reached` at `:350` or `asmC_cost_stages` instead). -/
theorem asmC_cost_le {Z : ℕ} {srcTC srcCC srcRC : ℕ → Cnt ℕ} {Wh nIn WT nT WC nC WR nR o1 oT oC oR : ℕ}
    {P1 PT PC PR : List XE} (hZ : Wh + 2 ≤ Z) (h16 : 16 < 2 ^ Z)
    (hB : nIn + xletsSize P1 + P1.length + nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length +
      Wh + nIn + 2 < 2 ^ Z)
    (hs : ∀ ins ∈ xletsProg nIn P1, xinsSmall Z Z ins)
    (hrd : ∀ g ∈ xwcirc Wh nIn (xletsProg nIn P1), ∀ i, readsW i g →
      i < nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    (hout : (xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0 <
      nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    {cT cC cR : ℕ}
    (hT : ∀ base o0, (stageC srcTC Wh nIn WT nT base oT o0 (xletsReg nIn P1)
      (xwout Wh nIn (xletsProg nIn P1)) PT).cost ≤ cT)
    (hC : ∀ base o0, (stageC srcCC Wh nIn WC nC base oC o0 (xletsReg nIn P1)
      (xwout Wh nIn (xletsProg nIn P1)) PC).cost ≤ cC)
    (hR : ∀ base o0, (stageC srcRC Wh nIn WR nR base oR o0 (xletsReg nIn P1)
      (xwout Wh nIn (xletsProg nIn P1)) PR).cost ≤ cR) :
    (asmC srcTC srcCC srcRC Wh nIn WT nT WC nC WR nR o1 oT oC oR P1 PT PC PR).cost ≤
      (xletsSize P1 + P1.length + (Wh + 1 + nIn * (Wh + 1) + xletsSize P1 * (60 * (Wh + 1) ^ 2) + 4) +
        1 + 9 * (xwcirc Wh nIn (xletsProg nIn P1)).length + 5) * cB Z + cT + cC + cR := by
  have hxl := xwcirc_length Wh nIn (xletsProg nIn P1)
  set C := xwcirc Wh nIn (xletsProg nIn P1) with hCd
  have hlenP := xletsProg_length nIn P1
  have c1 := xletsProgC_cost_le (Z := Z) (nIn := nIn) P1 (by omega) (by omega)
  have c2 := xwcircC_cost_le (Z := Z) (Zc := Z) (W := Wh) (nIn := nIn) (xletsProg nIn P1) le_rfl hZ
    (by omega) h16 (by omega) (by omega) hs
  rw [hlenP] at c2
  have c3 := cN_le_cB (a := nIn) (b := Wh) (Z := Z) (by omega) (by omega)
  have c4 := mapRelocC_cost_le (σ := relocWC Wh (nIn * Wh) nIn) (c := 4 * cB Z) C (fun g hg i hi =>
    relocWC_cost_le (by omega) (by omega) (by have := hrd g hg i hi; omega)
      (by have := hrd g hg i hi; omega))
  have c5 := relocWC_cost_le (Z := Z) (W := Wh) (k := nIn * Wh) (K := nIn)
    (t := (xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0) (by omega) (by omega)
    (by omega) (by omega)
  have c6 := lenC_cost_le (Z := Z) (l := C) (by omega)
  have c7 := cN_le_cB (a := nIn) (b := C.length) (Z := Z) (by omega) (by omega)
  simp only [asmC, cost_bind, xletsProgC_val, xwcircC_val, mulN_cost, mulN_val, lenC_val, addN_cost,
    addN_val, cost_pure, ← hCd]
  have h1 := hT (nIn + C.length)
    (relocWC Wh (nIn * Wh) nIn ((xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0)).val
  have h2 := hC (stageC srcTC Wh nIn WT nT (nIn + C.length) oT (relocWC Wh (nIn * Wh) nIn
    ((xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0)).val (xletsReg nIn P1)
    (xwout Wh nIn (xletsProg nIn P1)) PT).val.2.2 (stageC srcTC Wh nIn WT nT (nIn + C.length) oT
    (relocWC Wh (nIn * Wh) nIn ((xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0)).val
    (xletsReg nIn P1) (xwout Wh nIn (xletsProg nIn P1)) PT).val.2.1
  have h3 := hR (stageC srcCC Wh nIn WC nC (stageC srcTC Wh nIn WT nT (nIn + C.length) oT (relocWC Wh
    (nIn * Wh) nIn ((xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0)).val
    (xletsReg nIn P1) (xwout Wh nIn (xletsProg nIn P1)) PT).val.2.2 oC (stageC srcTC Wh nIn WT nT
    (nIn + C.length) oT (relocWC Wh (nIn * Wh) nIn ((xwout Wh nIn (xletsProg nIn P1)
    (xletsReg nIn P1 o1)).headD 0)).val (xletsReg nIn P1) (xwout Wh nIn (xletsProg nIn P1)) PT).val.2.1
    (xletsReg nIn P1) (xwout Wh nIn (xletsProg nIn P1)) PC).val.2.2 (stageC srcCC Wh nIn WC nC
    (stageC srcTC Wh nIn WT nT (nIn + C.length) oT (relocWC Wh (nIn * Wh) nIn ((xwout Wh nIn
    (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0)).val (xletsReg nIn P1)
    (xwout Wh nIn (xletsProg nIn P1)) PT).val.2.2 oC (stageC srcTC Wh nIn WT nT (nIn + C.length) oT
    (relocWC Wh (nIn * Wh) nIn ((xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0)).val
    (xletsReg nIn P1) (xwout Wh nIn (xletsProg nIn P1)) PT).val.2.1 (xletsReg nIn P1)
    (xwout Wh nIn (xletsProg nIn P1)) PC).val.2.1
  have e : (xletsSize P1 + P1.length + (Wh + 1 + nIn * (Wh + 1) + xletsSize P1 * (60 * (Wh + 1) ^ 2) + 4) +
        1 + 9 * C.length + 5) * cB Z =
      (xletsSize P1 + P1.length) * cB Z + (Wh + 1 + nIn * (Wh + 1) + xletsSize P1 * (60 * (Wh + 1) ^ 2) +
        4) * cB Z + cB Z + C.length * (2 * (4 * cB Z)) + 4 * cB Z + C.length * cB Z + cB Z := by ring
  rw [e]
  omega

/-! ### The cost at the offsets that the assembly reaches

`asmC_cost_le` takes bounds `cT, cC, cR` on an appended stage at *every* wire offset; as `stageC`
adds its offset, no constant gives such a bound. The theorems below bound the three calls that the
assembly makes, at the offsets and previous outputs that it computes. -/

/-- The output wire and the next free wire of an appended stage. -/
theorem stageC_val_snd (srcVC : ℕ → Cnt ℕ) (Wh nIn W n2 base o2 o0 : ℕ) (reg1 : ℕ → ℕ)
    (out1 : ℕ → List ℕ) (P : List XE) :
    (stageC srcVC Wh nIn W n2 base o2 o0 reg1 out1 P).val.2 =
      (base + (xwcirc W n2 (xletsProg n2 P)).length,
        base + (xwcirc W n2 (xletsProg n2 P)).length + 1) := by
  rw [stageC_val (srcV := fun q => (srcVC q).val) (fun _ => rfl)]

/-- **The cost of the assembly at the reached offsets**: the first stage and the three appended
stages, called at the offsets `b₂ = n_in + |C₁|`, `b₃ = b₂ + |C_T| + 1`, `b₄ = b₃ + |C_C| + 1` with
the previous outputs `w₁`, `b₃ - 1`, `b₄ - 1`. -/
theorem asmC_cost_reached {Z : ℕ} {srcTC srcCC srcRC : ℕ → Cnt ℕ}
    {Wh nIn WT nT WC nC WR nR o1 oT oC oR : ℕ} {P1 PT PC PR : List XE} (hZ : Wh + 2 ≤ Z)
    (h16 : 16 < 2 ^ Z)
    (hB : nIn + xletsSize P1 + P1.length + nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length +
      Wh + nIn + 2 < 2 ^ Z)
    (hs : ∀ ins ∈ xletsProg nIn P1, xinsSmall Z Z ins)
    (hrd : ∀ g ∈ xwcirc Wh nIn (xletsProg nIn P1), ∀ i, readsW i g →
      i < nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    (hout : (xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0 <
      nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length) :
    (asmC srcTC srcCC srcRC Wh nIn WT nT WC nC WR nR o1 oT oC oR P1 PT PC PR).cost ≤
      (xletsSize P1 + P1.length + (Wh + 1 + nIn * (Wh + 1) + xletsSize P1 * (60 * (Wh + 1) ^ 2) + 4) +
        1 + 9 * (xwcirc Wh nIn (xletsProg nIn P1)).length + 5) * cB Z +
      (stageC srcTC Wh nIn WT nT (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length) oT
        (relocW Wh (nIn * Wh) nIn ((xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0))
        (xletsReg nIn P1) (xwout Wh nIn (xletsProg nIn P1)) PT).cost +
      (stageC srcCC Wh nIn WC nC (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length +
          (xwcirc WT nT (xletsProg nT PT)).length + 1) oC
        (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length)
        (xletsReg nIn P1) (xwout Wh nIn (xletsProg nIn P1)) PC).cost +
      (stageC srcRC Wh nIn WR nR (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length +
          (xwcirc WT nT (xletsProg nT PT)).length + 1 + (xwcirc WC nC (xletsProg nC PC)).length + 1) oR
        (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length +
          1 + (xwcirc WC nC (xletsProg nC PC)).length)
        (xletsReg nIn P1) (xwout Wh nIn (xletsProg nIn P1)) PR).cost := by
  have hxl := xwcirc_length Wh nIn (xletsProg nIn P1)
  set C := xwcirc Wh nIn (xletsProg nIn P1) with hCd
  have hlenP := xletsProg_length nIn P1
  have c1 := xletsProgC_cost_le (Z := Z) (nIn := nIn) P1 (by omega) (by omega)
  have c2 := xwcircC_cost_le (Z := Z) (Zc := Z) (W := Wh) (nIn := nIn) (xletsProg nIn P1) le_rfl hZ
    (by omega) h16 (by omega) (by omega) hs
  rw [hlenP] at c2
  have c3 := cN_le_cB (a := nIn) (b := Wh) (Z := Z) (by omega) (by omega)
  have c4 := mapRelocC_cost_le (σ := relocWC Wh (nIn * Wh) nIn) (c := 4 * cB Z) C (fun g hg i hi =>
    relocWC_cost_le (by omega) (by omega) (by have := hrd g hg i hi; omega)
      (by have := hrd g hg i hi; omega))
  have c5 := relocWC_cost_le (Z := Z) (W := Wh) (k := nIn * Wh) (K := nIn)
    (t := (xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0) (by omega) (by omega)
    (by omega) (by omega)
  have c6 := lenC_cost_le (Z := Z) (l := C) (by omega)
  have c7 := cN_le_cB (a := nIn) (b := C.length) (Z := Z) (by omega) (by omega)
  simp only [asmC, cost_bind, xletsProgC_val, xwcircC_val, mulN_cost, mulN_val, lenC_val, addN_cost,
    addN_val, cost_pure, ← hCd, relocWC_val, stageC_val_snd]
  have e : (xletsSize P1 + P1.length + (Wh + 1 + nIn * (Wh + 1) + xletsSize P1 * (60 * (Wh + 1) ^ 2) +
        4) + 1 + 9 * C.length + 5) * cB Z =
      (xletsSize P1 + P1.length) * cB Z + (Wh + 1 + nIn * (Wh + 1) + xletsSize P1 * (60 * (Wh + 1) ^ 2) +
        4) * cB Z + cB Z + C.length * (2 * (4 * cB Z)) + 4 * cB Z + C.length * cB Z + cB Z := by ring
  rw [e]
  omega

/-- **The cost of the assembly**, with each appended stage bounded by `stageC_cost_le` at the
offset the assembly reaches. The bounds `stageB` are those of `stageC_cost_le`. -/
theorem asmC_cost_stages {Z : ℕ} {srcTC srcCC srcRC : ℕ → Cnt ℕ} {srcT srcC srcR : ℕ → ℕ}
    {csT csC csR : ℕ} {Wh nIn WT nT WC nC WR nR o1 oT oC oR : ℕ} {P1 PT PC PR : List XE}
    (hZ : Wh + 2 ≤ Z) (h16 : 16 < 2 ^ Z)
    (hB : nIn + xletsSize P1 + P1.length + nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length +
      Wh + nIn + 2 < 2 ^ Z)
    (hs : ∀ ins ∈ xletsProg nIn P1, xinsSmall Z Z ins)
    (hrd : ∀ g ∈ xwcirc Wh nIn (xletsProg nIn P1), ∀ i, readsW i g →
      i < nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    (hout : (xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0 <
      nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    -- the terminal stage at `b₂`
    (hsvT : ∀ q, (srcTC q).val = srcT q) (hcsT : ∀ q < nT, (srcTC q).cost ≤ csT)
    (hZT : WT + 2 ≤ Z)
    (hBT : nT + xletsSize PT + PT.length + nT * WT + (xwcirc WT nT (xletsProg nT PT)).length +
      (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length) + nIn * Wh + Wh + WT + nIn + 2 < 2 ^ Z)
    (hsT : ∀ ins ∈ xletsProg nT PT, xinsSmall Z Z ins)
    (hrdT : ∀ g ∈ xwcirc WT nT (xletsProg nT PT), ∀ i, readsW i g →
      i < nT * WT + (xwcirc WT nT (xletsProg nT PT)).length)
    (houtT : (xwout WT nT (xletsProg nT PT) (xletsReg nT PT oT)).headD 0 <
      nT * WT + (xwcirc WT nT (xletsProg nT PT)).length)
    (hxT : ∀ t < nT * WT, ∀ x ∈ xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 (srcT (t / WT))),
      x + nIn < 2 ^ Z)
    -- the column stage at `b₃`
    (hsvC : ∀ q, (srcCC q).val = srcC q) (hcsC : ∀ q < nC, (srcCC q).cost ≤ csC)
    (hZC : WC + 2 ≤ Z)
    (hBC : nC + xletsSize PC + PC.length + nC * WC + (xwcirc WC nC (xletsProg nC PC)).length +
      (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length + 1) +
      nIn * Wh + Wh + WC + nIn + 2 < 2 ^ Z)
    (hsC : ∀ ins ∈ xletsProg nC PC, xinsSmall Z Z ins)
    (hrdC : ∀ g ∈ xwcirc WC nC (xletsProg nC PC), ∀ i, readsW i g →
      i < nC * WC + (xwcirc WC nC (xletsProg nC PC)).length)
    (houtC : (xwout WC nC (xletsProg nC PC) (xletsReg nC PC oC)).headD 0 <
      nC * WC + (xwcirc WC nC (xletsProg nC PC)).length)
    (hxC : ∀ t < nC * WC, ∀ x ∈ xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 (srcC (t / WC))),
      x + nIn < 2 ^ Z)
    -- the erasure stage at `b₄`
    (hsvR : ∀ q, (srcRC q).val = srcR q) (hcsR : ∀ q < nR, (srcRC q).cost ≤ csR)
    (hZR : WR + 2 ≤ Z)
    (hBR : nR + xletsSize PR + PR.length + nR * WR + (xwcirc WR nR (xletsProg nR PR)).length +
      (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length + 1 +
        (xwcirc WC nC (xletsProg nC PC)).length + 1) + nIn * Wh + Wh + WR + nIn + 2 < 2 ^ Z)
    (hsR : ∀ ins ∈ xletsProg nR PR, xinsSmall Z Z ins)
    (hrdR : ∀ g ∈ xwcirc WR nR (xletsProg nR PR), ∀ i, readsW i g →
      i < nR * WR + (xwcirc WR nR (xletsProg nR PR)).length)
    (houtR : (xwout WR nR (xletsProg nR PR) (xletsReg nR PR oR)).headD 0 <
      nR * WR + (xwcirc WR nR (xletsProg nR PR)).length)
    (hxR : ∀ t < nR * WR, ∀ x ∈ xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 (srcR (t / WR))),
      x + nIn < 2 ^ Z) :
    (asmC srcTC srcCC srcRC Wh nIn WT nT WC nC WR nR o1 oT oC oR P1 PT PC PR).cost ≤
      (xletsSize P1 + P1.length + (Wh + 1 + nIn * (Wh + 1) + xletsSize P1 * (60 * (Wh + 1) ^ 2) + 4) +
        1 + 9 * (xwcirc Wh nIn (xletsProg nIn P1)).length + 5) * cB Z +
      ((xletsSize PT + PT.length + (WT + 1 + nT * (WT + 1) + xletsSize PT * (60 * (WT + 1) ^ 2) + 4) +
        2 + nT * WT * (Wh + 8) + 7 * (xwcirc WT nT (xletsProg nT PT)).length + 5) * cB Z +
        nT * WT * csT) +
      ((xletsSize PC + PC.length + (WC + 1 + nC * (WC + 1) + xletsSize PC * (60 * (WC + 1) ^ 2) + 4) +
        2 + nC * WC * (Wh + 8) + 7 * (xwcirc WC nC (xletsProg nC PC)).length + 5) * cB Z +
        nC * WC * csC) +
      ((xletsSize PR + PR.length + (WR + 1 + nR * (WR + 1) + xletsSize PR * (60 * (WR + 1) ^ 2) + 4) +
        2 + nR * WR * (Wh + 8) + 7 * (xwcirc WR nR (xletsProg nR PR)).length + 5) * cB Z +
        nR * WR * csR) := by
  have h0 := asmC_cost_reached (srcTC := srcTC) (srcCC := srcCC) (srcRC := srcRC) (WT := WT) (nT := nT)
    (WC := WC) (nC := nC) (WR := WR) (nR := nR) (oT := oT) (oC := oC) (oR := oR) (PT := PT) (PC := PC)
    (PR := PR) hZ h16 hB hs hrd hout
  have hT := stageC_cost_le (Wh := Wh) (nIn := nIn) (base := nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    (o2 := oT) (o0 := relocW Wh (nIn * Wh) nIn ((xwout Wh nIn (xletsProg nIn P1)
      (xletsReg nIn P1 o1)).headD 0)) (reg1 := xletsReg nIn P1) (out1 := xwout Wh nIn (xletsProg nIn P1))
    hsvT hcsT hZT h16 (by omega) hsT hrdT houtT hxT
  have hC := stageC_cost_le (Wh := Wh) (nIn := nIn) (base := nIn + (xwcirc Wh nIn
      (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length + 1)
    (o2 := oC) (o0 := nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length +
      (xwcirc WT nT (xletsProg nT PT)).length) (reg1 := xletsReg nIn P1)
    (out1 := xwout Wh nIn (xletsProg nIn P1)) hsvC hcsC hZC h16 (by omega) hsC hrdC houtC hxC
  have hR := stageC_cost_le (Wh := Wh) (nIn := nIn) (base := nIn + (xwcirc Wh nIn
      (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length + 1 +
      (xwcirc WC nC (xletsProg nC PC)).length + 1)
    (o2 := oR) (o0 := nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length +
      (xwcirc WT nT (xletsProg nT PT)).length + 1 + (xwcirc WC nC (xletsProg nC PC)).length)
    (reg1 := xletsReg nIn P1) (out1 := xwout Wh nIn (xletsProg nIn P1)) hsvR hcsR hZR h16 (by omega)
    hsR hrdR houtR hxR
  omega

end GenX

end Refined

end LinearQuerySynthesis
