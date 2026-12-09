import LinearQuerySynthesis.Consistency.UniformQGen.W3g.NumCore
import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-!
The top circuit of Theorem A.2 is `ecompile (Explicit.convA lw) os`: every gate of `os` on the
register wires, every lookup of tag `t` into the wires `tgt` replaced by one query between the
input gates of its site (`siteIn`: exchange the target with the word buffer, compute the address
`convA lw t`, prepare the response, Hadamards on the buffer) and the output gates (`siteOut`).

* **`siteInN`**, **`siteOutN`**, **`ecompN`**: the compilation on numbers, for numbered address
  computations `convN t`, buffer numbers `bufN` and response number `respN`. Computable.
* **`ecompile_num`**: for every injective numbering `ν` of the compiled wires, the numbered compiled
  circuit is `ecompN` of the numbered word circuit, the numbered address computations, the buffer
  numbers and the response number (any address computation `conv`).
* **`gateSN`**, **`srcAN`**, **`convAN`**, **`convA_num`**: the address computation of a lookup on
  numbers (constants: the bits of the tag; copies: the numbered local-field wires `lwN`), and its
  numbered image; **`ecompileConvA_num`**: the two together.
* **`ecompC`**, `ecompC_val`, **`ecompC_cost_le`**, `ecompCA_cost_le`: the counted generator, the
  counted word circuit then every written entry charged `emit b + c₀ arith b`; at most
  `|os| + looks(os) · 2 (19 (3 K + c) + 7 + K)` entries for address computations of at most `c`
  gates (`c = jW + 3 + locW` for `convA`).
-/


namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ SLC NumL WireA Bin

/-! ### The compilation on numbers -/

/-- **The input gates of a site, on numbers**: exchange the target `tgtN` with the buffer `bufN`,
the address computation `convN`, the response preparation, the Hadamards on the buffer. -/
def siteInN (convN : RCirc ℕ) (bufN tgtN : List ℕ) (respN : ℕ) : ECirc ℕ :=
  RCirc.lower (swapsRC (bufN.zip tgtN) ++ convN) ++ (xW respN ++ [EG.H respN]) ++ hLayer bufN

/-- **The output gates of a site, on numbers.** -/
def siteOutN (convN : RCirc ℕ) (bufN tgtN : List ℕ) (respN : ℕ) : ECirc ℕ :=
  hLayer bufN ++ (EG.H respN :: xW respN) ++
    RCirc.lower (RCirc.rev (swapsRC (bufN.zip tgtN) ++ convN))

/-- **The compiled circuit on numbers**: a gate is kept; a lookup of tag `t` into the wires `tgtN`
becomes the input gates of its site, one query on the response wire, the output gates. -/
def ecompN {T : Type} (convN : T → RCirc ℕ) (bufN : List ℕ) (respN : ℕ) :
    List (NOp T) → List (NOp Unit)
  | [] => []
  | .g e :: os => .g e :: ecompN convN bufN respN os
  | .look t tgtN :: os => nofCirc (siteInN (convN t) bufN tgtN respN) ++
      (.look () [respN] :: nofCirc (siteOutN (convN t) bufN tgtN respN)) ++
        ecompN convN bufN respN os

/-! ### Naturality -/

theorem zip_ofFn' {α β : Type*} {m : ℕ} (f : Fin m → α) (g : Fin m → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.ofFn_eq_map, List.zip_map']

section Nat

variable {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {A : Type*} [DecidableEq A] [Fintype A]

omit [DecidableEq W] [Fintype W] [DecidableEq A] [Fintype A] in
theorem map_sitePairs (ν : CW W K A → ℕ) (tgt : Fin K ↪ W) :
    (sitePairs (A := A) tgt).map (Prod.map ν ν) =
      (List.ofFn fun k => ν (bufW K A k)).zip (List.ofFn fun k => ν (Sum.inl (tgt k))) := by
  rw [zip_ofFn', sitePairs, List.map_ofFn]
  rfl

omit [DecidableEq W] [Fintype W] [DecidableEq A] [Fintype A] in
theorem map_siteRC (ν : CW W K A → ℕ) (conv : RCirc (CW W K A)) (tgt : Fin K ↪ W) :
    (siteRC conv tgt).map (RG.map ν) =
      swapsRC ((List.ofFn fun k => ν (bufW K A k)).zip (List.ofFn fun k => ν (Sum.inl (tgt k)))) ++
        conv.map (RG.map ν) := by
  rw [siteRC, List.map_append, GenQX.swapsRC_map, map_sitePairs]

omit [DecidableEq W] [Fintype W] [DecidableEq A] [Fintype A] in
theorem map_hBuf (ν : CW W K A → ℕ) :
    ECirc.map ν (hBuf W K A) = hLayer (List.ofFn fun k => ν (bufW K A k)) := by
  simp only [hBuf, hLayer, bufList, ECirc.map, List.map_ofFn]
  rfl

omit [Fintype W] [Fintype A] in
theorem map_siteIn {ν : CW W K A → ℕ} (hν : Function.Injective ν) (conv : RCirc (CW W K A))
    (tgt : Fin K ↪ W) :
    ECirc.map ν (Elem.siteIn conv tgt) =
      siteInN (conv.map (RG.map ν)) (List.ofFn fun k => ν (bufW K A k))
        (List.ofFn fun k => ν (Sum.inl (tgt k))) (ν (respW W K A)) := by
  rw [Elem.siteIn, siteInN, map_append, map_append, RCirc.lower_map hν, map_siteRC, map_hBuf]
  rfl

omit [Fintype W] [Fintype A] in
theorem map_siteOut {ν : CW W K A → ℕ} (hν : Function.Injective ν) (conv : RCirc (CW W K A))
    (tgt : Fin K ↪ W) :
    ECirc.map ν (Elem.siteOut conv tgt) =
      siteOutN (conv.map (RG.map ν)) (List.ofFn fun k => ν (bufW K A k))
        (List.ofFn fun k => ν (Sum.inl (tgt k))) (ν (respW W K A)) := by
  rw [Elem.siteOut, siteOutN, map_append, map_append, RCirc.lower_map hν, map_hBuf, RCirc.rev,
    RCirc.rev, List.map_reverse, map_siteRC]
  rfl

omit [Fintype W] [Fintype A] in
/-- **The numbered compiled circuit is the compilation on numbers**, for every injective numbering
`ν` of the compiled wires and every address computation `conv`. -/
theorem ecompile_num {T : Type} {ν : CW W K A → ℕ} (hν : Function.Injective ν)
    (conv : T → RCirc (CW W K A)) :
    ∀ os : List (EOp T K W), (ecompile conv os).map (EOp.num ν) =
      ecompN (fun t => (conv t).map (RG.map ν)) (List.ofFn fun k => ν (bufW K A k))
        (ν (respW W K A)) (os.map (EOp.num (ν ∘ Sum.inl)))
  | [] => rfl
  | .g e :: os => by
    rw [ecompile, List.map_cons, List.map_cons, ecompile_num hν conv os]
    simp only [EOp.num, EG.map_map, ecompN]
  | .look t tgt :: os => by
    rw [ecompile, List.map_append, List.map_append, List.map_cons, map_num_ofCirc,
      map_num_ofCirc, map_siteIn hν, map_siteOut hν, ecompile_num hν conv os, List.map_cons]
    simp only [EOp.num, ecompN, List.ofFn_succ, List.ofFn_zero]
    rfl

end Nat

/-! ### The address computation of a lookup on numbers -/

/-- The gate writing a source on the address wire numbered `aN`: `X` for the constant `1`, nothing
for `0`, a CNOT from the wire numbered `w` for a copy. -/
def gateSN (aN : ℕ) : ZMod 2 ⊕ ℕ → RCirc ℕ
  | .inl b => if b = 1 then [RG.X aN] else []
  | .inr w => [RG.CNOT w aN]

section Addr

variable {n p r : ℕ}

/-- **The source of an address bit, on numbers** (`srcA` with the numbered local-field wires
`lwN`): the bits of the depth and of the kind of the tag, then the copies. -/
def srcAN (lwN : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option ℕ)
    (t : Fin (Prm.J n + 1) × Fin 8) (i : AW n p) : ZMod 2 ⊕ ℕ :=
  if (i : ℕ) < OW.jW n then .inl (nbit t.1 i)
  else if h2 : (i : ℕ) < OW.jW n + 3 then .inl (nbit t.2 (i - OW.jW n))
  else (lwN t ⟨i - (OW.jW n + 3), by have := i.2; omega⟩).elim (.inl 0) .inr

variable (n p) in
/-- **The address computation of a lookup, on numbers**: the address wires in increasing order
(`Explicit.convA`), the address wire `a` numbered `auxN a`. -/
def convAN (lwN : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option ℕ) (auxN : AW n p → ℕ)
    (t : Fin (Prm.J n + 1) × Fin 8) : RCirc ℕ :=
  (List.finRange (OW.jW n + 3 + OW.locW n p)).flatMap fun a => gateSN (auxN a) (srcAN lwN t a)

variable {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP] {K : ℕ}

omit [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP] in
theorem map_gateS (ν : CW (WR ⊕ WP) K (AW n p) → ℕ) (a : AW n p) (s : ZMod 2 ⊕ (WR ⊕ WP)) :
    (gateS (K := K) a s).map (RG.map ν) =
      gateSN (ν (auxW K a)) (Sum.map id (fun w => ν (Sum.inl w)) s) := by
  rcases s with b | w
  · simp only [gateS, gateSN, Sum.map_inl, id]
    split_ifs <;> rfl
  · rfl

omit [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP] in
theorem map_srcA (ν : CW (WR ⊕ WP) K (AW n p) → ℕ)
    (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) (i : AW n p) :
    Sum.map id (fun w => ν (Sum.inl w)) (srcA (WP := WP) lw t i) =
      srcAN (fun t u => (lw t u).map fun w => ν (Sum.inl (Sum.inl w))) t i := by
  unfold srcA srcAN
  split_ifs
  · rfl
  · rfl
  · dsimp only
    cases lw t ⟨i - (OW.jW n + 3), by have := i.2; omega⟩ <;> rfl

omit [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP] in
/-- **The numbered address computation of `Explicit.convA` is `convAN`** of the numbered
local-field wires and address wires (no injectivity needed). -/
theorem convA_num (ν : CW (WR ⊕ WP) (OW.KM n p r) (AW n p) → ℕ)
    (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) :
    (Explicit.convA (r := r) (WP := WP) lw t).map (RG.map ν) =
      convAN n p (fun t u => (lw t u).map fun w => ν (Sum.inl (Sum.inl w)))
        (fun a => ν (auxW (OW.KM n p r) a)) t := by
  rw [Explicit.convA, setRC, List.map_flatMap, convAN]
  refine List.flatMap_congr fun a _ => ?_
  rw [map_gateS, map_srcA]

omit [Fintype WR] [Fintype WP] in
/-- **The numbered top compilation**: `ecompile (Explicit.convA lw)` on numbers. -/
theorem ecompileConvA_num (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    {ν : CW (WR ⊕ WP) (OW.KM n p r) (AW n p) → ℕ} (hν : Function.Injective ν)
    (os : List (EOp (Fin (Prm.J n + 1) × Fin 8) (OW.KM n p r) (WR ⊕ WP))) :
    (ecompile (Explicit.convA (r := r) (WP := WP) lw) os).map (EOp.num ν) =
      ecompN (convAN n p (fun t u => (lw t u).map fun w => ν (Sum.inl (Sum.inl w)))
          (fun a => ν (auxW (OW.KM n p r) a)))
        (List.ofFn fun k => ν (bufW (OW.KM n p r) (AW n p) k))
        (ν (respW (WR ⊕ WP) (OW.KM n p r) (AW n p))) (os.map (EOp.num (ν ∘ Sum.inl))) := by
  rw [ecompile_num hν]
  congr 1
  funext t
  exact convA_num ν lw t

end Addr

/-! ### Lengths -/

theorem length_gateSN_le (aN : ℕ) (s : ZMod 2 ⊕ ℕ) : (gateSN aN s).length ≤ 1 := by
  rcases s with b | w
  · show (if b = 1 then [RG.X aN] else []).length ≤ 1
    split_ifs <;> simp
  · simp [gateSN]

theorem length_convAN_le {n p : ℕ} (lwN : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option ℕ)
    (auxN : AW n p → ℕ) (t : Fin (Prm.J n + 1) × Fin 8) :
    (convAN n p lwN auxN t).length ≤ OW.jW n + 3 + OW.locW n p := by
  unfold convAN
  have : ∀ l : List (AW n p),
      (l.flatMap fun a => gateSN (auxN a) (srcAN lwN t a)).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := length_gateSN_le (auxN a) (srcAN lwN t a)
      omega
  exact (this _).trans (le_of_eq (List.length_finRange))

theorem length_swapsRC' (l : List (ℕ × ℕ)) : (swapsRC l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [swapsRC, List.flatMap_cons, List.length_append, ← swapsRC, ih, List.length_cons]
    simp only [swapRC, List.length_cons, List.length_nil]
    omega

theorem length_siteInN_le (convN : RCirc ℕ) (bufN tgtN : List ℕ) (respN : ℕ) :
    (siteInN convN bufN tgtN respN).length ≤ 19 * (3 * bufN.length + convN.length) + 7 +
      bufN.length := by
  have h := RCirc.length_lower_le' (swapsRC (bufN.zip tgtN) ++ convN)
  rw [List.length_append, length_swapsRC', List.length_zip] at h
  have hm : min bufN.length tgtN.length ≤ bufN.length := min_le_left _ _
  simp only [siteInN, List.length_append, length_xW, hLayer, List.length_map,
    List.length_singleton]
  have : 19 * (3 * min bufN.length tgtN.length + convN.length) ≤
      19 * (3 * bufN.length + convN.length) := by omega
  omega

theorem length_siteOutN_le (convN : RCirc ℕ) (bufN tgtN : List ℕ) (respN : ℕ) :
    (siteOutN convN bufN tgtN respN).length ≤ 19 * (3 * bufN.length + convN.length) + 7 +
      bufN.length := by
  have h := RCirc.length_lower_le' (RCirc.rev (swapsRC (bufN.zip tgtN) ++ convN))
  rw [RCirc.rev, List.length_reverse, List.length_append, length_swapsRC', List.length_zip] at h
  have hm : min bufN.length tgtN.length ≤ bufN.length := min_le_left _ _
  simp only [siteOutN, RCirc.rev, List.length_append, length_xW, hLayer, List.length_map,
    List.length_cons]
  have : 19 * (3 * min bufN.length tgtN.length + convN.length) ≤
      19 * (3 * bufN.length + convN.length) := by omega
  omega

/-- **The length of the compilation on numbers**: every entry, and `2 (19 (3 K + c) + 7 + K)` more
per lookup, for address computations of at most `c` gates and `K = |bufN|`. -/
theorem length_ecompN_le {T : Type} {convN : T → RCirc ℕ} {c : ℕ}
    (hc : ∀ t, (convN t).length ≤ c) (bufN : List ℕ) (respN : ℕ) :
    ∀ os : List (NOp T), (ecompN convN bufN respN os).length ≤
      os.length + nlooks os * (2 * (19 * (3 * bufN.length + c) + 7 + bufN.length))
  | [] => by simp [ecompN]
  | .g e :: os => by
    have := length_ecompN_le hc bufN respN os
    simp only [ecompN, List.length_cons, nlooks]
    omega
  | .look t tgtN :: os => by
    have h0 := length_ecompN_le hc bufN respN os
    have h1 := length_siteInN_le (convN t) bufN tgtN respN
    have h2 := length_siteOutN_le (convN t) bufN tgtN respN
    have h3 := hc t
    have h4 : 19 * (3 * bufN.length + (convN t).length) ≤ 19 * (3 * bufN.length + c) := by omega
    simp only [ecompN, List.length_append, List.length_cons, length_nofCirc, nlooks]
    rw [Nat.add_mul]
    omega

/-! ### The counted generator -/

/-- **The counted compilation**: the counted word circuit `osC`, then the written compiled circuit,
`emit b + c₀ arith b` per entry (`c₀`: the arithmetic of one entry: the bit of a tag for an address
constant, the positions of a site). -/
def ecompC {T : Type} (cm : CostIface) (b c₀ : ℕ) (osC : Exec.Cnt (List (NOp T)))
    (convN : T → RCirc ℕ) (bufN : List ℕ) (respN : ℕ) : Exec.Cnt (List (NOp Unit)) :=
  emitAfter cm b c₀ osC (ecompN convN bufN respN)

theorem ecompC_val {T : Type} (cm : CostIface) (b c₀ : ℕ) (osC : Exec.Cnt (List (NOp T)))
    (convN : T → RCirc ℕ) (bufN : List ℕ) (respN : ℕ) :
    (ecompC cm b c₀ osC convN bufN respN).val = ecompN convN bufN respN osC.val := rfl

theorem ecompC_cost_le {T : Type} (cm : CostIface) (b c₀ : ℕ) (osC : Exec.Cnt (List (NOp T)))
    {convN : T → RCirc ℕ} {c : ℕ} (hc : ∀ t, (convN t).length ≤ c) (bufN : List ℕ)
    (respN : ℕ) :
    (ecompC cm b c₀ osC convN bufN respN).cost ≤ osC.cost +
      (osC.val.length + nlooks osC.val * (2 * (19 * (3 * bufN.length + c) + 7 + bufN.length))) *
        (cm.emit b + c₀ * cm.arith b) :=
  emitAfter_cost_le cm b c₀ osC _ (length_ecompN_le hc bufN respN osC.val)

section Top

variable {n p r : ℕ} {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]

omit [Fintype WR] [Fintype WP] in
/-- **The value of the counted top compilation is the numbered `ecompile (Explicit.convA lw) os`**,
when the counted input is the numbered word circuit. -/
theorem ecompCA_val_num (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    {ν : CW (WR ⊕ WP) (OW.KM n p r) (AW n p) → ℕ} (hν : Function.Injective ν)
    (os : List (EOp (Fin (Prm.J n + 1) × Fin 8) (OW.KM n p r) (WR ⊕ WP))) (cm : CostIface)
    (b c₀ : ℕ) (osC : Exec.Cnt (List (NOp (Fin (Prm.J n + 1) × Fin 8))))
    (hos : osC.val = os.map (EOp.num (ν ∘ Sum.inl))) :
    (ecompC cm b c₀ osC (convAN n p (fun t u => (lw t u).map fun w => ν (Sum.inl (Sum.inl w)))
        (fun a => ν (auxW (OW.KM n p r) a)))
      (List.ofFn fun k => ν (bufW (OW.KM n p r) (AW n p) k))
      (ν (respW (WR ⊕ WP) (OW.KM n p r) (AW n p)))).val =
      (ecompile (Explicit.convA (r := r) (WP := WP) lw) os).map (EOp.num ν) := by
  rw [ecompC_val, hos, ecompileConvA_num lw hν]

/-- **The cost of the counted top compilation**: the counted word circuit, and at most
`|os| + looks(os) · 2 (19 (3 KM + jW + 3 + locW) + 7 + KM)` written entries. -/
theorem ecompCA_cost_le (cm : CostIface) (b c₀ : ℕ)
    (osC : Exec.Cnt (List (NOp (Fin (Prm.J n + 1) × Fin 8))))
    (lwN : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option ℕ) (auxN : AW n p → ℕ)
    (bufN : List ℕ) (respN : ℕ) :
    (ecompC cm b c₀ osC (convAN n p lwN auxN) bufN respN).cost ≤ osC.cost +
      (osC.val.length + nlooks osC.val *
        (2 * (19 * (3 * bufN.length + (OW.jW n + 3 + OW.locW n p)) + 7 + bufN.length))) *
        (cm.emit b + c₀ * cm.arith b) :=
  ecompC_cost_le cm b c₀ osC (length_convAN_le lwN auxN) bufN respN

end Top

end GenA2

end RS

end Refined

end LinearQuerySynthesis

