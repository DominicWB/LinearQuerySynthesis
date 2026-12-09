import LinearQuerySynthesis.Consistency.UniformQGen.W3j.Iface
import LinearQuerySynthesis.Refined.GenParH

/-!
* Naturality of the numbering `EOp.num` (lists, adjoints, circuits, relabelling, shift).
* The canonical numbering of the chain: the child's wires inside stage `i + 1` are the child's
  numbers shifted by the number `Enum.card (EWXE n p)` of encoder wires (`num_ιChL`).
* Counted copies (`adjNC`, `shiftNC`, `adjCC`), charged per written number.
* **`stageC`**, **`eoC`** (the levels), **`genA2G`** (the counted generator for any component
  generators `G: A2Gen`) and **`genA2G_val`**: its value is `oE n p`, the explicit chain `osE` and
  its three-call circuit in the canonical numbering, with its widths and wire lists.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen

/-! ### Naturality of the numbering -/

section NatL

variable {T : Type} {K : ℕ} {W W' : Type*}

theorem EG.adj_map' (f : W → W') (e : EG W) : (e.map f).adj = e.adj.map f := by
  cases e <;> rfl

theorem num_ofCirc (ν : W → ℕ) (c : ECirc W) :
    (EOps.ofCirc c : List (EOp T K W)).map (EOp.num ν) = ofCircN (ECirc.map ν c) := by
  simp only [EOps.ofCirc, ofCircN, ECirc.map, List.map_map]
  rfl

theorem num_adj (ν : W → ℕ) (l : List (EOp T K W)) :
    (EOps.adj l).map (EOp.num ν) = adjN (l.map (EOp.num ν)) := by
  simp only [EOps.adj, adjN, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun o _ => ?_
  cases o with
  | g e => simp only [Function.comp, EOp.adj, EOp.num, NOp.adj, EG.adj_map']
  | look t tgt => rfl

theorem num_map (ν : W' → ℕ) (f : W ↪ W') (o : EOp T K W) :
    EOp.num ν (EOp.map f o) = EOp.num (fun w => ν (f w)) o := by
  cases o with
  | g e => simp only [EOp.map, EOp.num, EG.map_map]; rfl
  | look t tgt => rfl

theorem num_shift (s : ℕ) (f : W → ℕ) (o : EOp T K W) :
    EOp.num (fun w => s + f w) o = NOp.shift s (EOp.num f o) := by
  cases o with
  | g e => simp only [EOp.num, NOp.shift, EG.map_map]; rfl
  | look t tgt => simp only [EOp.num, NOp.shift, List.map_ofFn]; rfl

theorem ecirc_map_adj (f : W → W') (c : ECirc W) :
    ECirc.map f (ECirc.adj c) = ECirc.adj (ECirc.map f c) := by
  simp only [ECirc.map, ECirc.adj, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  exact (EG.adj_map' f e).symm

theorem wsz_append (a b : List (NOp T)) : wsz (a ++ b) = wsz a + wsz b := by
  simp [wsz]

theorem wsz_adjN (l : List (NOp T)) : wsz (adjN l) = wsz l := by
  simp only [wsz, adjN, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun o _ => ?_
  cases o <;> rfl

theorem wsz_shiftN (s : ℕ) (l : List (NOp T)) : wsz (shiftN s l) = wsz l := by
  simp only [wsz, shiftN, List.map_map]
  congr 1
  refine List.map_congr_left fun o _ => ?_
  cases o <;> simp [NOp.shift, NOp.sz]

theorem wsz_ofCircN (c : ECirc ℕ) : wsz (ofCircN c : List (NOp T)) = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [wsz, ofCircN, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.length_cons]
    simp only [NOp.sz]
    ring

theorem sz_num_le [Fintype W] (ν : W → ℕ) (o : EOp T K W) :
    NOp.sz (EOp.num ν o) ≤ Fintype.card W + 3 := by
  cases o with
  | g e => simp [EOp.num, NOp.sz]
  | look t tgt =>
    have h := Fintype.card_le_of_embedding tgt
    simp only [Fintype.card_fin] at h
    simp only [EOp.num, NOp.sz, List.length_ofFn]
    omega

/-- **A numbered list has at most `card W + 3` numbers per entry.** -/
theorem wsz_num_le [Fintype W] (ν : W → ℕ) (l : List (EOp T K W)) :
    wsz (l.map (EOp.num ν)) ≤ (Fintype.card W + 3) * l.length := by
  induction l with
  | nil => simp [wsz]
  | cons o l ih =>
    simp only [wsz, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := sz_num_le ν o
    rw [Nat.mul_succ]
    omega

end NatL

/-! ### The canonical numbering of the chain -/

section Canon

variable (n p : ℕ)

/-- **The child's wires in stage `i + 1` are its numbers shifted by the encoder wires.** -/
theorem num_ιChL (i : ℕ) (w : WL n p i) :
    num (ιChL n p i w) = Enum.card (EWXE n p) + num w := by
  rcases w with x | q
  · rfl
  · show Enum.card (EWXE n p ⊕ WRE n p i) + num q = Enum.card (EWXE n p) + (Enum.card (WRE n p i) + num q)
    exact Nat.add_assoc _ _ _

theorem shift_child (i : ℕ) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) :
    eo.map (EOp.num fun w => num (ιChL n p i w)) =
      shiftN (Enum.card (EWXE n p)) (eo.map (EOp.num num)) := by
  simp only [shiftN, List.map_map]
  refine List.map_congr_left fun o _ => ?_
  simp only [Function.comp, num_ιChL]
  exact num_shift _ _ o

/-- **Stage `i + 1` of the chain, in its components** (`Explicit.stOpsXO`, `Explicit.stOpsG`). -/
theorem eoE_succ (i : ℕ) (hi : i + 1 ≤ Prm.J n) :
    eoE n p (i + 1) hi = ampE n p i (unInE n p i (c5E n p i) (c2E n p i)) ++
      (chE n p i (by omega) (eoE n p i (by omega)) ++
        (EOps.adj (ampE n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i))) ++
          permE n p i)) := rfl

/-- The circuit of Theorem A.2 before the compilation of its lookups. -/
noncomputable def topE : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n))) :=
  EOps.ofCirc (PcE n p) ++ (eoE n p (Prm.J n) le_rfl ++ EOps.ofCirc (ECirc.adj (PcE n p)))

theorem osE_eq : osE n p = ecompile (convE n p) (topE n p) := rfl

end Canon

/-! ### Counted copies -/

section Copy

variable {T : Type}

/-- **The adjoint of a written list, written** (one emission and one operation per number). -/
def adjNC (cm : CostIface) (b : ℕ) (l : List (NOp T)) : Exec.Cnt (List (NOp T)) :=
  ⟨adjN l, wsz l * unitC cm b 1⟩

/-- **A written list shifted by `s`, written** (one emission and one addition per number). -/
def shiftNC (cm : CostIface) (b s : ℕ) (l : List (NOp T)) : Exec.Cnt (List (NOp T)) :=
  ⟨shiftN s l, wsz l * unitC cm b 1⟩

/-- **The adjoint of a written circuit, written.** -/
def adjCC (cm : CostIface) (b : ℕ) (c : ECirc ℕ) : Exec.Cnt (ECirc ℕ) :=
  ⟨ECirc.adj c, 3 * c.length * unitC cm b 1⟩

@[simp] theorem adjNC_val (cm : CostIface) (b : ℕ) (l : List (NOp T)) :
    (adjNC cm b l).val = adjN l := rfl
@[simp] theorem adjNC_cost (cm : CostIface) (b : ℕ) (l : List (NOp T)) :
    (adjNC cm b l).cost = wsz l * unitC cm b 1 := rfl
@[simp] theorem shiftNC_val (cm : CostIface) (b s : ℕ) (l : List (NOp T)) :
    (shiftNC cm b s l).val = shiftN s l := rfl
@[simp] theorem shiftNC_cost (cm : CostIface) (b s : ℕ) (l : List (NOp T)) :
    (shiftNC cm b s l).cost = wsz l * unitC cm b 1 := rfl
@[simp] theorem adjCC_val (cm : CostIface) (b : ℕ) (c : ECirc ℕ) :
    (adjCC cm b c).val = ECirc.adj c := rfl
@[simp] theorem adjCC_cost (cm : CostIface) (b : ℕ) (c : ECirc ℕ) :
    (adjCC cm b c).cost = 3 * c.length * unitC cm b 1 := rfl

end Copy


/-!  ### The offsets of the stage numbering (`h0`, `h1`) -/

section Off

variable (n p : ℕ)

/--
 **`h0` at the canonical numbering**: the grid wires of stage `i + 1` are numbered
`K₁ + num g` (after the `K₁` index wires of the encoder).
-/
theorem phi5_num_inl (i : ℕ) (g : GridQ.GW (Prm.L n p) (fieldDeg n)) :
    (num (GenQX.phi5 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl g) : WL n p (i + 1))) =
      Prm.K₁ n p + num g := rfl

/-- `rOff` grows by the encoder wires of a stage. -/
theorem rOff_succ (i : ℕ) : rOff n p (i + 1) = Enum.card (EWXE n p) + rOff n p i := by
  show Enum.card (EWXE n p) + Enum.card (WRE n p i) + Enum.card (WPE n p) =
    Enum.card (EWXE n p) + (Enum.card (WRE n p i) + Enum.card (WPE n p))
  exact Nat.add_assoc _ _ _

/--
 **`h1` at the canonical numbering**: the reference wires of stage `i + 1` are numbered
`rOff n p (i + 1) + j`.
-/
theorem phi5_num_inr (i : ℕ) (j : Fin (GradG.gW (estar (Prm.L n p)))) :
    (num (GenQX.phi5 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inr j) : WL n p (i + 1))) =
      rOff n p (i + 1) + j := by
  show Enum.card (WRE n p (i + 1)) + (Enum.card (WPE n p) + (j : ℕ)) =
    Enum.card (WRE n p (i + 1)) + Enum.card (WPE n p) + j
  exact (Nat.add_assoc _ _ _).symm

/-- The reference wires of the top level are numbered `rOff n p J + num a`. -/
theorem qaE_num (a : QA (rCh n p) (Prm.L n p)) :
    (num (qaE (rCh n p) (Prm.L n p) (WRE n p (Prm.J n)) (WPE n p) a : WL n p (Prm.J n))) =
      rOff n p (Prm.J n) + num a := by
  show Enum.card (WRE n p (Prm.J n)) + (Enum.card (WPE n p) + num a) = _
  exact (Nat.add_assoc _ _ _).symm

end Off

/-! ### The counted generator -/

section Gen

variable (G : A2Gen) (cm : CostIface)

/--
 **The counted stage `i + 1`**, given the numbers `nm`, the exponents `es`, the offset `rq` of
the stage's reference wires and the child's numbered list `chN`: the cores of the transforms
(`c5XOC`, `c2XOC`, `c6XOC`, grid wires at `K₁ + num g`), the two encoders, their
amplification rounds, the adjoint of the output round, the child call on the shifted child, the
row permutation.
-/
def stageC (n p i : ℕ) (nm : Nums) (es : List ℕ) (rq : ℕ) (chN : List (NOp (TgE n))) :
    Exec.Cnt (List (NOp (TgE n))) := do
  let c5 ← c5XOC cm (wQ n p) nm.eE nm.nR es nm.k1 rq
  let c2 ← c2XOC cm (wQ n p) nm.eE nm.nR es nm.k1 rq
  let c6 ← c6XOC cm (wQ n p) nm.eE nm.nR es nm.k1 rq
  let ui ← G.unInC cm n p i c5 c2
  let uo ← G.unOutC cm n p i c5 c2 c6
  let ai ← G.ampC cm n p i ui
  let ao ← G.ampC cm n p i uo
  let aoA ← adjNC cm (wQ n p) ao
  let e ← shiftNC cm (wQ n p) nm.sE chN
  let ch ← G.chC cm n p i e
  let pm ← G.permC cm n p i
  pure (ai ++ (ch ++ (aoA ++ pm)))

/-- **The counted levels**, with the offset of their reference wires: the terminal (from its
coefficients `cf`), then one
charged addition (the offset) and one stage per level. -/
def eoC (n p : ℕ) (nm : Nums) (es : List ℕ) (cf : (ℤ × ℤ) × List (ℤ × ℤ)) :
    ℕ → Exec.Cnt (List (NOp (TgE n)) × ℕ)
  | 0 => do
    let e ← G.trmC cm n p cf
    pure (e, nm.rq0)
  | i + 1 => do
    let er ← eoC n p nm es cf i
    let rq ← addQ cm nm.sE er.2
    let l ← stageC G cm n p i nm es rq er.1
    pure (l, rq)

/--
 **Component-tariff assembly of Theorem A.2's circuit** (for the component generators `G`; calls `G.cfC n p` and `G.abC n p` separately and supplies `rCh n p`, `Prm.L n p` directly, whereas `U5I.coeffTablesC` in `U5Inst.lean` binds `schedParamsC` once and `LinearQuerySynthesis.Refined.RS.GenA2.genA2_machine_final` (`UniformQGen/D3/D3Final.lean:71`) proves the indexed-machine cost): the
numbers, the exponents of the grid (`Gen.PrmC.euLC`), the coefficients of the terminal, the levels, the coefficients and the
preparation of the reference (`prefC`, reference wires at `rOff n p J + num a`) and its
adjoint around the top level, the compilation of the lookups, the three-call circuit.
-/
def genA2G (n p : ℕ) : Exec.Cnt QOut := do
  let nm ← G.numsC cm n p
  let es ← Gen.PrmC.euLC nm.eL
  let cf ← G.cfC n p
  let er ← eoC G cm n p nm es cf (Prm.J n)
  let ab ← G.abC n p
  let pr ← prefC (rCh n p) (Prm.L n p) cm (wQ n p) ab (fun a => er.2 + num a)
  let prA ← adjCC cm (wQ n p) pr
  let os ← G.ecC cm n p (ofCircN pr ++ (er.1 ++ ofCircN prA))
  let o3 ← G.amp3C cm n p os
  pure ⟨os, o3, nm.width, nm.width3, nm.data, nm.addrIn, nm.resp⟩

/-! ### The value -/

theorem c5_val (n p i : ℕ) :
    (c5XOC cm (wQ n p) (numsE n p).eE (numsE n p).nR (eusL (Prm.L n p)) (numsE n p).k1
      (rOff n p (i + 1))).val = ECirc.map num (c5E n p i) :=
  c5XOC_val cm (wQ n p) (ν := (num : WL n p (i + 1) → ℕ)) (phi5_num_inl n p i) (phi5_num_inr n p i)

theorem c2_val (n p i : ℕ) :
    (c2XOC cm (wQ n p) (numsE n p).eE (numsE n p).nR (eusL (Prm.L n p)) (numsE n p).k1
      (rOff n p (i + 1))).val = ECirc.map num (c2E n p i) :=
  c2XOC_val cm (wQ n p) (ν := (num : WL n p (i + 1) → ℕ)) (phi5_num_inl n p i) (phi5_num_inr n p i)

theorem c6_val (n p i : ℕ) :
    (c6XOC cm (wQ n p) (numsE n p).eE (numsE n p).nR (eusL (Prm.L n p)) (numsE n p).k1
      (rOff n p (i + 1))).val = ECirc.map num (c6E n p i) :=
  c6XOC_val cm (wQ n p) (ν := (num : WL n p (i + 1) → ℕ)) (phi5_num_inl n p i) (phi5_num_inr n p i)

theorem stageC_val (n p i : ℕ) (hi : i + 1 ≤ Prm.J n) :
    (stageC G cm n p i (numsE n p) (eusL (Prm.L n p)) (rOff n p (i + 1))
        ((eoE n p i (by omega)).map (EOp.num num))).val =
      (eoE n p (i + 1) hi).map (EOp.num num) := by
  simp only [stageC, val_bind, val_pure, adjNC_val, shiftNC_val]
  rw [c5_val, c2_val, c6_val, G.unInC_val, G.unOutC_val, G.ampC_val, G.ampC_val,
    show (numsE n p).sE = Enum.card (EWXE n p) from rfl, ← shift_child,
    G.chC_val cm n p i (by omega), G.permC_val, eoE_succ n p i hi]
  simp only [List.map_append, num_adj]

theorem eoC_val (n p : ℕ) :
    ∀ (i : ℕ) (hi : i ≤ Prm.J n), (eoC G cm n p (numsE n p) (eusL (Prm.L n p)) (cfE n p) i).val =
      ((eoE n p i hi).map (EOp.num num), rOff n p i)
  | 0, _ => by
    simp only [eoC, val_bind, val_pure]
    rw [G.trmC_val]
    rfl
  | i + 1, hi => by
    simp only [eoC, val_bind, val_pure, addQ_val]
    rw [eoC_val n p i (by omega)]
    dsimp only
    rw [show (numsE n p).sE + rOff n p i = rOff n p (i + 1) from (rOff_succ n p i).symm,
      stageC_val G cm n p i hi]

/-- **The output of the generator**: the explicit chain `osE` and its three-call circuit
`amp3OpsP (dWE n p) (eRE n p) (osE n p)` in the canonical numbering `num` of the wires, the two
widths, the data, address and response wires. -/
noncomputable def oE (n p : ℕ) : QOut where
  ops := (osE n p).map (EOp.num num)
  ops3 := (amp3OpsP (dWE n p) (eRE n p) (osE n p)).map (EOp.num (num : XTop n p → ℕ))
  width := (numsE n p).width
  width3 := (numsE n p).width3
  data := (numsE n p).data
  addrIn := (numsE n p).addrIn
  resp := (numsE n p).resp

theorem topE_num (n p : ℕ) :
    (topE n p).map (EOp.num num) = ofCircN (ECirc.map num (PcE n p)) ++
      ((eoE n p (Prm.J n) le_rfl).map (EOp.num num) ++
        ofCircN (ECirc.adj (ECirc.map num (PcE n p)))) := by
  simp only [topE, List.map_append, num_ofCirc, ecirc_map_adj]

/-- The reference preparation written by the generator is `PcE` in the canonical numbering. -/
theorem pref_val (n p : ℕ) :
    (prefC (rCh n p) (Prm.L n p) cm (wQ n p) (abE (rCh n p) (estar (Prm.L n p)))
      (fun a => rOff n p (Prm.J n) + num a)).val = ECirc.map num (PcE n p) := by
  have href : (fun a => rOff n p (Prm.J n) + num a) =
      (num : WL n p (Prm.J n) → ℕ) ∘ qaE (rCh n p) (Prm.L n p) (WRE n p (Prm.J n)) (WPE n p) :=
    funext fun a => (qaE_num n p a).symm
  rw [href]
  exact PcC_val_num n p cm (wQ n p) num

/-- **The value of the generator** (for every family of component generators `G`). -/
theorem genA2G_val (n p : ℕ) : (genA2G G cm n p).val = oE n p := by
  have hes : (Gen.PrmC.euLC (numsE n p).eL).val = eusL (Prm.L n p) := Gen.PrmC.euLC_val _
  simp only [genA2G, val_bind, val_pure, adjCC_val]
  rw [G.numsC_val, hes, G.cfC_val, eoC_val G cm n p (Prm.J n) le_rfl]
  dsimp only
  rw [G.abC_val, pref_val, ← topE_num, G.ecC_val, ← osE_eq, G.amp3C_val]
  rfl

end Gen

end GenA2

end RS

end Refined

end LinearQuerySynthesis

