import LinearQuerySynthesis.Consistency.GenA2Core

/-! # Theorem A.2, generation: gate 5 of a stage on numbered wires (standalone check) -/

/-!
`Elem.g5C` (`Elem/StgAsm.lean`) is the grid Fourier transform of a stage: `L + 1` Fourier circuits
on `k` wires each, with one clean ancilla, built from the rotation words `wd` of the real angles
`±π/2^e`, and placed on the stage wires by two embeddings. It is a `noncomputable def`.

* `gridQftN`: a counted program (not `noncomputable`: Lean compiles it) that writes the gate list on
  wire numbers, from counted words `ws s e` for the angles `±π/2^e`.
* **`gridQftN_val`**: its value is the existing circuit `gridQft k L wd` relabelled by any injective
  `f` that is affine on the grid wires, when `wd` agrees with the words `ws` on the angles `±π/2^e`.
* **`g5C_gen`**: its value is the existing stage circuit `g5C pp k L mb Wch WP wd` in the numbering
  `num` (`Enum`) of the stage wires.
* **`gridQftN_cost_le`**: its cost in the interface `CostIface` is at most
  `k·A + L·(k·A + A) + (L + 1)·(k·(k·(2 C_w + (4 L_w + 4)·E + A) + E) + 57 k²·E)` for words of cost
  at most `C_w` and length at most `L_w` (`A = arith b`, `E = emit b`).
* `g5C_below`: every wire number written is below the number of stage wires `Enum.card (StWq …)`, hence below `2^b` when that number is at most `2^b` (the hypothesis `hcard` of `g5C_cost_le`).
-/

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

namespace GenQ

open Exec Gen

/-! ### The generators -/

section Gen

variable (cm : CostIface) (ws : Bool → ℕ → Cnt (List OG)) (b : ℕ)

/-- The controlled phase of angle `2π/2^e`: two controlled twirls, on the words of `±π/2^e`. -/
def cpN (c t a e : ℕ) : Cnt (ECirc ℕ) := do
  let V₁ ← ws false e
  let V₂ ← ws true e
  emitL cm b (ctwW c t V₁ ++ ctwW c a V₂)

/-- The controlled phases between `w` and the wires of the list, the first at exponent `e`. -/
def cpsN (w a : ℕ) : List ℕ → ℕ → Cnt (ECirc ℕ)
  | [], _ => pure []
  | v :: l, e => do
    let x ← cpN cm ws b w v a e
    let e' ← addQ cm e 1
    let y ← cpsN w a l e'
    pure (x ++ y)

/-- The Fourier circuit on the wires of the list (output bit-reversed). -/
def qftCN (a : ℕ) : List ℕ → Cnt (ECirc ℕ)
  | [] => pure []
  | w :: l => do
    let x ← qftCN a l
    let y ← cpsN cm ws b w a l 2
    let h ← emitL cm b [EG.H w]
    pure (x ++ y ++ h)

/-- The Fourier circuit with the bit reversal. -/
def qftSN (a : ℕ) (l : List ℕ) : Cnt (ECirc ℕ) := do
  let x ← qftCN cm ws b a l
  let y ← emitL cm b (RCirc.lower (revRC l))
  pure (x ++ y)

/-- The Fourier circuits of several registers. -/
def qftMN (a : ℕ) : List (List ℕ) → Cnt (ECirc ℕ)
  | [] => pure []
  | l :: ls => do
    let x ← qftMN a ls
    let y ← qftSN cm ws b a l
    pure (x ++ y)

/-- `L` consecutive blocks of `k` wire numbers from `u`. -/
def blocksN (k : ℕ) : ℕ → ℕ → Cnt (List (List ℕ))
  | _, 0 => pure []
  | u, L + 1 => do
    let l ← rangeQ cm u k
    let u' ← addQ cm u k
    let rest ← blocksN k u' L
    pure (l :: rest)

/-- **The grid Fourier circuit on numbered wires**: the first register on `o₀, …, o₀ + k - 1`, the
`L` others on `o₁ + i k + j`, the ancilla `a`. -/
def gridQftN (k L o₀ o₁ a : ℕ) : Cnt (ECirc ℕ) := do
  let l₀ ← rangeQ cm o₀ k
  let ls ← blocksN cm k o₁ L
  qftMN cm ws b a (l₀ :: ls)

end Gen

/-! ### The words -/

/-- The counted words `ws` are the words `wd` at the angles `±π/2^e`. -/
def WordsAt (ws : Bool → ℕ → Cnt (List OG)) (wd : ℝ → List OG) : Prop :=
  ∀ e : ℕ, (ws false e).val = wd (Real.pi / 2 ^ e) ∧ (ws true e).val = wd (-(Real.pi / 2 ^ e))

theorem cpAngle_half {m j : ℕ} (h : j ≤ m) : cpAngle m j / 2 = Real.pi / 2 ^ (m - j) := by
  have e : (2 : ℝ) ^ m = 2 ^ (m - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [cpAngle, e]
  field_simp

/-! ### The values -/

section Val

variable (cm : CostIface) {ws : Bool → ℕ → Cnt (List OG)} (b : ℕ) {wd : ℝ → List OG}
  (hw : WordsAt ws wd) {W : Type*} (f : W ⊕ Unit → ℕ)

include hw

theorem cpsN_val (w : W) : ∀ (l : List W) (e m : ℕ), e + l.length = m + 1 →
    (cpsN cm ws b (f (Sum.inl w)) (f (Sum.inr ())) (l.map (f ∘ Sum.inl)) e).val =
      ECirc.map f (cpsC wd w l m)
  | [], _, _, _ => rfl
  | v :: l, e, m, h => by
    rw [List.length_cons] at h
    have hj : l.length ≤ m := by omega
    have he : e = m - l.length := by omega
    have ih := cpsN_val w l (e + 1) m (by omega)
    simp only [List.map_cons, cpsN, val_bind, val_pure, addQ_val, cpN, emitL_val, ih, cpsC, cpC,
      map_append, ctwW_map, Function.comp_apply]
    rw [(hw e).1, (hw e).2, he, ← cpAngle_half hj, neg_div]

theorem qftCN_val : ∀ l : List W,
    (qftCN cm ws b (f (Sum.inr ())) (l.map (f ∘ Sum.inl))).val = ECirc.map f (qftC wd l)
  | [] => rfl
  | w :: l => by
    have ih := qftCN_val l
    have h2 := cpsN_val cm b hw f w l 2 (l.length + 1) (by omega)
    simp only [List.map_cons, qftCN, val_bind, val_pure, emitL_val, ih, qftC, map_append,
      Function.comp_apply] at h2 ⊢
    rw [h2]
    rfl

theorem qftSN_val [DecidableEq W] (hf : Function.Injective f) (l : List W) :
    (qftSN cm ws b (f (Sum.inr ())) (l.map (f ∘ Sum.inl))).val = ECirc.map f (qftS wd l) := by
  simp only [qftSN, val_bind, val_pure, emitL_val, qftCN_val cm b hw f l, qftS, map_append,
    RCirc.lower_map hf, RCirc.relabel, revRC_map, List.map_map]

theorem qftMN_val [DecidableEq W] (hf : Function.Injective f) : ∀ ls : List (List W),
    (qftMN cm ws b (f (Sum.inr ())) (ls.map (List.map (f ∘ Sum.inl)))).val =
      ECirc.map f (qftM wd ls)
  | [] => rfl
  | l :: ls => by
    simp only [List.map_cons, qftMN, val_bind, val_pure, qftMN_val hf ls,
      qftSN_val cm b hw f hf l, qftM, map_append]

end Val

theorem range'_eq_finRange_map (o k : ℕ) :
    List.range' o k = (List.finRange k).map fun j : Fin k => o + (j : ℕ) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_range']

theorem blocksN_val (cm : CostIface) (k : ℕ) : ∀ (L u : ℕ),
    (blocksN cm k u L).val = List.ofFn fun i : Fin L => List.range' (u + (i : ℕ) * k) k
  | 0, _ => rfl
  | L + 1, u => by
    simp only [blocksN, val_bind, val_pure, rangeQ_val, addQ_val, blocksN_val cm k L (u + k),
      List.ofFn_succ, Fin.val_zero, Nat.zero_mul, Nat.add_zero, Fin.val_succ]
    congr 2
    funext i
    congr 1
    ring

/-- **The generated list is the grid Fourier circuit in the numbering `f`.** -/
theorem gridQftN_val (cm : CostIface) {ws : Bool → ℕ → Cnt (List OG)} (b : ℕ) {wd : ℝ → List OG}
    (hw : WordsAt ws wd) {k L : ℕ} (f : (Fin k ⊕ (Fin L × Fin k)) ⊕ Unit → ℕ)
    (hf : Function.Injective f) {o₀ o₁ : ℕ}
    (h0 : ∀ j : Fin k, f (Sum.inl (Sum.inl j)) = o₀ + (j : ℕ))
    (h1 : ∀ (i : Fin L) (j : Fin k), f (Sum.inl (Sum.inr (i, j))) = o₁ + (i : ℕ) * k + (j : ℕ)) :
    (gridQftN cm ws b k L o₀ o₁ (f (Sum.inr ()))).val = ECirc.map f (gridQft k L wd) := by
  have e : (gridLists k L).map (List.map (f ∘ Sum.inl)) =
      List.range' o₀ k :: List.ofFn fun i : Fin L => List.range' (o₁ + (i : ℕ) * k) k := by
    simp only [gridLists, List.map_cons, List.map_map, List.map_ofFn, range'_eq_finRange_map]
    congr 1
    · exact List.map_congr_left fun j _ => h0 j
    · congr 1
      funext i
      simp only [Function.comp_apply, List.map_map]
      exact List.map_congr_left fun j _ => h1 i j
  have h := qftMN_val cm b hw f hf (gridLists k L)
  rw [e] at h
  simp only [gridQftN, val_bind, rangeQ_val, blocksN_val, gridQft]
  exact h

/-! ### The cost -/

theorem length_ctwW' {W : Type*} (c i : W) (V : List OG) :
    (ctwW c i V).length = 2 * V.length + 2 := by
  simp only [ctwW, onW, owAdj, List.length_append, List.length_singleton, List.length_map,
    List.length_reverse]
  omega

theorem RG.length_lower_le' {W : Type*} [DecidableEq W] (g : RG W) : g.lower.length ≤ 19 := by
  cases g with
  | X i => simp [RG.lower, xW]
  | CNOT c t => simp [RG.lower]
  | CCX a b t =>
    simp only [RG.lower]
    split_ifs <;> simp [ccxW, cczW, pairW, tripW]

theorem RCirc.length_lower_le' {W : Type*} [DecidableEq W] (c : RCirc W) :
    (RCirc.lower c).length ≤ 19 * c.length := by
  induction c with
  | nil => simp [RCirc.lower]
  | cons g c ih =>
    rw [RCirc.lower, List.flatMap_cons, List.length_append, ← RCirc.lower, List.length_cons]
    have := RG.length_lower_le' g
    omega

theorem length_shRC' {W : Type*} (w : W) : ∀ l : List W, (shRC w l).length = 3 * l.length
  | [] => rfl
  | v :: l => by
    rw [shRC, List.length_append, length_shRC' v l, List.length_cons]
    simp only [swapRC, List.length_cons, List.length_nil]; omega

theorem length_revRC_le' {W : Type*} : ∀ l : List W, (revRC l).length ≤ 3 * (l.length * l.length)
  | [] => le_rfl
  | w :: l => by
    rw [revRC, List.length_append, length_shRC', List.length_cons]
    have := length_revRC_le' l
    nlinarith

section Cost

variable (cm : CostIface) {ws : Bool → ℕ → Cnt (List OG)} {b M Cw Lw : ℕ}
  (hws : ∀ s e, e ≤ M → (ws s e).cost ≤ Cw ∧ (ws s e).val.length ≤ Lw)

include hws

theorem cpN_cost_le (c t a : ℕ) {e : ℕ} (he : e ≤ M) :
    (cpN cm ws b c t a e).cost ≤ 2 * Cw + (4 * Lw + 4) * cm.emit b := by
  obtain ⟨h1, h2⟩ := hws false e he
  obtain ⟨h3, h4⟩ := hws true e he
  simp only [cpN, cost_bind, emitL_cost, List.length_append, length_ctwW']
  have : (2 * (ws false e).val.length + 2 + (2 * (ws true e).val.length + 2)) * cm.emit b ≤
      (4 * Lw + 4) * cm.emit b := Nat.mul_le_mul_right _ (by omega)
  omega

theorem cpsN_cost_le (hb : 1 ≤ b) (hM : M < 2 ^ b) (w a : ℕ) : ∀ (l : List ℕ) (e : ℕ),
    e + l.length ≤ M + 1 →
      (cpsN cm ws b w a l e).cost ≤ l.length * (2 * Cw + (4 * Lw + 4) * cm.emit b + cm.arith b)
  | [], _, _ => by simp [cpsN]
  | v :: l, e, h => by
    rw [List.length_cons] at h
    have h1 := cpN_cost_le cm hws w v a (b := b) (e := e) (by omega)
    have h2 := addQ_cost_le cm (x := e) (y := 1) (b := b) (by omega) (Nat.one_lt_two_pow (by omega))
    have h3 := cpsN_cost_le hb hM w a l (e + 1) (by omega)
    simp only [cpsN, cost_bind, cost_pure, addQ_val, List.length_cons, Nat.add_zero]
    rw [Nat.succ_mul]
    omega

theorem qftCN_cost_le (hb : 1 ≤ b) (hM : M < 2 ^ b) (a : ℕ) : ∀ l : List ℕ, l.length ≤ M →
    (qftCN cm ws b a l).cost ≤
      l.length * (l.length * (2 * Cw + (4 * Lw + 4) * cm.emit b + cm.arith b) + cm.emit b)
  | [], _ => by simp [qftCN]
  | w :: l, h => by
    rw [List.length_cons] at h
    have h1 := qftCN_cost_le hb hM a l (by omega)
    have h2 := cpsN_cost_le cm hws hb hM w a l 2 (by omega)
    simp only [qftCN, cost_bind, cost_pure, emitL_cost, List.length_cons, List.length_nil,
      Nat.add_zero, Nat.zero_add, Nat.one_mul]
    generalize 2 * Cw + (4 * Lw + 4) * cm.emit b + cm.arith b = P at h1 h2 ⊢
    generalize cm.emit b = E at h1 ⊢
    generalize l.length = n at h1 h2 ⊢
    generalize (qftCN cm ws b a l).cost = c₁ at h1 ⊢
    generalize (cpsN cm ws b w a l 2).cost = c₂ at h2 ⊢
    nlinarith

/-- The bound for one Fourier circuit on `k` wires. -/
def qftB (cm : CostIface) (b Cw Lw k : ℕ) : ℕ :=
  k * (k * (2 * Cw + (4 * Lw + 4) * cm.emit b + cm.arith b) + cm.emit b) + 57 * (k * k) * cm.emit b

omit hws in
theorem length_lower_revRC_le (l : List ℕ) :
    (RCirc.lower (revRC l)).length ≤ 57 * (l.length * l.length) := by
  have h1 := RCirc.length_lower_le' (revRC l)
  have h2 := length_revRC_le' l
  omega

theorem qftSN_cost_le (hb : 1 ≤ b) (hM : M < 2 ^ b) (a : ℕ) (l : List ℕ) (h : l.length ≤ M) :
    (qftSN cm ws b a l).cost ≤ qftB cm b Cw Lw l.length := by
  have h1 := qftCN_cost_le cm hws hb hM a l h
  have h2 := Nat.mul_le_mul_right (cm.emit b) (length_lower_revRC_le l)
  simp only [qftSN, cost_bind, cost_pure, emitL_cost, Nat.add_zero, qftB]
  omega

theorem qftMN_cost_le (hb : 1 ≤ b) (hM : M < 2 ^ b) (a : ℕ) {k : ℕ} (hk : k ≤ M) :
    ∀ ls : List (List ℕ), (∀ l ∈ ls, l.length = k) →
      (qftMN cm ws b a ls).cost ≤ ls.length * qftB cm b Cw Lw k
  | [], _ => by simp [qftMN]
  | l :: ls, h => by
    have hl : l.length = k := h l List.mem_cons_self
    have h1 := qftMN_cost_le hb hM a hk ls fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    have h2 := qftSN_cost_le cm hws hb hM a l (by omega)
    rw [hl] at h2
    simp only [qftMN, cost_bind, cost_pure, List.length_cons, Nat.add_zero]
    rw [Nat.succ_mul]
    omega

omit hws in
theorem blocksN_cost_le (hb : 1 ≤ b) {k : ℕ} (hk : k < 2 ^ b) : ∀ (L u : ℕ), u + L * k < 2 ^ b →
    (blocksN cm k u L).cost ≤ L * (k * cm.arith b + cm.arith b)
  | 0, _, _ => by simp [blocksN]
  | L + 1, u, h => by
    rw [Nat.succ_mul] at h
    have h1 := rangeQ_cost_le cm hb u k (by omega)
    have h2 := addQ_cost_le cm (x := u) (y := k) (b := b) (by omega) hk
    have h3 := blocksN_cost_le hb hk L (u + k) (by omega)
    simp only [blocksN, cost_bind, cost_pure, addQ_val, Nat.add_zero]
    rw [Nat.succ_mul]
    omega

omit hws in
theorem blocksN_length (k : ℕ) : ∀ (L u : ℕ), (blocksN cm k u L).val.length = L ∧
    ∀ l ∈ (blocksN cm k u L).val, l.length = k := by
  intro L u
  rw [blocksN_val]
  refine ⟨List.length_ofFn, fun l hl => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  exact List.length_range'

/-- **The cost of generating the grid Fourier circuit.** -/
theorem gridQftN_cost_le (hb : 1 ≤ b) (hM : M < 2 ^ b) {k L o₀ o₁ : ℕ} (a : ℕ) (hk : k ≤ M)
    (h0 : o₀ + k ≤ 2 ^ b) (h1 : o₁ + L * k < 2 ^ b) :
    (gridQftN cm ws b k L o₀ o₁ a).cost ≤
      k * cm.arith b + L * (k * cm.arith b + cm.arith b) + (L + 1) * qftB cm b Cw Lw k := by
  have c1 := rangeQ_cost_le cm hb o₀ k h0
  have c2 := blocksN_cost_le cm hb (lt_of_le_of_lt hk hM) L o₁ h1
  obtain ⟨hlen, hall⟩ := blocksN_length cm k L o₁
  have c3 := qftMN_cost_le cm hws hb hM a hk ((rangeQ cm o₀ k).val :: (blocksN cm k o₁ L).val)
    (by
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · rw [rangeQ_val, List.length_range']
      · exact hall l hl)
  rw [List.length_cons, hlen] at c3
  simp only [gridQftN, cost_bind]
  omega

end Cost

/-! ### The stage circuit `g5C` -/

section Stage

variable (pp : PPar) (k L mb : ℕ) (Wch : Type) [Fintype Wch] [Enum Wch] (WP : Type) [Enum WP]

/-- The number of the ancilla of gate₅: the first wire of the stage pool. -/
def g5Anc : ℕ := Enum.card (StEW pp k L mb) + Enum.card Wch

/--
 **standalone check, value: the generated list is gate₅ of the stage on its numbered wires.** For
every word function `wd` that agrees with the counted words on the angles `±π/2^e`, the counted
program `gridQftN` returns the existing circuit `g5C pp k L mb Wch WP wd` with every wire replaced
by its number.
-/
theorem g5C_gen (cm : CostIface) {ws : Bool → ℕ → Cnt (List OG)} (b : ℕ) {wd : ℝ → List OG}
    (hw : WordsAt ws wd) :
    (gridQftN cm ws b k L pp.K₁ (pp.K₁ + k) (g5Anc pp k L mb Wch)).val =
      ECirc.map (num : StWq pp k L mb Wch WP → ℕ) (g5C pp k L mb Wch WP wd) := by
  rw [g5C, ECirc.map_map, ECirc.map_map]
  have hinj : Function.Injective ((num : StWq pp k L mb Wch WP → ℕ) ∘
      (ιEnc pp k L mb Wch WP) ∘ (gridPart k L (WI := Fin pp.K₁) (WT := Fin mb ⊕ Fin pp.K₁)
        (WC := Fin 1 ⊕ SW pp) (WR := SW pp) (WB := Fin 1)
        (pqU (pp := pp) (k := k) (L := L) (mb := mb) (Wch := Wch) (WP := WP) ()))) :=
    num_injective.comp ((ιEnc pp k L mb Wch WP).injective.comp (gridPart k L _).injective)
  exact gridQftN_val cm b hw _ hinj (o₀ := pp.K₁) (o₁ := pp.K₁ + k) (fun j => rfl) (fun i j => by
    show pp.K₁ + (k + ((j : ℕ) + k * (i : ℕ))) = pp.K₁ + k + (i : ℕ) * k + (j : ℕ)
    ring)

/--  **standalone check, width: every wire number written is below the number of stage wires.** -/
theorem g5C_below (cm : CostIface) {ws : Bool → ℕ → Cnt (List OG)} (b : ℕ) {wd : ℝ → List OG}
    (hw : WordsAt ws wd) :
    ∀ g ∈ (gridQftN cm ws b k L pp.K₁ (pp.K₁ + k) (g5Anc pp k L mb Wch)).val,
      EG.Below (Enum.card (StWq pp k L mb Wch WP)) g := by
  rw [g5C_gen pp k L mb Wch WP cm b hw]
  exact below_map num_lt _

/--
 **standalone check, cost: generating gate₅ of the stage.** With words of cost at most `C_w` and length
at most `L_w` for the exponents up to `k`, and `b` at least the bit length of the number of stage
wires, the cost is at most
`k·A + L·(k·A + A) + (L + 1)·(k·(k·(2 C_w + (4 L_w + 4)·E + A) + E) + 57 k²·E)`.
-/
theorem g5C_cost_le (cm : CostIface) {ws : Bool → ℕ → Cnt (List OG)} {b Cw Lw : ℕ}
    (hws : ∀ s e, e ≤ k → (ws s e).cost ≤ Cw ∧ (ws s e).val.length ≤ Lw) (hb : 1 ≤ b)
    (hcard : Enum.card (StWq pp k L mb Wch WP) ≤ 2 ^ b) :
    (gridQftN cm ws b k L pp.K₁ (pp.K₁ + k) (g5Anc pp k L mb Wch)).cost ≤
      k * cm.arith b + L * (k * cm.arith b + cm.arith b) + (L + 1) * qftB cm b Cw Lw k := by
  have hc : pp.K₁ + k + L * k + 1 ≤ Enum.card (StWq pp k L mb Wch WP) := by
    show pp.K₁ + k + L * k + 1 ≤ ((pp.K₁ + ((((k + L * k) + _) + _) + _)) + _) + ((1 + _) + _)
    omega
  refine gridQftN_cost_le cm hws hb (by omega) _ le_rfl (by omega) (by omega)

end Stage

/-! ### The program runs -/

/-- A toy word source (the empty word and `[H]`), to run the generator. -/
def wsToy : Bool → ℕ → Cnt (List OG) := fun s _ => ⟨if s then [OG.H] else [], 1⟩

/-- The gate list for `k = 2`, `L = 1`, wires `0, 1 | 2, 3`, ancilla `4`, evaluated by the kernel. -/
example : ((gridQftN CostIface.pkg wsToy 3 2 1 0 2 4).val.length,
    (gridQftN CostIface.pkg wsToy 3 2 1 0 2 4).cost) = (22, 576) := by decide

end GenQ

end Elem

end LinearQuerySynthesis
