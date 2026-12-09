/-
* `∀ x u, sel (addrOf x) u = x (aw u)`: bit `u` of the address of a query is the value of the wire
  `aw u`; `aw` is an embedding, so the `OW.width n p r` address wires are pairwise distinct wires of
  the circuit and are counted in `Fintype.card (CW W K A)`;
* `∀ u, aw u ≠ respW W K A`: no address wire is the response wire;
* every operation of `os` is an elementary gate or the lookup `EOp.look (respEmb W K A)`.

Endpoints: `refined_wire_compiled_addr`, `refined_wire_compiled_ref_addr`,
`refined_wire_channel_addr`, `refined_wire_sharp_addr`, `refined_wire_sharp_channel_addr`,
`refined_wire_final_addr`; each old statement is the corollary `<name>_of_addr`.
-/
import LinearQuerySynthesis.Refined.LinW
import LinearQuerySynthesis.Refined.FinW

/-!
# Theorem A.2: every query reads its address from wires of the circuit

* `Refined.RS.refined_wire_compiled_addr`, `refined_wire_compiled_ref_addr`, `refined_wire_channel_addr`,
  `refined_wire_sharp_addr`, `refined_wire_sharp_channel_addr`, `refined_wire_final_addr`: the endpoints
  of the refined wire route with the clause of Theorem A.2 "total qubits including the oracle input register": each
  query XORs the oracle bit into the one response wire and reads its address from `OW.width` pairwise
  distinct wires of the circuit, none of them the response wire. The package endpoints are the
  `..._of_addr` corollaries.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-! ### New: the address wires -/

section AddrWires

theorem append_wire {X : Type*} {a b : ℕ} (x : X → ZMod 2) (f : Fin a → X) (g : Fin b → X)
    (u : Fin (a + b)) :
    Fin.append (fun i => x (f i)) (fun j => x (g j)) u = x (Fin.append f g u) := by
  induction u using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.append_left]
  | right j => rw [Fin.append_right, Fin.append_right]

theorem append_injective {X : Type*} {a b : ℕ} {f : Fin a → X} {g : Fin b → X}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) :
    Function.Injective (Fin.append f g) := by
  intro u v h
  induction u using Fin.addCases with
  | left i =>
    induction v using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left] at h; rw [hf h]
    | right j => rw [Fin.append_left, Fin.append_right] at h; exact absurd h (hfg i j)
  | right i =>
    induction v using Fin.addCases with
    | left j => rw [Fin.append_right, Fin.append_left] at h; exact absurd h.symm (hfg j i)
    | right j => rw [Fin.append_right, Fin.append_right] at h; rw [hg h]

theorem append_ne {X : Type*} {a b : ℕ} {f : Fin a → X} {g : Fin b → X} {y : X}
    (hf : ∀ i, f i ≠ y) (hg : ∀ j, g j ≠ y) (u : Fin (a + b)) : Fin.append f g u ≠ y := by
  induction u using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hf i
  | right j => rw [Fin.append_right]; exact hg j

/-- Every operation of a compiled circuit is an elementary gate or the query into the response
wire. -/
theorem mem_ecompile_look {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {A : Type*}
    [DecidableEq A] [Fintype A] {T : Type*} (conv : T → RCirc (CW W K A)) :
    ∀ (os : List (EOp T K W)) (o : EOp Unit 1 (CW W K A)), o ∈ ecompile conv os →
      (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W K A)
  | [], o, h => by simp [ecompile] at h
  | .g e :: os, o, h => by
    rw [ecompile, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl ⟨_, rfl⟩
    · exact mem_ecompile_look conv os o h
  | .look t tgt :: os, o, h => by
    rw [ecompile, List.mem_append, List.mem_append, List.mem_cons] at h
    rcases h with (h | rfl | h) | h
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
      exact Or.inl ⟨e, rfl⟩
    · exact Or.inr rfl
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
      exact Or.inl ⟨e, rfl⟩
    · exact mem_ecompile_look conv os o h

variable {n p : ℕ} (r : ℕ)

variable {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]

/-- The wire of the register that holds bit `v` of the history. -/
noncomputable def histWire (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR)
    (v : Fin (Prm.J n * OW.gW n p)) : CW (WR ⊕ WP) (OW.KM n p r) (AW n p) :=
  Sum.inl (Sum.inl (hw (Prm.J n - v / OW.gW n p)
    ((σG (Prm.L n p) (fieldDeg n)).symm ⟨v % OW.gW n p, Nat.mod_lt _ (gW_pos_of v.2)⟩)))

/-- **The address wires of a query**: the word buffer, the address wires and the history wires of
the register, in the order of the address of `OW.oracleBitWire`. -/
noncomputable def awA (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR) :
    Fin (OW.width n p r) → CW (WR ⊕ WP) (OW.KM n p r) (AW n p) :=
  Fin.append (bufW (W := WR ⊕ WP) (OW.KM n p r) (AW n p))
    (Fin.append (auxW (W := WR ⊕ WP) (OW.KM n p r)) (histWire (WP := WP) r hw))

/-- **Bit `u` of the address of a query is the value of the wire `awA u`.** -/
theorem selA_wire (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR)
    (x : St (CW (WR ⊕ WP) (OW.KM n p r) (AW n p))) (u : Fin (OW.width n p r)) :
    selA r hw (addrOf x) u = x (awA (WP := WP) r hw u) := by
  have key : ∀ u : Fin (OW.KM n p r + (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p)),
      Fin.append (fun k => x (bufW (W := WR ⊕ WP) (OW.KM n p r) (AW n p) k))
        (Fin.append (fun a => x (auxW (W := WR ⊕ WP) (OW.KM n p r) a))
          (fun v => x (histWire (WP := WP) r hw v))) u =
        x (Fin.append (bufW (W := WR ⊕ WP) (OW.KM n p r) (AW n p))
          (Fin.append (auxW (W := WR ⊕ WP) (OW.KM n p r)) (histWire (WP := WP) r hw)) u) := by
    intro u
    rw [← append_wire x, ← funext (append_wire x _ _)]
  exact key u

/-- **The address wires are pairwise distinct** when the history wires are. -/
theorem awA_injective (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR)
    (hinj : ∀ l l' g g', 1 ≤ l → l ≤ Prm.J n → 1 ≤ l' → l' ≤ Prm.J n → hw l g = hw l' g' →
      l = l' ∧ g = g') :
    Function.Injective (awA (WP := WP) r hw) := by
  have hH : Function.Injective (histWire (WP := WP) (n := n) (p := p) r hw) := by
    intro v v' h
    have hg := gW_pos_of v.2
    have hq : (v : ℕ) / OW.gW n p < Prm.J n := (Nat.div_lt_iff_lt_mul hg).2 v.2
    have hq' : (v' : ℕ) / OW.gW n p < Prm.J n := (Nat.div_lt_iff_lt_mul hg).2 v'.2
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ (by omega) (Nat.sub_le _ _) (by omega) (Nat.sub_le _ _)
      (Sum.inl_injective (Sum.inl_injective h))
    have h3 : (v : ℕ) % OW.gW n p = (v' : ℕ) % OW.gW n p :=
      congrArg Fin.val ((σG (Prm.L n p) (fieldDeg n)).symm.injective h2)
    have h4 : (v : ℕ) / OW.gW n p = (v' : ℕ) / OW.gW n p := by omega
    apply Fin.ext
    rw [← Nat.div_add_mod (v : ℕ) (OW.gW n p), ← Nat.div_add_mod (v' : ℕ) (OW.gW n p), h3, h4]
  have key : Function.Injective (Fin.append (bufW (W := WR ⊕ WP) (OW.KM n p r) (AW n p))
      (Fin.append (auxW (W := WR ⊕ WP) (OW.KM n p r)) (histWire (WP := WP) r hw))) :=
    append_injective (fun a b h => by simpa [bufW] using h)
      (append_injective (fun a b h => by simpa [auxW] using h) hH
        (fun i j h => by simp [auxW, histWire] at h))
      (fun i j => append_ne (fun a h => by simp [bufW, auxW] at h)
        (fun v h => by simp [bufW, histWire] at h) j ∘ Eq.symm)
  exact key

/-- No address wire is the response wire. -/
theorem awA_ne_resp (hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR) (u : Fin (OW.width n p r)) :
    awA (WP := WP) r hw u ≠ respW (WR ⊕ WP) (OW.KM n p r) (AW n p) := by
  have key : ∀ u : Fin (OW.KM n p r + (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p)),
      Fin.append (bufW (W := WR ⊕ WP) (OW.KM n p r) (AW n p))
        (Fin.append (auxW (W := WR ⊕ WP) (OW.KM n p r)) (histWire (WP := WP) r hw)) u ≠
        respW (WR ⊕ WP) (OW.KM n p r) (AW n p) :=
    append_ne (fun k h => by simp [bufW, respW] at h)
      (append_ne (fun a h => by simp [auxW, respW] at h)
        (fun v h => by simp [histWire, respW] at h))
  exact key u

end AddrWires

/-! ### The level specification with distinct history wires (the package's proofs) -/

section Spec

variable (J L nR K₁ q Kh r β : ℕ) (F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)) (d₀ : ℕ)
  (hd0 : 1 ≤ d₀) (s : ℕ → ℕ)
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The level specification in elementary gates, with distinct history wires**:
`LevelSpecXE` and the wires `hw l g` of the levels `1 ≤ l ≤ i` are pairwise distinct. -/
def LevelSpecXEI (i d : ℕ) (α : ℝ) (good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop)
    (ε : ℝ) (wR wP gC gO : ℕ) : Prop :=
  ∃ (R RW WR WP : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype RW) (_ : DecidableEq RW)
    (_ : Fintype WR) (_ : DecidableEq WR) (_ : Fintype WP) (_ : DecidableEq WP)
    (idxEq : R ≃ (Fin d ⊕ Fin L) × RW) (rw₀ : RW)
    (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) R)
    (wd : Bin.EvalTree L nR d₀ s i → Fin (J + 1) × Fin 8 → R → Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2)
    (hist : R → ℕ → BGrid L nR) (loc : Fin (J + 1) × Fin 8 → R → LocX K₁ (2 ^ q))
    (E : Enc R WR) (_ : ChildIdxE E idxEq K₁) (hw : ℕ → GridQ.GW L nR → WR)
    (lw : Fin (J + 1) × Fin 8 → Fin (4 * K₁ + q) → Option WR)
    (e : List (EOp (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) (WR ⊕ (WP ⊕ QA r L))))
    (_ : StPoolX K₁ q Kh r β L nR K₁ ↪ WP),
    c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧ c.queries = 26 * i + 106 ∧
    (∀ t y, (t.1 : ℕ) ≤ i → (loc t y).1 < 2 ^ K₁ ∧ (loc t y).2.1 < 2 ^ K₁ ∧
      (loc t y).2.2.1 < 2 ^ K₁) ∧
    (∀ o t y, (t.1 : ℕ) ≤ i → wd o t y = OW.wordW F L nR K₁ d₀ hd0 s RR (hist y) (loc t y).1
      (loc t y).2.1 (loc t y).2.2.1 (loc t y).2.2.2.1 (loc t y).2.2.2.2 t.2 t.1 i o) ∧
    (∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ o, good U o →
      ‖(Matrix.of fun a a' => c.evalW (wd o) (idxEq.symm (Sum.inl a, rw₀))
        (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α) ∧
    (∀ y l g, 1 ≤ l → l ≤ i → E.enc y (hw l g) = (GridQ.bgEnc L nR).enc (hist y l) g) ∧
    (∀ t y u, (t.1 : ℕ) ≤ i → locBit K₁ q (loc t y) u = (lw t u).elim 0 (E.enc y)) ∧
    (∃ ε', ε' ≤ ε ∧ WImpl (encPool E (WP ⊕ QA r L)) e c ε') ∧
    Fintype.card WR ≤ wR ∧ Fintype.card (WP ⊕ QA r L) ≤ wP ∧ EOps.gates e ≤ gC ∧
    (∃ eo, RefC.RefRel (prefX r L (RefP.abR r (estar L)) WR WP) e eo ∧ EOps.gates eo ≤ gO) ∧
    (∀ a : Fin d, (a : ℕ) = 0 → E.enc (idxEq.symm (Sum.inl a, rw₀)) = 0) ∧
    (∀ l l' g g', 1 ≤ l → l ≤ i → 1 ≤ l' → l' ≤ i → hw l g = hw l' g' → l = l' ∧ g = g')

end Spec

section Zero

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **The terminal level in elementary gates**: `termCX` with `26` rounds and the words of the
terminal records, error `L_{26} (ν + ε_U + ε_Φ)` for records within `ν`, implemented within
`53 d₀·8·2^{-r}` by `trmOpsX`. -/
theorem levelSpecXEI_zero (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw) (hd1 : 1 ≤ d₀) (hd : d₀ < 256) {ν : ℝ}
    (hν : 0 ≤ ν) (hKT : 2 * d₀ ≤ 2 ^ K₁) (hdL : d₀ + L ≤ 2 ^ K₁) :
    LevelSpecXEI J L nR K₁ q Kh r β F d₀ hd0 s RR 0 d₀
      (ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)))
      (TermGood (L := L) (2 ^ q) (2 ^ β) ν d₀) (53 * (d₀ * (8 * (1 / 2 ^ r))))
      (Fintype.card (TWrX K₁ q Kh r β))
      (Fintype.card (TPoolX K₁ q Kh r β) + Fintype.card (StPoolX K₁ q Kh r β L nR K₁) +
        Fintype.card (QA r L))
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β)
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β) := by
  have : NeZero d₀ := ⟨by omega⟩
  have hT : TOK (ppW K₁ q Kh r β) d₀ L := ⟨hKT, hdL⟩
  set P := IvB.famXW q Kh r β hKh with hP
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨TRX K₁ q Kh r β d₀ L, TWX d₀ K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r),
    TWrX K₁ q Kh r β, TPoolX K₁ q Kh r β ⊕ StPoolX K₁ q Kh r β L nR K₁, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Equiv.refl _, tw₀X (IvC.fw₀ r),
    termCX P ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt => termWordRX P rt ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    fun _ _ => 0, fun _ y => ((Enum.equiv y.1 : ℕ), 0, 0, y.2.2.2.1, y.2.2.1.1),
    tXE hT, trmIdxX hT, fun _ _ => .inr (.inl (.inr 0)), fun _ u => trmLW K₁ q Kh r β u,
    ((trmOpsX K₁ q Kh r β d₀ ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))
      26).map (EOp.map poolInl)).map (EOp.map poolInl), ⟨Sum.inr, Sum.inr_injective⟩,
    isUnitary_termCX P _ _ 26, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl,
    le_of_eq (by rw [Fintype.card_sum, Fintype.card_sum]), ?_,
    ⟨_, refRel_liftQ _ (fun w hw => wiresC_prefX hw) _, ?_⟩, ?_, ?_⟩
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCX_tagsIn P _ _ 26)
  · rw [queries_termCX]
  · intro t y _
    beta_reduce
    have hx : (Enum.equiv y.1 : ℕ) < d₀ + L := (Enum.equiv y.1).2
    exact ⟨by omega, by positivity, by positivity⟩
  · intro rt t y ht0
    obtain ⟨j, k⟩ := t
    have hj : j = 0 := Fin.ext (by simpa using ht0)
    subst hj
    simp only [OW.wordW, Fin.val_zero, ite_true]
    exact termWordRX_site P F hcw hd0 rt k y
  · intro U hU rt hrt
    have h := termCX_boundR (L := L) P hd1 hd hU hKT (fun j => (hrt j).1) hν (fun j => (hrt j).2) ht
    rw [tPortMX, basisEmb_compress] at h
    exact h
  · intro y l g hl1 hl0
    omega
  · intro t y u _
    exact trmLW_spec hT y u
  · refine ⟨tErrX (tUnErrX r d₀) 26, le_of_eq ?_,
      WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
        (WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
          (xtrm_wimpl hT hKh hq (le_pow_tLX (by omega) (by omega)) _ _ 26))⟩
    rw [tErrX_eq, tUnErrX_eq r d₀ hd1]
    norm_num
  · rw [EOps.gates_map, EOps.gates_map]
    exact (gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · rw [EOps.gates_map, EOps.gates_map]
    exact (gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · -- the clean code of the data port `0` is zero
    intro a ha
    funext w
    rcases w with j | w
    · show natBits K₁ (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L)) j = 0
      rw [show (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L) : ℕ) = 0 from ha, natBits_zero_word]; rfl
    · show (twXE hT).enc (tw₀X (IvC.fw₀ r)) w = 0
      rw [twXE_zero]; rfl
  · intro l l' g g' h1 h2
    omega

end Zero

section Succ

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **One stage of Appendix H.4 in elementary gates**: from a level-`i` specification with error
`α` and implementation error `ε`, the stage with local reflections gives level `i + 1` with the
error of `levelSpecX_succ` and implementation error `24 εg + ε`, `εg = 2·e_*·8·2^{-r}` (the
grid transforms); the degree register on `K₁` wires. -/
theorem levelSpecXEI_succ (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw)
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    {i : ℕ} {α η ε : ℝ}
    {good : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    {wR wP gC gO : ℕ}
    (h : LevelSpecXEI J L nR K₁ q Kh r β F d₀ hd0 s RR i (dimR d₀ s i) α good ε wR wP gC gO)
    (hi : i + 1 ≤ J)
    {K : Code 𝔽 (s (i + 1)) nR} (hK : K.Valid) (hL1 : 1 ≤ L) (hη : 0 < η)
    (hKC : 2 * (L + 1) * dimR d₀ s i ≤ 2 ^ K₁) (hKR : dimR d₀ s i + s (i + 1) + L ≤ 2 ^ K₁)
    (hα : 0 ≤ α) (hvR : ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid (2 ^ q) (2 ^ β))
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) y -
      Bin.rowState (s := s (i + 1)) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    (hLK : L + 1 ≤ 2 ^ K₁) :
    LevelSpecXEI J L nR K₁ q Kh r β F d₀ hd0 s RR (i + 1) (dimR d₀ s (i + 1))
      (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
        (IvB.famXW q Kh r β hKh).εΦ))))
      (fun U o => Bin.StageGood (2 ^ q) (2 ^ β) η K U o.1 ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)) (o.2 z))
      (24 * (2 * (estar L * (8 * (1 / 2 ^ r)))) + ε)
      (Fintype.card (EWX K₁ q Kh r β L nR K₁) + wR) wP (stGX K₁ q Kh r β L nR K₁ + gC)
      (stGOX K₁ q Kh r β L nR K₁ + gO) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, eCh, ιS, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, hgC,
    ⟨eo, hRO, hgO⟩, hz, hinj⟩ := h
  set P := IvB.famXW q Kh r β hKh with hP
  have hd1 : 1 ≤ dimR d₀ s i := dimR_pos s hd0 i
  have : NeZero (dimR d₀ s i) := ⟨by omega⟩
  set a₀ : Fin (dimR d₀ s i) := 0 with ha₀
  have ha₀0 : (Enum.equiv a₀ : ℕ) = 0 := rfl
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := tgAt J i with htgdef
  have htg : Function.Injective tg := tgAt_injective J i
  have htg1 : ∀ k, ((tg k).1 : ℕ) = i + 1 := fun k => tgAt_fst hi k
  have hst : StOK (ppW K₁ q Kh r β) L (s (i + 1)) K₁ (Fin (dimR d₀ s i)) :=
    ⟨hLK, le_rfl, by show dimR d₀ s i + s (i + 1) + L ≤ _; exact hKR,
      by show (L + 1) * dimR d₀ s i * 2 ≤ _; nlinarith, by show 0 < dimR d₀ s i; omega⟩
  set rwS : (((BGrid L nR × (Fin (L + 1) × Fin (dimR d₀ s i))) × WcTX K₁ (CoefW.KW q Kh r β)
      (2 ^ q) (IvC.FW r)) × (ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) × Bool)) × R :=
    (((Bin.tgt₀ a₀, wc₀X P.f₀), (scr₀X P.f₀, false)), childPort idxEq rw₀ a₀) with hrwS
  refine ⟨SRX K₁ q Kh r β L nR (s (i + 1)) (Fin (dimR d₀ s i)) R,
    (((BGrid L nR × (Fin (L + 1) × Fin (dimR d₀ s i))) × WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q)
      (IvC.FW r)) × (ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) × Bool)) × R,
    EWX K₁ q Kh r β L nR K₁ ⊕ WR, WP,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    idxS L nR (s (i + 1)) K₁ q Kh r β (dimR d₀ s i) R, rwS,
    stageCL (nR := nR) (s := s (i + 1)) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq c,
    fun o => stageWordRX P tg a₀ o.1.colIn o.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm
      (fun z => wd (o.2 z)),
    fun y l => if l = i + 1 then y.1.2.1.1.1 else hist y.2 l,
    fun t y => if (t.1 : ℕ) = i + 1 then
      ((Enum.equiv y.1.1 : ℕ), (y.1.2.1.1.2.1 : ℕ), (y.1.2.1.1.2.2 : ℕ), offS t.2 y, labS t.2 y)
      else loc t y.2,
    encPr (encXE (nR := nR) hst) E, stIdxE hst E,
    fun l g => if l = i + 1 then .inl (.inr (.inl (.inl (.inl g)))) else .inr (hw l g),
    fun t u => if (t.1 : ℕ) = i + 1 then stLW t.2 u else (lw t u).map Sum.inr,
    stOpsX K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS (RefP.abR r (estar L)) tg
      ci eCh, ιS,
    isUnitary_stageCL P _ _ _ tg a₀ idxEq hcU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stageCL_tagsIn P _ _ _ a₀ idxEq (fun k => le_of_eq (htg1 k))
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageCL, hcq]; ring
  · intro t y ht
    beta_reduce
    by_cases hti : (t.1 : ℕ) = i + 1
    · simp only [hti, ite_true]
      have hx : (Enum.equiv y.1.1 : ℕ) < dimR d₀ s i + s (i + 1) + L := (Enum.equiv y.1.1).2
      have hm : (y.1.2.1.1.2.1 : ℕ) < L + 1 := y.1.2.1.1.2.1.2
      have ha : (y.1.2.1.1.2.2 : ℕ) < dimR d₀ s i := y.1.2.1.1.2.2.2
      refine ⟨by omega, by omega, by omega⟩
    · simp only [hti, ite_false]
      exact hrg t y.2 (by omega)
  · intro o t y ht
    beta_reduce
    rcases Nat.lt_or_ge (t.1 : ℕ) (i + 1) with hlt | hge
    · have hne : ∀ k, t ≠ tg k := fun k hk => by
        have := htg1 k; rw [← hk] at this; omega
      have hti : ¬ ((t.1 : ℕ) = i + 1) := by omega
      have hL : stageWordRX P tg a₀ o.1.colIn o.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm
          (fun z => wd (o.2 z)) t y = wd (o.2 y.1.2.1.1.1) t y.2 := by
        simp only [stageWordRX, hne, ite_false]
      rw [hL, hW (o.2 y.1.2.1.1.1) t y.2 (by omega)]
      simp only [hti, ite_false]
      have hji : t.1.val ≠ i + 1 := hti
      simp only [OW.wordW, hji, ite_false]
      refine OW.wordW_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun l h1 h2 h3 => ?_
      have hl : l ≠ i + 1 := by omega
      simp only [hl, ite_false]
    · have hti : (t.1 : ℕ) = i + 1 := by omega
      have htt : t = tg t.2 := by
        refine Prod.ext (Fin.ext ?_) rfl
        rw [htg1, hti]
      rw [htt]
      have e1 := stageWordRX_site P F hcw htg o.1 (RR (s (i + 1)) (dimR d₀ s i))
        (fun z => wd (o.2 z)) t.2 y
      rw [e1]
      have e2 : ((tg t.2).1 : ℕ) = i + 1 := htg1 t.2
      simp only [e2, ite_true]
      simp only [OW.wordW, ite_true]
      rfl
  · intro U hU o ho
    obtain ⟨⟨hD, hIn, hOut⟩, hch⟩ := ho
    have hVs : stageMat U o.1.perm ∈
        unitaryGroup (Fin (dimR d₀ s i) ⊕ Fin (s (i + 1))) ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
        (WCirc.submatrix_equiv_mem_unitaryGroup hU _)
    have hKC' : Fintype.card (TgC L (Fin (dimR d₀ s i))) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      calc (L + 1) * dimR d₀ s i * 2 = 2 * (L + 1) * dimR d₀ s i := by ring
        _ ≤ 2 ^ K₁ := hKC
    have hKR' : Fintype.card (TgR L (s (i + 1)) (Fin (dimR d₀ s i))) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_sum, Fintype.card_fin]; exact hKR
    have hchT : c.TagsIn fun t => t ∉ Set.range tg := WCirc.tagsIn_mono (fun t ht => by
      rintro ⟨k, rfl⟩
      have := htg1 k
      omega) hcT
    have hchild : ∀ z : BGrid L nR, ‖(Matrix.of fun a a' =>
        c.evalW (wd (o.2 z)) (childPort idxEq rw₀ a) (childPort idxEq rw₀ a')) -
          feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)‖ ≤ α := fun z =>
      hcb (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z))
        (feedback_mem_unitaryGroup hVs (binPhase_mem_unitaryGroup K z) hD (by norm_num)) (o.2 z)
        (hch z)
    have hb := stageCL_boundR P hK hL1 hVs hD hη hKC' hKR' (fun x z => (hIn x z).1)
      (fun x z => (hOut x z).1) hvR (fun x z => (hIn x z).2) (fun x z => (hOut x z).2) haR htg
      a₀ idxEq rw₀ hcU hchT (fun z => wd (o.2 z)) hα hchild o.1.perm
    set e : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) ≃ Fin (dimR d₀ s (i + 1)) := finSumFinEquiv
      with he
    have hπU : permMat o.1.perm * stageMat U o.1.perm = U.submatrix e e := by
      show permMat o.1.perm * (permMat o.1.perm⁻¹ * U.submatrix e e) = U.submatrix e e
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb
    refine le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.symm.injective
      e.symm.injective).trans hb)
    congr 1
    rw [portInX, withZero_basisEmb, basisEmb_compress]
    ext a a'
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rfl
  · intro y l g h1 h2
    beta_reduce
    by_cases hl : l = i + 1
    · simp only [hl, ite_true]
      rfl
    · simp only [hl, ite_false]
      exact hhw y.2 l g h1 (by omega)
  · intro t y u ht
    beta_reduce
    by_cases hti : (t.1 : ℕ) = i + 1
    · simp only [hti, ite_true]
      exact stLW_spec hst E t.2 y u
    · simp only [hti, ite_false]
      rw [option_elim_map_inr', hlw t y.2 u (by omega)]
      rfl
  · refine ⟨⟨stErrX (2 * (estar L * (8 * (1 / 2 ^ r)))) ε', ?_, ?_⟩, ?_, ?_, ?_,
      ⟨stOpsXO K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS tg ci eo, ?_, ?_⟩, ?_, ?_⟩
    · rw [stErrX_eq]; linarith
    · have : Nonempty R := ⟨idxEq.symm (Sum.inl a₀, rw₀)⟩
      rw [codeCol_eq ha₀0, codeRow_eq ha₀0]
      exact xst_wimpl hst E hKh hq (RefP.abR_ok r (estar L)) tg ci a₀ ha₀0 hce ιS
    · rw [Fintype.card_sum]; omega
    · exact hwP
    · exact (gates_stOpsX_le K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS hL1
        (RefP.abR r (estar L)) tg ci eCh).trans (Nat.add_le_add_left hgC _)
    · exact xst_refRel ιS (RefP.abR r (estar L)) tg ci hRO
    · exact (gates_stOpsXO_le K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS hL1
        tg ci eo).trans (Nat.add_le_add_left hgO _)
    · -- the clean code of the data port `0` is zero
      intro a ha
      have hix : (Enum.equiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))).symm
          (Sum.inl a : Fin (dimR d₀ s i + s (i + 1)) ⊕ Fin L)) : ℕ) = 0 := by
        have h1 := idxS_enum ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))).symm
          (Sum.inl a : Fin (dimR d₀ s i + s (i + 1)) ⊕ Fin L))
        rw [Equiv.apply_symm_apply] at h1
        rw [← h1]
        exact ha
      funext w
      rcases w with ((j | (((g | (t | t)) | (c | c)) | (rs | b))) | w)
      · show natBits K₁ (Enum.equiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))).symm
          (Sum.inl a : Fin (dimR d₀ s i + s (i + 1)) ⊕ Fin L))) j = 0
        rw [hix, natBits_zero_word]; rfl
      · show (GridQ.bgEnc L nR).enc 0 g = 0
        rcases g with j | ⟨u, hh, j⟩
        · show natBits (estar L) (0 : ZMod (2 ^ estar L)).val j = 0
          rw [ZMod.val_zero, natBits_zero_word]; rfl
        · show natBits (eu L (u + 1)) (0 : ZMod (2 ^ eu L (u + 1))).val j = 0
          rw [ZMod.val_zero, natBits_zero_word]; rfl
      · show natBits K₁ (Enum.equiv (0 : Fin (L + 1))) t = 0
        rw [show (Enum.equiv (0 : Fin (L + 1)) : ℕ) = 0 from rfl, natBits_zero_word]; rfl
      · show natBits K₁ (Enum.equiv a₀) t = 0
        rw [ha₀0, natBits_zero_word]; rfl
      · exact boolLeaf_false c
      · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) c = 0
        rw [scrE_zero]; rfl
      · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) rs = 0
        rw [scrE_zero]; rfl
      · exact boolLeaf_false b
      · show E.enc (childPort idxEq rw₀ a₀) w = 0
        rw [childPort, hz a₀ rfl]; rfl
    · -- the history wires stay distinct
      intro l l' g g' h1 h2 h1' h2' hh
      beta_reduce at hh
      by_cases hl : l = i + 1
      · by_cases hl' : l' = i + 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl')] at hh
          refine ⟨by omega, ?_⟩
          exact Sum.inl_injective (Sum.inl_injective (Sum.inl_injective
            (Sum.inr_injective (Sum.inl_injective hh))))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_right_of_eq_false _ _ (eq_false hl')] at hh
          exact absurd hh Sum.inl_ne_inr
      · by_cases hl' : l' = i + 1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_left_of_eq_true _ _ (eq_true hl')] at hh
          exact absurd hh Sum.inr_ne_inl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false hl')] at hh
          exact hinj l l' g g' h1 (by omega) h1' (by omega) (Sum.inr_injective hh)

end Succ

section Chain

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **Weakening the errors and the counts** of an elementary level specification. -/
theorem LevelSpecXEI.mono {i d : ℕ} {α α' ε ε' : ℝ} {wR wR' wP wP' gC gC' gO gO' : ℕ}
    {good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    (h : LevelSpecXEI J L nR K₁ q Kh r β F d₀ hd0 s RR i d α good ε wR wP gC gO) (hα : α ≤ α')
    (hε : ε ≤ ε') (hwR : wR ≤ wR') (hwP : wP ≤ wP') (hgC : gC ≤ gC') (hgO : gO ≤ gO') :
    LevelSpecXEI J L nR K₁ q Kh r β F d₀ hd0 s RR i d α' good ε' wR' wP' gC' gO' := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, ιS, h1, h2, h3, h0, h4, h5, h6, h7, ⟨ε₀, hε₀, he⟩, h8, h9, h10, ⟨eo, hR, hO⟩,
    h11, h12⟩ := h
  exact ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, ιS, h1, h2, h3, h0, h4, fun U hU o ho => (h5 U hU o ho).trans hα, h6, h7,
    ⟨ε₀, hε₀.trans hε, he⟩, h8.trans hwR, h9.trans hwP, h10.trans hgC, ⟨eo, hR, hO.trans hgO⟩,
    h11, h12⟩

/-- **The induction over the stages in elementary gates**: along dimensions
`d_{i+1} = d_i + s_{i+1}` with `1 ≤ d_0 < 256`, every level `i ≤ J` satisfies `LevelSpecXEI` with
the logical error of `levelSpecX_chain` and the implementation error
`53 d₀·8·2^{-r} + i·24·2 e_*·8·2^{-r}`, for the coefficients `RefP.abR` of the grid
transforms. -/
theorem levelSpecXEI_chain (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw)
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    (hd0' : d₀ < 256) {Nmax : ℕ} (hDmax : ∀ i ≤ J, dimR d₀ s i ≤ Nmax)
    (Kf : (s : ℕ) → Code 𝔽 s nR) (hKf : ∀ i, i + 1 ≤ J → (Kf (s (i + 1))).Valid) (hL1 : 1 ≤ L)
    {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) (hK : 2 * (L + 1) * Nmax ≤ 2 ^ K₁)
    (hK' : Nmax + L ≤ 2 ^ K₁)
    (hRR : ∀ i, i + 1 ≤ J → ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid (2 ^ q) (2 ^ β) ∧
      ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) y -
        Bin.rowState (s := s (i + 1)) (Kf (s (i + 1))) t y‖ ^ 2 ≤ (η / 8) ^ 2) :
    ∀ i ≤ J, LevelSpecXEI J L nR K₁ q Kh r β F d₀ hd0 s RR i (dimR d₀ s i)
      (ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
          (IvB.famXW q Kh r β hKh).εΦ)))))
      (Bin.Good (2 ^ q) (2 ^ β) η ν Kf d₀ s i)
      (53 * (d₀ * (8 * (1 / 2 ^ r))) + i * (24 * (2 * (estar L * (8 * (1 / 2 ^ r))))))
      (wRX K₁ q Kh r β L nR i) (wPX K₁ q Kh r β L nR i) (gCX K₁ q Kh r β L nR d₀ i)
      (gOX K₁ q Kh r β L nR d₀ i) := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hε : 0 ≤ (IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ :=
    add_nonneg (IvB.famXW q Kh r β hKh).εU_nonneg (IvB.famXW q Kh r β hKh).εΦ_nonneg
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hDmax 0 (Nat.zero_le _)
    simp only [dimR] at h0
    have hKT : 2 * d₀ ≤ 2 ^ K₁ :=
      calc 2 * d₀ ≤ 2 * (L + 1) * Nmax := by nlinarith
        _ ≤ 2 ^ K₁ := hK
    exact (levelSpecXEI_zero (J := J) (L := L) (nR := nR) (F := F) (d₀ := d₀) (hd0 := hd0)
      (s := s) (RR := RR) hKh hq hcw hd0 hd0' hν hKT (le_trans (by omega) hK')).mono
      (by simp) (by simp) (by simp [wRX]) (by simp [wPX]) (by simp [gCX]) (by simp [gOX])
  | succ i ih =>
    intro hi
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hNmax : 1 ≤ Nmax := le_trans (dimR_pos s hd0 i) hDi
    have hα : 0 ≤ ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
          (IvB.famXW q Kh r β hKh).εΦ)))) := by positivity
    have h := levelSpecXEI_succ (F := F) hKh hq hcw (ih (by omega)) hi (hKf i hi) hL1 hη
      (by calc 2 * (L + 1) * dimR d₀ s i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ K₁ := hK)
      (by omega) hα (fun t => (hRR i hi t).1) (fun t => (hRR i hi t).2)
      (by calc L + 1 ≤ 2 * (L + 1) * Nmax := by nlinarith
            _ ≤ 2 ^ K₁ := hK)
    refine h.mono (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
      (le_of_eq ?_)
    · push_cast
      ring
    · push_cast
      ring
    · unfold wRX
      ring
    · unfold wPX
      ring
    · unfold gCX
      ring
    · unfold gOX
      ring

end Chain

section Top

variable (n p r : ℕ)

/-- **The circuit of Appendix H.4 at the parameters of Theorem A.2 in elementary gates**: at the
top level `J`, the logical error of `levelSpecX_top`, the implementation error
`53 d₀·8·2^{-r} + J·24·2 e_*·8·2^{-r}` and the counts `wRX`, `wPX`, `gCX` of level `J`. -/
theorem levelSpecXEI_top :
    LevelSpecXEI (Prm.J n) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r
      (Prm.D n p + 3) (OW.famW n p r) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p)
      (Prm.J n) (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))
      (ampLip 26 * (Prm.ν n p + 32 * (1 / 2 ^ r)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 * (32 * (1 / 2 ^ r))))))
      (Bin.Good (Prm.Q n p) (Prm.B n p) (Prm.η n p) (Prm.ν n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.s n)
        (Prm.J n))
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r))))))
      (wRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.J n))
      (wPX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.J n))
      (gCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) (Prm.J n))
      (gOX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) (Prm.J n)) := by
  have h := Prm.ok n p
  have hqK : Prm.qQ n p < 2 ^ Prm.Kh n p := by
    unfold Prm.Kh
    have := Nat.le_pow_clog (show 1 < 2 by norm_num) (Prm.qQ n p + 1)
    omega
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hc := levelSpecXEI_chain (J := Prm.J n) (L := Prm.L n p) (nR := fieldDeg n)
    (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r) (β := Prm.D n p + 3)
    (F := OW.famW n p r) (d₀ := Prm.d₀ n) (hd0 := h.hd0) (s := Prm.s n) (RR := PrmB.RR n p)
    (Prm.hKh n p) hqK (famXP_cw n p r) (𝔽 := Fld n) h.hd0' (Nmax := 2 ^ n) h.hDmax
    (PrmB.Kf n) (fun i hi => PrmB.Kf_valid n hi) h.hL1 h.hη hν h.hK h.hK'
    (fun i hi t => PrmB.RR_good n p hi t) (Prm.J n) le_rfl
  have he : (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.hKh n p)).εU +
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.hKh n p)).εΦ =
        32 * (1 / 2 ^ r) := famXP_err n p r
  rw [he] at hc
  exact hc

end Top

section Compiled

variable (n p r : ℕ)

/-- **The circuit of Appendix H.4 with its address wires** (`refined_wire_compiled_ref` and: every
query is a lookup into the response wire, and bit `u` of its address `sel` is the value of the
wire `aw u`, for `OW.width n p r` pairwise distinct wires `aw` of the circuit, none the response).
**The circuit of Appendix H.4 in elementary gates with queries of `OW.oracleBitWire`, with
the reference of the grid transforms prepared once** (H.4, "Fourier phase from a reusable
register"): as `refined_wire_compiled`, with at most `gatesWR n p r` elementary gates. -/
theorem refined_wire_compiled_ref_addr :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, -, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, -,
    ⟨eo, hRO, hgO⟩, hz, hinj⟩ :=
    levelSpecXEI_top n p r
  set Pc : ECirc (WR ⊕ (WP ⊕ QA r (Prm.L n p))) :=
    prefX r (Prm.L n p) (RefP.abR r (estar (Prm.L n p))) WR WP with hPc
  have hl : ∀ (t : Fin (Prm.J n + 1) × Fin 8) (y : R), (loc t y).1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.2.1 < 2 ^ Prm.K₁ n p :=
    fun t y => hrg t y (Nat.lt_succ_iff.1 t.1.2)
  have hlw' : ∀ t y u, locBit (Prm.K₁ n p) (Prm.qQ n p) (loc t y) u = (lw t u).elim 0 (E.enc y) :=
    fun t y u => hlw t y u (Nat.lt_succ_iff.1 t.1.2)
  let eT := Prm.topEquiv n
  let idxEq' := idxEq.trans (Equiv.prodCongr (Equiv.sumCongr eT (Equiv.refl _)) (Equiv.refl _))
  let ι : Fin (2 ^ n) → R := fun a => idxEq'.symm (Sum.inl a, rw₀)
  have hι : Function.Injective ι := by
    intro a a' h
    have := congrArg (fun y => (idxEq' y).1) h
    simpa [ι] using this
  -- the data wires: the low `n` index wires of the top level
  have hok := Prm.ok n p
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  set dW : Fin n ↪ CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p) :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  have hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))) := fun j => rfl
  -- the clean codes: the data on the data wires, every other wire `0`
  have hcode : ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0 :=
    cleanSt_top_data n p r ci dW hdWa hz
  refine ⟨WR ⊕ (WP ⊕ QA r (Prm.L n p)), AW n p, inferInstance, inferInstance, inferInstance, inferInstance,
    ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
      (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc))), selA r hw, fun a => (encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a), dW,
    ⟨awA (WP := WP ⊕ QA r (Prm.L n p)) r hw, awA_injective r hw hinj⟩,
    ?_, ?_, ?_, fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode,
    fun x u => selA_wire r hw x u, fun u => awA_ne_resp r hw u,
    fun o ho => mem_ecompile_look _ _ o ho, fun U Uin hU' => ?_⟩
  · rw [looks_ecompile, EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc,
      EOps.looks_ofCirc, ← hRO.looks_eq, hce.looks_eq, hcq]
    omega
  · have h := gates_ecompile_le (c := OW.jW n + 3 + OW.locW n p)
      (fun t => length_convA_le (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t)
      (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))
    rw [EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc, EOps.looks_ofCirc,
      ← hRO.looks_eq, hce.looks_eq, hcq, EOps.gates_append, EOps.gates_append, EOps.gates_ofCirc,
      EOps.gates_ofCirc, ECirc.length_adj] at h
    have hP : Pc.length ≤ estar (Prm.L n p) * (2742 * r + 4587) :=
      length_prefX_le (r := r) (L := Prm.L n p) (RefP.abR r (estar (Prm.L n p))) WR WP
    simp only [Nat.zero_add, Nat.add_zero] at h
    unfold gatesWR
    omega
  · simp only [CW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    simp only [Fintype.card_sum, Fintype.card_fin] at hwP
    unfold qubitsW
    omega
  -- the words read from the oracle
  have hg := PrmB.qEval_goodTop n p U (Prm.inQC n p Uin) hU'
  have hwd : wordsOf n p r Uin hist loc = wd (PrmB.qEval n p (Prm.inQC n p Uin)) := by
    funext t y
    rw [wordsOf_eq Uin hist loc t y (hl t y), hW _ t y (Nat.lt_succ_iff.1 t.1.2)]
    rfl
  -- the oracle words of the compiled sites
  set g : St (AW n p) × St (WR ⊕ (WP ⊕ QA r (Prm.L n p))) → Fin (OW.KM n p r) → ZMod 2 := fun z j =>
    OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, z)) with hgdef
  have hG : ∀ t y, g (alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t ((encPool E (WP ⊕ QA r (Prm.L n p))).enc y), (encPool E (WP ⊕ QA r (Prm.L n p))).enc y) =
      wordsOf n p r Uin hist loc t y := by
    intro t y
    funext j
    show OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, _)) = _
    rw [selA_eq hist loc hw lw hhw hlw' t y]
    rfl
  have hq : wordFn g = fun z => OW.oracleBitWire n p r Uin (selA r hw z) := by
    funext z
    obtain ⟨m, a, x⟩ := z
    show dot (g (a, x)) m = OW.oracleBitWire n p r Uin (Fin.append m (Fin.append a (histW hw x)))
    rw [oracleBitWire_append]
    rfl
  have hI := ecompile_impl_ref (K := OW.KM n p r) (A := AW n p) hce hcU hRO
    (fun t => convA_spec (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) g (wordsOf n p r Uin hist loc) hG
    (fun t x x' hxx => by
      have hreg : ∀ w : WR, x (.inl w) = x' (.inl w) := fun w => hxx _ fun hw => by
        obtain ⟨a, ha⟩ := wiresC_prefX hw
        exact Sum.inl_ne_inr ha
      have h1 : alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t x =
          alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t x' := by
        funext i
        unfold alphaA srcA
        split_ifs
        · rfl
        · rfl
        · rcases lw t _ with _ | w
          · rfl
          · exact hreg w
      have h2 : histW hw x = histW hw x' := by
        funext v
        exact hreg _
      simp only [hgdef, selA, h1, h2])
  rw [hq] at hI
  have hblk := Impl.block_le hI ι hι
  -- the logical block
  have hU : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 eT
  have hb := hcb _ hU _ hg
  have hlog : ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
        (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
    rw [hwd]
    refine le_trans (le_trans (le_of_eq ?_) ((norm_submatrix_le _ eT.symm.injective
      eT.symm.injective).trans hb)) (top_err_le n p r)
    congr 1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (selA r hw z))
      (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a'))))
    (Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a'))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hblk' : ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin
      (selA r hw z)) (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a')))) -
      Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')‖ ≤ ε' := hblk
  linarith

end Compiled

section Channel

variable (n p : ℕ)

theorem refined_wire_sharp_channel_addr :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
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
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, hlk, hg, hq, -, hcode, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_ref_addr n p (rCh n p)
  have hgW := gatesWR_lin n p (rCh n p)
  have hqW := qubitsW_lin n p (rCh n p)
  have hY := Y0_ch_le n p
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  obtain ⟨B, hB⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  have hYB : (Prm.J n + 1) * Y0 n p (rCh n p) ≤ 128 * B := by
    rw [← hB]
    calc (Prm.J n + 1) * Y0 n p (rCh n p) ≤
          (Prm.J n + 1) * (128 * ((n + 1) * Prm.L n p + (n + p + 1))) :=
          Nat.mul_le_mul_left _ hY
      _ = 128 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
  rw [hR] at hgW
  have hg1 : EOps.gates os ≤ 2 ^ 50 * B + 5484 * R := by
    have e : 2 ^ 50 * B = 2 ^ 43 * (128 * B) := by ring
    rw [e]
    calc EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * Y0 n p (rCh n p)) + 5484 * R := hg.trans hgW
      _ ≤ 2 ^ 43 * (128 * B) + 5484 * R := by gcongr
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 32 * B := by
    have e : 2 ^ 32 * B = 2 ^ 25 * (128 * B) := by ring
    rw [e]
    calc Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
          2 ^ 25 * ((Prm.J n + 1) * Y0 n p (rCh n p)) := hq.trans hqW
      _ ≤ 2 ^ 25 * (128 * B) := by gcongr
  have hg1' := hg1
  have hq1' := hq1
  rw [← hB, ← hR] at hg1'
  rw [← hB] at hq1'
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk, by rw [hlk]; omega, hg1', hq1',
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, ?_, ?_, mem_amp3Ops dW os, hsel, hresp, hlook,
    fun U Uin hU' => ?_⟩
  · rw [hB, hR]
    have hB1 : 1 ≤ B := by
      rw [← hB]
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    have e1 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
    have e2 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]
    rw [e2] at hg1
    rw [e3] at hq1
    omega
  · rw [hB]
    have hB1 : 1 ≤ B := by
      rw [← hB]
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    have e1 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]
    rw [e3] at hq1
    omega
  -- the classical circuit of the same oracle
  have hA : AddrP.Adm n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
      OW.oracleBitWire n p (rCh n p) Uin a := fun a => WireM.oracleCircW_bit a hA
  have hF : (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
      (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) := funext fun z => hbit (sel z)
  refine ⟨hbit, oracleCircW_gates_ch hA, hF, ?_⟩
  -- the clean block in the basis of the data wires
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) with hG
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) = (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_ch n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  -- one traversal: the channel that discards the workspace
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  -- three calls: the clean isometry
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  -- three calls: the joint channel
  have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os))
  have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
      cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

/-- The statement of `refined_wire_sharp_channel` follows from `refined_wire_sharp_channel_addr`. -/
theorem refined_wire_sharp_channel_of_addr :

    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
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
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, hU⟩ :=
    refined_wire_sharp_channel_addr n p
  exact ⟨W, A, iW, jW, iA, jA, os, sel, dW, h1, h2, h3, h4, h5, h6, h7, h8, h9, hU⟩

end Channel

section CompiledAddr

variable (n p r : ℕ)

/-- `refined_wire_compiled` with the address wires. -/
theorem refined_wire_compiled_addr :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, -, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, hgC, -, hz, hinj⟩ :=
    levelSpecXEI_top n p r
  have hl : ∀ (t : Fin (Prm.J n + 1) × Fin 8) (y : R), (loc t y).1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.2.1 < 2 ^ Prm.K₁ n p :=
    fun t y => hrg t y (Nat.lt_succ_iff.1 t.1.2)
  have hlw' : ∀ t y u, locBit (Prm.K₁ n p) (Prm.qQ n p) (loc t y) u = (lw t u).elim 0 (E.enc y) :=
    fun t y u => hlw t y u (Nat.lt_succ_iff.1 t.1.2)
  let eT := Prm.topEquiv n
  let idxEq' := idxEq.trans (Equiv.prodCongr (Equiv.sumCongr eT (Equiv.refl _)) (Equiv.refl _))
  let ι : Fin (2 ^ n) → R := fun a => idxEq'.symm (Sum.inl a, rw₀)
  have hι : Function.Injective ι := by
    intro a a' h
    have := congrArg (fun y => (idxEq' y).1) h
    simpa [ι] using this
  -- the data wires: the low `n` index wires of the top level
  have hok := Prm.ok n p
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  set dW : Fin n ↪ CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p) :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  have hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))) := fun j => rfl
  -- the clean codes: the data on the data wires, every other wire `0`
  have hcode : ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0 :=
    cleanSt_top_data n p r ci dW hdWa hz
  refine ⟨WR ⊕ (WP ⊕ QA r (Prm.L n p)), AW n p, inferInstance, inferInstance, inferInstance, inferInstance,
    ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e, selA r hw, fun a => (encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a), dW,
    ⟨awA (WP := WP ⊕ QA r (Prm.L n p)) r hw, awA_injective r hw hinj⟩,
    ?_, ?_, ?_, fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode,
    fun x u => selA_wire r hw x u, fun u => awA_ne_resp r hw u,
    fun o ho => mem_ecompile_look _ _ o ho, fun U Uin hU' => ?_⟩
  · rw [looks_ecompile, hce.looks_eq, hcq]
  · have h := gates_ecompile_le (c := OW.jW n + 3 + OW.locW n p)
      (fun t => length_convA_le (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) e
    rw [hce.looks_eq, hcq] at h
    unfold gatesW
    omega
  · simp only [CW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    simp only [Fintype.card_sum, Fintype.card_fin] at hwP
    unfold qubitsW
    omega
  -- the words read from the oracle
  have hg := PrmB.qEval_goodTop n p U (Prm.inQC n p Uin) hU'
  have hwd : wordsOf n p r Uin hist loc = wd (PrmB.qEval n p (Prm.inQC n p Uin)) := by
    funext t y
    rw [wordsOf_eq Uin hist loc t y (hl t y), hW _ t y (Nat.lt_succ_iff.1 t.1.2)]
    rfl
  -- the oracle words of the compiled sites
  set g : St (AW n p) × St (WR ⊕ (WP ⊕ QA r (Prm.L n p))) → Fin (OW.KM n p r) → ZMod 2 := fun z j =>
    OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, z)) with hgdef
  have hG : ∀ t y, g (alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t ((encPool E (WP ⊕ QA r (Prm.L n p))).enc y), (encPool E (WP ⊕ QA r (Prm.L n p))).enc y) =
      wordsOf n p r Uin hist loc t y := by
    intro t y
    funext j
    show OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, _)) = _
    rw [selA_eq hist loc hw lw hhw hlw' t y]
    rfl
  have hq : wordFn g = fun z => OW.oracleBitWire n p r Uin (selA r hw z) := by
    funext z
    obtain ⟨m, a, x⟩ := z
    show dot (g (a, x)) m = OW.oracleBitWire n p r Uin (Fin.append m (Fin.append a (histW hw x)))
    rw [oracleBitWire_append]
    rfl
  have hI := ecompile_impl (K := OW.KM n p r) (A := AW n p) hce hcU
    (fun t => convA_spec (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) g (wordsOf n p r Uin hist loc) hG
  rw [hq] at hI
  have hblk := Impl.block_le hI ι hι
  -- the logical block
  have hU : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 eT
  have hb := hcb _ hU _ hg
  have hlog : ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
        (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
    rw [hwd]
    refine le_trans (le_trans (le_of_eq ?_) ((norm_submatrix_le _ eT.symm.injective
      eT.symm.injective).trans hb)) (top_err_le n p r)
    congr 1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (selA r hw z))
      (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a'))))
    (Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a'))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hblk' : ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin
      (selA r hw z)) (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a')))) -
      Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')‖ ≤ ε' := hblk
  linarith

/-- The statement of `refined_wire_compiled` follows from `refined_wire_compiled_addr`. -/
theorem refined_wire_compiled_of_addr :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, h1, h2, h3, h4, h5, -, -, -, hU⟩ :=
    refined_wire_compiled_addr n p r
  exact ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, h1, h2, h3, h4, h5, hU⟩

/-- The statement of `refined_wire_compiled_ref` follows from `refined_wire_compiled_ref_addr`. -/
theorem refined_wire_compiled_ref_of_addr :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, h1, h2, h3, h4, h5, -, -, -, hU⟩ :=
    refined_wire_compiled_ref_addr n p r
  exact ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, h1, h2, h3, h4, h5, hU⟩

/-- `refined_wire_sharp` with the address wires. -/
theorem refined_wire_sharp_addr (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, -, aw, hlk, hg, hq, hinp, -, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_ref_addr n p r
  have he := err_le_eps n p r hr
  have hJ := Prm.J_le n
  refine ⟨W, A, iW, jW, iA, jA, os, sel, inp, aw, hlk, by rw [hlk]; omega,
    hg.trans (gatesWR_lin n p r), hq.trans (qubitsW_lin n p r), hinp, hsel, hresp, hlook, fun U Uin hU' => ?_⟩
  have hA : AddrP.Adm n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a :=
    fun a => WireM.oracleCircW_bit a hA
  have e : (fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) =
      fun z => OW.oracleBitWire n p r Uin (sel z) := funext fun z => hbit (sel z)
  refine ⟨hbit, WireM.oracleCircW_gates_le hA, (hU U Uin hU').trans he, ?_⟩
  rw [e]
  exact (hU U Uin hU').trans he

/-- The statement of `refined_wire_sharp` follows from `refined_wire_sharp_addr`. -/
theorem refined_wire_sharp_of_addr (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, aw, h1, h2, h3, h4, h5, -, -, -, hU⟩ :=
    refined_wire_sharp_addr n p r hr
  exact ⟨W, A, iW, jW, iA, jA, os, sel, inp, h1, h2, h3, h4, h5, hU⟩

end CompiledAddr

section ChannelAddr

variable (n p : ℕ)

/-- `refined_wire_channel` with the address wires. -/
theorem refined_wire_channel_addr :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 33 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 15 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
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
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, hlk, hg, hq, -, hcode, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_addr n p (rCh n p)
  have hgW := gatesW_le n p (rCh n p)
  have hqW := qubitsW_le n p (rCh n p)
  have hVe : WireM.V n p (rCh n p) = 16384 * (n + p + 1) + rCh n p := rfl
  rw [hVe] at hgW hqW
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  have hV51 : 1 ≤ (16384 * (n + p + 1) + rCh n p) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hg1 : EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 := hg.trans hgW
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
      2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 := hq.trans hqW
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk, by rw [hlk]; omega, hg1, hq1,
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, ?_, ?_, mem_amp3Ops dW os, hsel, hresp, hlook,
    fun U Uin hU' => ?_⟩
  · generalize (16384 * (n + p + 1) + rCh n p) ^ 5 = P at hV51 hg1 hq1 ⊢
    omega
  · generalize (16384 * (n + p + 1) + rCh n p) ^ 5 = P at hV51 hq1 ⊢
    omega
  -- the classical circuit of the same oracle
  have hA : AddrP.Adm n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
      OW.oracleBitWire n p (rCh n p) Uin a := fun a => WireM.oracleCircW_bit a hA
  have hF : (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
      (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) := funext fun z => hbit (sel z)
  refine ⟨hbit, oracleCircW_gates_ch hA, hF, ?_⟩
  -- the clean block in the basis of the data wires
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) with hG
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) = (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_ch n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  -- one traversal: the channel that discards the workspace
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  -- three calls: the clean isometry
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  -- three calls: the joint channel
  have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os))
  have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
      cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

/-- The statement of `refined_wire_channel` follows from `refined_wire_channel_addr`. -/
theorem refined_wire_channel_of_addr :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 33 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 15 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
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
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, hU⟩ :=
    refined_wire_channel_addr n p
  exact ⟨W, A, iW, jW, iA, jA, os, sel, dW, h1, h2, h3, h4, h5, h6, h7, h8, h9, hU⟩

end ChannelAddr

/-- `refined_wire_final` with the address wires. -/
theorem refined_wire_final_addr (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, -, aw, hlk, hg, hq, hinp, -, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_addr n p r
  refine ⟨W, A, iW, jW, iA, jA, os, sel, inp, aw, hlk, hg, hq, hinp, hsel, hresp, hlook,
    fun U Uin hU' => ?_⟩
  have hA : AddrP.Adm n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a :=
    fun a => WireM.oracleCircW_bit a hA
  have e : (fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) =
      fun z => OW.oracleBitWire n p r Uin (sel z) := funext fun z => hbit (sel z)
  refine ⟨hbit, WireM.oracleCircW_gates_le hA, hU U Uin hU', ?_⟩
  rw [e]
  exact hU U Uin hU'

/-- The statement of `refined_wire_final` follows from `refined_wire_final_addr`. -/
theorem refined_wire_final_of_addr (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, aw, h1, h2, h3, h4, -, -, -, hU⟩ :=
    refined_wire_final_addr n p r
  exact ⟨W, A, iW, jW, iA, jA, os, sel, inp, h1, h2, h3, h4, hU⟩

end RS

end Refined

end LinearQuerySynthesis
