/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CntS
import LinearQuerySynthesis.Refined.WireTop

/-!
# The levels of Appendix H.4 in elementary gates

* `locBit`: bit `u` of the local field `(x, m, a, offset, label word)` of a lookup, in the layout
  of the wire oracle's address (`WireA.addrW`).
* **`LevelSpecXE`**: the level specification `LevelSpecX` for the preparations `IvB.famXW` of the
  wire oracle, together with an encoding `E` of the level register on register wires `WR`: the
  index on known wires (`ChildIdxE`), the grid point of every level `l ≤ i` on known wires `hw l`
  (in the layout of `GridQ.bgEnc`), every bit of the local field of every lookup either on a known
  register wire or `0` (`lw`), an elementary word circuit `e` on `WR ⊕ (WP ⊕ QA)` (with a pool `WP`
  of clean wires, which contains a stage pool `ιS : StPoolX ↪ WP` for the next stage, and the
  clean reference wires `QA` of the grid transforms) implementing the level circuit within `ε`, the
  counts of its wires and gates, a circuit `eo` with the preparations of the reference removed
  (`RefC.RefRel` for `prefX` at the coefficients `RefP.abR`) and its gates, and the clean code of
  the data port `0`, which is `0` on every register wire.
* `idxS_enum`, `stIdxE`: the index of a stage register on its first `K₁` wires.
* **`levelSpecXE_succ`**: one stage (`xst_wimpl`, `xst_refRel`), adding `24 εg`
  (`εg = 2·e_*·8·2^{-r}`, the grid transforms) to the child's error; the stage uses the child's pool
  and reference, so the pool does not grow.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW Bin WireA

/-! ### The local field in bits -/

/-- **Bit `u` of the local field** `(x, m, a, offset, label word)` of a lookup: `x`, `m`, `a` in
`K₁` bits each, the offset in `q` bits, the label word. -/
def locBit (K₁ q : ℕ) (lc : LocX K₁ (2 ^ q)) (u : Fin (4 * K₁ + q)) : ZMod 2 :=
  if (u : ℕ) < K₁ then nbit lc.1 u
  else if (u : ℕ) < 2 * K₁ then nbit lc.2.1 (u - K₁)
  else if (u : ℕ) < 3 * K₁ then nbit lc.2.2.1 (u - 2 * K₁)
  else if h4 : (u : ℕ) < 3 * K₁ + q then nbit lc.2.2.2.1 (u - 3 * K₁)
  else lc.2.2.2.2 ⟨u - (3 * K₁ + q), by have := u.2; omega⟩

/-! ### The specification -/

section Spec

variable (J L nR K₁ q Kh r β : ℕ) (F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)) (d₀ : ℕ)
  (hd0 : 1 ≤ d₀) (s : ℕ → ℕ)
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The level specification in elementary gates** (see the module docstring). -/
def LevelSpecXE (i d : ℕ) (α : ℝ) (good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop)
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
    (∀ a : Fin d, (a : ℕ) = 0 → E.enc (idxEq.symm (Sum.inl a, rw₀)) = 0)

end Spec

/-! ### The index of a stage register -/

section Idx

variable {K₁ q Kh r β L nR mb s : ℕ} {d : ℕ} {CW Wch : Type*} [Fintype CW] [DecidableEq CW]
  [Fintype Wch] [DecidableEq Wch]

/-- The index of a stage register as the index of the next level. -/
abbrev idxS (L nR s K₁ q Kh r β d : ℕ) (CW : Type*) :
    SRX K₁ q Kh r β L nR s (Fin d) CW ≃ (Fin (d + s) ⊕ Fin L) ×
      ((((BGrid L nR × (Fin (L + 1) × Fin d)) × WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)) ×
        (ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) × Bool)) × CW) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
    (Equiv.refl _))

theorem idxS_enum (x : (Fin d ⊕ Fin s) ⊕ Fin L) :
    (Enum.equiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))) x) : ℕ) =
      Enum.equiv x := by
  rcases x with (a | b) | c
  · show ((finSumFinEquiv (Sum.inl a) : Fin (d + s)) : ℕ) = a
    simp
  · show ((finSumFinEquiv (Sum.inr b) : Fin (d + s)) : ℕ) = d + b
    simp
  · rfl

variable (h : StOK (ppW K₁ q Kh r β) L s mb (Fin d)) (Ech : Enc CW Wch)

/-- **The index of a stage on its first `K₁` register wires.** -/
def stIdxE : ChildIdxE (encPr (encXE (nR := nR) h) Ech) (idxS L nR s K₁ q Kh r β d CW) K₁ where
  ι := ⟨fun j => .inl (.inl j), fun a b e => by simpa using e⟩
  idx y j := by
    show natBits K₁ (Enum.equiv y.1.1) j = _
    rw [show (idxS L nR s K₁ q Kh r β d CW y).1 =
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))) y.1.1 from rfl]
    congr 1
    exact (idxS_enum y.1.1).symm
  rest y y' hy w hw := by
    have hy' : y.1.2 = y'.1.2 ∧ y.2 = y'.2 := by
      simpa [idxS, Equiv.prodAssoc] using hy
    obtain ⟨h1, h2⟩ := hy'
    rcases w with (i | w) | ch
    · exact absurd rfl (hw i)
    · show (encXE h).enc y.1 (.inr w) = (encXE h).enc y'.1 (.inr w)
      have e : y.1 = (y.1.1, y'.1.2) := Prod.ext rfl h1
      rw [e]
      rfl
    · show Ech.enc y.2 ch = Ech.enc y'.2 ch
      rw [h2]

end Idx

/-! ### The local-field wires of a stage -/

section LocW

variable {K₁ q Kh r β L nR s : ℕ} {d : ℕ} {CW Wch : Type*}

/-- **The local-field wires of a lookup of kind `c` of a stage** (degree on `mb = K₁` wires): the
index, the degree, the output index, the offset and the label word of the scratch the kind reads. -/
def stLW (c : Fin 8) (u : Fin (4 * K₁ + q)) : Option (EWX K₁ q Kh r β L nR K₁ ⊕ Wch) :=
  if h1 : (u : ℕ) < K₁ then some (.inl (.inl ⟨u, h1⟩))
  else if h2 : (u : ℕ) < 2 * K₁ then some (.inl (.inr (.inl (.inl (.inr (.inl ⟨u - K₁, by omega⟩))))))
  else if h3 : (u : ℕ) < 3 * K₁ then
    some (.inl (.inr (.inl (.inl (.inr (.inr ⟨u - 2 * K₁, by omega⟩))))))
  else if h4 : (u : ℕ) < 3 * K₁ + q then
    (if c = 2 ∨ c = 3 then some (.inl (.inr (.inr (.inl (.inr (.inl ⟨u - 3 * K₁, by omega⟩))))))
      else some (.inl (.inr (.inl (.inr (.inr (.inr (.inl ⟨u - 3 * K₁, by omega⟩))))))))
  else
    (if c = 2 ∨ c = 3 then
      some (.inl (.inr (.inr (.inl (.inl (.inl ⟨u - (3 * K₁ + q), by have := u.2; omega⟩))))))
      else some (.inl (.inr (.inl (.inr (.inr (.inl (.inl ⟨u - (3 * K₁ + q), by
        have := u.2; omega⟩))))))))

theorem natBits_eq_nbit {K v : ℕ} (hv : v < 2 ^ K) (i : Fin K) : natBits K v i = nbit v i :=
  natBits_nbit hv i

variable [Fintype CW] [DecidableEq CW] [Fintype Wch] [DecidableEq Wch]
  (h : StOK (ppW K₁ q Kh r β) L s K₁ (Fin d)) (Ech : Enc CW Wch)

/-- **The local field of a stage lookup is on the local-field wires.** -/
theorem stLW_spec [NeZero d] (c : Fin 8) (y : SRX K₁ q Kh r β L nR s (Fin d) CW)
    (u : Fin (4 * K₁ + q)) :
    locBit K₁ q ((Enum.equiv y.1.1 : ℕ), (y.1.2.1.1.2.1 : ℕ), (y.1.2.1.1.2.2 : ℕ), offS c y,
      labS c y) u = (stLW (Wch := Wch) c u).elim 0 ((encPr (encXE (nR := nR) h) Ech).enc y) := by
  have hx : (Enum.equiv y.1.1 : ℕ) < 2 ^ K₁ := (Enum.equiv y.1.1).2.trans_le h.hR
  have hm : (y.1.2.1.1.2.1 : ℕ) < 2 ^ K₁ := lt_of_lt_of_le y.1.2.1.1.2.1.isLt h.hmb
  have ha : (y.1.2.1.1.2.2 : ℕ) < 2 ^ K₁ := lt_of_lt_of_le (Enum.equiv y.1.2.1.1.2.2).2 h.hκ
  unfold locBit stLW
  by_cases h1 : (u : ℕ) < K₁
  · rw [ite_eq_left h1, dite_eq_left h1]
    show _ = natBits K₁ (Enum.equiv y.1.1) ⟨u, h1⟩
    rw [natBits_eq_nbit hx]
  by_cases h2 : (u : ℕ) < 2 * K₁
  · rw [ite_eq_right h1, ite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    show _ = natBits K₁ (Enum.equiv y.1.2.1.1.2.1) ⟨u - K₁, by omega⟩
    rw [natBits_eq_nbit (by exact hm)]
    rfl
  by_cases h3 : (u : ℕ) < 3 * K₁
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
    show _ = natBits K₁ (Enum.equiv y.1.2.1.1.2.2) ⟨u - 2 * K₁, by omega⟩
    rw [natBits_eq_nbit (by exact ha)]
    rfl
  by_cases h4 : (u : ℕ) < 3 * K₁ + q
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_left h4, dite_eq_right h1,
      dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
    unfold offS
    by_cases hc : c = 2 ∨ c = 3
    · rw [ite_eq_left hc, ite_eq_left hc]
      show _ = natBits q (Enum.equiv y.1.2.2.1.2.1) ⟨u - 3 * K₁, by omega⟩
      rw [natBits_eq_nbit (by exact (Enum.equiv y.1.2.2.1.2.1).2)]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
      show _ = natBits q (Enum.equiv y.1.2.1.2.2.2.1) ⟨u - 3 * K₁, by omega⟩
      rw [natBits_eq_nbit (by exact (Enum.equiv y.1.2.1.2.2.2.1).2)]
      rfl
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_right h4, dite_eq_right h1,
      dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
    unfold labS
    by_cases hc : c = 2 ∨ c = 3
    · rw [ite_eq_left hc, ite_eq_left hc]
      show _ = (wordLeaf K₁).E.enc y.1.2.2.1.1.1 _
      rw [wordLeaf_enc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      show _ = (wordLeaf K₁).E.enc y.1.2.1.2.2.1.1 _
      rw [wordLeaf_enc]

end LocW

/-! ### One stage -/

section Succ

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

theorem option_elim_map_inr {A B : Type*} (o : Option A) (f : A ⊕ B → ZMod 2) :
    (o.map Sum.inl).elim 0 f = o.elim 0 (fun a => f (Sum.inl a)) := by
  cases o <;> rfl

theorem option_elim_map_inr' {A B : Type*} (o : Option B) (f : A ⊕ B → ZMod 2) :
    (o.map Sum.inr).elim 0 f = o.elim 0 (fun b => f (Sum.inr b)) := by
  cases o <;> rfl

/-- **One stage of Appendix H.4 in elementary gates**: from a level-`i` specification with error
`α` and implementation error `ε`, the stage with local reflections gives level `i + 1` with the
error of `levelSpecX_succ` and implementation error `24 εg + ε`, `εg = 2·e_*·8·2^{-r}` (the
grid transforms); the degree register on `K₁` wires. -/
theorem levelSpecXE_succ (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw)
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    {i : ℕ} {α η ε : ℝ}
    {good : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    {wR wP gC gO : ℕ}
    (h : LevelSpecXE J L nR K₁ q Kh r β F d₀ hd0 s RR i (dimR d₀ s i) α good ε wR wP gC gO)
    (hi : i + 1 ≤ J)
    {K : Code 𝔽 (s (i + 1)) nR} (hK : K.Valid) (hL1 : 1 ≤ L) (hη : 0 < η)
    (hKC : 2 * (L + 1) * dimR d₀ s i ≤ 2 ^ K₁) (hKR : dimR d₀ s i + s (i + 1) + L ≤ 2 ^ K₁)
    (hα : 0 ≤ α) (hvR : ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid (2 ^ q) (2 ^ β))
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) y -
      Bin.rowState (s := s (i + 1)) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    (hLK : L + 1 ≤ 2 ^ K₁) :
    LevelSpecXE J L nR K₁ q Kh r β F d₀ hd0 s RR (i + 1) (dimR d₀ s (i + 1))
      (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
        (IvB.famXW q Kh r β hKh).εΦ))))
      (fun U o => Bin.StageGood (2 ^ q) (2 ^ β) η K U o.1 ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)) (o.2 z))
      (24 * (2 * (estar L * (8 * (1 / 2 ^ r)))) + ε)
      (Fintype.card (EWX K₁ q Kh r β L nR K₁) + wR) wP (stGX K₁ q Kh r β L nR K₁ + gC)
      (stGOX K₁ q Kh r β L nR K₁ + gO) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, eCh, ιS, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, hgC,
    ⟨eo, hRO, hgO⟩, hz⟩ := h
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
      ⟨stOpsXO K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS tg ci eo, ?_, ?_⟩, ?_⟩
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

end Succ

end RS

end Refined

end LinearQuerySynthesis
