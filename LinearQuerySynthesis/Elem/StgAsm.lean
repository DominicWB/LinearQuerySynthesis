/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.StgPort

/-!
# A stage in elementary gates: assembly

The flagged stage `stageCF` (the amplified input encoder, the child call, the adjoint amplified
output encoder, the row permutation) as an elementary word circuit on the stage wires: the encoder
registers and the child's register wires, with the pool `StPoolW` (the stage's pool `StPool` and
the child's pool, so that the port tests read register wires only): the encoder gates (`gate₂_impl`, `gate₄_impl`, `gate₅_impl`, `gate₆_impl` lifted by
`st_encGate_impl`), the preparations (`st_col_wimpl`, `st_row_wimpl`), the reflections
(`st_rOut_impl`, `st_rIn_impl`), the exchange with the child (`st_swap_impl`), the child
(`st_child2_wimpl`, the child's operations on its register and pool wires) and the permutation
(`st_perm_wimpl`).

* `StPool`, `StPoolW` and their parts; the circuits `g2C`, `g4C`, `g5C`, `g6C`, `swC`.
* `colOps`, `rowOps`, `unInOps`, `unOutOps`, `ampOps`, `chOps`, **`stOps`**.
* **`st_wimpl`**: `stOps` implements `stageCF` within `stErr`; `stErr_eq`:
  `stErr = 18 (L+1) qftErr(η, k) + 12 ε_P + ε_child`.
* `codeCol_eq`, `codeRow_eq`: the codes of the construction are the binary codes.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The codes -/

section Codes

variable {L s : ℕ} {κ : Type*} [Enum κ] {K₁ : ℕ}

theorem codeCol_eq {a₀ : κ} (ha₀ : (Enum.equiv a₀ : ℕ) = 0) :
    codeCol (L := L) (K₁ := K₁) a₀ = enumCode (TgC L κ) K₁ := by
  refine zcode_eq_enumCode ?_
  rw [Enum.equiv_prod_val, Enum.equiv_prod_val, ha₀]; rfl

theorem codeRow_eq {a₀ : κ} (ha₀ : (Enum.equiv a₀ : ℕ) = 0) :
    codeRow (L := L) (s := s) (K₁ := K₁) a₀ = enumCode (TgR L s κ) K₁ :=
  zcode_eq_enumCode ha₀

end Codes

/-! ### The pool -/

section Pool

variable (pp : PPar) (k L mb : ℕ) (Wch : Type*) [Fintype Wch] [DecidableEq Wch]

/-- **The pool of a stage**: the ancillas of the grid Fourier transform, the degree test, the grid
negation, the core preparation gates, the two exchanges, the binary exchange with the child, the
two port tests. -/
abbrev StPool := Unit ⊕ (DtA k mb ⊕ (NegA k L ⊕ (PCore pp ⊕ (PMixA pp mb pp.K₁ ⊕ (PDecA pp ⊕
  (BsA pp.K₁ ⊕ (PtA (nOut pp k L mb Wch) 0 (wdOut pp k L mb Wch) ⊕
    PtA (nIn pp k L mb Wch) pp.K₁ (wdIn pp k L mb Wch))))))))

-- The instances of the nine-fold sum, once (the instance terms are large).
set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instFintypeStPool : Fintype (StPool pp k L mb Wch) := by
  unfold StPool; infer_instance

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instDecEqStPool : DecidableEq (StPool pp k L mb Wch) := by
  unfold StPool; infer_instance

/-- **The pool of a stage with the child's pool.** -/
abbrev StPoolW (WP : Type*) := StPool pp k L mb Wch ⊕ WP

variable {pp k L mb Wch} {WP : Type*}

def pqU : Unit ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inl a), fun a b _ => Subsingleton.elim a b⟩
def pqDt : DtA k mb ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inr (Sum.inl a)), fun a b e => by simpa using e⟩
def pqNg : NegA k L ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inr (Sum.inr (Sum.inl a))), fun a b e => by simpa using e⟩
def pqCo : PCore pp ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))), fun a b e => by simpa using e⟩
def pqMx : PMixA pp mb pp.K₁ ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))),
    fun a b e => by simpa using e⟩
def pqDc : PDecA pp ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))),
    fun a b e => by simpa using e⟩
def pqBs : BsA pp.K₁ ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))))),
    fun a b e => by simpa using e⟩
def pqTo : PtA (nOut pp k L mb Wch) 0 (wdOut pp k L mb Wch) ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inl a)))))))), fun a b e => by simpa using e⟩
def pqTi : PtA (nIn pp k L mb Wch) pp.K₁ (wdIn pp k L mb Wch) ↪ StPoolW pp k L mb Wch WP :=
  ⟨fun a => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr a)))))))), fun a b e => by simpa using e⟩
def pqCh : WP ↪ StPoolW pp k L mb Wch WP := ⟨Sum.inr, Sum.inr_injective⟩

end Pool

/-! ### The circuits and the operations -/

section Ops

variable (pp : PPar) (k L s mb : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]

/-- The stage wires: the encoder registers and the child's register wires; the stage pool and
the child's pool. -/
abbrev StWq := StW pp k L mb Wch (StPoolW pp k L mb Wch WP)

/-- The encoder wires and the pool in the stage. -/
noncomputable abbrev ιEnc : StEW pp k L mb ⊕ StPoolW pp k L mb Wch WP ↪ StWq pp k L mb Wch WP :=
  stEWEmb (Function.Embedding.refl _)

/-- `gate₅` in elementary gates on the stage. -/
noncomputable def g5C (wd : ℝ → List OG) : ECirc (StWq pp k L mb Wch WP) :=
  ((gridQft k L wd).map (gridPart k L (WI := Fin pp.K₁) (WT := Fin mb ⊕ Fin pp.K₁)
    (WC := Fin 1 ⊕ SW pp) (WR := SW pp) (WB := Fin 1) (pqU ()))).map (ιEnc pp k L mb Wch WP)

/-- `gate₂` in elementary gates on the stage. -/
noncomputable def g2C (wd : ℝ → List OG) : ECirc (StWq pp k L mb Wch WP) :=
  ((gridQft k L wd).adj.map (gridPart k L (WI := Fin pp.K₁) (WT := Fin mb ⊕ Fin pp.K₁)
    (WC := Fin 1 ⊕ SW pp) (WR := SW pp) (WB := Fin 1) (pqU ()))).map (ιEnc pp k L mb Wch WP)

/-- `gate₄` in elementary gates on the stage. -/
noncomputable def g4C : ECirc (StWq pp k L mb Wch WP) :=
  ((dtC k L mb (Wκ := Fin pp.K₁)).map (dtPart k L mb (WI := Fin pp.K₁) (WC := Fin 1 ⊕ SW pp)
    (WR := SW pp) pqDt)).map (ιEnc pp k L mb Wch WP)

/-- `gate₆` in elementary gates on the stage. -/
noncomputable def g6C : ECirc (StWq pp k L mb Wch WP) :=
  ((negC k L).map (gridPartA k L (WI := Fin pp.K₁) (WT := Fin mb ⊕ Fin pp.K₁)
    (WC := Fin 1 ⊕ SW pp) (WR := SW pp) (WB := Fin 1) pqNg)).map (ιEnc pp k L mb Wch WP)

variable {T : Type*}

/-- The column preparation. -/
noncomputable def colOps (wd : ℝ → List OG) (t₁ t₂ : T) :
    List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP)) :=
  EOps.ofCirc (g5C pp k L mb Wch WP wd) ++
    (pOps pp (MixW mb pp.K₁) wd pqCo
      (pMixC pp mb pp.K₁ (Enum.card κ) (Enum.card (TgC L κ)) pqMx) t₁ t₂).map
        (EOp.map (ιC pp k L mb Wch _))

/-- The row preparation. -/
noncomputable def rowOps (wd : ℝ → List OG) (t₁ t₂ : T) :
    List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP)) :=
  (pOps pp (Fin pp.K₁) wd pqCo (pDecC pp (Enum.card (TgR L s κ)) pqDc) t₁ t₂).map
    (EOp.map (ιR pp k L mb Wch _))

/-- The unamplified input encoder. -/
noncomputable def unInOps (wd : ℝ → List OG) (tc₁ tc₂ tr₁ tr₂ : T) :
    List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP)) :=
  colOps pp k L mb κ Wch WP wd tc₁ tc₂ ++ (EOps.ofCirc (g2C pp k L mb Wch WP wd) ++
    (EOps.adj (rowOps pp k L s mb κ Wch WP wd tr₁ tr₂) ++ (EOps.ofCirc (g4C pp k L mb Wch WP) ++
      EOps.ofCirc (g5C pp k L mb Wch WP wd))))

/-- The unamplified output encoder. -/
noncomputable def unOutOps (wd : ℝ → List OG) (tc₁ tc₂ tr₁ tr₂ : T) :
    List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP)) :=
  colOps pp k L mb κ Wch WP wd tc₁ tc₂ ++ (EOps.ofCirc (g2C pp k L mb Wch WP wd) ++
    (EOps.adj (rowOps pp k L s mb κ Wch WP wd tr₁ tr₂) ++ (EOps.ofCirc (g4C pp k L mb Wch WP) ++
      (EOps.ofCirc (g5C pp k L mb Wch WP wd) ++ EOps.ofCirc (g6C pp k L mb Wch WP)))))

/-- One round of amplification. -/
noncomputable def ampOps (u : List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP))) :
    List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP)) :=
  u ++ (EOps.ofCirc (rOutC (pqTo (pp := pp) (k := k) (L := L) (mb := mb) (Wch := Wch) (WP := WP)))
    ++ (EOps.adj u ++ (EOps.ofCirc (rInC (κ := κ) (s := s) (pqTi (pp := pp) (k := k) (L := L)
      (mb := mb) (Wch := Wch) (WP := WP))) ++ u)))

variable {CW : Type*} [Fintype CW] [DecidableEq CW] {NCh : NumEnc CW Wch} {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

/-- The exchange with the child. -/
noncomputable def swC (ci : ChildIdx NCh idxEq pp.K₁) : ECirc (StWq pp k L mb Wch WP) :=
  binSwapC (Enum.card κ) (ιKap pp k L mb Wch _) (ιChI NCh ci) (ιKap_ne_ιChI NCh ci)
    ⟨fun a => Sum.inr (pqBs a), fun a b e => by simpa using e⟩

/-- The child call. -/
noncomputable def chOps (ci : ChildIdx NCh idxEq pp.K₁)
    (eCh : List (EOp T (pp.K₁ + pp.KW) (Wch ⊕ WP))) :
    List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP)) :=
  EOps.ofCirc (swC pp k L mb κ Wch WP ci) ++ (eCh.map (EOp.map (ιCh2 pp k L mb pqCh)) ++
    EOps.ofCirc (swC pp k L mb κ Wch WP ci))

/-- **The elementary word circuit of a stage.** -/
noncomputable def stOps (wd : ℝ → List OG) (tg : Fin 8 → T) (ci : ChildIdx NCh idxEq pp.K₁)
    (eCh : List (EOp T (pp.K₁ + pp.KW) (Wch ⊕ WP))) :
    List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP)) :=
  ampOps pp k L s mb κ Wch WP (unInOps pp k L s mb κ Wch WP wd (tg 0) (tg 1) (tg 2) (tg 3)) ++
    (chOps pp k L mb κ Wch WP ci eCh ++
      (EOps.adj (ampOps pp k L s mb κ Wch WP (unOutOps pp k L s mb κ Wch WP wd (tg 4) (tg 5)
        (tg 2) (tg 3))) ++
        (permOps pp pqDc (Enum.card (TgR L s κ)) (tg 6) (tg 7)).map (EOp.map (ιR pp k L mb Wch _))))

end Ops

/-! ### The error -/

/-- The error of the preparation gates, in the form of `pOps_wimpl`. -/
noncomputable def pErrS (pp : PPar) (η : ℝ) : ℝ :=
  0 + (0 + (0 + ((6 * η * pp.b + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) + (2 * η * pp.bB +
    (0 + 0)))))

/-- **The error of a stage**, in the form of the derivation: the encoder gates `εg`, the
preparations `εP`, the child `εc`. -/
noncomputable def stErr (εg εP εc : ℝ) : ℝ :=
  ((εg + εP) + (εg + (εP + (0 + εg)))) + (0 + (((εg + εP) + (εg + (εP + (0 + εg)))) +
    (0 + ((εg + εP) + (εg + (εP + (0 + εg))))))) +
  ((0 + (εc + 0)) +
  ((((εg + εP) + (εg + (εP + (0 + (εg + 0))))) + (0 + (((εg + εP) + (εg + (εP + (0 + (εg + 0))))) +
    (0 + ((εg + εP) + (εg + (εP + (0 + (εg + 0))))))))) + (0 + (0 + 0))))

theorem stErr_eq (εg εP εc : ℝ) : stErr εg εP εc = 18 * εg + 12 * εP + εc := by
  unfold stErr; ring

/-! ### The implementation -/

section Impl

variable {pp : PPar} {k L s mb : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr} {WP : Type*} [Fintype WP] [DecidableEq WP]

/-- **A stage in elementary gates**: for rotation words within `η`, an exact-angle preparation
family at the parameters, a child index on known wires, a clean child port encoded as zeros at a
clean index of number `0`, and a child circuit implemented within `εc`, the elementary word
circuit `stOps` implements the stage within `stErr`. -/
theorem st_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {T : Type*} (tg : Fin 8 → T)
    (ci : ChildIdx NCh idxEq pp.K₁) (a₀ : κ) (cwr₀ : CWr) (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (hz : NCh.E.enc (childPort idxEq cwr₀ a₀) = 0) {child : WCirc T (pp.K₁ + pp.KW) CW}
    {eCh : List (EOp T (pp.K₁ + pp.KW) (Wch ⊕ WP))} {εc : ℝ}
    (hc : WImpl (NCh.addClean WP).E eCh child εc) :
    WImpl (stE k h NCh (StPoolW pp k L mb Wch WP)) (stOps pp k L s mb κ Wch WP wd tg ci eCh)
      (stageCF (M := 2 ^ k) (s := s) (pp.famE hp hKh hb) (enumCode (TgC L κ) pp.K₁)
        (enumCode (TgR L s κ) pp.K₁) (enumCode (TgR L s κ) pp.K₁) tg a₀ idxEq cwr₀ child)
      (stErr ((L + 1) * qftErr η k) (pErrS pp η) εc) := by
  -- the encoder gates
  have y₀ : StER pp k L s κ := Classical.arbitrary _
  have h5 := st_encGate_impl (PS := StPoolW pp k L mb Wch WP) h NCh (Function.Embedding.refl _)
    (gate₅_impl (s := s) (κ := κ) _ _ _ _ _ (pqU ()) y₀ hwd)
  have h2 := st_encGate_impl (PS := StPoolW pp k L mb Wch WP) h NCh (Function.Embedding.refl _)
    (gate₂_impl (s := s) (κ := κ) _ _ _ _ _ (pqU ()) y₀ hwd)
  have h4 := st_encGate_impl (PS := StPoolW pp k L mb Wch WP) h NCh (Function.Embedding.refl _)
    (gate₄_impl (s := s) (κ := κ) h.hmb _ _ _ _ pqDt y₀)
  have h6 := st_encGate_impl (PS := StPoolW pp k L mb Wch WP) h NCh (Function.Embedding.refl _)
    (gate₆_impl (s := s) (κ := κ) _ _ _ _ _ pqNg y₀)
  -- the preparations
  have hcol := st_col_wimpl h NCh (k := k) (PS := StPoolW pp k L mb Wch WP) (T := T) hp hKh hb hwd
    pqCo pqMx
  have hrow := st_row_wimpl h NCh (k := k) (PS := StPoolW pp k L mb Wch WP) (T := T) hp hKh hb hwd
    pqCo pqDc
  -- the encoders
  have hIn : WImpl (stE k h NCh (StPoolW pp k L mb Wch WP))
      (unInOps pp k L s mb κ Wch WP wd (tg 0) (tg 1) (tg 2) (tg 3))
      (unampInCF (M := 2 ^ k) (s := s) (CW := CW) (pp.famE hp hKh hb) (enumCode (TgC L κ) pp.K₁)
        (enumCode (TgR L s κ) pp.K₁) (tg 0) (tg 1) (tg 2) (tg 3))
      (((L + 1) * qftErr η k + pErrS pp η) + ((L + 1) * qftErr η k + (pErrS pp η +
        (0 + (L + 1) * qftErr η k)))) :=
    .seq (.seq (.gate h5) (hcol (tg 0) (tg 1))) (.seq (.gate h2)
      (.seq ((hrow (tg 2) (tg 3)).adj (isUnitary_rowPrepCF _ _ _ _)) (.seq (.gate h4) (.gate h5))))
  have hOut : WImpl (stE k h NCh (StPoolW pp k L mb Wch WP))
      (unOutOps pp k L s mb κ Wch WP wd (tg 4) (tg 5) (tg 2) (tg 3))
      (unampOutCF (M := 2 ^ k) (s := s) (CW := CW) (pp.famE hp hKh hb) (enumCode (TgC L κ) pp.K₁)
        (enumCode (TgR L s κ) pp.K₁) (tg 4) (tg 5) (tg 2) (tg 3))
      (((L + 1) * qftErr η k + pErrS pp η) + ((L + 1) * qftErr η k + (pErrS pp η +
        (0 + ((L + 1) * qftErr η k + 0))))) :=
    .seq (.seq (.gate h5) (hcol (tg 4) (tg 5))) (.seq (.gate h2)
      (.seq ((hrow (tg 2) (tg 3)).adj (isUnitary_rowPrepCF _ _ _ _)) (.seq (.gate h4)
        (.seq (.gate h5) (.gate h6)))))
  -- the reflections
  have hrO := st_rOut_impl h NCh (k := k) (s := s) (idxEq := idxEq) a₀ cwr₀ ha₀ hz
    (pqTo (pp := pp) (k := k) (L := L) (mb := mb) (Wch := Wch) (WP := WP))
  have hrI := st_rIn_impl h NCh (k := k) (s := s) (idxEq := idxEq) a₀ cwr₀ ha₀ hz
    (pqTi (pp := pp) (k := k) (L := L) (mb := mb) (Wch := Wch) (WP := WP))
  have hAIn := WImpl.seq hIn (WImpl.seq (WImpl.gate hrO) (WImpl.seq
    (hIn.adj (isUnitary_unampInCF _ _ _ _ _ _ _)) (WImpl.seq (WImpl.gate hrI) hIn)))
  have hAOut := WImpl.seq hOut (WImpl.seq (WImpl.gate hrO) (WImpl.seq
    (hOut.adj (isUnitary_unampOutCF _ _ _ _ _ _ _)) (WImpl.seq (WImpl.gate hrI) hOut)))
  -- the child call
  have hsw := st_swap_impl h NCh (k := k) (s := s) ci
    (pqBs (pp := pp) (k := k) (L := L) (mb := mb) (Wch := Wch) (WP := WP))
  have hChild := WImpl.seq (WImpl.gate hsw) (WImpl.seq (st_child2_wimpl h NCh
    (PS := StPoolW pp k L mb Wch WP) pqCh hc) (WImpl.gate hsw))
  -- the permutation
  have hperm := st_perm_wimpl h NCh (k := k) (PS := StPoolW pp k L mb Wch WP) pqDc (tg 6) (tg 7)
  have hAOutU := isUnitary_ampC (isUnitary_unampOutCF (pp.famE hp hKh hb) (M := 2 ^ k) (s := s)
    (CW := CW) (enumCode (TgC L κ) pp.K₁) (enumCode (TgR L s κ) pp.K₁) (tg 4) (tg 5) (tg 2)
    (tg 3)) (portInF_isometry a₀ idxEq cwr₀) (portOutF_isometry a₀ idxEq cwr₀)
  exact WImpl.seq hAIn (WImpl.seq hChild (WImpl.seq (hAOut.adj hAOutU) hperm))

end Impl

end Elem

end LinearQuerySynthesis
