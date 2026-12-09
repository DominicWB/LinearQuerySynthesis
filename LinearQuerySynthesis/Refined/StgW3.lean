/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StgW2
import LinearQuerySynthesis.Refined.LinDeg
import LinearQuerySynthesis.Refined.RefCancel

/-!
# A stage of Appendix H.4 in elementary gates: the gates of the encoder registers

* `QA`, `ιQ`, `qftX`, `qftAdjX`: the grid Fourier transform of `GridQ.refGridQft_impl` (the
  reference prepared and unprepared by coefficient rotations) on the phase wires and pool wires.
* **`xgate₅_impl`**, **`xgate₂_impl`**: `Bin.gate₅` and `Bin.gate₂` within `2·e_*·8·2^{-r}` each.
* `gate₆_eq_sq`, **`xgate₆_impl`**: `Bin.gate₆ = gate₂²`, by two inverse transforms.
* `degPermB_spec`, `degPermB_symm_spec`: the degree test `Bin.degPerm` in numbers.
* `dtInX`, `dtCX`, `τX`, **`xgate₄_impl`**: the degree test `Bin.gate₄` on the degree coordinate of the
  phase, the degree and the degree flag, by the let-program `Elem.dtProg` at `k = e_*`, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW Bin

/-! ### The grid transforms -/

section QFT

variable (r L : ℕ)

/-- **The ancillas of a grid transform**: the reference and the workspace of the transforms, the
record wires of the rotations, the rotation workspace. -/
abbrev QA := (Fin (GradG.gW (estar L)) ⊕ Fin (2 * r + 4)) ⊕ Fin (CoefG.nW r)

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  {P' : Type*} [Fintype P'] [DecidableEq P'] (h : StOK (ppW K₁ q Kh r β) L s mb κ)

variable (K₁ q Kh β nR mb) in
/-- The wires of a grid transform among the encoder wires and the pool. -/
def ιQF (pq : QA r L ↪ P') : RefP.Wf (GridQ.GW L nR) (estar L) r →
    EWX K₁ q Kh r β L nR mb ⊕ P'
  | .inl (.inl (.inl g)) => .inl (.inr (.inl (.inl (.inl g))))
  | .inl (.inl (.inr j)) => .inr (pq (.inl (.inl j)))
  | .inl (.inr j) => .inr (pq (.inl (.inr j)))
  | .inr j => .inr (pq (.inr j))

theorem ιQF_inj (pq : QA r L ↪ P') : Function.Injective (ιQF K₁ q Kh β nR mb pq) := by
  rintro (((g | j) | j) | j) (((g' | j') | j') | j') e <;>
    simp only [ιQF, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  all_goals first
    | rw [e]
    | (have := pq.injective e; simp_all)

variable (K₁ q Kh β nR mb) in
/-- The wires of a grid transform. -/
def ιQ (pq : QA r L ↪ P') : RefP.Wf (GridQ.GW L nR) (estar L) r ↪ EWX K₁ q Kh r β L nR mb ⊕ P' :=
  ⟨ιQF K₁ q Kh β nR mb pq, ιQF_inj pq⟩

variable (K₁ q Kh β nR mb) in
/-- **The grid Fourier transform on the encoder wires.** -/
noncomputable def qftX (ab : Fin (estar L) → ℤ × ℤ) (pq : QA r L ↪ P') :
    ECirc (EWX K₁ q Kh r β L nR mb ⊕ P') :=
  (RefP.refConj r ab (GridQ.bgQft L nR)).map (ιQ K₁ q Kh β nR mb pq)

variable (K₁ q Kh β nR mb) in
/-- **The inverse grid Fourier transform on the encoder wires.** -/
noncomputable def qftAdjX (ab : Fin (estar L) → ℤ × ℤ) (pq : QA r L ↪ P') :
    ECirc (EWX K₁ q Kh r β L nR mb ⊕ P') :=
  (RefP.refConj r ab (GridQ.bgQft L nR)).adj.map (ιQ K₁ q Kh β nR mb pq)

/-- The phase register and the rest. -/
abbrev ePhX := (Bin.eqPh (L := L) (nR := nR) (s := s) (κ := κ)
  (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
  (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))).trans (Equiv.punitProd _)

theorem qft_h1 (pq : QA r L ↪ P') (y : ERX K₁ q Kh r β L nR s κ)
    (w : RefP.Wf (GridQ.GW L nR) (estar L) r) :
    (encPool (encXE h) P').enc y (ιQ K₁ q Kh β nR mb pq w) =
      ((RefP.dE (GridQ.GW L nR) (estar L) r).comp (GridQ.bgEnc L nR)).enc
        (ePhX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) y).1 w := by
  rcases w with (((g | j) | j) | j)
  all_goals rfl

theorem qft_h2 (pq : QA r L ↪ P') (y y' : ERX K₁ q Kh r β L nR s κ)
    (hyy : (ePhX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) y).2 =
      (ePhX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) y').2)
    (w : EWX K₁ q Kh r β L nR mb ⊕ P') (hw : w ∉ Set.range (ιQ K₁ q Kh β nR mb pq)) :
    (encPool (encXE h) P').enc y w = (encPool (encXE h) P').enc y' w := by
  have e : ∀ z : ERX K₁ q Kh r β L nR s κ,
      (ePhX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) z).2 =
        ((z.2.1.1.2, z.2.1.2), (z.1, z.2.2)) := fun z => rfl
  rw [e, e] at hyy
  simp only [Prod.mk.injEq] at hyy
  obtain ⟨⟨hT, hC⟩, hI, hR⟩ := hyy
  rcases w with ((i | (((g | t) | c) | rb)) | p)
  · show natBits K₁ (Enum.equiv y.1) i = natBits K₁ (Enum.equiv y'.1) i
    rw [hI]
  · exact absurd ⟨.inl (.inl (.inl g)), rfl⟩ hw
  · show (encPr (NumEnc.leaf (Fin (L + 1)) mb h.hmb (Nat.succ_pos L)).E
        (NumEnc.leaf κ K₁ h.hκ h.hκp).E).enc y.2.1.1.2 t =
      (encPr (NumEnc.leaf (Fin (L + 1)) mb h.hmb (Nat.succ_pos L)).E
        (NumEnc.leaf κ K₁ h.hκ h.hκp).E).enc y'.2.1.1.2 t
    rw [hT]
  · show (encPr boolLeaf.E (scrE K₁ (CoefW.KW q Kh r β) q r)).enc y.2.1.2 c =
      (encPr boolLeaf.E (scrE K₁ (CoefW.KW q Kh r β) q r)).enc y'.2.1.2 c
    rw [hC]
  · show (encPr (scrE K₁ (CoefW.KW q Kh r β) q r) boolLeaf.E).enc y.2.2 rb =
      (encPr (scrE K₁ (CoefW.KW q Kh r β) q r) boolLeaf.E).enc y'.2.2 rb
    rw [hR]
  · rfl

/-- **`Bin.gate₅`, the Fourier transform of the phase**, by the grid transform with its prepared
reference, within `2·e_*·8·2^{-r}`. -/
theorem xgate₅_impl (pq : QA r L ↪ P') (y₀ : ERX K₁ q Kh r β L nR s κ)
    {ab : Fin (estar L) → ℤ × ℤ} (hab : RefP.CoefOK r (estar L) ab) :
    Impl (encPool (encXE h) P') (qftX K₁ q Kh β nR mb ab pq).eval
      (Bin.gate₅ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)))
      (2 * (estar L * (8 * (1 / 2 ^ r)))) := by
  rw [Bin.gate₅, regGate_unit_eq]
  exact Impl.sub ePhX (ιQ K₁ q Kh β nR mb pq) 0 (ePhX y₀).2 (qft_h1 h pq) (qft_h2 h pq)
    (GridQ.refGridQft_impl L nR hab)

/-- **`Bin.gate₂`, the inverse Fourier transform of the phase**, by the adjoint circuit, within
`2·e_*·8·2^{-r}`. -/
theorem xgate₂_impl (pq : QA r L ↪ P') (y₀ : ERX K₁ q Kh r β L nR s κ)
    {ab : Fin (estar L) → ℤ × ℤ} (hab : RefP.CoefOK r (estar L) ab) :
    Impl (encPool (encXE h) P') (qftAdjX K₁ q Kh β nR mb ab pq).eval
      (Bin.gate₂ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)))
      (2 * (estar L * (8 * (1 / 2 ^ r)))) := by
  rw [Bin.gate₂, regGate_unit_eq]
  exact Impl.sub ePhX (ιQ K₁ q Kh β nR mb pq) 0 (ePhX y₀).2 (qft_h1 h pq) (qft_h2 h pq)
    ((GridQ.refGridQft_impl L nR hab).adj_circ Bin.fourierMat_mem_unitaryGroup)

/-- **The negation of the phase is the square of the inverse transform.** -/
theorem gate₆_eq_sq {Wc Wr : Type*} [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr] :
    (Bin.gate₆ : Matrix (Bin.EncReg L nR s κ Wc Wr) (Bin.EncReg L nR s κ Wc Wr) ℂ) =
      Bin.gate₂ * Bin.gate₂ := by
  rw [Bin.gate₂, regGate_mul_same, Bin.gate₆]
  congr 1
  funext _
  have hU := Bin.fourierMat_mem_unitaryGroup (L := L) (nR := nR)
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
  calc permMat (Equiv.neg (BGrid L nR))
      = permMat (Equiv.neg (BGrid L nR)) * (Bin.fourierMat (L := L) (nR := nR) *
          (Bin.fourierMat (L := L) (nR := nR))ᴴ) := by rw [hU, Matrix.mul_one]
    _ = (permMat (Equiv.neg (BGrid L nR)) * Bin.fourierMat (L := L) (nR := nR)) *
          (Bin.fourierMat (L := L) (nR := nR))ᴴ := by rw [Matrix.mul_assoc]
    _ = _ := by rw [Bin.negFourier_eq]

/-- **`Bin.gate₆`, the negation of the phase**, by two inverse transforms, within
`2·(2·e_*·8·2^{-r})`. -/
theorem xgate₆_impl (pq : QA r L ↪ P') (y₀ : ERX K₁ q Kh r β L nR s κ)
    {ab : Fin (estar L) → ℤ × ℤ} (hab : RefP.CoefOK r (estar L) ab) :
    Impl (encPool (encXE h) P') (qftAdjX K₁ q Kh β nR mb ab pq ++
        qftAdjX K₁ q Kh β nR mb ab pq).eval
      (Bin.gate₆ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)))
      (2 * (estar L * (8 * (1 / 2 ^ r))) + 2 * (estar L * (8 * (1 / 2 ^ r)))) := by
  rw [gate₆_eq_sq]
  exact Impl.append (xgate₂_impl h pq y₀ hab) (xgate₂_impl h pq y₀ hab)
    (norm_le_one_of_mem_unitaryGroup (gate₂_memX (L := L) (nR := nR) (s := s) (κ := κ)
      (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q) (F := IvC.FW r)))

/-! ### The reference preparation on the ancillas of a transform -/

variable (r L) in
/-- The wires of the rotation of reference qubit `j` among the ancillas of a grid transform: the
record wires, reference wire `j` as the target, the rotation workspace. -/
def ιJQ (j : Fin (estar L)) : CoefG.Wg (RefP.Xq r) r → QA r L
  | .inl i => .inl (if h : (i : ℕ) < 2 * r + 4 then .inr ⟨i, h⟩ else
      .inl ⟨j, by have := j.isLt; unfold GradG.gW; omega⟩)
  | .inr k => .inr k

variable (r L) in
/-- **The preparation of the phase reference on the ancillas of a grid transform**: the rotation
of every reference qubit. -/
noncomputable def prepQA (ab : Fin (estar L) → ℤ × ℤ) : List (Fin (estar L)) → ECirc (QA r L)
  | [] => []
  | j :: l => (RefP.oneQ r (ab j).1 (ab j).2).map (ιJQ r L j) ++ prepQA ab l

theorem length_prepQA_le (ab : Fin (estar L) → ℤ × ℤ) :
    ∀ l : List (Fin (estar L)), (prepQA r L ab l).length ≤ l.length * (2742 * r + 4587)
  | [] => by simp [prepQA]
  | j :: l => by
    have h1 := RefP.length_oneQ_le (r := r) (ab j).1 (ab j).2
    have h2 := length_prepQA_le ab l
    rw [prepQA, List.length_append, ECirc.length_map, List.length_cons]
    nlinarith

/-- **The preparation of the reference of a transform is the preparation on its ancillas.** -/
theorem prepW_map_ιQF (pq : QA r L ↪ P') (ab : Fin (estar L) → ℤ × ℤ) :
    ∀ l : List (Fin (estar L)), (RefP.prepW r ab l).map (ιQF K₁ q Kh β nR mb pq) =
      (prepQA r L ab l).map (fun a => (Sum.inr (pq a) : EWX K₁ q Kh r β L nR mb ⊕ P'))
  | [] => rfl
  | j :: l => by
    have ih := prepW_map_ιQF pq ab l
    simp only [RefP.prepW, prepQA, ECirc.map, List.map_append] at ih ⊢
    rw [ih, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, EG.map_map]
    congr 1
    funext w
    rcases w with i | k
    · by_cases hi : (i : ℕ) < 2 * r + 4
      · simp only [Function.comp_apply, RefP.ιJ_apply, RefP.ιJf, ιJQ, dite_eq_left hi, ιQF]
      · simp only [Function.comp_apply, RefP.ιJ_apply, RefP.ιJf, ιJQ, dite_eq_right hi, ιQF,
          RefP.refW]
    · rfl

variable (K₁ q Kh β nR mb) in
/-- **The core of a grid transform** on the encoder wires: the transform on the ideal reference. -/
noncomputable def qftCoreX (pq : QA r L ↪ P') : ECirc (EWX K₁ q Kh r β L nR mb ⊕ P') :=
  (RefP.liftC (r := r) (GridQ.bgQft L nR)).map (ιQ K₁ q Kh β nR mb pq)

theorem EG.adj_adj {V : Type*} (g : EG V) : g.adj.adj = g := by cases g <;> rfl

theorem ECirc.adj_adj {V : Type*} (c : ECirc V) : ECirc.adj (ECirc.adj c) = c := by
  simp only [ECirc.adj, List.map_reverse, List.map_map, List.reverse_reverse]
  rw [show (EG.adj ∘ EG.adj : EG V → EG V) = id from funext EG.adj_adj, List.map_id]

theorem ECirc.adj_append {V : Type*} (c₁ c₂ : ECirc V) :
    ECirc.adj (c₁ ++ c₂) = ECirc.adj c₂ ++ ECirc.adj c₁ := by
  simp [ECirc.adj]

/-- **A grid transform is the preparation of its reference, its core and the unpreparation.** -/
theorem qftX_eq (ab : Fin (estar L) → ℤ × ℤ) (pq : QA r L ↪ P') :
    qftX K₁ q Kh β nR mb ab pq =
      (prepQA r L ab (List.finRange (estar L))).map (fun a => Sum.inr (pq a)) ++
        qftCoreX K₁ q Kh β nR mb pq ++
          ECirc.adj ((prepQA r L ab (List.finRange (estar L))).map (fun a => Sum.inr (pq a))) := by
  have h := prepW_map_ιQF (K₁ := K₁) (q := q) (Kh := Kh) (β := β) (nR := nR) (mb := mb) pq ab
    (List.finRange (estar L))
  have hι : (⇑(ιQ K₁ q Kh β nR mb pq) : RefP.Wf (GridQ.GW L nR) (estar L) r → _) =
      ιQF K₁ q Kh β nR mb pq := rfl
  rw [qftX, RefP.refConj, qftCoreX, hι]
  rw [ECirc.map, List.map_append, List.map_append, ← ECirc.map, ← ECirc.map, ← ECirc.map,
    ← RefC.ECirc.adj_map, h]

/-- **An inverse grid transform is the preparation, the inverse core and the unpreparation.** -/
theorem qftAdjX_eq (ab : Fin (estar L) → ℤ × ℤ) (pq : QA r L ↪ P') :
    qftAdjX K₁ q Kh β nR mb ab pq =
      (prepQA r L ab (List.finRange (estar L))).map (fun a => Sum.inr (pq a)) ++
        ECirc.adj (qftCoreX K₁ q Kh β nR mb pq) ++
          ECirc.adj ((prepQA r L ab (List.finRange (estar L))).map (fun a => Sum.inr (pq a))) := by
  rw [qftAdjX, ← RefC.ECirc.adj_map]
  show ECirc.adj (qftX K₁ q Kh β nR mb ab pq) = _
  rw [qftX_eq, ECirc.adj_append, ECirc.adj_append, ECirc.adj_adj, List.append_assoc]

/-- **The gates of the core of a grid transform**: `O(m L + e_*²)` (`∑ e_u² < 6L`). -/
theorem length_qftCoreX_le (pq : QA r L ↪ P') (hL : 1 ≤ L) :
    (qftCoreX K₁ q Kh β nR mb pq).length ≤
      675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) := by
  rw [qftCoreX, ECirc.length_map, RefP.length_liftC]
  have h2 := GridQ.length_qftP_le (E := estar L) (GridQ.bgLists L nR)
  have hsum : ((GridQ.bgLists L nR).map fun l => 675 * l.length ^ 2 + 618 * l.length).sum =
      675 * (estar L ^ 2 + nR * ∑ u : Fin L, eu L (u + 1) ^ 2) +
        618 * (estar L + nR * ∑ u : Fin L, eu L (u + 1)) := by
    rw [GridQ.sum_bgLists]
    simp only [GridQ.regW_length, List.length_map, List.length_finRange, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have e : ∀ x : Fin L, nR * (675 * eu L (↑x + 1) ^ 2 + 618 * eu L (↑x + 1)) =
        675 * (nR * eu L (↑x + 1) ^ 2) + 618 * (nR * eu L (↑x + 1)) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hq := GridQ.sum_fin_eu_sq_lt L hL
  have hl := GridQ.sum_fin_eu_lt L hL
  have hq' : nR * ∑ u : Fin L, eu L (u + 1) ^ 2 ≤ 6 * nR * L := by nlinarith
  have hl' : nR * ∑ u : Fin L, eu L (u + 1) ≤ 2 * nR * L := by nlinarith
  rw [hsum] at h2
  unfold GridQ.bgQft
  nlinarith

end QFT

/-! ### The shared reference -/

section Ref

variable (r L : ℕ)

/-- The reference in a pool and the reference. -/
def qaR (P : Type*) : QA r L ↪ P ⊕ QA r L := ⟨Sum.inr, Sum.inr_injective⟩

/-- The reference among register wires `WR`, a pool `WP` and the reference. -/
def qaE (WR WP : Type*) : QA r L ↪ WR ⊕ (WP ⊕ QA r L) :=
  ⟨fun a => .inr (.inr a), fun a b e => by simpa using e⟩

/-- **The preparation of the shared reference** on the wires `WR ⊕ (WP ⊕ QA)`: the rotation of
every reference qubit, with the coefficients `ab`. -/
noncomputable def prefX (ab : Fin (estar L) → ℤ × ℤ) (WR WP : Type*) : ECirc (WR ⊕ (WP ⊕ QA r L)) :=
  (prepQA r L ab (List.finRange (estar L))).map (qaE r L WR WP)

variable {r L}

theorem length_prefX_le (ab : Fin (estar L) → ℤ × ℤ) (WR WP : Type*) :
    (prefX r L ab WR WP).length ≤ estar L * (2742 * r + 4587) := by
  have h := length_prepQA_le (r := r) ab (List.finRange (estar L))
  rw [List.length_finRange] at h
  rw [prefX, ECirc.length_map]
  exact h

/-- **The wires of the preparation are reference wires.** -/
theorem wiresC_prefX {ab : Fin (estar L) → ℤ × ℤ} {WR WP : Type*} [Fintype WR] [DecidableEq WR]
    [Fintype WP] [DecidableEq WP] {w : WR ⊕ (WP ⊕ QA r L)}
    (h : RefC.wiresC (prefX r L ab WR WP) w) : ∃ a, w = .inr (.inr a) := by
  obtain ⟨a, -, rfl⟩ := (RefC.wiresC_map (qaE r L WR WP) _ w).1 h
  exact ⟨a, rfl⟩

/-- **Relabelling the register wires keeps the preparation.** -/
theorem prefX_map (ab : Fin (estar L) → ℤ × ℤ) {WR WR' WP : Type*} (f : WR ⊕ (WP ⊕ QA r L) →
    WR' ⊕ (WP ⊕ QA r L)) (hf : ∀ a, f (.inr (.inr a)) = .inr (.inr a)) :
    (prefX r L ab WR WP).map f = prefX r L ab WR' WP := by
  rw [prefX, prefX, ECirc.map_map]
  congr 1
  funext a
  exact hf a

end Ref

section QFT2

variable {K₁ q Kh r β L nR mb : ℕ} {WP : Type*} [Fintype WP] [DecidableEq WP]

/-- **A grid transform on the shared reference is the preparation, the core and the
unpreparation**, on the encoder wires, a pool and the reference. -/
theorem qftX_ref (ab : Fin (estar L) → ℤ × ℤ) :
    qftX K₁ q Kh β nR mb ab (qaR r L WP) =
      prefX r L ab (EWX K₁ q Kh r β L nR mb) WP ++ qftCoreX K₁ q Kh β nR mb (qaR r L WP) ++
        ECirc.adj (prefX r L ab (EWX K₁ q Kh r β L nR mb) WP) := by
  rw [qftX_eq]
  rfl

theorem qftAdjX_ref (ab : Fin (estar L) → ℤ × ℤ) :
    qftAdjX K₁ q Kh β nR mb ab (qaR r L WP) =
      prefX r L ab (EWX K₁ q Kh r β L nR mb) WP ++
        ECirc.adj (qftCoreX K₁ q Kh β nR mb (qaR r L WP)) ++
        ECirc.adj (prefX r L ab (EWX K₁ q Kh r β L nR mb) WP) := by
  rw [qftAdjX_eq]
  rfl

end QFT2

/-! ### The degree test in numbers -/

section DegNum

variable {L nR : ℕ} {κ : Type*}

theorem degInB_eq (w : BGrid L nR) :
    Bin.degIn w = (2 ^ estar L - w.1.val) % 2 ^ estar L := ZMod.neg_val' w.1

theorem degPermB_spec (p : (BGrid L nR × (Fin (L + 1) × κ)) × Bool) :
    (Bin.degPerm p).1.1 = p.1.1 ∧ (Bin.degPerm p).1.2.2 = p.1.2.2 ∧
      (((Bin.degPerm p).1.2.1 : ℕ) : ℤ) = (((p.1.2.1 : ℕ) : ℤ) +
        (-1) * (if Bin.degIn p.1.1 ≤ L then (Bin.degIn p.1.1 : ℤ) else 0)) % ((L : ℤ) + 1) ∧
      (Bin.degPerm p).2 = if Bin.degIn p.1.1 ≤ L then p.2 else !p.2 := by
  obtain ⟨⟨w, ⟨m, a⟩⟩, f⟩ := p
  by_cases h : Bin.degIn w ≤ L
  · have e : Bin.degPerm ((w, (m, a)), f) = ((w, (m - ⟨Bin.degIn w, Nat.lt_succ_of_le h⟩, a)), f) := by
      simp [Bin.degPerm, h]
    rw [e]
    refine ⟨rfl, rfl, ?_, by simp [h]⟩
    simp only [h, ite_true]
    have hlt := (m - ⟨Bin.degIn w, Nat.lt_succ_of_le h⟩).isLt
    by_cases hdr : Bin.degIn w ≤ m.val
    · have hv : ((m - ⟨Bin.degIn w, Nat.lt_succ_of_le h⟩ : Fin (L + 1)) : ℕ) = m.val - Bin.degIn w :=
        Fin.coe_sub_iff_le.2 hdr
      refine eq_emod_of_cong 0 ?_ (by positivity) (by exact_mod_cast hlt)
      rw [hv, Nat.cast_sub hdr]; ring
    · have hv : ((m - ⟨Bin.degIn w, Nat.lt_succ_of_le h⟩ : Fin (L + 1)) : ℕ) =
          L + 1 + m.val - Bin.degIn w :=
        Fin.coe_sub_iff_lt.2 (by show m.val < Bin.degIn w; omega)
      refine eq_emod_of_cong 1 ?_ (by positivity) (by exact_mod_cast hlt)
      rw [hv, Nat.cast_sub (by omega)]; push_cast; ring
  · have e : Bin.degPerm ((w, (m, a)), f) = ((w, (m, a)), !f) := by simp [Bin.degPerm, h]
    rw [e]
    refine ⟨rfl, rfl, ?_, by simp [h]⟩
    simp only [h, ite_false, mul_zero, add_zero]
    exact (Int.emod_eq_of_lt (by positivity) (by have := m.isLt; omega)).symm

theorem degPermB_symm_spec (p : (BGrid L nR × (Fin (L + 1) × κ)) × Bool) :
    (Bin.degPerm.symm p).1.1 = p.1.1 ∧ (Bin.degPerm.symm p).1.2.2 = p.1.2.2 ∧
      (((Bin.degPerm.symm p).1.2.1 : ℕ) : ℤ) = (((p.1.2.1 : ℕ) : ℤ) +
        1 * (if Bin.degIn p.1.1 ≤ L then (Bin.degIn p.1.1 : ℤ) else 0)) % ((L : ℤ) + 1) ∧
      (Bin.degPerm.symm p).2 = if Bin.degIn p.1.1 ≤ L then p.2 else !p.2 := by
  obtain ⟨⟨w, ⟨m, a⟩⟩, f⟩ := p
  by_cases h : Bin.degIn w ≤ L
  · have e : Bin.degPerm.symm ((w, (m, a)), f) =
        ((w, (m + ⟨Bin.degIn w, Nat.lt_succ_of_le h⟩, a)), f) := by
      simp [Bin.degPerm, h]
    rw [e]
    refine ⟨rfl, rfl, ?_, by simp [h]⟩
    simp only [h, ite_true, one_mul]
    rw [Fin.val_add, Int.natCast_emod]
    push_cast
    rfl
  · have e : Bin.degPerm.symm ((w, (m, a)), f) = ((w, (m, a)), !f) := by simp [Bin.degPerm, h]
    rw [e]
    refine ⟨rfl, rfl, ?_, by simp [h]⟩
    simp only [h, ite_false, mul_zero, add_zero]
    exact (Int.emod_eq_of_lt (by positivity) (by have := m.isLt; omega)).symm

end DegNum

/-! ### The degree test on the encoder wires -/

section Deg

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  {P' : Type*} [Fintype P'] [DecidableEq P'] (h : StOK (ppW K₁ q Kh r β) L s mb κ)

variable (K₁ q Kh r β L nR mb) in
/-- The bits read and written by the degree test: the degree coordinate of the phase, the
degree, the degree flag. -/
def dtInXF (u : Fin (estar L + mb + 1)) : EWX K₁ q Kh r β L nR mb ⊕ P' :=
  if h1 : (u : ℕ) < estar L then .inl (.inr (.inl (.inl (.inl (.inl ⟨u, h1⟩)))))
  else if h2 : (u : ℕ) < estar L + mb then
    .inl (.inr (.inl (.inl (.inr (.inl ⟨u - estar L, by omega⟩)))))
  else .inl (.inr (.inr (.inr 0)))

theorem dtInX_lo {u : Fin (estar L + mb + 1)} (h1 : (u : ℕ) < estar L) :
    dtInXF K₁ q Kh r β L nR mb (P' := P') u = .inl (.inr (.inl (.inl (.inl (.inl ⟨u, h1⟩))))) := by
  rw [dtInXF, dite_eq_left h1]

theorem dtInX_mid {u : Fin (estar L + mb + 1)} (h1 : ¬ (u : ℕ) < estar L)
    (h2 : (u : ℕ) < estar L + mb) :
    dtInXF K₁ q Kh r β L nR mb (P' := P') u =
      .inl (.inr (.inl (.inl (.inr (.inl ⟨u - estar L, by omega⟩))))) := by
  rw [dtInXF, dite_eq_right h1, dite_eq_left h2]

theorem dtInX_hi {u : Fin (estar L + mb + 1)} (h1 : ¬ (u : ℕ) < estar L)
    (h2 : ¬ (u : ℕ) < estar L + mb) :
    dtInXF K₁ q Kh r β L nR mb (P' := P') u = .inl (.inr (.inr (.inr 0))) := by
  rw [dtInXF, dite_eq_right h1, dite_eq_right h2]

theorem dtInXF_inj : Function.Injective (dtInXF K₁ q Kh r β L nR mb (P' := P')) := by
  intro u u' e
  have := u.2
  have := u'.2
  by_cases a1 : (u : ℕ) < estar L <;> by_cases a2 : (u : ℕ) < estar L + mb <;>
    by_cases b1 : (u' : ℕ) < estar L <;> by_cases b2 : (u' : ℕ) < estar L + mb
  all_goals first
    | (rw [dtInX_lo a1] at e)
    | (rw [dtInX_mid a1 a2] at e)
    | (rw [dtInX_hi a1 a2] at e)
  all_goals first
    | (rw [dtInX_lo b1] at e)
    | (rw [dtInX_mid b1 b2] at e)
    | (rw [dtInX_hi b1 b2] at e)
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.mk.injEq] at e
  all_goals ext; omega

variable (K₁ q Kh r β L nR mb) in
/-- The bits read and written by the degree test. -/
def dtInX : Fin (estar L + mb + 1) ↪ EWX K₁ q Kh r β L nR mb ⊕ P' :=
  ⟨dtInXF K₁ q Kh r β L nR mb, dtInXF_inj⟩

variable (K₁ q Kh r β L nR mb) in
/-- The bits read and written by the degree test, as one word. -/
def dtInX1 : Fin (1 * (estar L + mb + 1)) ↪ EWX K₁ q Kh r β L nR mb ⊕ P' :=
  ⟨fun d => dtInXF K₁ q Kh r β L nR mb ⟨d, by have := d.2; omega⟩, fun a b e => by
    have := dtInXF_inj e
    ext; simpa using congrArg Fin.val this⟩

theorem dtInX1_apply (d : Fin (1 * (estar L + mb + 1))) :
    dtInX1 K₁ q Kh r β L nR mb (P' := P') d =
      dtInXF K₁ q Kh r β L nR mb ⟨d, by have := d.2; omega⟩ := rfl

variable (K₁ q Kh r β L nR mb) in
/-- **The degree-test circuit** on the encoder wires, with the ancillas `pd`: the linear degree
test of `LinDeg.lean`. -/
def dtCX (pd : LX.LDtA (estar L) mb ↪ P') : ECirc (EWX K₁ q Kh r β L nR mb ⊕ P') :=
  RCirc.lower (LX.lwordPermRC (estar L + mb + 4) (estar L + mb + 1) (dtInX1 K₁ q Kh r β L nR mb)
    ⟨fun j => .inr (pd (.inl j)), fun a b e => by simpa using e⟩
    (fun p => .inr (pd (.inr (.inl p)))) (fun g => .inr (pd (.inr (.inr g))))
    (.inr (pd (.inr (.inr ⟨0, LX.ldtG_pos (estar L) mb⟩))))
    (LX.ldtProg (estar L) mb L (-1)) (LX.ldtProg (estar L) mb L 1) (LX.ldtO (estar L) mb)
    (LX.ldtO (estar L) mb))

/-- The degree test as a permutation of the encoder registers. -/
abbrev eDgX := (Bin.eqDeg (L := L) (nR := nR) (s := s) (κ := κ)
  (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
  (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))).trans (Equiv.punitProd _)

/-- **The degree test as a permutation of the encoder registers.** -/
def τX : Equiv.Perm (ERX K₁ q Kh r β L nR s κ) :=
  (eDgX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β)).trans
    ((Equiv.prodCongr Bin.degPerm (Equiv.refl _)).trans
      (eDgX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β)).symm)

theorem τX_apply (y : ERX K₁ q Kh r β L nR s κ) :
    τX y = ((y.1, (((Bin.degPerm ((y.2.1.1, y.2.2.2))).1, y.2.1.2),
      (y.2.2.1, (Bin.degPerm ((y.2.1.1, y.2.2.2))).2))) : ERX K₁ q Kh r β L nR s κ) := rfl

theorem gate₄_eq_τX :
    (Bin.gate₄ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))) =
      permMat (τX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β)) := by
  rw [Bin.gate₄, regGate_unit_eq, permMat_kron_submatrix]
  rfl

variable (P') in
theorem dtX_bits_lo (y : ERX K₁ q Kh r β L nR s κ) {u : ℕ} (hu : u < estar L) :
    bitsZ (fun i => (encPool (encXE h) P').enc y (dtInX K₁ q Kh r β L nR mb i)) u =
      ((natBits (estar L) y.2.1.1.1.1.val ⟨u, hu⟩).val : ℤ) := by
  have h1 : u < estar L + mb + 1 := by omega
  rw [bitsZ, dite_eq_left h1]
  show (((encPool (encXE h) P').enc y (dtInXF K₁ q Kh r β L nR mb ⟨u, h1⟩)).val : ℤ) = _
  rw [dtInX_lo (show ((⟨u, h1⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L from hu)]
  rfl

variable (P') in
theorem dtX_bits_mid (y : ERX K₁ q Kh r β L nR s κ) {u : ℕ} (hu1 : estar L ≤ u)
    (hu2 : u < estar L + mb) :
    bitsZ (fun i => (encPool (encXE h) P').enc y (dtInX K₁ q Kh r β L nR mb i)) u =
      ((natBits mb y.2.1.1.2.1.val ⟨u - estar L, by omega⟩).val : ℤ) := by
  have h1 : u < estar L + mb + 1 := by omega
  rw [bitsZ, dite_eq_left h1]
  show (((encPool (encXE h) P').enc y (dtInXF K₁ q Kh r β L nR mb ⟨u, h1⟩)).val : ℤ) = _
  rw [dtInX_mid (show ¬ ((⟨u, h1⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L by simp; omega)
    (show ((⟨u, h1⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L + mb from hu2)]
  rfl

variable (P') in
theorem dtX_bits_hi (y : ERX K₁ q Kh r β L nR s κ) :
    bitsZ (fun i => (encPool (encXE h) P').enc y (dtInX K₁ q Kh r β L nR mb i))
      (estar L + mb) = (y.2.2.2.toNat : ℤ) := by
  have h1 : estar L + mb < estar L + mb + 1 := by omega
  rw [bitsZ, dite_eq_left h1]
  show (((encPool (encXE h) P').enc y (dtInXF K₁ q Kh r β L nR mb ⟨estar L + mb, h1⟩)).val : ℤ) = _
  rw [dtInX_hi (show ¬ ((⟨estar L + mb, h1⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L by simp)
    (show ¬ ((⟨estar L + mb, h1⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L + mb by simp)]
  show (((boolLeaf.E.enc y.2.2.2) 0).val : ℤ) = _
  rw [boolLeaf_val]

variable (P') in
theorem dtX1_lo (y : ERX K₁ q Kh r β L nR s κ) (j : Fin (estar L)) :
    (encPool (encXE h) P').enc y (dtInX1 K₁ q Kh r β L nR mb ⟨j, by have := j.2; omega⟩) =
      natBits (estar L) y.2.1.1.1.1.val j := by
  rw [dtInX1_apply, dtInX_lo (show ((⟨j, _⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L from j.2)]
  rfl

variable (P') in
theorem dtX1_mid (y : ERX K₁ q Kh r β L nR s κ) (j : Fin mb) :
    (encPool (encXE h) P').enc y
      (dtInX1 K₁ q Kh r β L nR mb ⟨estar L + j, by have := j.2; omega⟩) =
      natBits mb y.2.1.1.2.1.val j := by
  rw [dtInX1_apply, dtInX_mid (show ¬ ((⟨estar L + j, _⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L
    by simp) (show ((⟨estar L + j, _⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L + mb by
      simp)]
  show natBits mb y.2.1.1.2.1.val _ = _
  first | (congr 1; done) | (congr 1; ext; simp)

variable (P') in
theorem dtX1_hi (y : ERX K₁ q Kh r β L nR s κ) :
    ((encPool (encXE h) P').enc y
      (dtInX1 K₁ q Kh r β L nR mb ⟨estar L + mb, by omega⟩)).val = y.2.2.2.toNat := by
  rw [dtInX1_apply, dtInX_hi (show ¬ ((⟨estar L + mb, _⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L
    by simp) (show ¬ ((⟨estar L + mb, _⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L + mb by simp)]
  show ((boolLeaf.E.enc y.2.2.2) 0).val = _
  rw [boolLeaf_val]

variable (P') in
/-- **The linear degree-test program computes the bits of `y'` from the bits of `y`**, for `y'`
with the degree coordinate of `y`, the degree `(m + σ [d ≤ L] d) mod (L + 1)` and the flag flipped
when `d > L`. -/
theorem dtBitsX {σ : ℤ} (hσ : σ = -1 ∨ σ = 1) (y y' : ERX K₁ q Kh r β L nR s κ)
    (hg : y'.2.1.1.1.1 = y.2.1.1.1.1)
    (hr' : ((y'.2.1.1.2.1 : ℕ) : ℤ) = (((y.2.1.1.2.1 : ℕ) : ℤ) +
      σ * (if Bin.degIn y.2.1.1.1 ≤ L then (Bin.degIn y.2.1.1.1 : ℤ) else 0)) % ((L : ℤ) + 1))
    (hf' : y'.2.2.2 = if Bin.degIn y.2.1.1.1 ≤ L then y.2.2.2 else !y.2.2.2) :
    LX.LProgBits (estar L + mb + 4) (LX.ldtProg (estar L) mb L σ) (LX.ldtO (estar L) mb)
      (fun i => (encPool (encXE h) P').enc y (dtInX1 K₁ q Kh r β L nR mb i))
      (fun i => (encPool (encXE h) P').enc y' (dtInX1 K₁ q Kh r β L nR mb i)) := by
  rw [degInB_eq] at hr' hf'
  have hz := ZMod.val_lt y.2.1.1.1.1
  have hrL : (y.2.1.1.2.1 : ℕ) ≤ L := Nat.lt_succ_iff.1 y.2.1.1.2.1.isLt
  have hw := LX.wordsZ_three (fun i => (encPool (encXE h) P').enc y (dtInX1 K₁ q Kh r β L nR mb i))
    hz (lt_of_lt_of_le y.2.1.1.2.1.isLt h.hmb) (dtX1_lo P' h y) (dtX1_mid P' h y)
    (dtX1_hi P' h y)
  obtain ⟨hLets, h20, h22⟩ := LX.ldtProg_spec hσ h.hmb _ hz hrL (Bool.toNat_le _) hw
  have hlen : (LX.ldtProg (estar L) mb L σ).length = 22 := rfl
  refine ⟨hLets, fun u => ?_⟩
  have hu := u.2
  by_cases h1 : (u : ℕ) < estar L
  · have hO : LX.ldtO (estar L) mb u = (0, (u : ℕ)) := by rw [LX.ldtO, ite_eq_left h1]
    rw [hO]
    dsimp only
    rw [LX.lletsEval_lt _ _ _ (by norm_num)]
    refine ⟨by rw [hlen]; omega, by omega, LX.wordsZ_nonneg _ _, ?_⟩
    rw [LX.wordsZ_bit _ (by norm_num), dite_eq_left (by omega)]
    have e : (⟨(u : ℕ) + (estar L + mb + 1) * 0, by omega⟩ : Fin (1 * (estar L + mb + 1))) =
        ⟨((⟨u, h1⟩ : Fin (estar L)) : ℕ), by omega⟩ := Fin.ext (by simp)
    have e' : u = ⟨((⟨u, h1⟩ : Fin (estar L)) : ℕ), by omega⟩ := Fin.ext rfl
    rw [e, dtX1_lo P' h y ⟨u, h1⟩]
    conv_rhs => rw [e', dtX1_lo P' h y' ⟨u, h1⟩, hg]
  by_cases h2 : (u : ℕ) < estar L + mb
  · have hO : LX.ldtO (estar L) mb u = (20, (u : ℕ) - estar L) := by
      rw [LX.ldtO, ite_eq_right h1, ite_eq_left h2]
    rw [hO]
    dsimp only
    rw [h20, ← hr']
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    have e' : u = ⟨estar L + ((⟨(u : ℕ) - estar L, by omega⟩ : Fin mb) : ℕ), by omega⟩ :=
      Fin.ext (by simp; omega)
    conv_rhs => rw [e', dtX1_mid P' h y' ⟨(u : ℕ) - estar L, by omega⟩]
    rw [natBits_apply, Nat.mod_eq_of_lt (lt_of_lt_of_le y'.2.1.1.2.1.isLt h.hmb)]
  · have hO : LX.ldtO (estar L) mb u = (22, 0) := by
      rw [LX.ldtO, ite_eq_right h1, ite_eq_right h2]
    have hf : LX.lletsEval (LX.ldtProg (estar L) mb L σ)
        (LX.wordsZ fun i => (encPool (encXE h) P').enc y (dtInX1 K₁ q Kh r β L nR mb i)) 1 22 =
        (y'.2.2.2.toNat : ℤ) := by
      rw [h22, hf']
      split_ifs
      · rfl
      · cases y.2.2.2 <;> rfl
    rw [hO]
    dsimp only
    rw [hf]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, pow_zero, Nat.div_one]
    have e' : u = ⟨estar L + mb, by omega⟩ := Fin.ext (by show (u : ℕ) = estar L + mb; omega)
    conv_rhs => rw [e']
    rw [dtX1_hi P' h y']
    cases y'.2.2.2 <;> rfl

/-- **`Bin.gate₄`, the degree test, exactly**, by the linear degree-test circuit on the degree
coordinate of the phase, the degree and the degree flag, with clean ancillas `pd`. -/
theorem xgate₄_impl (pd : LX.LDtA (estar L) mb ↪ P') :
    Impl (encPool (encXE h) P') (dtCX K₁ q Kh r β L nR mb pd).eval
      (Bin.gate₄ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))) 0 := by
  rw [gate₄_eq_τX]
  have hl : ∀ u, ∃ g, dtInX1 K₁ q Kh r β L nR mb (P' := P') u = .inl g := fun u => by
    rw [dtInX1_apply]
    by_cases h1 : (u : ℕ) < estar L
    · exact ⟨_, dtInX_lo (u := ⟨u, _⟩) h1⟩
    · by_cases h2 : (u : ℕ) < estar L + mb
      · exact ⟨_, dtInX_mid (u := ⟨u, _⟩) h1 h2⟩
      · exact ⟨_, dtInX_hi (u := ⟨u, _⟩) h1 h2⟩
  have hinj : Function.Injective (Sum.elim (dtInX1 K₁ q Kh r β L nR mb (P' := P'))
      (Sum.elim (⟨fun j => .inr (pd (.inl j)), fun a b e => by simpa using e⟩ :
          Fin (1 * (estar L + mb + 1)) ↪ EWX K₁ q Kh r β L nR mb ⊕ P')
        (Sum.elim (fun p => (.inr (pd (.inr (.inl p))) : EWX K₁ q Kh r β L nR mb ⊕ P'))
          (fun g => .inr (pd (.inr (.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') e <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [(dtInX1 K₁ q Kh r β L nR mb).injective e]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at e; exact absurd e (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at e; exact absurd e (by simp))
      | (have := pd.injective (Sum.inr.inj e); simp only [Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at this; rw [this])
      | (have := pd.injective (Sum.inr.inj e); simp at this)
  refine LX.Impl.of_lwordPerm (by omega) hinj (LX.ldtProg_ok _ _ _ _) (LX.ldtProg_ok _ _ _ _)
    (LX.ldtG_bound _ _ _ _) (LX.ldtG_bound _ _ _ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y w hw => ?_)
    (fun y => ?_) (fun y => ?_)
  · obtain ⟨g1, g2, -, -⟩ := degPermB_spec (y.2.1.1, y.2.2.2)
    rw [τX_apply]
    rcases w with ((i | (((g | (t | t)) | c) | (rs | df))) | p)
    · rfl
    · rcases g with j | ⟨u, hh, j⟩
      · refine absurd ?_ (hw ⟨j, by omega⟩)
        rw [dtInX1_apply, dtInX_lo (show ((⟨(j : ℕ), _⟩ : Fin (estar L + mb + 1)) : ℕ) < estar L
          from j.2)]
      · show (GridQ.bgEnc L nR).enc (Bin.degPerm (y.2.1.1, y.2.2.2)).1.1 (.inr ⟨u, (hh, j)⟩) =
          (GridQ.bgEnc L nR).enc y.2.1.1.1 (.inr ⟨u, (hh, j)⟩)
        rw [g1]
    · refine absurd ?_ (hw ⟨estar L + t, by omega⟩)
      rw [dtInX1_apply, dtInX_mid (by simp) (by simp)]
      congr 6
      ext; simp
    · show natBits K₁ (Enum.equiv (Bin.degPerm (y.2.1.1, y.2.2.2)).1.2.2) t =
        natBits K₁ (Enum.equiv y.2.1.1.2.2) t
      rw [g2]
    · rfl
    · rfl
    · refine absurd ?_ (hw ⟨estar L + mb, by omega⟩)
      rw [dtInX1_apply, dtInX_hi (by simp) (by simp), Subsingleton.elim df 0]
    · rfl
  · obtain ⟨g1, -, g3, g4⟩ := degPermB_spec (y.2.1.1, y.2.2.2)
    exact dtBitsX P' h (Or.inl rfl) y (τX y) (by rw [τX_apply]; exact congrArg Prod.fst g1)
      (by rw [τX_apply]; exact g3) (by rw [τX_apply]; exact g4)
  · obtain ⟨g1, -, g3, g4⟩ := degPermB_symm_spec (Bin.degPerm (y.2.1.1, y.2.2.2))
    have e1 : (τX y).2.1.1 = (Bin.degPerm (y.2.1.1, y.2.2.2)).1 := rfl
    have e2 : (τX y).2.2.2 = (Bin.degPerm (y.2.1.1, y.2.2.2)).2 := rfl
    have hsy : Bin.degPerm.symm (Bin.degPerm (y.2.1.1, y.2.2.2)) = (y.2.1.1, y.2.2.2) :=
      Equiv.symm_apply_apply _ _
    rw [hsy] at g1 g3 g4
    refine dtBitsX P' h (Or.inr rfl) (τX y) y ?_ ?_ ?_
    · rw [e1]; exact congrArg Prod.fst g1
    · rw [e1]; exact g3
    · rw [e1, e2]; exact g4

end Deg

end RS

end Refined

end LinearQuerySynthesis
