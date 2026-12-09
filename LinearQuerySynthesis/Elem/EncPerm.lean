/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.WordPerm

/-!
# The classical gates of the encoder: the grid negation and the degree test

The relabelling `z ↦ -z` of the phase grid (`gate₆`) and the exact degree test (`gate₄`) are
permutations of basis states, built with the permutation circuit of `Elem/WordPerm.lean` from two
let-programs (forward and inverse) on the bits of the parts they act on.

* `bit_mod_pow`, `binExp`: bits and binary numbers in let-programs.
* `gwEquiv`, `gcoord`, `gridEnc_gw`: the bits of the grid, coordinate by coordinate.
* `negEs`, `negC`, **`negC_impl`**: `permMat (Equiv.neg _)` on the grid, exactly.
* `gridPartA`, **`gate₆_impl`**: on the encoder registers, exactly; `length_negC_le`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### Bits and binary numbers -/

/-- Bit `j` of a number is bit `j` of its residue modulo `2^K`, for `j < K`. -/
theorem bit_mod_pow (a : ℕ) {j K : ℕ} (hj : j < K) : a % 2 ^ K / 2 ^ j % 2 = a / 2 ^ j % 2 := by
  have h : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

/-- **A binary number from its bits** on the variables `base, …, base + K - 1`. -/
def binExp (K base : ℕ) : WExp := linExp 0 (List.ofFn fun j : Fin K => (2 : ℤ) ^ (j : ℕ)) base

theorem binExp_eval {K base z : ℕ} (hz : z < 2 ^ K) {v : ℕ → ℤ}
    (hv : ∀ j : Fin K, v (base + j) = ((natBits K z j).val : ℤ)) :
    (binExp K base).eval v = z := by
  rw [binExp, linExp_eval, linSum_ofFn, zero_add]
  have : ∑ j : Fin K, (2 : ℤ) ^ (j : ℕ) * v (base + j) =
      ((bitsNat (natBits K z) : ℕ) : ℤ) := by
    rw [bitsNat_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv j, mul_comm]
  rw [this, bitsNat_natBits hz]

theorem binExp_size (K base : ℕ) : (binExp K base).size = 3 * K + 1 := by
  rw [binExp, linExp_size, List.length_ofFn]

theorem binExp_varsLt {K base t : ℕ} (h : base + K ≤ t) : (binExp K base).VarsLt t :=
  linExp_varsLt 0 _ base t (by rw [List.length_ofFn]; exact h)

theorem binExp_allIn {Wd K base z : ℕ} (hWd : K + 2 ≤ Wd) (hz : z < 2 ^ K) {v : ℕ → ℤ}
    (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hv : ∀ j : Fin K, v (base + j) = ((natBits K z j).val : ℤ)) :
    (binExp K base).AllIn Wd v := by
  have hp : (2 : ℤ) ^ K < 2 ^ (Wd - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  refine linExp_allIn (by omega) 0 le_rfl v h01 _ base (fun c hc => ?_) ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
    exact ⟨by positivity, pow_lt_pow_right₀ (by norm_num) (by have := j.2; omega)⟩
  · show (binExp K base).eval v < _
    rw [binExp_eval hz hv]
    have : ((z : ℕ) : ℤ) < 2 ^ K := by exact_mod_cast hz
    linarith

/-- Two's complement range of a value in `[0, 2^K]`, for `K + 2` bits. -/
theorem inRange_of_le {K : ℕ} {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ 2 ^ K) : InRange (K + 2) a := by
  have : (2 : ℤ) ^ (K + 2 - 1) = 2 * 2 ^ K := by
    rw [show K + 2 - 1 = K + 1 by omega, pow_succ, mul_comm]
  have hp : (0 : ℤ) < 2 ^ K := by positivity
  refine ⟨?_, ?_⟩ <;> rw [this] <;> linarith

/-- Bit `j` of `2^K - z`, for `z < 2^K`, is bit `j` of the negation modulo `2^K`. -/
theorem negBit_eq {K : ℕ} (z : ZMod (2 ^ K)) (j : Fin K) :
    (((2 : ℤ) ^ K - (z.val : ℤ)).toNat) / 2 ^ (j : ℕ) % 2 = (natBits K (-z).val j).val := by
  have hz := ZMod.val_lt z
  have he : ((2 : ℤ) ^ K - (z.val : ℤ)) = ((2 ^ K - z.val : ℕ) : ℤ) := by
    rw [Nat.cast_sub hz.le]; push_cast; ring
  rw [he, Int.toNat_natCast, natBits_apply, ZMod.neg_val', Nat.mod_mod, bit_mod_pow _ j.2]

/-! ### The bits of the grid -/

section Grid

variable (k L : ℕ)

/-- **The bits of the grid**: bit `j` of coordinate `c`, coordinate `0` the common one. -/
def gwEquiv : Fin (L + 1) × Fin k ≃ Fin k ⊕ (Fin L × Fin k) where
  toFun p := Fin.cases (motive := fun _ => Fin k ⊕ (Fin L × Fin k)) (Sum.inl p.2)
    (fun c => Sum.inr (c, p.2)) p.1
  invFun g := Sum.elim (fun j => ((0 : Fin (L + 1)), j)) (fun q => (q.1.succ, q.2)) g
  left_inv p := by
    obtain ⟨c, j⟩ := p
    cases c using Fin.cases with
    | zero => rfl
    | succ c => rfl
  right_inv g := by
    rcases g with j | ⟨c, j⟩
    · rfl
    · rfl

/-- The coordinates of a grid point, coordinate `0` the common one. -/
def gcoord {M : ℕ} (w : Grid M L) (c : Fin (L + 1)) : ZMod M :=
  Fin.cases (motive := fun _ => ZMod M) w.1 w.2 c

theorem gcoord_neg {M : ℕ} (w : Grid M L) (c : Fin (L + 1)) :
    gcoord L (-w) c = -gcoord L w c := by
  cases c using Fin.cases with
  | zero => rfl
  | succ c => rfl

/-- **The bits of the grid code** are the bits of the coordinates. -/
theorem gridEnc_gw (w : Grid (2 ^ k) L) (p : Fin (L + 1) × Fin k) :
    (gridEnc k L).E.enc w (gwEquiv k L p) = natBits k (gcoord L w p.1).val p.2 := by
  obtain ⟨c, j⟩ := p
  cases c using Fin.cases with
  | zero =>
    show (zLeaf k).E.enc w.1 j = _
    rw [zLeaf_enc]; rfl
  | succ c =>
    show (zLeaf k).E.enc (w.2 c) j = _
    rw [zLeaf_enc]; rfl

end Grid

/-! ### The grid negation -/

section Neg

variable (k L : ℕ)

/-- **The negation program**: `2^k - z_c` for each coordinate `c`, from its bits. -/
def negEs : List WExp :=
  List.ofFn fun c : Fin (L + 1) => WExp.sub (.cst (2 ^ k)) (binExp k ((c : ℕ) * k))

/-- Bit `j` of coordinate `c` is bit `j` of variable `(L + 1) k + c`. -/
def negO (q : Fin ((L + 1) * k)) : ℕ × ℕ :=
  ((L + 1) * k + ((finProdFinEquiv.symm q).1 : ℕ), ((finProdFinEquiv.symm q).2 : ℕ))

/-- The number of work wires of the negation circuit. -/
def negG : ℕ := 2 + 6 * (k + 2) ^ 2 * letsSize (negEs k L)

/-- The ancillas of the negation circuit: copies, padding, work. -/
abbrev NegA := Fin ((L + 1) * k) ⊕ ((Fin ((L + 1) * k) × Fin (k + 2 - 1)) ⊕ Fin (negG k L))

/-- The wires of the negation circuit: the grid and the ancillas. -/
abbrev NegW := (Fin k ⊕ (Fin L × Fin k)) ⊕ NegA k L

/-- The bits of the grid among the wires. -/
def negIn : Fin ((L + 1) * k) ↪ NegW k L :=
  ((finProdFinEquiv.symm.trans (gwEquiv k L)).toEmbedding).trans
    ⟨Sum.inl, Sum.inl_injective⟩

/-- The copy wires. -/
def negOut : Fin ((L + 1) * k) ↪ NegW k L :=
  ⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩

/-- The padding wires. -/
def negPad : Fin ((L + 1) * k) × Fin (k + 2 - 1) → NegW k L := fun p => Sum.inr (Sum.inr (Sum.inl p))

/-- The work wires. -/
def negWork : Fin (negG k L) → NegW k L := fun g => Sum.inr (Sum.inr (Sum.inr g))

theorem negG_pos : 0 < negG k L := by unfold negG; omega

/-- **The grid negation circuit.** -/
def negRC : RCirc (NegW k L) :=
  wordPermRC (k + 2) (negIn k L) (negOut k L) (negPad k L) (negWork k L)
    (negWork k L ⟨0, negG_pos k L⟩) (negEs k L) (negEs k L) (negO k L) (negO k L)

/-- The grid negation circuit in elementary gates. -/
def negC : ECirc (NegW k L) := RCirc.lower (negRC k L)

theorem letsSize_negEs : letsSize (negEs k L) = (L + 1) * (3 * k + 3) := by
  simp only [letsSize, negEs, List.map_ofFn, List.sum_ofFn, Function.comp_def, WExp.size,
    binExp_size]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem negEs_blk : BlkOK (negEs k L) ((L + 1) * k) := by
  intro e he
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 he
  refine ⟨trivial, binExp_varsLt ?_⟩
  have := Nat.mul_le_mul_right k (show (c : ℕ) + 1 ≤ L + 1 from c.2)
  rw [add_mul, one_mul] at this
  exact this

/-- The code of the grid with clean ancillas. -/
abbrev negEnc := ((gridEnc k L).addClean (NegA k L)).E

theorem negIn_enc (y : Grid (2 ^ k) L) (c : Fin (L + 1)) (j : Fin k) :
    (negEnc k L).enc y (negIn k L (finProdFinEquiv (c, j))) = natBits k (gcoord L y c).val j := by
  show (gridEnc k L).E.enc y (gwEquiv k L (finProdFinEquiv.symm (finProdFinEquiv (c, j)))) = _
  rw [Equiv.symm_apply_apply, gridEnc_gw]

theorem negBits_input (y : Grid (2 ^ k) L) (c : Fin (L + 1)) (j : Fin k) :
    bitsZ (fun i => (negEnc k L).enc y (negIn k L i)) ((c : ℕ) * k + (j : ℕ)) =
      ((natBits k (gcoord L y c).val j).val : ℤ) := by
  have hlt : (c : ℕ) * k + j < (L + 1) * k := by
    have := Nat.mul_le_mul_right k (show (c : ℕ) + 1 ≤ L + 1 from c.2)
    rw [add_mul, one_mul] at this
    have := j.2
    omega
  have he : (⟨(c : ℕ) * k + (j : ℕ), hlt⟩ : Fin ((L + 1) * k)) = finProdFinEquiv (c, j) :=
    Fin.ext (by show (c : ℕ) * k + j = j + k * c; ring)
  rw [bitsZ, dite_eq_left hlt, he, negIn_enc]

/-- **The negation program computes the bits of `-y` from the bits of `y`.** -/
theorem negBits (y : Grid (2 ^ k) L) :
    ProgBits (k + 2) (negEs k L) (negO k L) (fun i => (negEnc k L).enc y (negIn k L i))
      (fun i => (negEnc k L).enc (-y) (negIn k L i)) := by
  set b : Fin ((L + 1) * k) → ZMod 2 := fun i => (negEnc k L).enc y (negIn k L i) with hb
  have hblk := negEs_blk k L
  have hval : ∀ c : Fin (L + 1), (binExp k ((c : ℕ) * k)).eval (bitsZ b) = (gcoord L y c).val :=
    fun c => binExp_eval (ZMod.val_lt _) (fun j => negBits_input k L y c j)
  have hz : ∀ c : Fin (L + 1), ((gcoord L y c).val : ℤ) < 2 ^ k := fun c => by
    exact_mod_cast ZMod.val_lt (gcoord L y c)
  refine ⟨LetsIn_block _ _ _ _ hblk fun e he => ?_, fun q => ?_⟩
  · obtain ⟨c, rfl⟩ := List.mem_ofFn.1 he
    have hb' := binExp_allIn (Wd := k + 2) le_rfl (ZMod.val_lt (gcoord L y c)) (bitsZ_bounds b)
      (fun j => negBits_input k L y c j)
    refine ⟨inRange_of_le (by positivity) le_rfl, hb', ?_⟩
    show InRange (k + 2) (2 ^ k - (binExp k ((c : ℕ) * k)).eval (bitsZ b))
    rw [hval c]
    have h0 : (0 : ℤ) ≤ (gcoord L y c).val := by positivity
    exact inRange_of_le (by linarith [hz c]) (by linarith)
  · obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    have hO : negO k L (finProdFinEquiv (c, j)) = ((L + 1) * k + (c : ℕ), (j : ℕ)) := by
      simp only [negO, Equiv.symm_apply_apply]
    have hv : letsEval (negEs k L) (bitsZ b) ((L + 1) * k) ((L + 1) * k + (c : ℕ)) =
        (2 : ℤ) ^ k - ((gcoord L y c).val : ℤ) := by
      rw [letsEval_block _ _ _ hblk, bEnv_at _ _ _ (c : ℕ)
        (by have := c.2; simp only [negEs, List.length_ofFn]; omega)]
      simp only [negEs, List.getElem_ofFn]
      show 2 ^ k - (binExp k ((c : ℕ) * k)).eval (bitsZ b) = _
      rw [hval c]
    rw [hO]
    refine ⟨by have := c.2; simp only [negEs, List.length_ofFn]; omega, by have := j.2; omega,
      ?_, ?_⟩
    · rw [hv]; linarith [hz c]
    · rw [hv, negBit_eq, ← gcoord_neg]
      show _ = ((negEnc k L).enc (-y) (negIn k L (finProdFinEquiv (c, j)))).val
      rw [negIn_enc]

/-- **The grid negation circuit implements `z ↦ -z` exactly.** -/
theorem negC_impl :
    Impl (negEnc k L) (ECirc.eval (negC k L)) (permMat (Equiv.neg (Grid (2 ^ k) L))) 0 := by
  have hr : ∀ a : NegA k L, Sum.elim (negOut k L) (Sum.elim (negPad k L) (negWork k L)) a =
      Sum.inr a := by
    rintro (a | a | a) <;> rfl
  have hinj : Function.Injective (Sum.elim (negIn k L)
      (Sum.elim (negOut k L) (Sum.elim (negPad k L) (negWork k L)))) := by
    rintro (i | a) (i' | a') h
    · simp only [Sum.elim_inl] at h; rw [(negIn k L).injective h]
    · simp only [Sum.elim_inl, Sum.elim_inr, hr] at h
      exact absurd h (by simp [negIn])
    · simp only [Sum.elim_inl, Sum.elim_inr, hr] at h
      exact absurd h (by simp [negIn])
    · simp only [Sum.elim_inr, hr, Sum.inr.injEq] at h; rw [h]
  have hok := (negEs_blk k L).letsOK
  unfold negC negRC
  refine Impl.of_wordPerm (by omega) hinj hok hok le_rfl le_rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun y w hw => ?_) (fun y => negBits k L y) (fun y => ?_)
  · rcases w with g | a
    · refine (hw (finProdFinEquiv ((gwEquiv k L).symm g)) ?_).elim
      show Sum.inl (gwEquiv k L (finProdFinEquiv.symm (finProdFinEquiv ((gwEquiv k L).symm g)))) =
        Sum.inl g
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · rfl
  · have := negBits k L (-y)
    rw [neg_neg] at this
    exact this

theorem length_negC_le :
    (negC k L).length ≤ 19 * (8 * negG k L + 5 * ((L + 1) * k)) := by
  have hP := negBits k L 0
  have h3 := (letCirc_spec (by omega) (negEs_blk k L).letsOK _
    (fun i _ => bitsZ_inRange (by omega) _ i) hP.1).2.2
  have h3' : (wcirc (k + 2) ((L + 1) * k) (letsProg ((L + 1) * k) (negEs k L))).length ≤
      negG k L := h3
  have h1 := RCirc.length_lower_le (negRC k L)
  have h2 : (negRC k L).length ≤ 4 * (wcirc (k + 2) ((L + 1) * k)
      (letsProg ((L + 1) * k) (negEs k L))).length + 4 * (wcirc (k + 2) ((L + 1) * k)
      (letsProg ((L + 1) * k) (negEs k L))).length + 5 * ((L + 1) * k) :=
    length_wordPermRC_le (k + 2) (negIn k L) (negOut k L) (negPad k L) (negWork k L)
      (negWork k L ⟨0, negG_pos k L⟩) (negEs k L) (negEs k L) (negO k L) (negO k L)
  rw [negC]
  omega

end Neg

/-! ### `gate₆` on the encoder registers -/

variable (k L s : ℕ) {κ Wc Wr : Type*} [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc]
  [Fintype Wr] [DecidableEq Wr]
variable {WI WT WC WR WB P : Type*} [Fintype WI] [DecidableEq WI] [Fintype WT] [DecidableEq WT]
  [Fintype WC] [DecidableEq WC] [Fintype WR] [DecidableEq WR] [Fintype WB] [DecidableEq WB]
  [Fintype P] [DecidableEq P]

/-- **The grid wires and the pool wires `pa` in the encoder wires.** -/
def gridPartA {A : Type*} (pa : A ↪ P) :
    (Fin k ⊕ (Fin L × Fin k)) ⊕ A ↪ EncW k L WI WT WC WR WB ⊕ P where
  toFun w := match w with
    | Sum.inl g => Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl g))))
    | Sum.inr a => Sum.inr (pa a)
  inj' w w' h := by
    rcases w with g | a <;> rcases w' with g' | a'
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h; rw [h]
    · simp at h
    · simp at h
    · simp only [Sum.inr.injEq] at h; rw [pa.injective h]

variable {k L s}

omit [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]
  [DecidableEq WI] [DecidableEq WT] [DecidableEq WC] [DecidableEq WR] [DecidableEq WB]
  [DecidableEq P] in
theorem gridPartA_codes (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) {A : Type*} [Fintype A]
    (pa : A ↪ P) :
    ∀ y w, (encRegFull k L s NI NT NC NR NB P).E.enc y (gridPartA k L pa w) =
      ((gridEnc k L).addClean A).E.enc (eqPh' k L s y).1 w := by
  intro y w
  rcases w with g | a
  · rfl
  · rfl

omit [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]
  [DecidableEq WI] [DecidableEq WT] [DecidableEq WC] [DecidableEq WR] [DecidableEq WB]
  [DecidableEq P] in
theorem gridPartA_rest (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) {A : Type*} (pa : A ↪ P) :
    ∀ y y', (eqPh' k L s y).2 = (eqPh' k L s y').2 → ∀ w, w ∉ Set.range (gridPartA k L pa) →
      (encRegFull k L s NI NT NC NR NB P).E.enc y w =
        (encRegFull k L s NI NT NC NR NB P).E.enc y' w := by
  intro y y' h w hw
  simp only [eqPh'_apply, Prod.mk.injEq] at h
  obtain ⟨⟨hT, hC⟩, hI, hR⟩ := h
  rcases w with ((i | (((g | t) | c) | r)) | p)
  · show NI.E.enc y.1 i = NI.E.enc y'.1 i
    rw [hI]
  · exact absurd ⟨Sum.inl g, rfl⟩ hw
  · show NT.E.enc y.2.1.1.2 t = NT.E.enc y'.2.1.1.2 t
    rw [hT]
  · show NC.E.enc y.2.1.2 c = NC.E.enc y'.2.1.2 c
    rw [hC]
  · show (NumEnc.prod NR NB).E.enc y.2.2 r = (NumEnc.prod NR NB).E.enc y'.2.2 r
    rw [hR]
  · rfl

/-- **`gate₆`, the relabelling `z ↦ -z` of the phase grid**, exactly, by the grid negation circuit
on the grid wires and pool wires `pa`. -/
theorem gate₆_impl (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI) (NT : NumEnc (Fin (L + 1) × κ) WT)
    (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (NB : NumEnc Bool WB) (pa : NegA k L ↪ P)
    (y₀ : EncReg (2 ^ k) L s κ Wc Wr) :
    Impl (encRegFull k L s NI NT NC NR NB P).E (ECirc.eval ((negC k L).map (gridPartA k L pa)))
      (gate₆ (M := 2 ^ k) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr)) 0 := by
  rw [gate₆, regGate_unit_eq]
  exact Impl.sub (eqPh' k L s) (gridPartA k L pa) 0 (eqPh' k L s y₀).2
    (gridPartA_codes NI NT NC NR NB pa) (gridPartA_rest NI NT NC NR NB pa) (negC_impl k L)

end Elem

end LinearQuerySynthesis
