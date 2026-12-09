import LinearQuerySynthesis.Consistency.GenA2ExDefs
import LinearQuerySynthesis.Consistency.AddressWires

/-! # Theorem A.2, explicit chain: the circuit `GenA2.osE` level by level (definitions) -/

/-!
## The explicit chain of Theorem A.2: definitions

The circuit of `RS.refined_wire_sharp_channel_addr` (Consistency/AddressWires.lean) is a witness
inside proofs of existentials: `levelSpecXEI_succ` obtains the previous level from `∃`. This file
writes the same construction as explicit terms, level by level, with the witnesses the package's
proofs choose (`levelSpecXEI_zero` l.243-256, `levelSpecXEI_succ` l.350-369, l.465,
`refined_wire_compiled_ref_addr` l.703-799), at `r = rCh n p`, with three changes only:

Level `i` (`0 ≤ i ≤ J`): register `RE i ≃ (Fin (dimR d₀ s i) ⊕ Fin L) × RWE i` (`idxEqE`), clean rest
`rw0E i`, register wires `WRE i`, encoding `EE i`, child index `ciE i` (on the wires `ιChE i`),
history wires `hwE i`, local-field wires `lwE i`, the circuit `eE i` (grid transforms with the
reference prepared) and `eoE i` (their cores), on the shared pool `WPE` (`ιSE`) and the reference
`QA r L`. The encodings and child indices need the size facts of the level (`hTE`, `hstE`), so they
and the circuits take `i ≤ J`. Top: `osE`, its address map `selE`, data wires `dWE`, address wires
`awE` and the order `eRE`. The undetermined choices of the package's circuit named above
(`Fintype.equivFin`, `Finset.univ.toList`, the exact roundings of reals) are replaced; this file
does not check that no other use of choice reaches the data (`#print axioms` lists
`Classical.choice` for every declaration, as for the package's).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-! ### The size facts of the levels -/

instance instNeZeroD0 (n : ℕ) : NeZero (Prm.d₀ n) := ⟨by have := (Prm.ok n 0).hd0; omega⟩

instance instNeZeroDimR (n i : ℕ) : NeZero (dimR (Prm.d₀ n) (Prm.s n) i) :=
  ⟨by have := dimR_pos (Prm.s n) (Prm.ok n 0).hd0 i; omega⟩

noncomputable section Chain

variable (n p : ℕ)

/-- The size facts of the terminal level (`levelSpecXEI_chain`, zero case). -/
theorem hTE : TOK (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (Prm.d₀ n) (Prm.L n p) := by
  have h := Prm.ok n p
  have h0 := h.hDmax 0 (Nat.zero_le _)
  simp only [dimR] at h0
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hK := h.hK
  have hK' := h.hK'
  refine ⟨?_, ?_⟩
  · show 2 * Prm.d₀ n ≤ 2 ^ Prm.K₁ n p
    calc 2 * Prm.d₀ n ≤ 2 * (Prm.L n p + 1) * 2 ^ n := by nlinarith
      _ ≤ 2 ^ Prm.K₁ n p := hK
  · show Prm.d₀ n + Prm.L n p ≤ 2 ^ Prm.K₁ n p
    omega

/-- The size facts of stage `i + 1 ≤ J` (`levelSpecXEI_succ`, `hst`, with the bounds of
`levelSpecXEI_chain`). -/
theorem hstE (i : ℕ) (hi : i + 1 ≤ Prm.J n) :
    StOK (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.L n p)
      (Prm.s n (i + 1)) (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) := by
  have h := Prm.ok n p
  have hDi := h.hDmax i (by omega)
  have hDi1 := h.hDmax (i + 1) hi
  simp only [dimR] at hDi1
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hd1 : 1 ≤ dimR (Prm.d₀ n) (Prm.s n) i := dimR_pos (Prm.s n) h.hd0 i
  have hK := h.hK
  have hK' := h.hK'
  have hKC : 2 * (Prm.L n p + 1) * dimR (Prm.d₀ n) (Prm.s n) i ≤ 2 ^ Prm.K₁ n p :=
    le_trans (Nat.mul_le_mul_left _ hDi) hK
  have hLK : Prm.L n p + 1 ≤ 2 ^ Prm.K₁ n p :=
    le_trans (by nlinarith) hK
  exact ⟨hLK, le_rfl,
    by show dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p ≤ 2 ^ Prm.K₁ n p; omega,
    by show (Prm.L n p + 1) * dimR (Prm.d₀ n) (Prm.s n) i * 2 ≤ 2 ^ Prm.K₁ n p; nlinarith,
    by show 0 < dimR (Prm.d₀ n) (Prm.s n) i; omega⟩

/-- The data wires fit in the index wires of the top level (`refined_wire_compiled_ref_addr`). -/
theorem hnKE : n ≤ Prm.K₁ n p := by
  have hok := Prm.ok n p
  have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

/-! ### The types of the levels -/

/-- **The register of level `i`**: the terminal register at `0`, the stage register above. -/
def RE : ℕ → Type
  | 0 => TRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
      (Prm.L n p)
  | i + 1 => SRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (RE i)

/-- **The rest of the register of level `i`** beside its index. -/
def RWE : ℕ → Type
  | 0 => TWX (Prm.d₀ n) (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (2 ^ Prm.qQ n p) (IvC.FW (rCh n p))
  | i + 1 => (((BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) ×
      Fin (dimR (Prm.d₀ n) (Prm.s n) i))) ×
      WcTX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (2 ^ Prm.qQ n p) (IvC.FW (rCh n p))) ×
      (ScrX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (2 ^ Prm.qQ n p) (IvC.FW (rCh n p)) × Bool)) × RE n p i

/-- **The register wires of level `i`**: the terminal wires at `0`; the encoder wires of the stage,
then the child's wires, above. -/
def WRE : ℕ → Type
  | 0 => TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
  | i + 1 => EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) ⊕ WRE i

/-- **The shared pool**: the terminal pool and the stage pool (every stage uses the same pool). -/
abbrev WPE : Type :=
  TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) ⊕
    StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p)

instance instFintypeRE : (i : ℕ) → Fintype (RE n p i)
  | 0 => inferInstanceAs (Fintype (TRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.d₀ n) (Prm.L n p)))
  | i + 1 =>
    letI := instFintypeRE i
    inferInstanceAs (Fintype (SRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (RE n p i)))

instance instDecEqRE : (i : ℕ) → DecidableEq (RE n p i)
  | 0 => inferInstanceAs (DecidableEq (TRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.d₀ n) (Prm.L n p)))
  | i + 1 =>
    letI := instDecEqRE i
    inferInstanceAs (DecidableEq (SRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
      (RE n p i)))

instance instFintypeRWE : (i : ℕ) → Fintype (RWE n p i)
  | 0 => inferInstanceAs (Fintype (TWX (Prm.d₀ n) (Prm.K₁ n p)
      (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (2 ^ Prm.qQ n p)
      (IvC.FW (rCh n p))))
  | i + 1 =>
    letI := instFintypeRE n p i
    inferInstanceAs (Fintype ((((BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) ×
      Fin (dimR (Prm.d₀ n) (Prm.s n) i))) ×
      WcTX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (2 ^ Prm.qQ n p) (IvC.FW (rCh n p))) ×
      (ScrX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (2 ^ Prm.qQ n p) (IvC.FW (rCh n p)) × Bool)) × RE n p i))

instance instDecEqRWE : (i : ℕ) → DecidableEq (RWE n p i)
  | 0 => inferInstanceAs (DecidableEq (TWX (Prm.d₀ n) (Prm.K₁ n p)
      (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (2 ^ Prm.qQ n p)
      (IvC.FW (rCh n p))))
  | i + 1 =>
    letI := instDecEqRE n p i
    inferInstanceAs (DecidableEq ((((BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) ×
      Fin (dimR (Prm.d₀ n) (Prm.s n) i))) ×
      WcTX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (2 ^ Prm.qQ n p) (IvC.FW (rCh n p))) ×
      (ScrX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (2 ^ Prm.qQ n p) (IvC.FW (rCh n p)) × Bool)) × RE n p i))

instance instFintypeWRE : (i : ℕ) → Fintype (WRE n p i)
  | 0 => inferInstanceAs (Fintype (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3)))
  | i + 1 =>
    letI := instFintypeWRE i
    inferInstanceAs (Fintype (EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) ⊕ WRE n p i))

instance instDecEqWRE : (i : ℕ) → DecidableEq (WRE n p i)
  | 0 => inferInstanceAs (DecidableEq (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3)))
  | i + 1 =>
    letI := instDecEqWRE i
    inferInstanceAs (DecidableEq (EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) ⊕ WRE n p i))

/-- **The enumeration of the register wires** (the numbering of the wires of the written
circuit). -/
instance instEnumWRE : (i : ℕ) → Enum (WRE n p i)
  | 0 => inferInstanceAs (Enum (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3)))
  | i + 1 =>
    letI := instEnumWRE i
    inferInstanceAs (Enum (EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) ⊕ WRE n p i))

/-! ### The registers, encodings and child indices of the levels -/

/-- **The index of the register of level `i`** (`Equiv.refl` at `0`, `idxS` above). -/
def idxEqE : (i : ℕ) → RE n p i ≃ (Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.L n p)) × RWE n p i
  | 0 => Equiv.refl (TRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.d₀ n) (Prm.L n p))
  | i + 1 => idxS (Prm.L n p) (fieldDeg n) (Prm.s n (i + 1)) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p)
      (rCh n p) (Prm.D n p + 3) (dimR (Prm.d₀ n) (Prm.s n) i) (RE n p i)

/-- **The clean rest of the register of level `i`** (`tw₀X` at `0`, `rwS` above). -/
def rw0E : (i : ℕ) → RWE n p i
  | 0 => (tw₀X (IvC.fw₀ (rCh n p)) : TWX (Prm.d₀ n) (Prm.K₁ n p)
      (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (2 ^ Prm.qQ n p)
      (IvC.FW (rCh n p)))
  | i + 1 => ((((Bin.tgt₀ (L := Prm.L n p) (nR := fieldDeg n)
        (0 : Fin (dimR (Prm.d₀ n) (Prm.s n) i)),
      wc₀X (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).f₀),
      (scr₀X (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).f₀,
        false)),
      childPort (idxEqE n p i) (rw0E i) (0 : Fin (dimR (Prm.d₀ n) (Prm.s n) i))) :
      (((BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) ×
        Fin (dimR (Prm.d₀ n) (Prm.s n) i))) ×
        WcTX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (2 ^ Prm.qQ n p) (IvC.FW (rCh n p))) ×
        (ScrX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (2 ^ Prm.qQ n p) (IvC.FW (rCh n p)) × Bool)) × RE n p i)

/-- **The binary encoding of the register of level `i`** (`tXE` at `0`, `encPr (encXE _) _`
above). -/
def EE : (i : ℕ) → i ≤ Prm.J n → Enc (RE n p i) (WRE n p i)
  | 0, _ => tXE (hTE n p)
  | i + 1, hi => encPr (encXE (nR := fieldDeg n) (hstE n p i hi)) (EE i (by omega))

/-- **The child index of level `i`** (`trmIdxX` at `0`, `stIdxE` above). -/
def ciE : (i : ℕ) → (hi : i ≤ Prm.J n) → ChildIdxE (EE n p i hi) (idxEqE n p i) (Prm.K₁ n p)
  | 0, _ => trmIdxX (hTE n p)
  | i + 1, hi => stIdxE (nR := fieldDeg n) (hstE n p i hi) (EE n p i (by omega))

/-- **The index wires of level `i`**, explicitly. -/
def ιChE : (i : ℕ) → Fin (Prm.K₁ n p) ↪ WRE n p i
  | 0 => (⟨Sum.inl, Sum.inl_injective⟩ : Fin (Prm.K₁ n p) ↪
      TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
  | i + 1 => (⟨fun j => Sum.inl (Sum.inl j), fun a b e => by simpa using e⟩ : Fin (Prm.K₁ n p) ↪
      EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) ⊕ WRE n p i)

/-- The child index of level `i` sits on the wires `ιChE i`. -/
theorem ciE_ι : ∀ (i : ℕ) (hi : i ≤ Prm.J n), (ciE n p i hi).ι = ιChE n p i
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-! ### The wires of the history and of the local fields -/

/-- **The history wires of level `i`** (register `l ≤ i` of the history on the grid wires of the
encoder of stage `l`). -/
def hwE : (i : ℕ) → ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WRE n p i
  | 0 => fun _ _ => (Sum.inr (Sum.inl (Sum.inr 0)) :
      TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
  | i + 1 => fun l g => if l = i + 1 then
      (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl g)))) : EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p)
        (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) ⊕ WRE n p i)
    else Sum.inr (hwE i l g)

theorem hwE_succ_pos (i : ℕ) {l : ℕ} (hl : l = i + 1) (g : GridQ.GW (Prm.L n p) (fieldDeg n)) :
    @Eq ((EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p)) ⊕ WRE n p i) (hwE n p (i + 1) l g)
      (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl g))))) :=
  ite_eq_left hl

theorem hwE_succ_neg (i : ℕ) {l : ℕ} (hl : ¬l = i + 1) (g : GridQ.GW (Prm.L n p) (fieldDeg n)) :
    @Eq ((EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p)) ⊕ WRE n p i) (hwE n p (i + 1) l g) (Sum.inr (hwE n p i l g)) :=
  ite_eq_right hl

/-- **The history wires of the levels `1 ≤ l ≤ i` are pairwise distinct** (the last clause of
`LevelSpecXEI`). -/
theorem hwE_inj : ∀ (i : ℕ) (l l' : ℕ) (g g' : GridQ.GW (Prm.L n p) (fieldDeg n)), 1 ≤ l → l ≤ i →
    1 ≤ l' → l' ≤ i → hwE n p i l g = hwE n p i l' g' → l = l' ∧ g = g'
  | 0, l, _, _, _, h1, h2, _, _, _ => by omega
  | i + 1, l, l', g, g', h1, h2, h1', h2', hh => by
    have hh' : @Eq ((EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p)) ⊕ WRE n p i) (hwE n p (i + 1) l g) (hwE n p (i + 1) l' g') := hh
    by_cases hl : l = i + 1 <;> by_cases hl' : l' = i + 1
    · have e := (hwE_succ_pos n p i hl g).symm.trans (hh'.trans (hwE_succ_pos n p i hl' g'))
      exact ⟨by omega, Sum.inl_injective (Sum.inl_injective (Sum.inl_injective
        (Sum.inr_injective (Sum.inl_injective e))))⟩
    · have e := (hwE_succ_pos n p i hl g).symm.trans (hh'.trans (hwE_succ_neg n p i hl' g'))
      exact absurd e Sum.inl_ne_inr
    · have e := (hwE_succ_neg n p i hl g).symm.trans (hh'.trans (hwE_succ_pos n p i hl' g'))
      exact absurd e Sum.inr_ne_inl
    · have e := (hwE_succ_neg n p i hl g).symm.trans (hh'.trans (hwE_succ_neg n p i hl' g'))
      exact hwE_inj i l l' g g' h1 (by omega) h1' (by omega) (Sum.inr_injective e)

/-- **The local-field wires of the lookups of level `i`** (`trmLW` at `0`; `stLW` for the tags of
stage `i + 1`, the child's otherwise). -/
def lwE : (i : ℕ) → Fin (Prm.J n + 1) × Fin 8 → Fin (4 * Prm.K₁ n p + Prm.qQ n p) →
    Option (WRE n p i)
  | 0 => fun _ u => trmLW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) u
  | i + 1 => fun t u => if (t.1 : ℕ) = i + 1 then
      stLW (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := rCh n p)
        (β := Prm.D n p + 3) (L := Prm.L n p) (nR := fieldDeg n) (Wch := WRE n p i) t.2 u
    else (lwE i t u).map Sum.inr

/-! ### The circuits of the levels -/

/-- The stage pool inside the shared pool. -/
def ιSE : StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) ↪ WPE n p :=
  ⟨Sum.inr, Sum.inr_injective⟩

/-- **The terminal circuit on the level-`0` wires** (`trmOpsX` with `26` rounds, lifted to the
shared pool and the reference; its reference-free form is itself). -/
def e0E : List (EOp (Fin (Prm.J n + 1) × Fin 8)
    (Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (WRE n p 0 ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))) :=
  ((Explicit.trmOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
    ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) 26).map
      (EOp.map (poolInl (W := TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (P := TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Q := StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p))))).map
    (EOp.map (poolInl (W := TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (P := WPE n p) (Q := QA (rCh n p) (Prm.L n p))))

/-- **The circuit of level `i` with the grid transforms on the prepared reference**
(`levelSpecXEI_succ`: `stOpsX` with the coefficients `abE` of the reference). -/
def eE : (i : ℕ) → i ≤ Prm.J n → List (EOp (Fin (Prm.J n + 1) × Fin 8)
    (Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (WRE n p i ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))))
  | 0, _ => e0E n p
  | i + 1, hi => Explicit.stOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
      (WRE n p i) (WPE n p) (ιSE n p) (abE (rCh n p) (estar (Prm.L n p))) (tgAt (Prm.J n) i)
      (ciE n p i (by omega)) (eE i (by omega))

/-- **The circuit of level `i` with the cores of its grid transforms** (`levelSpecXEI_succ`,
l.465: `stOpsXO`; the reference is prepared once, at the top). -/
def eoE : (i : ℕ) → i ≤ Prm.J n → List (EOp (Fin (Prm.J n + 1) × Fin 8)
    (Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (WRE n p i ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))))
  | 0, _ => e0E n p
  | i + 1, hi => Explicit.stOpsXO (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
      (WRE n p i) (WPE n p) (ιSE n p) (tgAt (Prm.J n) i) (ciE n p i (by omega)) (eoE i (by omega))

/-! ### The top circuit -/

/-- **The preparation of the reference** at the top, with the computed coefficients `abE`. -/
def PcE : ECirc (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))) :=
  prefX (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (WRE n p (Prm.J n)) (WPE n p)

/-- **The circuit of Theorem A.2, explicitly** (`refined_wire_compiled_ref_addr`, l.797): the
reference prepared once around the top level's circuit with the cores of its transforms, every
lookup compiled with its address computation (`Explicit.convA`, the address wires in increasing
order). -/
def osE : List (EOp Unit 1 (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
    (OW.KM n p (rCh n p)) (AW n p))) :=
  ecompile (Explicit.convA (r := rCh n p) (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p))
      (lwE n p (Prm.J n)))
    (EOps.ofCirc (PcE n p) ++ (eoE n p (Prm.J n) le_rfl ++ EOps.ofCirc (ECirc.adj (PcE n p))))

/-- **The address map of the queries** (`selA` on the history wires of the top level). -/
def selE : (Fin (OW.KM n p (rCh n p)) → ZMod 2) ×
    (St (AW n p) × St (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))) →
    Fin (OW.width n p (rCh n p)) → ZMod 2 :=
  selA (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (rCh n p) (hwE n p (Prm.J n))

/-- **The data wires**: the low `n` index wires of the top level. -/
def dWE : Fin n ↪ CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
    (OW.KM n p (rCh n p)) (AW n p) :=
  ⟨fun j => Sum.inl (Sum.inl ((ciE n p (Prm.J n) le_rfl).ι (Fin.castLE (hnKE n p) j))),
    fun j j' h => by
      have h1 : (ciE n p (Prm.J n) le_rfl).ι (Fin.castLE (hnKE n p) j) =
          (ciE n p (Prm.J n) le_rfl).ι (Fin.castLE (hnKE n p) j') := by simpa using h
      exact Fin.castLE_injective (hnKE n p) ((ciE n p (Prm.J n) le_rfl).ι.injective h1)⟩

theorem dWE_apply (j : Fin n) :
    dWE n p j = Sum.inl (Sum.inl (ιChE n p (Prm.J n) (Fin.castLE (hnKE n p) j))) := by
  show Sum.inl (Sum.inl ((ciE n p (Prm.J n) le_rfl).ι (Fin.castLE (hnKE n p) j))) = _
  rw [ciE_ι]

/-- **The address wires of the queries** (`awA`: the word buffer, the address wires and the
history wires of the top level), pairwise distinct by `hwE_inj`. -/
def awE : Fin (OW.width n p (rCh n p)) ↪ CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
    (OW.KM n p (rCh n p)) (AW n p) :=
  ⟨awA (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (rCh n p) (hwE n p (Prm.J n)),
    awA_injective (rCh n p) (hwE n p (Prm.J n)) (hwE_inj n p (Prm.J n))⟩

/-- **The explicit order of the clean-test wires of the three-call circuit**: the workspace wires
in the order of the enumeration of the circuit's wires, then the two ancillas. -/
def eRE : RIn (dWE n p) ≃ Fin (rk (dWE n p)) :=
  (Equiv.sumCongr (Explicit.equivFinS fun x => ∀ j, dWE n p j ≠ x) (Equiv.refl (Fin 2))).trans
    (finSumFinEquiv.trans (finCongr (by
      show _ = Fintype.card ({x // ∀ j, dWE n p j ≠ x} ⊕ Fin 2)
      rw [Fintype.card_sum, Fintype.card_fin])))

/-- Auxiliary specification. -/
example : Prop :=
  ClausesA2 n p (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))) (AW n p) (osE n p)
    (selE n p) (dWE n p) (awE n p) (eRE n p)

end Chain

end GenA2

end RS

end Refined

end LinearQuerySynthesis
