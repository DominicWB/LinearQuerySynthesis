/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Block
import LinearQuerySynthesis.GateCost

/-!
# The transitions along the history of an address, at every depth

For the evaluator's parameters (`Prm`), the transition from level `i + 1` to level `i`
(`Prm.trF`: dimension `d_{i+1} = d_i + s_{i+1}`, the denominators `2^{e_{i+1}}` of the supplied
matrix of level `i+1`, the target `2^{-(D_τ + 5(i+1))}` of `pathC`) is one relocatable block.
`Prm.blocks c b vsrc`: the blocks of the transitions `c - 1, …, 0`, the first reading its matrix
from the sources `vsrc` and every other one from the child words of the block above; the grid
point of transition `i` from the sources `zsrc i` (an address decoder).

**`chain_ok`** (the recursion on depth): at a fixed point, if the sources hold the numerators of a
matrix `Uq` of level `c` within `τ₀ 17^{-c}` of a unitary, and the grid sources hold the grid
points `zs`, then every block satisfies the setting of its transition (`ChainOK`), with the
evaluator's matrices along the path: the child of every block is the matrix of the block below.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-- The dimension of level `i`. -/
abbrev dimL (i : ℕ) : ℕ := dimR (d₀ n) (s n) i

/-- The target accuracy exponent of the transition from level `i + 1` to level `i` (as in
`pathC`). -/
def tLev (i : ℕ) : ℕ := Dτ n p + 5 * (i + 1)

/-- The denominator exponent of the matrix of level `i` along a path: the input precision at the
top, the rounding bits of the child below. -/
def eLev (i : ℕ) : ℕ :=
  if i = J n then inExp n p else stepBits (dimL n i) (s n (i + 1)) (tLev n p i)

/-- **The parameters of the transition from level `i + 1` to level `i`**, with word sizes
`W`, `E₁`. -/
def trF (W E1 i : ℕ) : FPar :=
  ⟨dimL n i, 0, s n (i + 1), eLev n p (i + 1), stepBits (dimL n i) (s n (i + 1)) (tLev n p i),
    phaseBits (s n (i + 1)) (KM n p) (tLev n p i), stepIters (tLev n p i), KM n p, L n p, P n p,
    W, E1⟩

/-- The input words of transition `i`: the matrix from `vsrc`, the grid point from `zsrc i`. -/
def srcOf (W E1 i : ℕ) (vsrc : ℕ → WExp) (zsrc : ℕ → ℕ → WExp) (u : ℕ) : WExp :=
  if u < 2 * ((trF n p W E1 i).d * (trF n p W E1 i).d) then vsrc u
  else zsrc i (u - 2 * ((trF n p W E1 i).d * (trF n p W E1 i).d))

/-- **The blocks of the transitions `c - 1, …, 0`** from position `b`: the first reads its matrix
from `vsrc`, every other one from the child words of the block above. -/
def blocks (W E1 : ℕ) (zsrc : ℕ → ℕ → WExp) : (c : ℕ) → (b : ℕ) → (vsrc : ℕ → WExp) → List WExp
  | 0, _, _ => []
  | c + 1, b, vsrc =>
    (trF n p W E1 c).tblock b (srcOf n p W E1 c vsrc zsrc) ++
      blocks W E1 zsrc c (b + (trF n p W E1 c).o2) (fun u => var (b + (trF n p W E1 c).oF + u))

/-- The sources `vsrc` hold the numerators of `Uq` at scale `2^E`. -/
def RepV (G : ℕ → ℤ) (vsrc : ℕ → WExp) (d : ℕ) (Uq : Matrix (Fin d) (Fin d) QC) (E : ℕ) : Prop :=
  ∀ a c : Fin d, (((vsrc (2 * (a * d + c))).eval G : ℤ) : ℚ) = (Uq a c).re * 2 ^ E ∧
    (((vsrc (2 * (a * d + c) + 1)).eval G : ℤ) : ℚ) = (Uq a c).im * 2 ^ E

/-- The grid sources of transition `i` hold the grid point `z`. -/
def RepG (G : ℕ → ℤ) (zsrc : ℕ → ℕ → WExp) (i : ℕ) (z : Grid (M n p) (L n p)) : Prop :=
  (zsrc i 0).eval G = ((z.1.val : ℕ) : ℤ) ∧
    ∀ l : Fin (L n p), (zsrc i (1 + l)).eval G = (((z.2 l).val : ℕ) : ℤ)

/-- The scanned matrix of transition `c` for the matrix `Uq` of level `c + 1`. -/
def stW {c : ℕ} (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC) :
    Matrix (Fin (dimL n c) ⊕ Fin (s n (c + 1))) (Fin (dimL n c) ⊕ Fin (s n (c + 1))) QC :=
  Uq.submatrix finSumFinEquiv finSumFinEquiv

/-- The unitary of transition `c` seen on `Fin d_c ⊕ Fin s_{c+1}`. -/
def stU {c : ℕ} (U : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) ℂ) :
    Matrix (Fin (dimL n c) ⊕ Fin (s n (c + 1))) (Fin (dimL n c) ⊕ Fin (s n (c + 1))) ℂ :=
  U.submatrix finSumFinEquiv finSumFinEquiv

/-- The child of level `c` of the matrix `Uq` of level `c + 1` at the grid point `z`. -/
def chM {c : ℕ} (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC)
    (z : Grid (M n p) (L n p)) : Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC :=
  (childQ (stW n Uq) (execPerm (stW n Uq) (dfltRow n p c)) (KM n p) (P n p) (tLev n p c) z).get

/-- **The chain invariant**: every block satisfies the setting of its transition, along the
evaluator's matrices of the path with grid points `zs`. -/
def ChainOK (W E1 : ℕ) (zs : ℕ → Grid (M n p) (L n p)) (G : ℕ → ℤ) :
    (c : ℕ) → (b : ℕ) → Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC → Prop
  | 0, _, _ => True
  | c + 1, b, Uq =>
    (∃ (U : Matrix (Fin (trF n p W E1 c).k ⊕ Fin (trF n p W E1 c).s)
        (Fin (trF n p W E1 c).k ⊕ Fin (trF n p W E1 c).s) ℂ) (e : ℝ),
      (trF n p W E1 c).TSetting (FPar.loc G b) (stW n Uq) (zs c) (dfltRow n p c) U e
        (tLev n p c)) ∧
    ChainOK W E1 zs G c (b + (trF n p W E1 c).o2) (chM n p Uq (zs c))

theorem trF_d (W E1 c : ℕ) : (trF n p W E1 c).d = dimL n (c + 1) := rfl

theorem eLev_lt {c : ℕ} (hc : c < J n) :
    eLev n p c = stepBits (dimL n c) (s n (c + 1)) (tLev n p c) := by
  unfold eLev; rw [ite_eq_right (by omega)]

/-- The tolerance of level `c + 1` leaves room for one step: `16 e + 2^{-t} ≤ τ₀ 17^{-c}`. -/
theorem tol_step (c : ℕ) :
    16 * (τ₀ n p * (1 / 17 : ℝ) ^ (c + 1)) + (1 / 2 : ℝ) ^ tLev n p c ≤
      τ₀ n p * (1 / 17 : ℝ) ^ c := by
  have h17 := pow_half_le_17 (Dτ n p) c
  have hτD : τ₀ n p = (1 / 2 : ℝ) ^ Dτ n p := rfl
  rw [← hτD] at h17
  have e17 : τ₀ n p * (1 / 17 : ℝ) ^ c = 17 * (τ₀ n p * (1 / 17 : ℝ) ^ (c + 1)) := by
    rw [pow_succ]; ring
  rw [e17]
  unfold tLev
  linarith

/-- **The recursion on depth.** At a fixed point of the blocks of the transitions `c - 1, …, 0`
whose sources hold a matrix `Uq` of level `c` within `τ₀ 17^{-c}` of a unitary and the grid
points `zs`, every block satisfies the setting of its transition along the evaluator's path. -/
theorem chain_ok (W E1 : ℕ) (zsrc : ℕ → ℕ → WExp) (zs : ℕ → Grid (M n p) (L n p)) (G : ℕ → ℤ)
    (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges) :
    ∀ c ≤ J n, ∀ (b : ℕ) (vsrc : ℕ → WExp) (Uq : Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC)
      (U : Matrix (Fin (dimL n c)) (Fin (dimL n c)) ℂ), U ∈ unitaryGroup (Fin (dimL n c)) ℂ →
      ‖cm Uq - U‖ ≤ τ₀ n p * (1 / 17) ^ c →
      IsFix (blocks n p W E1 zsrc c b vsrc) G b →
      RepV G vsrc (dimL n c) Uq (eLev n p c) →
      (∀ i < c, RepG n p G zsrc i (zs i)) →
      ChainOK n p W E1 zs G c b Uq := by
  intro c
  induction c with
  | zero => intro _ _ _ _ _ _ _ _ _ _; trivial
  | succ c ih =>
    intro hc b vsrc Uq U hU hUe hfix hV hz
    have hok := ok n p
    have hcJ : c < J n := by omega
    have hfix1 : IsFix ((trF n p W E1 c).tblock b (srcOf n p W E1 c vsrc zsrc)) G b := by
      unfold blocks at hfix; exact hfix.left
    have hfix2 : IsFix (blocks n p W E1 zsrc c (b + (trF n p W E1 c).o2)
        (fun u => var (b + (trF n p W E1 c).oF + u))) G (b + (trF n p W E1 c).o2) := by
      unfold blocks at hfix
      have := IsFix.right hfix
      rwa [FPar.tblock_length] at this
    obtain ⟨hfF, hin⟩ := (trF n p W E1 c).tblock_fix hfix1
    set F := trF n p W E1 c with hF
    have hdd : F.d = dimL n (c + 1) := rfl
    have hD : 0 < F.d := dimR_pos (s n) hok.hd0 (c + 1)
    -- the input words
    have hVloc : F.InV (FPar.loc G b) (stW n Uq) := by
      refine F.inV_submatrix (Uq := Uq) (fun i j => ?_)
      have hi : (i : ℕ) < F.d := i.2
      have hj : (j : ℕ) < F.d := j.2
      have key : ∀ q < 2, FPar.loc G b (F.vI i j q) =
          (vsrc (2 * (i * dimL n (c + 1) + j) + q)).eval G := by
        intro q hq
        have hlt : F.vI i j q < 2 * (F.d * F.d) := by
          have := idx_lt hi hj; unfold FPar.vI; omega
        rw [hin _ (lt_of_lt_of_le hlt (by unfold FPar.nIn0; omega))]
        unfold srcOf
        rw [ite_eq_left hlt]
        rfl
      obtain ⟨h0, h1⟩ := hV i j
      rw [key 0 (by norm_num), key 1 (by norm_num)]
      exact ⟨h0, h1⟩
    have hzloc : F.InZ (FPar.loc G b) (zs c) := by
      obtain ⟨hz0, hzl⟩ := hz c (by omega)
      refine ⟨?_, fun l => ?_⟩
      · rw [hin F.zI0 (by unfold FPar.zI0 FPar.nIn0; omega)]
        unfold srcOf FPar.zI0
        rw [← hF, ite_eq_right (by omega), Nat.sub_self]
        exact hz0
      · rw [hin (F.zIl l) (by unfold FPar.zIl FPar.nIn0; have := l.2; omega)]
        unfold srcOf FPar.zIl
        rw [← hF, ite_eq_right (by omega), show 2 * (F.d * F.d) + 1 + (l : ℕ) - 2 * (F.d * F.d) = 1 + l by omega]
        exact hzl l
    -- the setting of the transition
    set e : ℝ := τ₀ n p * (1 / 17) ^ (c + 1) with he
    have hU' : stU n U ∈ unitaryGroup (Fin (dimL n c) ⊕ Fin (s n (c + 1))) ℂ :=
      WCirc.submatrix_equiv_mem_unitaryGroup hU _
    have hUe' : ‖cm (stW n Uq) - stU n U‖ ≤ e := by
      have : cm (stW n Uq) - stU n U = (cm Uq - U).submatrix finSumFinEquiv finSumFinEquiv := by
        ext a b'; rfl
      rw [this]
      exact (norm_submatrix_le _ finSumFinEquiv.injective finSumFinEquiv.injective).trans hUe
    have hstep := tol_step n p c
    have he16 : 16 * e + (1 / 2 : ℝ) ^ tLev n p c ≤ 1 / 16 := by
      have h1 : τ₀ n p * (1 / 17 : ℝ) ^ c ≤ τ₀ n p := by
        have : (1 / 17 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have := hok.hτ₀
        nlinarith
      linarith [hok.hτ1]
    have S : F.TSetting (FPar.loc G b) (stW n Uq) (zs c) (dfltRow n p c) (stU n U) e (tLev n p c) :=
      ⟨hfF, hVloc, hzloc, hR c hcJ, (hok.hstep c hcJ).1, (hok.hstep c hcJ).2, hU', hUe', he16, rfl,
        rfl, rfl, hok.hP.pos, dimR_pos (s n) hok.hd0 c⟩
    refine ⟨⟨_, e, S⟩, ?_⟩
    -- the block below
    obtain ⟨Uc, hUc, hclose⟩ := S.child_near
    have hinC := S.inC
    refine ih (by omega) (b + F.o2) (fun u => var (b + F.oF + u)) (chM n p Uq (zs c)) Uc hUc
      (hclose.trans hstep) hfix2 ?_ (fun i hi => hz i (by omega))
    intro a c'
    have ha : (a : ℕ) < F.k := a.2
    have hc' : (c' : ℕ) < F.k := c'.2
    obtain ⟨h0, h1⟩ := hinC a c'
    have hbS : F.bS = eLev n p c := (eLev_lt n p hcJ).symm
    have hpos : ∀ q, b + F.oF + (2 * (a * dimL n c + c') + q) = F.fI a c' q + b := by
      intro q; unfold FPar.fI; show _ = F.oF + (2 * (a * (dimL n c + 0) + c') + q) + b; ring
    refine ⟨?_, ?_⟩
    · show ((G (b + F.oF + (2 * (a * dimL n c + c') + 0)) : ℤ) : ℚ) = _
      rw [hpos 0, ← hbS]
      exact h0
    · show ((G (b + F.oF + (2 * (a * dimL n c + c') + 1)) : ℤ) : ℚ) = _
      rw [hpos 1, ← hbS]
      exact h1

end Prm

end LinearQuerySynthesis
