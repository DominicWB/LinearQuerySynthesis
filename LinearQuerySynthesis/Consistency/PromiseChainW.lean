import LinearQuerySynthesis.Consistency.PromiseTol
import LinearQuerySynthesis.FbCirc.Chain

/-! # Equal-register synthesis: the Boolean-circuit chain with the manuscript's 16-recurrence -/

/-! ## The chain invariant of the generated Boolean circuit at the level tolerance `sT` -/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-- **The recursion on depth.** At a fixed point of the blocks of the transitions `c - 1, …, 0`
whose sources hold a matrix `Uq` of level `c` within `sT aW τ₀ c` of a unitary (in place of
`τ₀ 17^{-c}`) and the grid points `zs`, every block satisfies the setting of its transition along
the evaluator's path. `Prm.chain_ok` with its own proof. -/
theorem chain_ok_w (W E1 : ℕ) (zsrc : ℕ → ℕ → WExp) (zs : ℕ → Grid (M n p) (L n p)) (G : ℕ → ℤ)
    (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges) :
    ∀ c ≤ J n, ∀ (b : ℕ) (vsrc : ℕ → WExp) (Uq : Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC)
      (U : Matrix (Fin (dimL n c)) (Fin (dimL n c)) ℂ), U ∈ unitaryGroup (Fin (dimL n c)) ℂ →
      ‖cm Uq - U‖ ≤ sT (aW n p) (τ₀ n p) c →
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
    set e : ℝ := sT (aW n p) (τ₀ n p) (c + 1) with he
    have hU' : stU n U ∈ unitaryGroup (Fin (dimL n c) ⊕ Fin (s n (c + 1))) ℂ :=
      WCirc.submatrix_equiv_mem_unitaryGroup hU _
    have hUe' : ‖cm (stW n Uq) - stU n U‖ ≤ e := by
      have : cm (stW n Uq) - stU n U = (cm Uq - U).submatrix finSumFinEquiv finSumFinEquiv := by
        ext a b'; rfl
      rw [this]
      exact (norm_submatrix_le _ finSumFinEquiv.injective finSumFinEquiv.injective).trans hUe
    have hstep : 16 * e + (1 / 2 : ℝ) ^ tLev n p c ≤ sT (aW n p) (τ₀ n p) c := sT_stepW n p c
    have he16 : 16 * e + (1 / 2 : ℝ) ^ tLev n p c ≤ 1 / 16 :=
      hstep.trans (sT_le_sixteenth n p c)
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
