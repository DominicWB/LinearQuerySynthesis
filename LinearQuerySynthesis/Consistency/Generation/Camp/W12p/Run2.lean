import LinearQuerySynthesis.Refined.GenCost1
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Tab
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.StW3
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwStage
import LinearQuerySynthesis.Refined.LinW

set_option autoImplicit false

/-!
# Two level loops in one program

`lvRun2P b Pre es₁ U₁ Mid es₂ U₂ = lvRunP b Pre es₁ U₁; Mid; lvInit b; (J levels of lvG … es₂ U₂)`:
a first pass over the levels (for example a sum), a step between, and a second pass. **`lvTail_ht`** (the start and one loop from the six atoms), **`lvRun2P`**, and the size bound
**`nB_le`** of a level of the column stage.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-- **The start and one loop**, from the six atoms. -/
theorem lvTail_ht (b Zj n p : ℕ) (es : List AE) (U : Prog) (cU : ℕ) (R : St → Prop) (Q : ℕ → St → Prop)
    (hbZ : b + 20000 < 2 ^ Zj) (hlen : es.length ≤ 60) (hw : wfL 1 PrmC.caM es = true)
    (hm : mxL PrmC.caM es ≤ 50000) (hops : opsL es ≤ 1000)
    (hR : ∀ s s', R s → (∀ i, (i < b + 100 ∨ (b + 115 ≤ i ∧ i < b + 200)) → s'.reg i = s.reg i) →
      s'.arr = s.arr → s'.out = s.out → Q 0 s')
    (hQ : ∀ k s s', Q k s → (∀ i, (i < b + 105 ∨ (b + 120 + es.length ≤ i ∧ i < b + 200)) → s'.reg i = s.reg i) →
      s'.arr = s.arr → s'.out = s.out → Q k s')
    (hU : ∀ k < Prm.J n, ∀ s, Q k s → s.reg (b + 105) = ((Prm.J n - 1 - k : ℕ) : ℤ) →
      AtomsAt s (b + 100) (PrmC.aMr n p (Prm.J n - 1 - k)) (b + 4) (ZG n p) →
      ValsAt (b + 100) es (PrmC.aMr n p (Prm.J n - 1 - k)) s →
      Q (k + 1) (U.run s).val ∧ (∀ i < b + 120, (U.run s).val.reg i = s.reg i) ∧ (U.run s).cost ≤ cU) :
    W1gc.HT (fun s => At6 b n p s ∧ R s) (.seq (lvInit b) (.rep (.reg (b + 102)) (lvG (b + 100) (b + 4) es U)))
      (Q (Prm.J n)) (initCost n p Zj + loopCost n p Zj es cU) := by
  have hI : W1gc.HT (fun s => At6 b n p s ∧ R s) (lvInit b) (fun s => LI (b + 100) (b + 4) n p 0 s ∧ Q 0 s)
      (initCost n p Zj) := by
    intro s ⟨h6, hRs⟩
    obtain ⟨l1, l2, l3, l4, l5⟩ := lvInit_ht b Zj n p hbZ s h6
    exact ⟨⟨l1, hR s _ hRs l2 l3 l4⟩, l5⟩
  have hscr : b + 100 + 100 + scrL es < 2 ^ Zj := by unfold scrL; omega
  have hL := lvLoop_ht (b + 100) (b + 4) Zj n p es U cU Q (by omega) (by omega) hlen hw hm hscr
    (fun k s s' hs h => hQ k s s' hs (fun i hi => h i (by omega)))
    (fun k hk s hs h5 hat hv => by
      obtain ⟨u1, u2, u3⟩ := hU k hk s hs h5 hat hv
      exact ⟨u1, fun i hi => u2 i (by omega), u3⟩)
  exact hI.seq hL

/-- **Two passes over the levels.** -/
def lvRun2P (b : ℕ) (Pre : Prog) (es₁ : List AE) (U₁ Mid : Prog) (es₂ : List AE) (U₂ : Prog) : Prog :=
  .seq (lvRunP b Pre es₁ U₁) (.seq Mid (.seq (lvInit b) (.rep (.reg (b + 102)) (lvG (b + 100) (b + 4) es₂ U₂))))

/-! ### Sizes -/



/-- **The input words of a level of the column stage**: `nB ≤ 8 N² + N (vA2 + 9)`. -/
theorem nB_le (n p : ℕ) {i : ℕ} (hi : i < Prm.J n) : WireC.nB n p i ≤ 8 * (2 ^ n) ^ 2 + 2 ^ n * (vA2 n p + 9) := by
  have hk := _root_.LinearQuerySynthesis.Gen.PrmC.dimR_le_N n (i := i) hi.le
  have hs := _root_.LinearQuerySynthesis.Prm.s_le_N n hi
  have he := _root_.LinearQuerySynthesis.IBC.W1z.estar_le_vA2 n p
  have hd : AddrC.dL n i ≤ 2 * 2 ^ n := by show AddrC.kL n i + AddrC.sL n i ≤ _; unfold AddrC.kL AddrC.sL; omega
  have h1 : AddrC.dL n i * AddrC.dL n i ≤ (2 * 2 ^ n) * (2 * 2 ^ n) := Nat.mul_le_mul hd hd
  have h2 : AddrC.sL n i * AddrC.eK n p ≤ 2 ^ n * (vA2 n p + 9) := Nat.mul_le_mul hs (by show estar _ ≤ _; omega)
  have e : (2 * 2 ^ n) * (2 * 2 ^ n) = 4 * (2 ^ n) ^ 2 := by ring
  show 2 * (AddrC.dL n i * AddrC.dL n i) + AddrC.sL n i * AddrC.eK n p ≤ _
  omega

end W12p

end IBC

end LinearQuerySynthesis

