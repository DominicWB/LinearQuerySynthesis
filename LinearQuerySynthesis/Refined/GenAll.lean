/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenParH
import LinearQuerySynthesis.Consistency.FieldGcdD

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the circuit from the input

**`genR n p U_in`** computes, from `n`, `p` and the dyadic input matrix `U_in` alone, the schedule of the levels, the
radices of the address and the number of register values, the modulus of the field, the data of the levels of the
chain, the four stage programs, the three source maps and the numbers of the assembly, and assembles the gates.
**`genR_val`**: its value is the gate list of the refined oracle circuit `AddrM.oracleCircR n p U_in`.

Every arithmetic operation on numbers is charged by the cost model of `Gen.Basic`; reading a list cell or an entry
of the input, as well as the `tab.getD i (inWords W i)` fallback (`SLWord.lean:764`) and list traversal (`GenX.lean:256`), is free.

The modulus of the field is found by the counted gcd search with degree tracking `GenS.FieldC.findIrrGD`
(`Consistency/FieldGcdD.lean`, in place of the trial-division search `findIrrC`): its value
is the same, `findIrr d` (`findIrrGD_val`), and its cost is charged in `field_costGD` through
`findIrrGD_cost_le_findIrrC`, so the cost bounds of `genR` are unchanged.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-- **The counted generator of the refined oracle circuit.** -/
def genR (n p : ℕ) {E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) : Cnt (List SLC.Gt) := do
  -- the schedule, the small numbers, the radices
  let st ← st1C n
  let sm ← evalLC [n, p, st.1] smallE
  let rc ← radsC st.1 st.2.1 st.2.2.1 st.2.2.2 sm
  -- the field
  let fM ← GenS.FieldC.findIrrGD (sm.getD 1 0)
  let fS ← sizeC fM
  let fS1 ← subN fS 1
  let fP ← pw2C fS1
  -- the levels of the chain
  let ds ← mapC (lvDataC n p st.1 st.2.1 st.2.2.1 st.2.2.2 (sm.getD 0 0) (sm.getD 1 0) fM fS fP) 0 st.1
  -- the first stage
  let r1 ← prog1R n p Uin st.1 st.2.1 st.2.2.1 st.2.2.2 rc.1 rc.2 ds
  let tn3 ← mapC (fun i => do
    let i1 ← addN i 1
    bLC ds st.1 i1) 0 st.1
  let b0 ← bLC ds st.1 0
  -- the shared tables
  let shl ← evalLC [n, p, st.1] shE
  let S ← shRC shl
  -- the terminal stage
  let rT ← stageTR [n, p, st.1, st.2.1, st.2.2.1.getD 1 0] r1.2 b0 S
  -- the column stage
  let wc ← evalLC [n, p, st.1] wcE
  let wz ← rootNumC (wc.getD 2 0) (wc.getD 3 0)
  let rC ← stageCR n p st.1 st.2.1 st.2.2.1 st.2.2.2 r1.2 (wc.getD 3 0) (wc.getD 0 0) ds tn3 wz S
  -- the erasure stage
  let rg ← evalLC [n, p, st.1] rgE
  let rR ← stageRR n p st.1 st.2.1 st.2.2.1 st.2.2.2 r1.2 rg (sm.getD 0 0) (sm.getD 1 0) fM fS fP S
  -- the assembly
  GenX.asmC (GenS.srcTC rT.2.2) (GenS.srcCC rC.2.2.1 rC.2.2.2.1 rC.2.2.2.2 st.1) (GenS.srcRC rR.2.2)
    (sm.getD 7 0) (r1.2.getD 2 0) (rT.2.1.getD 0 0) (rT.2.1.getD 1 0) (rC.2.1.getD 0 0) (rC.2.1.getD 1 0)
    (rR.2.1.getD 0 0) (rR.2.1.getD 1 0) (r1.2.getD 26 0) (rT.2.1.getD 2 0) (rC.2.1.getD 2 0) (rR.2.1.getD 2 0)
    r1.1 rT.1 rC.1 rR.1

variable (n p : ℕ)

theorem tn3_val : (mapC (fun i => do
    let i1 ← addN i 1
    bLC (lvDs n p) (J n) i1) 0 (J n)).val = tn3V n p := by
  rw [mapC_val0]
  exact List.map_congr_left fun i _ => by simp only [val_bind, addN_val, bLC_val n p (J n) le_rfl]

/-- **The counted generator emits the refined oracle circuit**: for every `n`, `p` and input `U_in`, the value of
`genR n p U_in` is the gate list of `AddrM.oracleCircR n p U_in`. -/
theorem genR_val (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (genR n p Uin).val = (AddrM.oracleCircR n p Uin).gates := by
  have hsm : smallE.map (AE.eval [n, p, J n]) = sms n p := rfl
  have hds : (mapC (lvDataC n p (J n) (d₀ n) (sLs n) (dLs n) (L n p) (fieldDeg n) (modulus n) (modulus n).size
      (2 ^ ((modulus n).size - 1))) 0 (J n)).val = lvDs n p := by
    rw [mapC_val0]; rfl
  have hs1 : (sLs n).getD 1 0 = s n 1 := by rw [sLs, getD_map_range _ _ (by omega)]
  have hsm0 : (sms n p).getD 0 0 = L n p := by rw [sms, smallE_val]; rfl
  have hsm1 : (sms n p).getD 1 0 = fieldDeg n := by rw [sms, smallE_val]; rfl
  have hsm7 : (sms n p).getD 7 0 = Bin.PrmB.Wh n p := by rw [sms, smallE_val]; rfl
  have hmod : (GenS.FieldC.findIrrGD (fieldDeg n)).val = modulus n := GenS.FieldC.findIrrGD_val _
  have haT : [n, p, J n, d₀ n, s n 1] = aT n p := rfl
  have hb0 : (bLC (lvDs n p) (J n) 0).val = AddrT.b0 n p := bLC_val n p (J n) le_rfl 0
  have hwc : wcE.map (AE.eval [n, p, J n]) = [AddrC.WC n p, AddrR.WR n p, Bin.PrmB.bZ n p, estar (L n p)] :=
    wcE_val n p
  have hrg : rgE.map (AE.eval [n, p, J n]) = rgs n p := rfl
  simp only [genR, val_bind, st1C_val, evalLC_val, hsm, radsC_val, hsm0, hsm1, hsm7, hmod, sizeC_val, subN_val,
    pw2C_val, hds, prog1R_val, tn3_val, hb0, shRC_val, hs1, haT, stageTR_val, hwc, hrg, List.getD_cons_zero,
    List.getD_cons_succ, rootNumC_val, stageCR_val, stageRR_val]
  rw [gls_eq]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact GenX.asmC_val Uin (fun q => GenS.srcTC_val n p q) (fun q => GenS.srcCC_val n p q)
    (fun q => GenS.srcRC_val n p q)

end PrmC

end Gen

end LinearQuerySynthesis
