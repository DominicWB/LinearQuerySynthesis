import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Cost2

set_option autoImplicit false

/-!
* **`tabGen`**: a table of `J M` entries given by expressions over the block (`wP_spec`) has a writer at `BdG`
  (`totC_le`, constant `KT = 10^50`);
* the tables of the rounds (`M = L + 2`, all at the small width) via `rdTab`: `tab_tn2` (`oRd j`),
  `tab_tn3` (`tt j`), and `tab_tn4` (`pdR (oDe i) j = oc i + 4 + L m + oRd j`, `pdR_eq`);
* the tables of the levels (`M = 1`, value at the big width): `lvTab t` for `10 ≤ t < 98` (entry `t - 10` of the 88
  numbers of the level, `lvE`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd

/-- **A table of expression entries has a writer at `BdG`.** -/
theorem tabGen (M : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (eLen eI eJ eV eUpd : AE) (big : Bool)
    (hM1 : ∀ n p, 1 ≤ M n p) (hM2 : ∀ n p, M n p ≤ Prm.L n p + 2) (hMb : big = true → ∀ n p, M n p = 1)
    (hI : ∀ n p y, eI.eval (gL n p ++ [y]) = y / M n p)
    (hJ : ∀ n p y, eJ.eval (gL n p ++ [y]) = y % M n p)
    (hLen : ∀ n p, eLen.eval [n, p, Prm.J n, Prm.d₀ n] = Prm.J n * M n p)
    (hV : ∀ n p y, y < Prm.J n * M n p → eV.eval (blkY n p (M n p) y) = F n p y)
    (hU : ∀ n p y, y < Prm.J n * M n p → eUpd.eval (blkY n p (M n p) y) =
      if y % M n p + 1 = M n p then WireR.oc n p (RS.rCh n p) (y / M n p) + WireR.nE n p (RS.rCh n p) (y / M n p)
      else WireR.oc n p (RS.rCh n p) (y / M n p))
    (LtI : ∀ n p y, y < Prm.J n * M n p → eI.Lt (gL n p ++ [y]) (Zs n p))
    (LtJ : ∀ n p y, y < Prm.J n * M n p → eJ.Lt (gL n p ++ [y]) (Zs n p))
    (LtLen : ∀ n p, eLen.Lt [n, p, Prm.J n, Prm.d₀ n] (Zb n p))
    (LtV : ∀ n p y, y < Prm.J n * M n p → eV.Lt (blkY n p (M n p) y) (Zv big n p))
    (LtU : ∀ n p y, y < Prm.J n * M n p → eUpd.Lt (blkY n p (M n p) y) (Zs n p))
    (hops : eLen.ops + eI.ops + eJ.ops + eV.ops + eUpd.ops ≤ 4000) :
    TabW (fun n p y => if y < Prm.J n * M n p then ((F n p y : ℕ) : ℤ) else 0) := by
  refine ⟨fun A b _ => wP eLen eI eJ eV eUpd big A b, KT, fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨⟨k1, k2, k3, k4⟩, kc⟩ := wP_spec M F eLen eI eJ eV eUpd big hM1 hM2 hI hJ hLen hV hU LtI LtJ LtLen
    LtV LtU hops A b a Zi hb hA hZ n p s hs
  exact ⟨⟨k1, k2, fun B _ hB => k3 B hB, k4⟩, kc.trans (totC_le eLen eI eJ eV eUpd big M hM2 hMb hops n p Zi)⟩

/-! ### The block of an entry meets its small bounds -/

theorem atomsOK_y {n p M y : ℕ} (hM1 : 1 ≤ M) (hM2 : M ≤ Prm.L n p + 2) (hy : y < Prm.J n * M) :
    AtomsOK (vA2 n p) (blkY n p M y ++ [0, 0, 0, 0]) caS := by
  have hi : y / M < Prm.J n := (Nat.div_lt_iff_lt_mul (by omega)).2 hy
  have hj : y % M ≤ 2 ^ (20 * vA2 n p) := by
    have := Nat.mod_lt y (show 0 < M by omega); have := L2_le20 n p; omega
  exact atomsOK_blk hi.le (k_le_V hM2 hy) hj (oc_le hi.le) (oRdL_le hi.le) (oRd_le hi.le hj) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

theorem atomsOK_g {n p M y : ℕ} (hM1 : 1 ≤ M) (hM2 : M ≤ Prm.L n p + 2) (hy : y < Prm.J n * M) :
    AtomsOK (vA2 n p) (gL n p ++ [y]) caS := by
  have h := atomsOK_y hM1 hM2 hy
  have e : blkY n p M y ++ [0, 0, 0, 0] = (gL n p ++ [y]) ++ ([y / M, itS n (Prm.J n - y / M),
      itS n (Prm.J n - y / M - 1), itS n (Prm.J n - y / M - 1 - 1)] ++ PrmC.aMr n p (y / M) ++
      [y % M, WireR.oc n p (RS.rCh n p) (y / M), PrmC.oRdL n p (y / M),
        (PrmC.dP0 n p (y / M)).oRd (y % M), 0, 0, 0, 0]) := by
    simp [b25, p10, List.append_assoc]
  rw [e] at h; exact atomsOK_prefix h

theorem ltY {n p M y : ℕ} (hM1 : 1 ≤ M) (hM2 : M ≤ Prm.L n p + 2) (hy : y < Prm.J n * M) (e : AE)
    (hw : e.wf 1 caS = true) (hm : e.mx caS ≤ 256) : e.Lt (blkY n p M y) (Zs n p) :=
  ltS (atomsOK_prefix (atomsOK_y hM1 hM2 hy)) e hw hm

theorem ltG {n p M y : ℕ} (hM1 : 1 ≤ M) (hM2 : M ≤ Prm.L n p + 2) (hy : y < Prm.J n * M) (e : AE)
    (hw : e.wf 1 caS = true) (hm : e.mx caS ≤ 256) : e.Lt (gL n p ++ [y]) (Zs n p) :=
  ltS (atomsOK_g hM1 hM2 hy) e hw hm

/-! ### The tables of the rounds -/

set_option maxRecDepth 100000 in
theorem f_rd : rdI.wf 1 caS = true ∧ rdI.mx caS ≤ 256 ∧ rdJ.wf 1 caS = true ∧ rdJ.mx caS ≤ 256 ∧
    rdUpd.wf 1 caS = true ∧ rdUpd.mx caS ≤ 256 ∧ rd2E.wf 1 caS = true ∧ rd2E.mx caS ≤ 256 ∧
    rd3E.wf 1 caS = true ∧ rd3E.mx caS ≤ 256 ∧ rd4E.wf 1 caS = true ∧ rd4E.mx caS ≤ 256 ∧
    rdLen.wf 1 ca4b = true ∧ rdLen.mx ca4b ≤ 1048576 := by decide

set_option maxRecDepth 100000 in
theorem ops_rd : rdLen.ops + rdI.ops + rdJ.ops + rd2E.ops + rdUpd.ops ≤ 4000 ∧
    rdLen.ops + rdI.ops + rdJ.ops + rd3E.ops + rdUpd.ops ≤ 4000 ∧
    rdLen.ops + rdI.ops + rdJ.ops + rd4E.ops + rdUpd.ops ≤ 4000 := by decide

/-- A table of the rounds from its entry expression. -/
theorem rdTab (eV : AE) (F : ℕ → ℕ → ℕ → ℕ)
    (hV : ∀ n p y, y < Prm.J n * (Prm.L n p + 2) → eV.eval (blkY n p (Prm.L n p + 2) y) = F n p y)
    (hw : eV.wf 1 caS = true) (hm : eV.mx caS ≤ 256)
    (hops : rdLen.ops + rdI.ops + rdJ.ops + eV.ops + rdUpd.ops ≤ 4000) :
    TabW (fun n p y => if y < Prm.J n * (Prm.L n p + 2) then ((F n p y : ℕ) : ℤ) else 0) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -, -, -, -, a13, a14⟩ := f_rd
  exact tabGen (fun n p => Prm.L n p + 2) F rdLen rdI rdJ eV rdUpd false (fun _ _ => by omega) (fun _ _ => le_rfl)
    (fun h => by cases h) (fun n p y => rdI_val n p y) (fun n p y => rdJ_val n p y) (fun n p => rdLen_val n p) hV
    (fun n p y _ => rdUpd_val n p y _ _ _ _) (fun n p y hy => ltG (by omega) le_rfl hy rdI a1 a2)
    (fun n p y hy => ltG (by omega) le_rfl hy rdJ a3 a4) (fun n p => ltB (atomsOK4b n p) rdLen a13 a14)
    (fun n p y hy => ltY (by omega) le_rfl hy eV hw hm) (fun n p y hy => ltY (by omega) le_rfl hy rdUpd a5 a6) hops

/-- `nRd j = oD j 0 + s`. -/
theorem nRd_eq (D : DecC.DPar) (j : ℕ) : D.nRd j = D.oD j 0 + D.s := by
  simp only [DecC.DPar.nRd, DecC.DPar.oD, DecC.DPar.oH, DecC.DPar.oZ, DecC.DPar.oE2, DecC.DPar.oFn, DecC.DPar.oT,
    DecC.DPar.oCl]
  omega

/-- **The multiplicities after `j` rounds**: `pdR o j = o + L m + oRd j`. -/
theorem pdR_eq (D : DecC.DPar) (o : ℕ) : ∀ j, D.pdR o j = o + D.nW + D.oRd j
  | 0 => rfl
  | j + 1 => by
    show D.oD j (D.oR0 o + D.oRd j) = _
    rw [PrmC.oD_eq, show D.oRd (j + 1) = D.oRd j + D.nRd j from rfl, nRd_eq]
    simp only [DecC.DPar.oR0]
    omega

theorem tnR_rd (n p t y : ℕ) (h2 : 2 ≤ t) (h4 : t ≤ 4) :
    ((EWR n p).tn t y : ℤ) = if y < Prm.J n * (Prm.L n p + 2) then
      ((WRowT.tnR n p (RS.rCh n p) t y : ℕ) : ℤ) else 0 := by
  show ((WRowT.tnRb n p (RS.rCh n p) t y : ℕ) : ℤ) = _
  unfold WRowT.tnRb
  rw [WRowT.tnRng_rd n p _ h2 h4]
  split_ifs <;> rfl

/-- **`envWRb`'s natural table `2`** (`oRd` of the rounds). -/
theorem tab_tn2 : TabW (fun n p i => ((EWR n p).tn 2 i : ℤ)) := by
  have h := rdTab rd2E (fun n p y => (PrmC.dP0 n p (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2)))
    (fun n p y _ => rd2E_val n p y _ _ _) f_rd.2.2.2.2.2.2.1 f_rd.2.2.2.2.2.2.2.1 ops_rd.1
  have e : (fun n p i => ((EWR n p).tn 2 i : ℤ)) = (fun n p y => if y < Prm.J n * (Prm.L n p + 2) then
      (((PrmC.dP0 n p (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2)) : ℕ) : ℤ) else 0) := by
    funext n p y
    rw [tnR_rd n p 2 y (by norm_num) (by norm_num)]
    split_ifs
    · show (((WRowT.Dl n p (RS.rCh n p) (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2)) : ℕ) : ℤ) = _
      rw [PrmC.oRd_W n p _ _ 0]
    · rfl
  rw [e]; exact h

/-- **`envWRb`'s natural table `3`** (`tt` of the rounds). -/
theorem tab_tn3 : TabW (fun n p i => ((EWR n p).tn 3 i : ℤ)) := by
  have h := rdTab rd3E (fun n p y => (PrmC.dP0 n p (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)))
    (fun n p y _ => rd3E_val n p y _ _ _ _ _) f_rd.2.2.2.2.2.2.2.2.1 f_rd.2.2.2.2.2.2.2.2.2.1 ops_rd.2.1
  have e : (fun n p i => ((EWR n p).tn 3 i : ℤ)) = (fun n p y => if y < Prm.J n * (Prm.L n p + 2) then
      (((PrmC.dP0 n p (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) : ℕ) : ℤ) else 0) := by
    funext n p y
    rw [tnR_rd n p 3 y (by norm_num) (by norm_num)]
    split_ifs <;> rfl
  rw [e]; exact h

/-- **`envWRb`'s natural table `4`** (`pdR` of the rounds). -/
theorem tab_tn4 : TabW (fun n p i => ((EWR n p).tn 4 i : ℤ)) := by
  have h := rdTab rd4E (fun n p y => WireR.oc n p (RS.rCh n p) (y / (Prm.L n p + 2)) + 4 + Prm.L n p * fieldDeg n +
      (PrmC.dP0 n p (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2)))
    (fun n p y _ => rd4E_val n p y _ _ _) f_rd.2.2.2.2.2.2.2.2.2.2.1 f_rd.2.2.2.2.2.2.2.2.2.2.2.1 ops_rd.2.2
  have e : (fun n p i => ((EWR n p).tn 4 i : ℤ)) = (fun n p y => if y < Prm.J n * (Prm.L n p + 2) then
      ((WireR.oc n p (RS.rCh n p) (y / (Prm.L n p + 2)) + 4 + Prm.L n p * fieldDeg n +
        (PrmC.dP0 n p (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2)) : ℕ) : ℤ) else 0) := by
    funext n p y
    rw [tnR_rd n p 4 y (by norm_num) (by norm_num)]
    split_ifs
    · show (((WRowT.Dl n p (RS.rCh n p) (y / (Prm.L n p + 2))).pdR
        (WireR.oDe n p (RS.rCh n p) (y / (Prm.L n p + 2))) (y % (Prm.L n p + 2)) : ℕ) : ℤ) = _
      rw [pdR_eq, PrmC.oRd_W n p _ _ 0]
      rfl
    · rfl
  rw [e]; exact h

end W1ge

end IBC

end LinearQuerySynthesis
