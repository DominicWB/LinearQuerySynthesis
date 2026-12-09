import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcWrap2

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
`ecBody_pt`: from a memory with the input entries at `a` and the copy of `prmV n p` at `hl`, every
entry of `prmV n p` below `2^Z₀`, the body writes `ecVal n p os` with work `wBody n p os` and values
below `2^(2 Z₀ + 11)`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ NumL IBC IBC.LP IBC.LP.TW5

/-- An atom bound below the depth of an explicit level list (by `simp`). -/
macro "wsx" : tactic => `(tactic| first | exact True.intro | (show _ < _; simp))

/-- The work of the builder and `ecCore`. -/
noncomputable def ecW (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) : ℕ :=
  wBuild (OW.jW n) (AE n p) (8 * (Prm.J n + 1)) + (1 + (4 + 11 * (encNLU (encT tgN) (os.map (EOp.num num))).length +
    ((os.map (EOp.num num)).map (wEnt tgN (KE n p) (rowsE n p))).sum))

/-- The work of the body. -/
noncomputable def wBody (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) : ℕ := 53 + ecW n p os

set_option maxHeartbeats 1000000 in
theorem ecBody_pt (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) (a hl Z₀ : ℕ)
    (hX : ∀ x ∈ prmV n p, x.natAbs < 2 ^ Z₀) :
    PT ecBody [(n : ℤ), (p : ℤ), (a : ℤ), ((encNLU (encT tgN) (os.map (EOp.num num))).length : ℤ), 28,
        ((hl + 28 : ℕ) : ℤ), (hl : ℤ)]
      (fun m => HeapAt m a (encNLU (encT tgN) (os.map (EOp.num num))) ∧ HeapAt m hl (prmV n p))
      (ecVal n p os) (wBody n p os) (2 * Z₀ + 11) := by
  set X := 2 ^ Z₀ with hXd
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hXX : X ≤ X * X := Nat.le_mul_self X
  have ent : ∀ {i y : ℕ}, i < 28 → (prmV n p).getD i 0 = (y : ℤ) → y < X := fun {i y} hi hy => by
    have := hX _ (getD_mem' (d := 0) (by rw [length_prmV]; exact hi))
    rwa [hy, Int.natAbs_natCast] at this
  obtain ⟨g0, g2, g4, g6, g7, g11, g12, g15, g16, g19⟩ := prmV_get n p
  have hJ := ent (by norm_num) g0
  have hK := ent (by norm_num) g2
  have hq := ent (by norm_num) g4
  have hr := ent (by norm_num) g6
  have hKE := ent (by norm_num) g7
  have hcE := ent (by norm_num) g11
  have hc0 := ent (by norm_num) g12
  have hcP := ent (by norm_num) g15
  have hcQ := ent (by norm_num) g16
  have hjW := ent (by norm_num) g19
  have hJcE : Prm.J n * Enum.card (EWXE n p) ≤ X * X := Nat.mul_le_mul hJ.le hcE.le
  have hSE : SE n p = 2 * Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) +
      Prm.qQ n p + rCh n p + 3 := rfl
  have hKEd : KE n p = Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) := rfl
  have hAE : AE n p = OW.jW n + 3 + (4 * Prm.K₁ n p + Prm.qQ n p) := rfl
  have hcW := cWE_eq n p
  have hG := card_EWXE n p
  have hrespd : respE n p = cWE n p + KE n p + AE n p := rfl
  have hpow : X * X * 2048 = 2 ^ (2 * Z₀ + 11) := by rw [hXd, ← pow_add, ← two_mul, pow_add]; norm_num
  have hb : ∀ y, y ≤ 64 * (X * X) → y < 2 ^ (2 * Z₀ + 11) := fun y hy => by rw [← hpow]; omega
  have hjWZ : OW.jW n ≤ Z₀ := Nat.size_le.2 hJ
  have hQ : ∀ m, HeapAt m hl (prmV n p) → ∀ i < 28, hl + i < m.heap.length := fun m h i hi =>
    heapAt_lt h (by rw [length_prmV]; exact hi)
  have hR : ∀ m, HeapAt m hl (prmV n p) → ∀ i < 28, m.heap.getD (hl + i) 0 = (prmV n p).getD i 0 :=
    fun m h i hi => heapAt_read h (by rw [length_prmV]; exact hi)
  unfold ecBody rdP wBody
  refine pt_mono (W := 1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (ecW n p os)))))))))))))))))))))))))))))))))))))))))))) ?_ (le_of_eq (by ring)) le_rfl
  refine pt_bindP' .add (v 6) (c ((0 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 0) (app_add' hl 0)
    (fun m hm => hQ m hm.2 0 (by norm_num)) ?_
  flat
  refine pt_hget (v 7) (by wsx) (x := ((Prm.J n : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 0 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 0 (by norm_num), g0]
  · show (((hl + 0 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 0 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((2 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 2) (app_add' hl 2)
    (fun m hm => hQ m hm.2 2 (by norm_num)) ?_
  flat
  refine pt_hget (v 9) (by wsx) (x := ((Prm.K₁ n p : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 2 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 2 (by norm_num), g2]
  · show (((hl + 2 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 2 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((4 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 4) (app_add' hl 4)
    (fun m hm => hQ m hm.2 4 (by norm_num)) ?_
  flat
  refine pt_hget (v 11) (by wsx) (x := ((Prm.qQ n p : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 4 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 4 (by norm_num), g4]
  · show (((hl + 4 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 4 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((6 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 6) (app_add' hl 6)
    (fun m hm => hQ m hm.2 6 (by norm_num)) ?_
  flat
  refine pt_hget (v 13) (by wsx) (x := ((rCh n p : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 6 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 6 (by norm_num), g6]
  · show (((hl + 6 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 6 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((7 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 7) (app_add' hl 7)
    (fun m hm => hQ m hm.2 7 (by norm_num)) ?_
  flat
  refine pt_hget (v 15) (by wsx) (x := ((KE n p : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 7 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 7 (by norm_num), g7]
  · show (((hl + 7 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 7 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((11 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 11) (app_add' hl 11)
    (fun m hm => hQ m hm.2 11 (by norm_num)) ?_
  flat
  refine pt_hget (v 17) (by wsx) (x := ((Enum.card (EWXE n p) : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 11 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 11 (by norm_num), g11]
  · show (((hl + 11 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 11 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((12 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 12) (app_add' hl 12)
    (fun m hm => hQ m hm.2 12 (by norm_num)) ?_
  flat
  refine pt_hget (v 19) (by wsx) (x := ((Enum.card (WRE n p 0) : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 12 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 12 (by norm_num), g12]
  · show (((hl + 12 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 12 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((15 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 15) (app_add' hl 15)
    (fun m hm => hQ m hm.2 15 (by norm_num)) ?_
  flat
  refine pt_hget (v 21) (by wsx) (x := ((Enum.card (WPE n p) : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 15 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 15 (by norm_num), g15]
  · show (((hl + 15 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 15 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((16 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 16) (app_add' hl 16)
    (fun m hm => hQ m hm.2 16 (by norm_num)) ?_
  flat
  refine pt_hget (v 23) (by wsx) (x := ((Enum.card (QA (rCh n p) (Prm.L n p)) : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 16 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 16 (by norm_num), g16]
  · show (((hl + 16 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 16 (by norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((19 : ℕ) : ℤ)) (by wsx) (by wsx) (x := hl + 19) (app_add' hl 19)
    (fun m hm => hQ m hm.2 19 (by norm_num)) ?_
  flat
  refine pt_hget (v 25) (by wsx) (x := ((OW.jW n : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((hl + 19 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, hR m hm.2 19 (by norm_num), g19]
  · show (((hl + 19 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact hQ m hm.2 19 (by norm_num)
  flat
  refine pt_bindN .sub (v 16) (v 10) (by wsx) (by wsx) (x := CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    ((app_sub' (by omega : Prm.K₁ n p ≤ KE n p)).trans (castEq (by omega))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 10) (c 2) (by wsx) (by wsx) (x := Prm.K₁ n p * 2)
    (app_mul' _ 2) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 28) (v 27) (by wsx) (by wsx) (x := Prm.K₁ n p * 2 + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 29) (v 12) (by wsx) (by wsx) (x := Prm.K₁ n p * 2 + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) + Prm.qQ n p)
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 30) (v 14) (by wsx) (by wsx) (x := Prm.K₁ n p * 2 + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) + Prm.qQ n p + rCh n p)
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 31) (c 3) (by wsx) (by wsx) (x := SE n p)
    ((app_add' _ 3).trans (castEq (by rw [hSE]; ring))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 10) (c 3) (by wsx) (by wsx) (x := Prm.K₁ n p * 3)
    (app_mul' _ 3) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 33) (c 2) (by wsx) (by wsx) (x := Prm.K₁ n p * 3 + 2)
    (app_add' _ 2) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 32) (c 2) (by wsx) (by wsx) (x := SE n p * 2)
    (app_mul' _ 2) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 34) (v 35) (by wsx) (by wsx) (x := Prm.K₁ n p * 3 + 2 + SE n p * 2)
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .sub (v 18) (v 36) (by wsx) (by wsx) (x := Enum.card (GridQ.GW (Prm.L n p) (fieldDeg n)))
    ((app_sub' (by omega : Prm.K₁ n p * 3 + 2 + SE n p * 2 ≤ Enum.card (EWXE n p))).trans (castEq (by omega))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 10) (c 4) (by wsx) (by wsx) (x := Prm.K₁ n p * 4)
    (app_mul' _ 4) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 26) (c 3) (by wsx) (by wsx) (x := OW.jW n + 3)
    (app_add' _ 3) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 39) (v 38) (by wsx) (by wsx) (x := OW.jW n + 3 + Prm.K₁ n p * 4)
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 40) (v 12) (by wsx) (by wsx) (x := AE n p)
    ((app_add' _ _).trans (castEq (by rw [hAE]; ring))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 8) (c 1) (by wsx) (by wsx) (x := Prm.J n + 1)
    (app_add' _ 1) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 42) (c 8) (by wsx) (by wsx) (x := 8 * (Prm.J n + 1))
    ((app_mul' _ 8).trans (castEq (by ring))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 8) (v 18) (by wsx) (by wsx) (x := Prm.J n * Enum.card (EWXE n p))
    (app_mul' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 20) (v 44) (by wsx) (by wsx) (x := Enum.card (WRE n p 0) + Prm.J n * Enum.card (EWXE n p))
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 45) (v 22) (by wsx) (by wsx) (x := Enum.card (WRE n p 0) + Prm.J n * Enum.card (EWXE n p) + Enum.card (WPE n p))
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 46) (v 24) (by wsx) (by wsx) (x := cWE n p)
    ((app_add' _ _).trans (castEq hcW.symm)) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 47) (v 16) (by wsx) (by wsx) (x := cWE n p + KE n p)
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 48) (v 41) (by wsx) (by wsx) (x := respE n p)
    ((app_add' _ _).trans (castEq hrespd.symm)) (hb _ (by omega)) ?_
  flat
  have hS : StableM fun m => HeapAt m a (encNLU (encT tgN) (os.map (EOp.num num))) ∧ HeapAt m hl (prmV n p) :=
    stableM_and heapAt_stable heapAt_stable
  have hEC := ecB_pt (T := TgE n) (tg := tgN) (nos := os.map (EOp.num num)) hS
    (J := Prm.J n) (jW := OW.jW n) (cE := Enum.card (EWXE n p)) (K := Prm.K₁ n p) (q := Prm.qQ n p) (KW := CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (G := Enum.card (GridQ.GW (Prm.L n p) (fieldDeg n))) (S := SE n p)
    (A := AE n p) (nT := 8 * (Prm.J n + 1)) (a := a) (KE := KE n p) (cW := cWE n p) (resp := respE n p)
    (Bb := 2 * Z₀ + 10) rfl (by omega) (by omega)
    (lt_of_lt_of_le hKE (Nat.pow_le_pow_right two_pos (by omega)))
    (by rw [show 2 ^ (2 * Z₀ + 10) = X * X * 1024 by rw [hXd, ← pow_add, ← two_mul, pow_add]; norm_num]; omega)
    hrespd (fun t => tgN_lt t) (fun m hm => hm.1) (look_len n p os)
  rw [rowZ_eq n p, ← ecVal_eq] at hEC
  refine pt_mono (pt_call (by rfl) (by rfl) (allWS_spec (by decide)) (by rfl) (by rfl) hEC) (le_of_eq ?_)
    (by omega)
  unfold ecW
  rfl

end GenA2

end RS

end Refined

end LinearQuerySynthesis

