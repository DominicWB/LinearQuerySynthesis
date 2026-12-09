import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Vals

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `cWT_le`: `card (WRE n p 0) + card TPoolX ≤ 2^20 (n + p + 1)` (every attenuation wire number is below).
* The tables of the twins this unit calls, as runs `List.range'`: TwinRC's `tblC`, `tblG` of the round
  (`tC_eq`, `tG_eq`), the output and work wires of the Bennett circuit (`tO_eq`, `tW_eq`).
* `atC_val`: the numbered attenuation is `swap ++ Bennett ++ round ++ Bennett ++ swap`.
-/

namespace LinearQuerySynthesis.Refined.RS.GenA2

namespace TW15

open IBC IBC.LP Elem Elem.GenQ NumL Explicit PrepGW NatW Bin PrepG CoefG TwinRC TwinLX LX

noncomputable section

variable (n p : ℕ)

/-! ### Bounds -/

theorem prm_le : Prm.K₁ n p ≤ 200 * (n + p + 1) ∧ Prm.D n p ≤ 300 * (n + p + 1) ∧
    Prm.qQ n p ≤ 800 * (n + p + 1) ∧ Prm.Kh n p ≤ 800 * (n + p + 1) ∧
    2 ^ Prm.Kh n p ≤ 1600 * (n + p + 1) ∧ rCh n p ≤ 130 * (n + p + 1) := by
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  have hcJ : Prm.cJ n ≤ Prm.J n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := Prm.J n + 1)).le
  have hL : Prm.L n p ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
  have hK : Prm.K₁ n p ≤ n + Prm.L n p + 2 := by
    unfold Prm.K₁
    apply Nat.clog_le_of_le_pow
    have ha : Prm.L n p + 1 ≤ 2 ^ Prm.L n p := Nat.lt_two_pow_self
    have hb : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : 2 ^ (n + Prm.L n p + 2) = 4 * (2 ^ Prm.L n p * 2 ^ n) := by
      rw [pow_add, pow_add]; ring
    rw [e]
    have h1 : (Prm.L n p + 1) * 2 ^ n ≤ 2 ^ Prm.L n p * 2 ^ n := Nat.mul_le_mul_right _ ha
    have h2 : 2 ^ Prm.L n p ≤ 2 ^ Prm.L n p * 2 ^ n := Nat.le_mul_of_pos_right _ hb
    have e2 : 2 * (Prm.L n p + 1) * 2 ^ n = 2 * ((Prm.L n p + 1) * 2 ^ n) := by ring
    rw [e2]
    omega
  have hD : Prm.D n p = 85 + (p + 9 + Prm.cJ n) := rfl
  have hq : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  have hKh : Prm.Kh n p = Nat.size (Prm.qQ n p) := TNA.clog_two_succ _
  have h2 : 2 ^ Prm.Kh n p ≤ 2 * Prm.qQ n p := by
    rw [hKh]; exact TNA.two_pow_size_le (by omega)
  have hs : Prm.Kh n p ≤ Prm.qQ n p := by
    rw [hKh]; exact Nat.size_le.2 Nat.lt_two_pow_self
  have hr := rCh_le n p
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem cWn_eq : cWn n p = TNC.twrxN n p := by
  unfold cWn; rw [TNC.card_WRE]; ring

/-- **Every attenuation wire number is below `2^20 (n + p + 1)`.** -/
theorem cWT_le : cWn n p + cTn n p ≤ 1048576 * (n + p + 1) := by
  obtain ⟨hK, hD, hq, hh, h2, hr⟩ := prm_le n p
  rw [cWn_eq, cTn, TNC.card_TPoolX]
  simp only [TNC.twrxN, TNC.twrxF, TNC.swxF, TNC.kwF, TNC.tpoolF, TNC.prepF, TNC.mixF, TNC.bsF, TNC.ptF,
    TNC.nwtF, TNC.atF, TNC.gvF]
  have hmin : min 8 (Prm.K₁ n p) ≤ 8 := min_le_left _ _
  have hmul : (55 + 42 * min 8 (Prm.K₁ n p)) * (Prm.K₁ n p + 0 + Prm.K₁ n p + 4) ≤
      391 * (Prm.K₁ n p + 0 + Prm.K₁ n p + 4) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The two subtracted cards are inside the terminal pool. -/
theorem cTn_ge : 16 * rCh n p + 36 + (179 * Prm.K₁ n p + 191 * rCh n p + 742) ≤ cTn n p := by
  rw [cTn_eq, card_AtP, card_GvP]; omega

theorem base_add : baseN n p + (16 * rCh n p + 36) + (179 * Prm.K₁ n p + 191 * rCh n p + 742) =
    cWn n p + cTn n p := by
  have := cTn_ge n p; unfold baseN; omega

theorem flag_lt : 2 * Prm.K₁ n p + 1 < cWn n p := by
  rw [cWn_eq]; simp only [TNC.twrxN, TNC.twrxF]; omega

/-! ### Tables as runs -/

theorem ofFn_range' {k : ℕ} (f : Fin k → ℕ) (c : ℕ) (hf : ∀ j : Fin k, f j = c + j) :
    List.ofFn f = List.range' c k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_range', hf, Nat.one_mul]

/-- The round's record wires (TwinRC `tblC`): the coefficient outputs, then the target. -/
theorem tC_eq : tblC (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p)) (at_hout (rCh n p))
      (at_ht (rCh n p)) (at_hot (rCh n p))) (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))) =
    encL (List.range' (baseN n p + (10 * rCh n p + 14)) (2 * rCh n p + 4) ++
      [baseN n p + (10 * rCh n p + 13)]) := by
  unfold tblC
  refine congrArg encL ?_
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    have hi : i < 2 * rCh n p + 5 := by simp at h1; omega
    show νA n p (gcwF (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p)) (at_hout (rCh n p))
      (at_ht (rCh n p)) ⟨i, hi⟩).1 = _
    by_cases h : i < 2 * rCh n p + 4
    · rw [List.getElem_append_left (by simpa using h)]
      simp only [gcwF, h, ↓reduceDIte]
      rw [νA_out]
      simp only [List.getElem_range', Nat.one_mul]
      omega
    · have e : i = 2 * rCh n p + 4 := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp only [gcwF, h, ↓reduceDIte]
      rw [νA_tgt]
      simp

/-- The round's workspace (TwinRC `tblG`). -/
theorem tG_eq : tblG (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))) =
    encL (List.range' (baseN n p) (10 * rCh n p + 13)) := by
  unfold tblG
  refine congrArg encL ?_
  exact ofFn_range' _ _ fun j => νA_gw n p j

/-- The output wires of the Bennett circuit. -/
theorem tO_eq : List.ofFn (fun j : Fin (2 * rCh n p + 4) => νA n p (atOut (rCh n p) j)) =
    List.range' (baseN n p + (10 * rCh n p + 14)) (2 * rCh n p + 4) :=
  ofFn_range' _ _ fun j => by rw [νA_out]; omega

/-- The work wires of the Bennett circuit. -/
theorem tW_eq : List.ofFn (fun g : Fin (gAt (rCh n p)) => νA n p (atWork (rCh n p) g)) =
    List.range' (baseN n p + (12 * rCh n p + 18)) (4 * rCh n p + 18) := by
  have e : gAt (rCh n p) = 4 * rCh n p + 18 := by simp only [gAt]; ring
  rw [ofFn_range' _ (baseN n p + (12 * rCh n p + 18)) fun g => by rw [νA_work]; omega, e]

/-! ### The value -/

/-- The exchange of the flag and the target, numbered. -/
def swV : List ℤ :=
  [3, ((2 * Prm.K₁ n p + 1 : ℕ) : ℤ), ((baseN n p + (10 * rCh n p + 13) : ℕ) : ℤ),
    3, ((baseN n p + (10 * rCh n p + 13) : ℕ) : ℤ), ((2 * Prm.K₁ n p + 1 : ℕ) : ℤ),
    3, ((2 * Prm.K₁ n p + 1 : ℕ) : ℤ), ((baseN n p + (10 * rCh n p + 13) : ℕ) : ℤ)]

/-- The Bennett circuit of the constant program, numbered. -/
def benV (A B : ℤ) : List ℤ :=
  encC (ECirc.map (νA n p) (RCirc.lower (lwordBenRC (rCh n p + 4) 0 (atIn (rCh n p)) (atOut (rCh n p))
    (atPad (rCh n p)) (atWork (rCh n p)) (atTgt (rCh n p)) (lcstProg A B) (cstO (rCh n p)))))

/-- The round, numbered. -/
def rndV : List ℤ :=
  encC (ECirc.map (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p))))
    (roundW (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p)) (at_hout (rCh n p))
      (at_ht (rCh n p)) (at_hot (rCh n p))) .y))

theorem sw_val : encC (ECirc.map (νA n p) (atSwC (rCh n p))) = swV n p := by
  simp only [atSwC, swapRC, RCirc.lower, List.flatMap_cons, List.flatMap_nil, RG.lower, List.append_nil,
    ECirc.map, List.map_cons, List.map_nil, EG.map, encC, IBC.LP.encG,
    List.cons_append, List.nil_append, νA_flag, νA_tgt, swV]

theorem egmap_comp {A B C : Type*} (f : B → C) (g : A → B) : EG.map f ∘ EG.map g = EG.map (f ∘ g) := by
  funext e; cases e <;> rfl

theorem atC_val (A B : ℤ) :
    encC (ECirc.map (νA n p) (RS.atC (rCh n p) A B)) =
      swV n p ++ benV n p A B ++ rndV n p ++ benV n p A B ++ swV n p := by
  rw [← sw_val]
  simp only [RS.atC, RS.atGC, lwordActC, ECirc.map, List.map_append, encC, List.flatMap_append, benV, rndV,
    List.map_map, egmap_comp, List.append_assoc]

end

end TW15

end LinearQuerySynthesis.Refined.RS.GenA2
