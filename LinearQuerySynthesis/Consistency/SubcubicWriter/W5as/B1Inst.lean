import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Arith

set_option autoImplicit false

/-!
# The sub-twins at one plan (instances with uniform work `tB` and fit `BtB`)

`RawSZ` … `RawEE`: the statements used (the kit `size_twin`, `compLets_twin`,
`compLetsOut_twin`, `affine_twin`, the five leaves), as propositions of a fixed program and constant.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput

/-! ## The statements used -/

def RawSZ (T : LProg) (c : ℕ) : Prop := ∀ (x m : ℕ), x < 2 ^ m →
    IsTwin T 2 (fun xs _ => xs = [(x : ℤ), (m : ℤ)]) (fun _ _ => [(x.size : ℤ)])
      (fun _ => c * (m + 1)) (fun _ => c)

def RawSI (T : LProg) (c : ℕ) : Prop := ∀ (P : RecordColumn.Shape) (d : ℕ) (R : Route P d)
    (ea ez e w zp op wa wz : ℕ) (a : ArrayPins d) (z : ArrayPins P.s) (reg : List ℕ)
    (aA aZ aR aRR aDR aCR : ℕ),
    IsTwin T 18 (fun xs m => xs = [(P.s : ℤ), (P.k : ℤ), (d : ℤ), (ea : ℤ), (ez : ℤ), (e : ℤ), (w : ℤ),
          (zp : ℤ), (op : ℤ), (wa : ℤ), (wz : ℤ), (aA : ℤ), (aZ : ℤ), (aR : ℤ), (reg.length : ℤ),
          (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)] ∧
        HeapAt m aA (encAP a) ∧ HeapAt m aZ (encAP z) ∧ HeapAt m aR (encL reg) ∧
        HeapAt m aRR (encRoute R.rr) ∧ HeapAt m aDR (encRoute R.dr) ∧ HeapAt m aCR (encRoute R.cr) ∧
        (∀ i j k, (a i j k).length = wa) ∧ (∀ i j k, (z i j k).length = wz))
      (fun _ _ => encL (srcTab (P.n + 1)
        (R.pins (WiredScreen.resize reg w) (aligned ea e w zp a) (aligned ez e w zp z)) zp op))
      (fun _ => c * (P.s + P.k + 1) ^ 2 * (w + 1))
      (fun _ => ((P.s + P.k + 1) ^ 2 + ea + ez + e + w).size + c)

def RawES (T : LProg) (c : ℕ) : Prop := ∀ (P : RecordColumn.Shape) (w e : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(P.s : ℤ), (P.k : ℤ), (w : ℤ), (e : ℤ)])
      (fun _ _ => TwinLX.encLEs ((Seed.prog P w e).map Refined.LX.LE.e))
      (fun _ => c * ((P.s + P.k + 1) ^ 2 + e))
      (fun _ => ((P.s + P.k + 1) ^ 2 + w + 2 ^ e).size + c)

def RawEC (T : LProg) (c : ℕ) : Prop := ∀ (P : RecordColumn.Shape) (L : ℕ),
    IsTwin T 5 (fun xs _ => xs = [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (L : ℤ)])
      (fun _ _ => TwinLX.encLEs ((P.code L).map Refined.LX.LE.e))
      (fun _ => c * (L + 1) * (P.s + P.k + 1) ^ 2)
      (fun _ => ((L + 1) * (P.s + P.k + 1) ^ 2 + P.E).size + c)

def RawEE (T : LProg) (c : ℕ) : Prop := ∀ (L k Q b : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(L : ℤ), (k : ℤ), (Q : ℤ), (b : ℤ)])
      (fun _ _ => TwinLX.encLEs ((RecordColumnPrefix.es (RecordColumnMass.degree L k)
        (RecordColumnMass.dim L k) Q b).map Refined.LX.LE.e))
      (fun _ => c * (L + 1) * (k + 1))
      (fun _ => ((L + 1) * (k + 1) + Q + b).size + c)

def RawME (T : LProg) (c : ℕ) : Prop := ∀ (L k w w' z o : ℕ) (r : ℕ → Fin k → ℕ → List ℕ)
    (aR : ℕ), (∀ j < L, ∀ c q, q < 2 → (r j c q).length = w) →
    IsTwin T 7 (fun xs m => xs = [(L : ℤ), (k : ℤ), (w : ℤ), (w' : ℤ), (z : ℤ), (o : ℤ), (aR : ℤ)] ∧
        HeapAt m aR (encRt L k r))
      (fun _ _ => encL (srcTab (2 * RecordColumnMass.dim L k)
        (fun u => WiredScreen.resize (RecordColumnMass.ports L k w z r u) w') z o))
      (fun _ => c * (L + 1) * (k + 1) * (w + w' + 1))
      (fun _ => ((L + 1) * (k + 1) * (w + 1) + w').size + c)

def RawCL (T : LProg) (C : ℕ) : Prop := ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp)
    (aE aR : ℕ),
    IsTwin T 8 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (srcTab n R z0 z1)) ∧
        LetsOK es n ∧ 1 ≤ W ∧ ∀ i < n, (R i).length = W)
      (fun _ _ => encGtL (SLC.comp W z0 z1 k R n (letsProg n es)).1)
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
      (fun _ => (k + C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2).size +
        C)

def RawCO (T : LProg) (C : ℕ) : Prop := ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ)
    (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
    IsTwin T 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (srcTab n R z0 z1)) ∧
        HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
        ∀ u ∈ us, u < n + es.length)
      (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
      (fun _ => (k + C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
        (W + 1) ^ 3).size + C)

def RawAF (T : LProg) (C : ℕ) : Prop := ∀ (a s m : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => C * (m + 1)) (fun _ => (a + s * m).size + C)

/-! ## Instances -/

section Inst

variable {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz : ℕ) {N : ℕ}

theorem heap2 (a b : List ℤ) : HeapAt ⟨[], a ++ b⟩ 0 a ∧ HeapAt ⟨[], a ++ b⟩ a.length b :=
  ⟨TW5.heapAt_take (heapAt_append_self [] [] (a ++ b)), heapAt_append_self [] a b⟩

theorem K2S : KK P ^ 2 ≤ KK P ^ 2 * SS G wa wz := Nat.le_mul_of_pos_right _ (bnds G wa wz).S1

/-- `to_tB` with any power of `N` up to 2. -/
theorem to_tB' {X q e a b : ℕ} (hN1 : 1 ≤ N) (h : X ≤ q * (N ^ e * (KK P ^ a * SS G wa wz ^ b)))
    (hq : q ≤ 10 ^ 10) (he : e ≤ 2) (ha : a ≤ 2) (hb : b ≤ 7) : X ≤ tB G wa wz N := by
  refine to_tB G wa wz (q := q) (a := a) (b := b) (h.trans ?_) hq ha hb
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN1 he))

theorem cfit {c : ℕ} (hN : c ≤ N) : c ≤ cB N * SS G wa wz := by
  have := NcS G wa wz hN; omega

/-- Monomial facts (all below the work unit `MM`). -/
structure MF : Prop where
  S_S2 : SS G wa wz ≤ SS G wa wz ^ 2
  K_K2 : KK P ≤ KK P ^ 2
  K2_M : KK P ^ 2 ≤ MM G wa wz
  S2_M : SS G wa wz ^ 2 ≤ MM G wa wz
  K2S_M : KK P ^ 2 * SS G wa wz ≤ MM G wa wz
  KS_M : KK P * SS G wa wz ≤ MM G wa wz
  K2S2_M : KK P ^ 2 * SS G wa wz ^ 2 ≤ MM G wa wz
  S_K2S : SS G wa wz ≤ KK P ^ 2 * SS G wa wz
  K2_K2S : KK P ^ 2 ≤ KK P ^ 2 * SS G wa wz
  KS_K2S : KK P * SS G wa wz ≤ KK P ^ 2 * SS G wa wz
  M1 : 1 ≤ MM G wa wz

theorem mf : MF G wa wz := by
  have B := bnds G wa wz
  have hS2 : SS G wa wz ≤ SS G wa wz ^ 2 := Nat.le_self_pow (by norm_num) _
  have hK2 : KK P ≤ KK P ^ 2 := Nat.le_self_pow (by norm_num) _
  have hS0 : 0 < SS G wa wz := B.S1
  have hK0 : 0 < KK P := B.K1
  have m1 := km_le G wa wz (a := 2) (b := 0) (by norm_num) (by norm_num)
  have m2 := km_le G wa wz (a := 0) (b := 2) (by norm_num) (by norm_num)
  have m3 := km_le G wa wz (a := 2) (b := 1) (by norm_num) (by norm_num)
  have m4 := km_le G wa wz (a := 1) (b := 1) (by norm_num) (by norm_num)
  have m5 := km_le G wa wz (a := 2) (b := 2) (by norm_num) (by norm_num)
  have m6 := km_le G wa wz (a := 0) (b := 0) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, one_mul, mul_one] at m1 m2 m3 m4 m5 m6
  exact ⟨hS2, hK2, m1, m2, m3, m4, m5, Nat.le_mul_of_pos_left _ (by positivity),
    Nat.le_mul_of_pos_right _ hS0, Nat.mul_le_mul_right _ hK2, m6⟩

theorem inst_sz {T : LProg} {c : ℕ} (h : RawSZ T c) (hN : c ≤ N) (hN1 : 1 ≤ N) :
    IsTwin T 2 (fun xs (_ : Mem) => xs = [(G.D : ℤ), (G.D : ℤ)] ∧ True)
      (fun _ _ => [(G.D.size : ℤ)]) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) ∧
    IsTwin T 2 (fun xs (_ : Mem) => xs = [(G.L : ℤ), (G.L : ℤ)] ∧ True)
      (fun _ _ => [(G.L.size : ℤ)]) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have hf : c ≤ BtB G wa wz N := by
    have := fitB G wa wz (X := 0) (Nat.zero_le _) (cfit G wa wz hN); simpa using this
  have hD := B.D1
  have hL : G.L + 1 ≤ SS G wa wz * KK P := by have := B.LS; nlinarith [B.K1]
  refine ⟨(h G.D G.D Nat.lt_two_pow_self).mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl)
      (fun _ => to_tB' G wa wz (q := 1) (e := 1) (a := 1) (b := 1) hN1 ?_ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (fun _ => hf),
    (h G.L G.L Nat.lt_two_pow_self).mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl)
      (fun _ => to_tB' G wa wz (q := 1) (e := 1) (a := 1) (b := 1) hN1 ?_ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (fun _ => hf)⟩
  · calc c * (G.D + 1) ≤ N * (SS G wa wz * KK P) := by gcongr
      _ = 1 * (N ^ 1 * (KK P ^ 1 * SS G wa wz ^ 1)) := by ring
  · calc c * (G.L + 1) ≤ N * (SS G wa wz * KK P) := by gcongr
      _ = 1 * (N ^ 1 * (KK P ^ 1 * SS G wa wz ^ 1)) := by ring

theorem inst_si {T : LProg} {c : ℕ} (h : RawSI T c) (hN : c ≤ N) (hN1 : 1 ≤ N)
    (aA aZ aR aT aL aRR aDR aCR : ℕ) :
    IsTwin T 18 (fun xs m => xs = [(P.s : ℤ), (P.k : ℤ), (d : ℤ), (G.ea : ℤ), (G.ez : ℤ), (G.e : ℤ),
          (G.w : ℤ), (G.zp : ℤ), (G.op : ℤ), (wa : ℤ), (wz : ℤ), (aA : ℤ), (aZ : ℤ), (aR : ℤ),
          (G.reg.length : ℤ), (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)] ∧ PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => inTab G) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have hw := B.w1
  have hK : P.s + P.k + 1 = KK P := rfl
  refine (h P d G.R G.ea G.ez G.e G.w G.zp G.op wa wz G.a G.z G.reg aA aZ aR aRR aDR aCR).mono
    (fun _ _ _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2⟩) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_)
  · refine to_tB' G wa wz (q := 300) (e := 1) (a := 2) (b := 2) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [hK]
    calc c * KK P ^ 2 * (G.w + 1) ≤ N * KK P ^ 2 * (300 * SS G wa wz ^ 2) := by gcongr
      _ = 300 * (N ^ 1 * (KK P ^ 2 * SS G wa wz ^ 2)) := by ring
  · refine fitB G wa wz ?_ (cfit G wa wz hN)
    have F := mf G wa wz
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := F
    have h1 : (P.s + P.k + 1) ^ 2 + G.ea + G.ez + G.e + G.w ≤ 500 * MM G wa wz := by
      rw [hK]; have := B.eaS; have := B.ezS; have := B.eS; omega
    have := tB_le_pw G wa wz N
    omega

theorem w_pos : 1 ≤ G.w := by rw [w_eq G]; omega

theorem w'_pos : 1 ≤ G.w' := by rw [w'_eq G]; omega

/-! ### The encoded programs -/

theorem inst_es {T : LProg} {c : ℕ} (h : RawES T c) (hN : c ≤ N) (hN1 : 1 ≤ N) :
    IsTwin T 4 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (G.w : ℤ), (G.e : ℤ)] ∧ True)
      (fun _ _ => encS G) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) ∧
    (encS G).length ≤ 2 * (N * (KK P ^ 2 * SS G wa wz)) := by
  have B := bnds G wa wz
  have F := mf G wa wz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := F
  have hK : P.s + P.k + 1 = KK P := rfl
  have hW : c * ((P.s + P.k + 1) ^ 2 + G.e) ≤ 2 * (N * (KK P ^ 2 * SS G wa wz)) := by
    rw [hK]
    have : (KK P) ^ 2 + G.e ≤ 2 * (KK P ^ 2 * SS G wa wz) := by have := B.eS; omega
    calc c * (KK P ^ 2 + G.e) ≤ N * (2 * (KK P ^ 2 * SS G wa wz)) := by gcongr
      _ = 2 * (N * (KK P ^ 2 * SS G wa wz)) := by ring
  refine ⟨(h P G.w G.e).mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_), ?_⟩
  · refine to_tB' G wa wz (q := 2) (e := 1) (a := 2) (b := 1) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simpa using hW
  · have hs := size_add_le ((P.s + P.k + 1) ^ 2 + G.w) (2 ^ G.e)
    rw [Nat.size_pow] at hs
    have := fitB G wa wz (N := N) (X := (P.s + P.k + 1) ^ 2 + G.w) ?_ (NcS G wa wz hN)
    · have := B.eS; omega
    · rw [hK]; have := B.w1; have := tB_le_pw G wa wz N; omega
  · exact (outLen (h P G.w G.e) (m := ⟨[], []⟩) rfl rfl).trans hW

theorem inst_ec {T : LProg} {c : ℕ} (h : RawEC T c) (hN : c ≤ N) (hN1 : 1 ≤ N) :
    IsTwin T 5 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (G.L : ℤ)] ∧ True)
      (fun _ _ => encC G) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) ∧
    (encC G).length ≤ N * (KK P ^ 2 * SS G wa wz) := by
  have B := bnds G wa wz
  have F := mf G wa wz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := F
  have hK : P.s + P.k + 1 = KK P := rfl
  have hL : G.L + 1 ≤ SS G wa wz := B.LS
  have hW : c * (G.L + 1) * (P.s + P.k + 1) ^ 2 ≤ N * (KK P ^ 2 * SS G wa wz) := by
    rw [hK]
    calc c * (G.L + 1) * KK P ^ 2 ≤ N * SS G wa wz * KK P ^ 2 := by gcongr
      _ = N * (KK P ^ 2 * SS G wa wz) := by ring
  refine ⟨(h P G.L).mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_), ?_⟩
  · exact to_tB' G wa wz (q := 1) (e := 1) (a := 2) (b := 1) hN1 (by simpa using hW) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · refine fitB G wa wz ?_ (cfit G wa wz hN)
    have : (G.L + 1) * (P.s + P.k + 1) ^ 2 ≤ KK P ^ 2 * SS G wa wz := by
      rw [hK, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hL
    have := B.ES; have := tB_le_pw G wa wz N; omega
  · exact (outLen (h P G.L) (m := ⟨[], []⟩) rfl rfl).trans hW

theorem inst_ee {T : LProg} {c : ℕ} (h : RawEE T c) (hN : c ≤ N) (hN1 : 1 ≤ N) :
    IsTwin T 4 (fun xs (_ : Mem) => xs = [(G.L : ℤ), (P.k : ℤ), (G.Q : ℤ), (P.b : ℤ)] ∧ True)
      (fun _ _ => encE G) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) ∧
    (encE G).length ≤ N * (KK P * SS G wa wz) := by
  have B := bnds G wa wz
  have F := mf G wa wz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := F
  have hL : G.L + 1 ≤ SS G wa wz := B.LS
  have hk : P.k + 1 ≤ KK P := B.kK
  have hW : c * (G.L + 1) * (P.k + 1) ≤ N * (KK P * SS G wa wz) := by
    calc c * (G.L + 1) * (P.k + 1) ≤ N * SS G wa wz * KK P := by gcongr
      _ = N * (KK P * SS G wa wz) := by ring
  refine ⟨(h G.L P.k G.Q P.b).mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_), ?_⟩
  · refine to_tB' G wa wz (q := 1) (e := 1) (a := 1) (b := 1) hN1 ?_ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    simpa using hW
  · have hs := size_add_le ((G.L + 1) * (P.k + 1) + P.b) G.Q
    rw [show (G.L + 1) * (P.k + 1) + G.Q + P.b = (G.L + 1) * (P.k + 1) + P.b + G.Q by ring]
    have := fitB G wa wz (N := N) (X := (G.L + 1) * (P.k + 1) + P.b) ?_ (NcS G wa wz hN)
    · have := B.QS; omega
    · have : (G.L + 1) * (P.k + 1) ≤ KK P * SS G wa wz := by rw [Nat.mul_comm (KK P)]; exact Nat.mul_le_mul hL hk
      have := B.bS; have := tB_le_pw G wa wz N; omega
  · exact (outLen (h G.L P.k G.Q P.b) (m := ⟨[], []⟩) rfl rfl).trans hW

/-! ### Tables -/

theorem inst_af {T : LProg} {c : ℕ} (h : RawAF T c) (hN : c ≤ N) (hN1 : 1 ≤ N) :
    IsTwin T 3 (fun xs (_ : Mem) => xs = [((P.n + 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ), (P.n : ℤ)] ∧ True)
      (fun _ _ => encL (us1 P)) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) ∧
    IsTwin T 3 (fun xs (_ : Mem) => xs = [((2 * G.D + G.D + 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ),
          ((G.D + 1 : ℕ) : ℤ)] ∧ True) (fun _ _ => encL (usF G)) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have F := mf G wa wz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := F
  have hn := B.n1
  have hD := B.D1
  have hp := tB_le_pw G wa wz N
  refine ⟨(h (P.n + 1) 1 P.n).mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_),
    (h (2 * G.D + G.D + 1) 1 (G.D + 1)).mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => ?_)
      (fun _ => ?_)⟩
  · refine to_tB' G wa wz (q := 2) (e := 1) (a := 2) (b := 0) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    calc c * (P.n + 1) ≤ N * (2 * KK P ^ 2) := by gcongr
      _ = 2 * (N ^ 1 * (KK P ^ 2 * SS G wa wz ^ 0)) := by ring
  · exact fitB G wa wz (by omega) (cfit G wa wz hN)
  · refine to_tB' G wa wz (q := 2) (e := 1) (a := 1) (b := 1) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have : G.D + 1 + 1 ≤ 2 * (SS G wa wz * KK P) := by have := B.S1; have := B.K1; nlinarith
    calc c * (G.D + 1 + 1) ≤ N * (2 * (SS G wa wz * KK P)) := by gcongr
      _ = 2 * (N ^ 1 * (KK P ^ 1 * SS G wa wz ^ 1)) := by ring
  · refine fitB G wa wz ?_ (cfit G wa wz hN)
    have : SS G wa wz * KK P ≤ MM G wa wz := by rw [Nat.mul_comm]; exact (mf G wa wz).KS_M
    omega

theorem inst_ur (hN1 : 1 ≤ N) :
    IsTwin usRP 4 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (G.L : ℤ), (P.n : ℤ)] ∧ True)
      (fun _ _ => encL (usR P G.L)) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have F := mf G wa wz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := F
  have hp := tB_le_pw G wa wz N
  have hL : G.L + 1 ≤ SS G wa wz := B.LS
  have hk : P.k + 1 ≤ KK P := B.kK
  have h1 : G.L * (8 + (P.k + P.k) * 6) ≤ SS G wa wz * (8 * KK P + 12 * KK P) := by
    apply Nat.mul_le_mul (by omega); omega
  have h2 : (G.L + 1) * (P.s + P.k + 1) * 4 ≤ 4 * (KK P * SS G wa wz) := by
    rw [show P.s + P.k + 1 = KK P from rfl]
    calc (G.L + 1) * KK P * 4 ≤ SS G wa wz * KK P * 4 := by gcongr
      _ = 4 * (KK P * SS G wa wz) := by ring
  refine (usR_twin P G.L).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_)
  · refine to_tB' G wa wz (q := 28) (e := 1) (a := 1) (b := 1) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have : 1 ≤ N * (KK P * SS G wa wz) := Nat.mul_le_mul hN1 (Nat.mul_le_mul B.K1 B.S1)
    have : KK P * SS G wa wz ≤ N * (KK P * SS G wa wz) := Nat.le_mul_of_pos_left _ hN1
    have : SS G wa wz * (8 * KK P + 12 * KK P) = 20 * (KK P * SS G wa wz) := by ring
    simp only [pow_one]; omega
  · have := fitB G wa wz (N := N) (X := P.n + (G.L + 1) * (P.s + P.k + 1) * 4) ?_ (C := 0) (Nat.zero_le _)
    · simpa using this
    · have := B.n1; have := (mf G wa wz).KS_M; omega

end Inst

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
