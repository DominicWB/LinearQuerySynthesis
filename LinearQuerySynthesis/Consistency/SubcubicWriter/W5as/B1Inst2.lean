import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Inst

set_option autoImplicit false

/-!
# Compiled-program instances of the three plan let-programs (`inst_c1`, `inst_c2`, `inst_c3`)
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput

section Inst2

variable {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz : ℕ) {N : ℕ}

theorem MM_le_tB : 10 ^ 10 * MM G wa wz ≤ tB G wa wz N ∨ N = 0 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact Or.inr h
  · left; unfold tB AA
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ h
    calc 10 ^ 10 * MM G wa wz = 10 ^ 10 * 1 * MM G wa wz := by ring
      _ ≤ 10 ^ 10 * N ^ 2 * MM G wa wz := by gcongr

theorem M_tB (hN1 : 1 ≤ N) : 10 ^ 10 * MM G wa wz ≤ tB G wa wz N := by
  rcases MM_le_tB G wa wz (N := N) with h | h
  · exact h
  · omega

theorem pw_eq2 : planWork G wa wz (cB N) 7 = 300 * tB G wa wz N + 500 * MM G wa wz := by
  rw [pw_eq]; unfold cB tB; ring

theorem one_le_NKS (hN1 : 1 ≤ N) : 1 ≤ N * (KK P ^ 2 * SS G wa wz) :=
  Nat.mul_le_mul hN1 (Nat.mul_le_mul (Nat.one_le_pow _ _ (bnds G wa wz).K1) (bnds G wa wz).S1)

theorem KS_NKS (hN1 : 1 ≤ N) : KK P ^ 2 * SS G wa wz ≤ N * (KK P ^ 2 * SS G wa wz) :=
  Nat.le_mul_of_pos_left _ hN1

/-! ### The seed program -/

theorem inst_c1 {T : LProg} {C : ℕ} (h : RawCL T C) (hN : C ≤ N) (hN1 : 1 ≤ N)
    (hS : (encS G).length ≤ 2 * (N * (KK P ^ 2 * SS G wa wz))) (hIn hES : ℕ) :
    IsTwin T 8 (fun xs m => xs = [(G.w : ℤ), ((P.n + 1 : ℕ) : ℤ), (G.base : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hES : ℤ), ((encS G).length : ℤ), (hIn : ℤ)] ∧
          (HeapAt m hES (encS G) ∧ HeapAt m hIn (inTab G)))
      (fun _ _ => encGtL (prepG G).1) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have hS' : (TwinLX.encLEs ((Seed.prog P G.w G.e).map Refined.LX.LE.e)).length ≤
      2 * (N * (KK P ^ 2 * SS G wa wz)) := hS
  have hY : P.n + 1 + (TwinLX.encLEs ((Seed.prog P G.w G.e).map Refined.LX.LE.e)).length + 1 ≤
      5 * (N * (KK P ^ 2 * SS G wa wz)) := by
    have := B.n1; have := KS_NKS G wa wz hN1; have := one_le_NKS G wa wz hN1
    have := (mf G wa wz).K2_K2S; omega
  have hw := B.w1
  have hW : C * (P.n + 1 + (TwinLX.encLEs ((Seed.prog P G.w G.e).map Refined.LX.LE.e)).length + 1) *
      (G.w + 1) ^ 2 ≤ tB G wa wz N := by
    refine to_tB' G wa wz (q := 450000) (e := 2) (a := 2) (b := 5) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    calc _ ≤ N * (5 * (N * (KK P ^ 2 * SS G wa wz))) * (300 * SS G wa wz ^ 2) ^ 2 := by gcongr
      _ = 450000 * (N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 5)) := by ring
  have hp := pw_eq2 G wa wz (N := N)
  exact (h G.w (P.n + 1) G.base G.zp G.op G.inPins (Seed.prog P G.w G.e) hES hIn).mono
    (fun _ _ _ hp => ⟨hp.1, hp.2.1, hp.2.2, (Seed.vars P G.w G.e).letsOK, w_pos G, inPins_len G⟩)
    (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => fitB G wa wz (by omega) (cfit G wa wz hN))

theorem len_c1 {T : LProg} {C : ℕ} (h : RawCL T C) (hN : C ≤ N) (hN1 : 1 ≤ N)
    (hS : (encS G).length ≤ 2 * (N * (KK P ^ 2 * SS G wa wz))) :
    (encGtL (prepG G).1).length ≤ tB G wa wz N :=
  outLen (inst_c1 G wa wz h hN hN1 hS (encS G).length 0) (m := ⟨[], encS G ++ inTab G⟩) (by rfl)
    ⟨rfl, heap2 _ _⟩

theorem us1_lt : ∀ u ∈ us1 P, u < P.n + 1 + (Seed.prog P G.w G.e).length := by
  intro u hu
  simp only [us1, List.mem_map, List.mem_range] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  rw [prog_len]; omega

theorem inst_co1 {T : LProg} {C : ℕ} (h : RawCO T C) (hN : C ≤ N) (hN1 : 1 ≤ N)
    (hS : (encS G).length ≤ 2 * (N * (KK P ^ 2 * SS G wa wz))) (hIn hES hU1 : ℕ) :
    IsTwin T 10 (fun xs m => xs = [(G.w : ℤ), ((P.n + 1 : ℕ) : ℤ), (G.base : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hES : ℤ), ((encS G).length : ℤ), (hIn : ℤ), (hU1 : ℤ), (P.n : ℤ)] ∧
          (HeapAt m hES (encS G) ∧ HeapAt m hIn (inTab G) ∧ HeapAt m hU1 (encL (us1 P))))
      (fun _ _ => encL ((us1 P).flatMap fun u => (prepG G).2 (letsReg (P.n + 1) (Seed.prog P G.w G.e) u)))
      (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have hS' : (TwinLX.encLEs ((Seed.prog P G.w G.e).map Refined.LX.LE.e)).length ≤
      2 * (N * (KK P ^ 2 * SS G wa wz)) := hS
  have hu : (us1 P).length = P.n := by simp [us1]
  have hY : P.n + 1 + (TwinLX.encLEs ((Seed.prog P G.w G.e).map Refined.LX.LE.e)).length + (us1 P).length + 1 ≤
      7 * (N * (KK P ^ 2 * SS G wa wz)) := by
    have := B.n1; have := KS_NKS G wa wz hN1; have := one_le_NKS G wa wz hN1
    have := (mf G wa wz).K2_K2S; omega
  have hw := B.w1
  have hW : C * (P.n + 1 + (TwinLX.encLEs ((Seed.prog P G.w G.e).map Refined.LX.LE.e)).length + (us1 P).length + 1) *
      (G.w + 1) ^ 3 ≤ tB G wa wz N := by
    refine to_tB' G wa wz (q := 189000000) (e := 2) (a := 2) (b := 7) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    calc _ ≤ N * (7 * (N * (KK P ^ 2 * SS G wa wz))) * (300 * SS G wa wz ^ 2) ^ 3 := by gcongr
      _ = 189000000 * (N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 7)) := by ring
  have hp := pw_eq2 G wa wz (N := N)
  exact (h G.w (P.n + 1) G.base G.zp G.op G.inPins (Seed.prog P G.w G.e) (us1 P) hES hIn hU1).mono
    (fun _ _ _ hp => ⟨by rw [hp.1, hu]; rfl, hp.2.1, hp.2.2.1, hp.2.2.2, (Seed.vars P G.w G.e).letsOK, w_pos G,
      inPins_len G, us1_lt G⟩)
    (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => fitB G wa wz (by omega) (cfit G wa wz hN))

/-! ### The row-cache program -/

theorem inst_c2 {T : LProg} {C : ℕ} (h : RawCL T C) (hN : C ≤ N) (hN1 : 1 ≤ N)
    (hC : (encC G).length ≤ N * (KK P ^ 2 * SS G wa wz)) (hp1 : (prepG G).1.length ≤ tB G wa wz N)
    (hP hEC : ℕ) :
    IsTwin T 8 (fun xs m => xs = [(G.w : ℤ), (P.n : ℤ), (base1 G : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEC : ℤ), ((encC G).length : ℤ), (hP : ℤ)] ∧
          (HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G)))
      (fun _ _ => encGtL (planG G).1) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have hC' : (TwinLX.encLEs ((P.code G.L).map Refined.LX.LE.e)).length ≤ N * (KK P ^ 2 * SS G wa wz) := hC
  have hY : P.n + (TwinLX.encLEs ((P.code G.L).map Refined.LX.LE.e)).length + 1 ≤
      4 * (N * (KK P ^ 2 * SS G wa wz)) := by
    have := B.n1; have := KS_NKS G wa wz hN1; have := one_le_NKS G wa wz hN1
    have := (mf G wa wz).K2_K2S; omega
  have hw := B.w1
  have hW : C * (P.n + (TwinLX.encLEs ((P.code G.L).map Refined.LX.LE.e)).length + 1) * (G.w + 1) ^ 2 ≤
      tB G wa wz N := by
    refine to_tB' G wa wz (q := 360000) (e := 2) (a := 2) (b := 5) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    calc _ ≤ N * (4 * (N * (KK P ^ 2 * SS G wa wz))) * (300 * SS G wa wz ^ 2) ^ 2 := by gcongr
      _ = 360000 * (N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 5)) := by ring
  have hp := pw_eq2 G wa wz (N := N)
  refine (h G.w P.n (base1 G) G.zp G.op (Seed.pref P G.w G.e G.base G.zp G.op G.inPins) (P.code G.L) hEC hP).mono
    (fun _ _ _ hp => ⟨hp.1, hp.2.1, by rw [← prefTab_eq G]; exact hp.2.2, P.ok G.L, w_pos G,
      fun _ hi => pref_len G hi⟩)
    (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => fitB G wa wz ?_ (cfit G wa wz hN))
  have hb1 : base1 G = G.base + (prepG G).1.length := rfl
  omega

theorem len_c2 {T : LProg} {C : ℕ} (h : RawCL T C) (hN : C ≤ N) (hN1 : 1 ≤ N)
    (hC : (encC G).length ≤ N * (KK P ^ 2 * SS G wa wz)) (hp1 : (prepG G).1.length ≤ tB G wa wz N) :
    (encGtL (planG G).1).length ≤ tB G wa wz N :=
  outLen (inst_c2 G wa wz h hN hN1 hC hp1 (encC G).length 0) (m := ⟨[], encC G ++ prefTab G⟩) (by rfl)
    ⟨rfl, heap2 _ _⟩

theorem inst_co2 {T : LProg} {C : ℕ} (h : RawCO T C) (hN : C ≤ N) (hN1 : 1 ≤ N)
    (hC : (encC G).length ≤ N * (KK P ^ 2 * SS G wa wz)) (hp1 : (prepG G).1.length ≤ tB G wa wz N)
    (hP hEC hUR : ℕ) :
    IsTwin T 10 (fun xs m => xs = [(G.w : ℤ), (P.n : ℤ), (base1 G : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEC : ℤ), ((encC G).length : ℤ), (hP : ℤ), (hUR : ℤ),
          ((encL (usR P G.L)).length : ℤ)] ∧
          (HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G) ∧ HeapAt m hUR (encL (usR P G.L))))
      (fun _ _ => encR G) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have hC' : (TwinLX.encLEs ((P.code G.L).map Refined.LX.LE.e)).length ≤ N * (KK P ^ 2 * SS G wa wz) := hC
  have hu : (usR P G.L).length ≤ 2 * (KK P ^ 2 * SS G wa wz) := by
    rw [usR_length]
    have hL : G.L ≤ SS G wa wz := B.LS.le
    have hk : P.k + P.k ≤ 2 * KK P ^ 2 := by have := B.kK; have := (mf G wa wz).K_K2; omega
    calc G.L * (P.k + P.k) ≤ SS G wa wz * (2 * KK P ^ 2) := Nat.mul_le_mul hL hk
      _ = 2 * (KK P ^ 2 * SS G wa wz) := by ring
  have hY : P.n + (TwinLX.encLEs ((P.code G.L).map Refined.LX.LE.e)).length + (usR P G.L).length + 1 ≤
      6 * (N * (KK P ^ 2 * SS G wa wz)) := by
    have := B.n1; have := KS_NKS G wa wz hN1; have := one_le_NKS G wa wz hN1
    have := (mf G wa wz).K2_K2S; omega
  have hw := B.w1
  have hW : C * (P.n + (TwinLX.encLEs ((P.code G.L).map Refined.LX.LE.e)).length + (usR P G.L).length + 1) *
      (G.w + 1) ^ 3 ≤ tB G wa wz N := by
    refine to_tB' G wa wz (q := 162000000) (e := 2) (a := 2) (b := 7) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    calc _ ≤ N * (6 * (N * (KK P ^ 2 * SS G wa wz))) * (300 * SS G wa wz ^ 2) ^ 3 := by gcongr
      _ = 162000000 * (N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 7)) := by ring
  have hp := pw_eq2 G wa wz (N := N)
  refine (h G.w P.n (base1 G) G.zp G.op (Seed.pref P G.w G.e G.base G.zp G.op G.inPins) (P.code G.L) (usR P G.L)
    hEC hP hUR).mono
    (fun _ _ _ hp => ⟨by rw [hp.1]; simp only [encL, List.length_map]; rfl, hp.2.1, by rw [← prefTab_eq G]; exact hp.2.2.1, hp.2.2.2,
      P.ok G.L, w_pos G, fun _ hi => pref_len G hi, usR_lt P G.L⟩)
    (fun _ _ _ _ => rOut_eq G) (fun _ => hW) (fun _ => fitB G wa wz ?_ (cfit G wa wz hN))
  have hb1 : base1 G = G.base + (prepG G).1.length := rfl
  omega

/-! ### The floors -/

theorem Dsq : G.D.size ^ 2 ≤ 16 * (KK P * SS G wa wz) := by
  have B := bnds G wa wz
  have h1 : G.D.size ^ 2 ≤ G.D.size ^ 3 := by
    rcases Nat.eq_zero_or_pos G.D.size with h | h
    · rw [h]; norm_num
    · exact Nat.pow_le_pow_right h (by norm_num)
  have := B.Dc; have := B.D1
  have : SS G wa wz * KK P = KK P * SS G wa wz := Nat.mul_comm _ _
  omega

theorem w'sq : (G.w' + 1) ^ 2 ≤ 746642 * SS G wa wz ^ 4 + 32 * (KK P * SS G wa wz) := by
  have B := bnds G wa wz
  have h1 := sq_add (611 * SS G wa wz ^ 2) G.D.size
  have h2 : (G.w' + 1) ^ 2 ≤ (611 * SS G wa wz ^ 2 + G.D.size) ^ 2 := Nat.pow_le_pow_left B.w'1 2
  have h3 := Dsq G wa wz
  have h4 : (611 * SS G wa wz ^ 2) ^ 2 = 373321 * SS G wa wz ^ 4 := by ring
  omega

theorem w'cube : (G.w' + 1) ^ 3 ≤ 912396524 * SS G wa wz ^ 6 + 64 * (KK P * SS G wa wz) := by
  have B := bnds G wa wz
  have h1 := cube_add (611 * SS G wa wz ^ 2) G.D.size
  have h2 : (G.w' + 1) ^ 3 ≤ (611 * SS G wa wz ^ 2 + G.D.size) ^ 3 := Nat.pow_le_pow_left B.w'1 3
  have h3 := B.Dc; have h3' := B.D1
  have h5 : SS G wa wz * KK P = KK P * SS G wa wz := Nat.mul_comm _ _
  have h4 : (611 * SS G wa wz ^ 2) ^ 3 = 228099131 * SS G wa wz ^ 6 := by ring
  omega

theorem inst_c3 {T : LProg} {C : ℕ} (h : RawCL T C) (hN : C ≤ N) (hN1 : 1 ≤ N)
    (hE : (encE G).length ≤ N * (KK P * SS G wa wz)) (hp1 : (prepG G).1.length ≤ tB G wa wz N)
    (hp2 : (planG G).1.length ≤ tB G wa wz N) (hMI hEE : ℕ) :
    IsTwin T 8 (fun xs m => xs = [(G.w' : ℤ), ((2 * G.D : ℕ) : ℤ), ((G.base + G.seed.length : ℕ) : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEE : ℤ), ((encE G).length : ℤ), (hMI : ℤ)] ∧
          (HeapAt m hEE (encE G) ∧ HeapAt m hMI (mIn G)))
      (fun _ _ => encGtL (massC G).1) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have hE' : (TwinLX.encLEs ((esF G).map Refined.LX.LE.e)).length ≤ N * (KK P * SS G wa wz) := hE
  have hY : 2 * G.D + (TwinLX.encLEs ((esF G).map Refined.LX.LE.e)).length + 1 ≤ 4 * (N * (KK P * SS G wa wz)) := by
    have := B.D1
    have : SS G wa wz * KK P = KK P * SS G wa wz := Nat.mul_comm _ _
    have : KK P * SS G wa wz ≤ N * (KK P * SS G wa wz) := Nat.le_mul_of_pos_left _ hN1
    omega
  have hw := w'sq G wa wz
  have hW : C * (2 * G.D + (TwinLX.encLEs ((esF G).map Refined.LX.LE.e)).length + 1) * (G.w' + 1) ^ 2 ≤
      tB G wa wz N := by
    refine to_tB' G wa wz (q := 3000000) (e := 2) (a := 2) (b := 5) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have m1 : N ^ 2 * (KK P * SS G wa wz ^ 5) ≤ N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (mf G wa wz).K_K2)
    have m2 : N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 2) ≤ N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right B.S1 (by norm_num)))
    calc _ ≤ N * (4 * (N * (KK P * SS G wa wz))) * (746642 * SS G wa wz ^ 4 + 32 * (KK P * SS G wa wz)) := by
          gcongr
      _ = 2986568 * (N ^ 2 * (KK P * SS G wa wz ^ 5)) + 128 * (N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 2)) := by ring
      _ ≤ 3000000 * (N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 5)) := by omega
  have hp := pw_eq2 G wa wz (N := N)
  have hs2 := seed_len G
  refine (h G.w' (2 * G.D) (G.base + G.seed.length) G.zp G.op
    (RecordColumnMass.inputs G.L P.k G.Q G.w G.zp G.r) (esF G) hEE hMI).mono
    (fun _ _ _ hp => ⟨hp.1, hp.2.1, hp.2.2, RecordColumnPrefix.ok _ _ _ _, w'_pos G,
      fun _ _ => WiredScreen.resize_length _ _⟩)
    (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => fitB G wa wz ?_ (cfit G wa wz hN))
  omega

theorem usF_lt : ∀ u ∈ usF G, u < 2 * G.D + (esF G).length := by
  intro u hu
  simp only [usF, List.mem_map, List.mem_range] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  unfold esF; rw [RecordColumnPrefix.len]
  have : G.D = RecordColumnMass.dim G.L P.k := rfl
  omega

theorem inst_co3 {T : LProg} {C : ℕ} (h : RawCO T C) (hN : C ≤ N) (hN1 : 1 ≤ N)
    (hE : (encE G).length ≤ N * (KK P * SS G wa wz)) (hp1 : (prepG G).1.length ≤ tB G wa wz N)
    (hp2 : (planG G).1.length ≤ tB G wa wz N) (hMI hEE hUF : ℕ) :
    IsTwin T 10 (fun xs m => xs = [(G.w' : ℤ), ((2 * G.D : ℕ) : ℤ),
          ((G.base + G.seed.length : ℕ) : ℤ), (G.zp : ℤ), (G.op : ℤ), (hEE : ℤ), ((encE G).length : ℤ), (hMI : ℤ),
          (hUF : ℤ), ((G.D + 1 : ℕ) : ℤ)] ∧
          (HeapAt m hEE (encE G) ∧ HeapAt m hMI (mIn G) ∧ HeapAt m hUF (encL (usF G))))
      (fun _ _ => encF G) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  have hE' : (TwinLX.encLEs ((esF G).map Refined.LX.LE.e)).length ≤ N * (KK P * SS G wa wz) := hE
  have hu : (usF G).length = G.D + 1 := by simp [usF]
  have hY : 2 * G.D + (TwinLX.encLEs ((esF G).map Refined.LX.LE.e)).length + (usF G).length + 1 ≤
      5 * (N * (KK P * SS G wa wz)) := by
    have := B.D1
    have : SS G wa wz * KK P = KK P * SS G wa wz := Nat.mul_comm _ _
    have : KK P * SS G wa wz ≤ N * (KK P * SS G wa wz) := Nat.le_mul_of_pos_left _ hN1
    omega
  have hw := w'cube G wa wz
  have hW : C * (2 * G.D + (TwinLX.encLEs ((esF G).map Refined.LX.LE.e)).length + (usF G).length + 1) *
      (G.w' + 1) ^ 3 ≤ tB G wa wz N := by
    refine to_tB' G wa wz (q := 5000000000) (e := 2) (a := 2) (b := 7) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have m1 : N ^ 2 * (KK P * SS G wa wz ^ 7) ≤ N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 7) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (mf G wa wz).K_K2)
    have m2 : N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 2) ≤ N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 7) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right B.S1 (by norm_num)))
    calc _ ≤ N * (5 * (N * (KK P * SS G wa wz))) * (912396524 * SS G wa wz ^ 6 + 64 * (KK P * SS G wa wz)) := by
          gcongr
      _ = 4561982620 * (N ^ 2 * (KK P * SS G wa wz ^ 7)) + 320 * (N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 2)) := by ring
      _ ≤ 5000000000 * (N ^ 2 * (KK P ^ 2 * SS G wa wz ^ 7)) := by omega
  have hp := pw_eq2 G wa wz (N := N)
  have hs2 := seed_len G
  refine (h G.w' (2 * G.D) (G.base + G.seed.length) G.zp G.op
    (RecordColumnMass.inputs G.L P.k G.Q G.w G.zp G.r) (esF G) (usF G) hEE hMI hUF).mono
    (fun _ _ _ hp => ⟨by rw [hp.1, hu]; rfl, hp.2.1, hp.2.2.1, hp.2.2.2, RecordColumnPrefix.ok _ _ _ _, w'_pos G,
      fun _ _ => WiredScreen.resize_length _ _, usF_lt G⟩)
    (fun _ _ _ _ => (encF_eq G).symm) (fun _ => hW) (fun _ => fitB G wa wz ?_ (cfit G wa wz hN))
  omega

/-! ### The floors' input table -/

theorem inst_me {T : LProg} {C : ℕ} (h : RawME T C) (hN : C ≤ N) (hN1 : 1 ≤ N) (hRt : ℕ) :
    IsTwin T 7 (fun xs m => xs = [(G.L : ℤ), (P.k : ℤ), (G.w : ℤ), (G.w' : ℤ), (G.zp : ℤ),
          (G.op : ℤ), (hRt : ℤ)] ∧ HeapAt m hRt (encR G))
      (fun _ _ => mIn G) (fun _ => tB G wa wz N) (fun _ => BtB G wa wz N) := by
  have B := bnds G wa wz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := mf G wa wz
  have hL : G.L + 1 ≤ SS G wa wz := B.LS
  have hk : P.k + 1 ≤ KK P := B.kK
  have hD := B.D1
  have hDs := B.Ds
  have hww : G.w + G.w' + 1 ≤ 912 * (KK P * SS G wa wz ^ 2) := by
    have := B.w1; have := B.w'1
    have : SS G wa wz ^ 2 ≤ KK P * SS G wa wz ^ 2 := Nat.le_mul_of_pos_left _ B.K1
    have : KK P * SS G wa wz ≤ KK P * SS G wa wz ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
    have : SS G wa wz * KK P = KK P * SS G wa wz := Nat.mul_comm _ _
    omega
  have hW : C * (G.L + 1) * (P.k + 1) * (G.w + G.w' + 1) ≤ tB G wa wz N := by
    refine to_tB' G wa wz (q := 912) (e := 1) (a := 2) (b := 3) hN1 ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    calc _ ≤ N * SS G wa wz * KK P * (912 * (KK P * SS G wa wz ^ 2)) := by gcongr
      _ = 912 * (N ^ 1 * (KK P ^ 2 * SS G wa wz ^ 3)) := by ring
  have hp := pw_eq2 G wa wz (N := N)
  have hM := M_tB G wa wz hN1
  refine (h G.L P.k G.w G.w' G.zp G.op G.r hRt (fun j hj c q hq => r_length G hj c hq)).mono
    (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => fitB G wa wz ?_ (cfit G wa wz hN))
  have h1 : (G.L + 1) * (P.k + 1) * (G.w + 1) ≤ SS G wa wz * KK P * (300 * SS G wa wz ^ 2) := by
    have := B.w1; gcongr
  have h2 : SS G wa wz * KK P * (300 * SS G wa wz ^ 2) = 300 * (KK P * SS G wa wz ^ 3) := by ring
  have h3 : KK P * SS G wa wz ^ 3 ≤ MM G wa wz := by
    have := km_le G wa wz (a := 1) (b := 3) (by norm_num) (by norm_num); simpa using this
  have := B.w'1
  have : SS G wa wz * KK P = KK P * SS G wa wz := Nat.mul_comm _ _
  omega

/-! ### The small numbers -/

/-- The bound of the small numbers of the context. -/
def Vb : ℕ := 2 * G.D + G.D + 1 + G.D.size + G.L.size + G.w' + 17 * mB G + G.L * (G.n + 17 * mB G + 2) +
      G.w + G.w + P.n + 1 + P.s * (P.s + P.k + (P.s + P.k)) + P.s + P.k + (P.s + P.k) + G.ea + G.ez + P.b +
      G.n + G.va + G.vz + G.Q.size + G.L + 1 + P.s + P.s

theorem smallB : SmallB G (Vb G) := le_rfl

theorem Vb_le (hN1 : 1 ≤ N) : Vb G ≤ tB G wa wz N := by
  have B := bnds G wa wz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := mf G wa wz
  have hM := M_tB G wa wz hN1
  have h1 : P.s * (P.s + P.k + (P.s + P.k)) ≤ 2 * KK P ^ 2 := by
    have := B.sK; have := B.kK; unfold KK at *; nlinarith
  have := B.w1; have := B.w'1; have := B.mB; have := B.D1; have := B.Ds; have := B.Ls; have := B.n1
  have := B.sK; have := B.kK; have := B.nS; have := B.LS; have := B.eaS; have := B.ezS; have := B.bS
  have := B.vaS; have := B.vzS; have := B.QS
  have : SS G wa wz * KK P = KK P * SS G wa wz := Nat.mul_comm _ _
  unfold Vb; omega

end Inst2

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
