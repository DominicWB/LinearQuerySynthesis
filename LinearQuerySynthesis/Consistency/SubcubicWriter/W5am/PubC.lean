import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptValues
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubB

set_option autoImplicit false

/-!
# The payload layer of the published reader

`layer_twin`: the `d + 1` relocated payload circuits `RecordTerminalBatch.layer a Q B bL p (d + 1)` from
the job pins (`flat (width a) 3 (p k)`, `k ≤ d`, as one heap array).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordTerminalRead WExp

/-- The payload program. -/
abbrev payEs (a Q B : ℕ) : List WExp := [RecordTerminalPayload.payload (wa a) a Q B]

/-- Length of the encoded payload program. -/
def lP (a Q B : ℕ) : ℕ := (TwinLX.encLEs ((payEs a Q B).map Refined.LX.LE.e)).length

/-- Number of gates of the payload circuit. -/
def lC (a Q B : ℕ) : ℕ := (RecordTerminalPayload.code a Q B).length

theorem code_eq (a Q B : ℕ) : RecordTerminalPayload.code a Q B = wcirc (wa a) 3 (letsProg 3 (payEs a Q B)) := rfl

/-- The encoder of the payload program. -/
structure PayK where
  TP : LProg
  CP : ℕ
  hP : ∀ (W a Q B : ℕ), IsTwin TP 6
      (fun xs _ => xs = [(W : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ)])
      (fun _ _ => TwinLX.encLEs ([RecordTerminalPayload.payload W a Q B].map Refined.LX.LE.e))
      (fun _ => CP) (fun _ => (payCap W a Q B).size + CP)

theorem payK : Nonempty PayK := by
  obtain ⟨TP, CP, hP⟩ := encPay_twin
  exact ⟨⟨TP, CP, hP⟩⟩

theorem lP_le (P : PayK) (a Q B : ℕ) : lP a Q B ≤ P.CP :=
  outLen (P.hP (wa a) a Q B) (xs := [((wa a : ℕ) : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ),
    ((2 ^ (5 * a) : ℕ) : ℤ)]) (m := ⟨[], []⟩) rfl rfl

theorem lC_le (K : IdxK) (a Q B : ℕ) : 3 * lC a Q B ≤ K.CW * (3 + lP a Q B + 1) * (wa a + 1) ^ 2 := by
  have h := outLen (K.hW (wa a) 3 (payEs a Q B) 0)
    (xs := [((wa a : ℕ) : ℤ), ((3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((lP a Q B : ℕ) : ℤ)])
    (m := ⟨[], TwinLX.encLEs ((payEs a Q B).map Refined.LX.LE.e)⟩) rfl
    ⟨rfl, ⟨by simp, fun j hj => by simp⟩, pay_ok _ _ _ _, by show 1 ≤ (5 * a + 3) * 200 + 4; omega⟩
  rw [encGtL_len] at h
  exact h

theorem flat3_len (W : ℕ) (P : ℕ → List ℕ) : (RecordTerminalBatch.flat W 3 P).length = 3 * W := by
  simp [RecordTerminalBatch.flat]

/-- `[d, a, Q, B, 2^a, 2^(5a), bL, aJ]`: the payload layer. -/
def layerP (TP TW TL : LProg) : LProg :=
  .bind .mul (al 5) (av 1) <| .bind .add (av 8) (al 3) <| .bind .mul (av 9) (al 200) <|
  .bind .add (av 10) (al 4) <| .bind .mul (al 3) (av 11) <| .bind .add (av 0) (al 1) <|
  matP 14 (shiftP (TP.call 6 14 [av 11, av 1, av 2, av 3, av 4, av 5]) 14 1) <|
  matP 17 (shiftP (TW.call 4 17 [av 11, al 3, av 16, av 14]) 17 1) <|
  .bind .div (av 17) (al 3) <| .bind .add (av 12) (av 20) <| .bind .add (av 21) (al 1) <|
  .loop (av 13) <|
    .bind .mul (av 23) (av 22) <| .bind .add (av 6) (av 24) <| .bind .mul (av 23) (av 12) <|
    .bind .add (av 7) (av 26) <|
    TL.call 5 28 [av 25, av 27, av 12, av 19, av 20]

theorem work_layer (CP CW CL d WA lP lC : ℕ) (hlP : lP ≤ CP) (hlC : 3 * lC ≤ CW * (3 + lP + 1) * (WA + 1) ^ 2) :
    CP + 7 * lP + (CW * (3 + lP + 1) * (WA + 1) ^ 2 + 7 * (3 * lC) +
      (2 + (d + 1) * (CL * (3 * WA + lC + 1) + 1 + 1 + 1 + 1 + 2) + 1 + 1 + 1) + 10) + 10 +
        1 + 1 + 1 + 1 + 1 + 1 ≤
      (8 * CP + 8 * CW * (4 + CP) + CL * (4 + CW * (4 + CP)) + 60) * ((d + 1) * (WA + 1) ^ 2) := by
  set X := (d + 1) * (WA + 1) ^ 2 with hX
  have hY : (WA + 1) ^ 2 ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  have hX1 : 1 ≤ X := le_trans (Nat.one_le_pow _ _ (by omega)) hY
  have hA : 3 + lP + 1 ≤ 4 + CP := by omega
  have hB : CW * (3 + lP + 1) * (WA + 1) ^ 2 ≤ CW * (4 + CP) * X :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hY) le_rfl
  have hC : 3 * lC ≤ CW * (4 + CP) * X := le_trans hlC hB
  have hW : 3 * WA + lC + 1 ≤ (4 + CW * (4 + CP)) * (WA + 1) ^ 2 := by
    have h1 : 3 * WA + 1 ≤ 4 * (WA + 1) ^ 2 := by nlinarith
    have h2 : lC ≤ CW * (4 + CP) * (WA + 1) ^ 2 := by
      have : CW * (3 + lP + 1) * (WA + 1) ^ 2 ≤ CW * (4 + CP) * (WA + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
      omega
    nlinarith
  have hL : (d + 1) * (CL * (3 * WA + lC + 1) + 1 + 1 + 1 + 1 + 2) ≤
      CL * (4 + CW * (4 + CP)) * X + 6 * X := by
    have h1 : CL * (3 * WA + lC + 1) ≤ CL * ((4 + CW * (4 + CP)) * (WA + 1) ^ 2) := Nat.mul_le_mul_left _ hW
    have h2 : (d + 1) * (CL * (3 * WA + lC + 1) + 1 + 1 + 1 + 1 + 2) ≤
        (d + 1) * (CL * ((4 + CW * (4 + CP)) * (WA + 1) ^ 2) + 6) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (d + 1) * (CL * ((4 + CW * (4 + CP)) * (WA + 1) ^ 2) + 6) =
        CL * (4 + CW * (4 + CP)) * X + 6 * (d + 1) := by rw [hX]; ring
    have h4 : d + 1 ≤ X := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have e : (8 * CP + 8 * CW * (4 + CP) + CL * (4 + CW * (4 + CP)) + 60) * X =
      8 * CP * X + 8 * (CW * (4 + CP) * X) + CL * (4 + CW * (4 + CP)) * X + 60 * X := by ring
  rw [e]
  have hP : CP ≤ CP * X := Nat.le_mul_of_pos_right _ hX1
  nlinarith

theorem cost_bound (CP CW CL d WA lP lC : ℕ) (hlP : lP ≤ CP) (hlC : 3 * lC ≤ CW * (3 + lP + 1) * (WA + 1) ^ 2) :
    (d + 1) * (3 * WA + lC + 1) ≤
      (8 * CP + 8 * CW * (4 + CP) + CL * (4 + CW * (4 + CP)) + 60) * ((d + 1) * (WA + 1) ^ 2) := by
  have hA : 3 + lP + 1 ≤ 4 + CP := by omega
  have hW : 3 * WA + lC + 1 ≤ (4 + CW * (4 + CP)) * (WA + 1) ^ 2 := by
    have h1 : 3 * WA + 1 ≤ 4 * (WA + 1) ^ 2 := by nlinarith
    have h2 : lC ≤ CW * (4 + CP) * (WA + 1) ^ 2 := by
      have : CW * (3 + lP + 1) * (WA + 1) ^ 2 ≤ CW * (4 + CP) * (WA + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
      omega
    nlinarith
  have h3 : 4 + CW * (4 + CP) ≤ 8 * CP + 8 * CW * (4 + CP) + CL * (4 + CW * (4 + CP)) + 60 := by
    have : CW * (4 + CP) ≤ 8 * CW * (4 + CP) := Nat.mul_le_mul_right _ (by omega)
    omega
  calc (d + 1) * (3 * WA + lC + 1) ≤ (d + 1) * ((4 + CW * (4 + CP)) * (WA + 1) ^ 2) := Nat.mul_le_mul_left _ hW
    _ = (4 + CW * (4 + CP)) * ((d + 1) * (WA + 1) ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

theorem cost_eq (a Q B : ℕ) : RecordTerminalBatch.cost a Q B = 3 * wa a + lC a Q B + 1 := rfl

theorem layer_twin (K : IdxK) (P : PayK) : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B bL aJ : ℕ) (p : ℕ → ℕ → List ℕ),
    IsTwin T 8 (fun xs m => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ),
          (bL : ℤ), (aJ : ℤ)] ∧
        HeapAt m aJ (TermTwin.encWords (d + 1) (fun k => RecordTerminalBatch.flat (wa a) 3 (p k))))
      (fun _ _ => encGtL (RecordTerminalBatch.layer a Q B bL p (d + 1)))
      (fun _ => C * ((d + 1) * (wa a + 1) ^ 2))
      (fun _ => (bL + C * ((d + 1) * (wa a + 1) ^ 2)).size + (payCap (wa a) a Q B).size + C) := by
  obtain ⟨TL, CL, hL⟩ := GateTwin.link_twin
  refine ⟨layerP P.TP K.TW TL, 8 * P.CP + 8 * K.CW * (4 + P.CP) + CL * (4 + K.CW * (4 + P.CP)) + 60,
    fun d a Q B bL aJ p => ?_⟩
  set WA := wa a with hWA
  set es := payEs a Q B with hes
  set vP := TwinLX.encLEs (es.map Refined.LX.LE.e) with hvP
  set cd := RecordTerminalPayload.code a Q B with hcd
  set cost := 3 * WA + cd.length + 1 with hcost
  set CC := 8 * P.CP + 8 * K.CW * (4 + P.CP) + CL * (4 + K.CW * (4 + P.CP)) + 60 with hCC
  set cap := bL + (d + 1) * cost with hcap
  have hWA4 : 4 ≤ WA := by simp only [hWA, wa]; omega
  have hWAe : WA = (5 * a + 3) * 200 + 4 := by simp only [hWA, wa]
  have hlP : vP.length ≤ P.CP := lP_le P a Q B
  have hlC : 3 * cd.length ≤ K.CW * (3 + vP.length + 1) * (WA + 1) ^ 2 := lC_le K a Q B
  have hfl : ∀ j < d + 1, (RecordTerminalBatch.flat WA 3 (p j)).length = 3 * WA := fun j _ => flat3_len _ _
  let H0 : Mem → Prop := fun m => HeapAt m aJ (TermTwin.encWords (d + 1) (fun k => RecordTerminalBatch.flat WA 3 (p k)))
  have hH0 : HM H0 := hm_heapAt _ _
  have hend : ∀ m, H0 m → aJ + (d + 1) * (3 * WA) ≤ m.heap.length := fun m hm => heapAt_words_end hm hfl
  let E14 : List ℤ := [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ),
    (bL : ℤ), (aJ : ℤ), ((5 * a : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ), (((5 * a + 3) * 200 : ℕ) : ℤ), ((WA : ℕ) : ℤ),
    ((3 * WA : ℕ) : ℤ), ((d + 1 : ℕ) : ℤ)]
  have hreads : ∀ g ∈ cd, g.Reads (3 * WA + cd.length) :=
    wcirc_reads (W := WA) (n := 3) (by omega) (letsProg_wwf (pay_ok WA a Q B))
  -- one job
  have hJ : ∀ (aE aG : ℕ), ∀ k < d + 1, IsTwin (.bind .mul (av 23) (av 22) <| .bind .add (av 6) (av 24) <|
        .bind .mul (av 23) (av 12) <| .bind .add (av 7) (av 26) <|
        TL.call 5 28 [av 25, av 27, av 12, av 19, av 20]) 24
      (Pin (E14 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encGtL cd).length : ℤ), ((aG + (encGtL cd).length : ℕ) : ℤ), (aG : ℤ)] ++
          [((cd.length : ℕ) : ℤ), ((3 * WA + cd.length : ℕ) : ℤ), ((cost : ℕ) : ℤ)] ++ [(k : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vP) ∧ HeapAt m aG (encGtL cd)))
      (fun _ _ => encGtL (RecordTerminalBatch.one a Q B (bL + k * RecordTerminalBatch.cost a Q B) (p k)))
      (fun _ => CL * (3 * WA + cd.length + 1) + 1 + 1 + 1 + 1) (fun _ => cap.size + CL) := by
    intro aE aG k hk
    have hkc : k * cost ≤ d * cost := Nat.mul_le_mul_right _ (by omega)
    have hdc : (d + 1) * cost = d * cost + cost := by ring
    have hcap' : cap = bL + (d * cost + cost) := by rw [hcap, hdc]
    have hk3 : k * (3 * WA) + 3 * WA ≤ (d + 1) * (3 * WA) := by nlinarith
    have hLk := callP (pin_of (hL (bL + k * cost) (3 * WA + cd.length) (RecordTerminalBatch.flat WA 3 (p k)) cd
      (aJ + k * (3 * WA)) aG hreads)) (E := E14 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encGtL cd).length : ℤ), ((aG + (encGtL cd).length : ℕ) : ℤ), (aG : ℤ)] ++
          [((cd.length : ℕ) : ℤ), ((3 * WA + cd.length : ℕ) : ℤ), ((cost : ℕ) : ℤ)] ++ [(k : ℤ)] ++
          [((k * cost : ℕ) : ℤ), ((bL + k * cost : ℕ) : ℤ), ((k * (3 * WA) : ℕ) : ℤ), ((aJ + k * (3 * WA) : ℕ) : ℤ)])
      (H := fun m => (H0 m ∧ HeapAt m aE vP) ∧ HeapAt m aG (encGtL cd)) (k := 28)
      [av 25, av 27, av 12, av 19, av 20] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, E14, flat3_len], heapAt_word hm.1.1 hfl hk, hm.2⟩)
    refine weakC (bindP .mul (av 23) (av 22) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((k * cost : ℕ) : ℤ)) (by exact op_mul _ _) (fit_sz (y := cap) (c := 0) (by omega))
      (bindP .add (av 6) (av 24) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((bL + k * cost : ℕ) : ℤ)) (by exact op_add _ _) (fit_sz (y := cap) (c := 0) (by omega))
      (bindP .mul (av 23) (av 12) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((k * (3 * WA) : ℕ) : ℤ)) (by exact op_mul _ _)
        (fit_addr' (fun m hm => by have := hend m hm.1.1; omega))
      (bindP .add (av 7) (av 26) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((aJ + k * (3 * WA) : ℕ) : ℤ)) (by exact op_add _ _)
        (fit_addr (fun m hm => by have := hend m hm.1.1; omega)) (rePin rfl hLk)))))
      (fun _ _ _ hp => hp) (congrArg encGtL rfl) (by rw [flat3_len]) ?_
    have h0 : TW5.argsLmax [av 25, av 27, av 12, av 19, av 20] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have s1 : (bL + k * cost + (3 * WA + cd.length)).size ≤ cap.size := size_mono (by
      rw [hcap]; have : k * cost + (3 * WA + cd.length) ≤ (d + 1) * cost := by nlinarith
      omega)
    simp only [h0, max_le_iff]
    clear_value cd cost cap WA vP es
    omega
  have hcapc : cost ≤ cap := by rw [hcap]; nlinarith
  have hlp : ∀ (aE aG : ℕ), IsTwin (.loop (av 13) <|
        .bind .mul (av 23) (av 22) <| .bind .add (av 6) (av 24) <| .bind .mul (av 23) (av 12) <|
        .bind .add (av 7) (av 26) <| TL.call 5 28 [av 25, av 27, av 12, av 19, av 20]) 23
      (Pin (E14 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encGtL cd).length : ℤ), ((aG + (encGtL cd).length : ℕ) : ℤ), (aG : ℤ)] ++
          [((cd.length : ℕ) : ℤ), ((3 * WA + cd.length : ℕ) : ℤ), ((cost : ℕ) : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vP) ∧ HeapAt m aG (encGtL cd)))
      (fun _ _ => (List.range (d + 1)).flatMap fun k =>
        encGtL (RecordTerminalBatch.one a Q B (bL + k * RecordTerminalBatch.cost a Q B) (p k)))
      (fun _ => 2 + (d + 1) * (CL * (3 * WA + cd.length + 1) + 1 + 1 + 1 + 1 + 2)) (fun _ => cap.size + CL) :=
    fun aE aG => loopP (hH := (hH0.and aE vP).and aG (encGtL cd)) (d + 1) (av 13) (by simp [Atom.WS]) rfl (by rfl)
      (by exact Int.toNat_natCast _) _ _ _ (hJ aE aG 0 (by omega)).ws (hJ aE aG)
  have hB3 : ∀ (aE aG : ℕ), IsTwin (.bind .div (av 17) (al 3) <| .bind .add (av 12) (av 20) <|
        .bind .add (av 21) (al 1) <| .loop (av 13) <|
        .bind .mul (av 23) (av 22) <| .bind .add (av 6) (av 24) <| .bind .mul (av 23) (av 12) <|
        .bind .add (av 7) (av 26) <| TL.call 5 28 [av 25, av 27, av 12, av 19, av 20]) 20
      (Pin (E14 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encGtL cd).length : ℤ), ((aG + (encGtL cd).length : ℕ) : ℤ), (aG : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vP) ∧ HeapAt m aG (encGtL cd))) _ _ _ := fun aE aG =>
    bindP .div (av 17) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((cd.length : ℕ) : ℤ))
      (by show Op.app .div (((encGtL cd).length : ℕ) : ℤ) ((3 : ℕ) : ℤ) = _
          rw [op_div, encGtL_len, Nat.mul_div_cancel_left _ (by norm_num)])
      (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 12) (av 20) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((3 * WA + cd.length : ℕ) : ℤ)) (by exact op_add _ _) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 21) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((cost : ℕ) : ℤ))
      (by exact op_add _ _) (fit_sz (y := cap) (c := 0) hcapc) (rePin rfl (hlp aE aG))))
  have hWl : ∀ aE : ℕ, IsTwin (matP 17 (shiftP (K.TW.call 4 17 [av 11, al 3, av 16, av 14]) 17 1) <|
        .bind .div (av 17) (al 3) <| .bind .add (av 12) (av 20) <| .bind .add (av 21) (al 1) <| .loop (av 13) <|
        .bind .mul (av 23) (av 22) <| .bind .add (av 6) (av 24) <| .bind .mul (av 23) (av 12) <|
        .bind .add (av 7) (av 26) <| TL.call 5 28 [av 25, av 27, av 12, av 19, av 20]) 17
      (Pin (E14 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => H0 m ∧ HeapAt m aE vP))
      _ _ _ := fun aE =>
    letP (hH0.and aE vP)
      (callP (K.hW WA 3 es aE) [av 11, al 3, av 16, av 14] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, E14, hvP, hes], hm.2, pay_ok _ _ _ _, by omega⟩))
      (fun aG => hB3 aE aG)
  have hEl := letP hH0 (E := E14)
    (callP (pinEq (H := fun _ => True) (P.hP WA a Q B)) [av 11, av 1, av 2, av 3, av 4, av 5] rfl
      (by simp [Atom.WS]) (fun m _ => ⟨by simp [argVals, Atom.ev, E14], trivial⟩)) hWl
  have h5a : 5 * a ≤ WA := by omega
  have hWc : 3 * WA ≤ cap := by rw [hcap]; nlinarith
  refine weakC (bindP (E := [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ),
      (bL : ℤ), (aJ : ℤ)]) (H := H0) .mul (al 5) (av 1)
    trivial (by simp [Atom.WS]) (by rfl) (s := ((5 * a : ℕ) : ℤ)) (by exact op_mul 5 a)
    (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 8) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((5 * a + 3 : ℕ) : ℤ))
      (by exact op_add _ 3) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .mul (av 9) (al 200) (by simp [Atom.WS]) trivial (by rfl) (s := (((5 * a + 3) * 200 : ℕ) : ℤ))
      (by exact op_mul _ 200) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 10) (al 4) (by simp [Atom.WS]) trivial (by rfl) (s := ((WA : ℕ) : ℤ))
      (by exact op_add _ 4) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .mul (al 3) (av 11) trivial (by simp [Atom.WS]) (by rfl) (s := ((3 * WA : ℕ) : ℤ))
      (by exact op_mul 3 _) (fit_sz (y := cap) (c := 0) hWc)
    (bindP .add (av 0) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 1 : ℕ) : ℤ))
      (by exact op_add d 1) (fit_sz (y := cap) (c := 0) (by rw [hcap]; nlinarith)) (rePin rfl hEl)))))))
    (fun _ _ _ hp => hp) ?_ ?_ ?_
  · -- value
    rw [layer_eq, encGtL_flatMap]
  · -- work
    rw [show (TwinLX.encLEs (List.map Refined.LX.LE.e [RecordTerminalPayload.payload WA a Q B])).length = vP.length
        from rfl, show encGtL (wcirc WA 3 (letsProg 3 es)) = encGtL cd from rfl, encGtL_len]
    clear_value cd cost cap vP es
    exact le_trans (work_layer P.CP K.CW CL d WA vP.length cd.length hlP hlC) (le_of_eq (by rw [hCC]))
  · -- width
    have hcb : cap ≤ bL + CC * ((d + 1) * (WA + 1) ^ 2) := by
      have := cost_bound P.CP K.CW CL d WA vP.length cd.length hlP hlC
      rw [hcap, hcost, hCC]; omega
    have s1 : cap.size ≤ (bL + CC * ((d + 1) * (WA + 1) ^ 2)).size := size_mono hcb
    have h1 : TW5.argsLmax [av 11, av 1, av 2, av 3, av 4, av 5] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have h2 : TW5.argsLmax [av 11, al 3, av 16, av 14] ≤ 3 := by simp [TW5.argsLmax, Atom.lmax]
    have hc : P.CP + K.CW + CL + 3 ≤ CC := by
      have : 8 * K.CW ≤ 8 * K.CW * (4 + P.CP) := Nat.le_mul_of_pos_right _ (by omega)
      have : CL ≤ CL * (4 + K.CW * (4 + P.CP)) := Nat.le_mul_of_pos_right _ (by omega)
      rw [hCC]; omega
    simp only [max_le_iff, h1]
    clear_value cd cost cap vP es CC
    omega

end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

