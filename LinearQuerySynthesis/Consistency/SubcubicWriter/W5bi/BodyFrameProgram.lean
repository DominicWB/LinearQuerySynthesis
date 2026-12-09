import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.G2BodyGen

set_option autoImplicit false

/-! Supporting definitions and lemmas (`cost_arith`, `fit_of`, `heapAt_self`, `frontHeap_ex`, `stageOutput`, `encodedFromFields`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload FrontTwin

/-! ## Arithmetic and memory facts -/

/-- **The cost inequality** of the body, over its atoms. -/
theorem cost_arith {Cf Cp Cc Caff cpay cread fw K cl v2 di dr PG P Pp : ℕ}
    (h1 : 3 + K + cl ≤ Cp * fw) (h2 : v2 ≤ Cc * fw) (h4 : 3 * PG + 8 * K ≤ cpay * Pp)
    (hPp : Pp ≤ P) (hd : di + dr + 2 ≤ 2 * P) (hS : K + 1 ≤ P) :
    Cp * fw + Cc * fw + Cf * fw + 7 * (3 + K + cl + v2 + (di + dr)) + Caff * (di + 1) +
      Caff * (dr + 1) + cpay * Pp + cread * (K + 1) + Caff * (K + 1) + 42 * PG + 63 * K + 7 * cl +
      140 ≤
    200 * (Cf + Cp + Cc + Caff + cpay + cread + 1) * (fw + 1) +
      200 * (Cf + Cp + Cc + Caff + cpay + cread + 1) * P := by
  have hA : Caff * (di + dr + 2) ≤ Caff * (2 * P) := Nat.mul_le_mul_left _ hd
  have hB : cread * (K + 1) ≤ cread * P := Nat.mul_le_mul_left _ hS
  have hC : Caff * (K + 1) ≤ Caff * P := Nat.mul_le_mul_left _ hS
  have hD : cpay * Pp ≤ cpay * P := Nat.mul_le_mul_left _ hPp
  have hE : (15 * Cp + 8 * Cc + Cf) * fw ≤ 200 * (Cf + Cp + Cc + Caff + cpay + cread + 1) * fw :=
    Nat.mul_le_mul_right _ (by omega)
  have hF : (14 + 3 * Caff + 15 * cpay + cread) * P ≤
      200 * (Cf + Cp + Cc + Caff + cpay + cread + 1) * P :=
    Nat.mul_le_mul_right _ (by omega)
  linarith [hA, hB, hC, hD, hE, hF, h1, h2, h4, hd]

/-- A fit width below `B = N.size + L + c (S + 1)`. -/
theorem fit_of {N L c S v Cx Z : ℕ} (hv : v ≤ N) (hC : Cx ≤ c) (hZ : N.size + L + c * (S + 1) ≤ Z) :
    v.size + Cx ≤ Z := by
  have h3 := Nat.size_le_size hv
  have h4 : Cx ≤ c * (S + 1) := le_trans hC (Nat.le_mul_of_pos_right _ (by omega))
  omega

/-- A list alone on a heap. -/
theorem heapAt_self (b l : List ℤ) : HeapAt ⟨b, l⟩ 0 l :=
  ⟨by simp, fun j _ => by simp⟩

/-- Some memory holds the inputs of the front (at some addresses). -/
theorem frontHeap_ex {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    ∃ aK aU m, FrontHeap H aK aU m := by
  have h := heapAt_self [] ((encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)) ++
    H.ds.flatMap RowsTwin.encBits)
  have h2 := TW5.heapAt_drop h
  rw [Nat.zero_add] at h2
  exact ⟨0, (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)).length, _, TW5.heapAt_take h, h2⟩

/-! ## The level body -/

theorem stageOutput {T : LProg} {k : ℕ} {P : List ℤ → Mem → Prop}
    {actual wanted : List ℤ} {work bits : List ℤ → ℕ}
    (e : actual = wanted)
    (h : IsTwin T k (fun xs m => ∃ _ : Unit, P xs m) (fun _ _ => actual) work bits) :
    IsTwin T k P (fun _ _ => wanted) work bits := by
  subst wanted
  exact h.mono (fun _ _ _ hP => ⟨(), hP⟩) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

theorem encodedFromFields (b : Body) (front pay read : List Gt) (act flag K : ℕ)
    (win child : List ℕ) (pin : ℕ → ℕ)
    (hc : b.code = (front ++ pay) ++ read) (ha : b.active = act) (hf : b.childOK = flag)
    (hw : b.winner = win) (hl : win.length = K) (hp : b.payload = (List.range K).map pin)
    (hch : b.child = child) :
    encGtL front ++ (encGtL pay ++ (encGtL read ++ ([(act : ℤ), (flag : ℤ), (K : ℤ)] ++
      (encL win ++ ([(K : ℤ)] ++ (encL ((List.range K).map pin) ++ ([(child.length : ℤ)] ++ encL child))))))) =
      encBody b := by
  simp only [encBody, hc, ha, hf, hw, hl, hp, hch, encGtL_append, List.length_map, List.length_range,
    List.append_assoc, List.cons_append, List.nil_append]

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000 in
theorem assembledForFrame (Tf : LProg) (Cf : ℕ)
  (hf :
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ),
      FrontOK H →
        IsTwin Tf 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm) (fun _ _ => encGtL H.front)
          (fun _ => Cf * frontWork H) fun _ => (frontNum H + Cf * frontWork H).size + frontLit H + Cf)
  (Tp : LProg) (Cp : ℕ)
  (hp :
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ),
      FrontOK H →
        IsTwin Tp 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm) (fun _ _ => encL (portList H))
          (fun _ => Cp * frontWork H) fun _ => (frontNum H + Cp * frontWork H).size + frontLit H + Cp)
  (Tc : LProg) (Cc : ℕ)
  (hc :
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ),
      FrontOK H →
        IsTwin Tc 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm) (fun _ _ => encAP H.chosen)
          (fun _ => Cc * frontWork H) fun _ => (frontNum H + Cc * frontWork H).size + frontLit H + Cc)
  (Taff : LProg) (Caff : ℕ)
  (haff :
    ∀ (a s m : ℕ),
      IsTwin Taff 3 (fun xs _ => xs = [↑a, ↑s, ↑m]) (fun _ _ => encL (List.map (fun i => a + s * i) (List.range m)))
        (fun _ => Caff * (m + 1)) fun _ => (a + s * m).size + Caff)
  (Tpay : LProg) (cpay jpay : ℕ)
  (hpay :
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ),
      i < (final C₀ n p).J →
        IsTwin Tpay 29
          (fun xs m => xs = payArgs H aC aπ ∧ HeapAt m aC (encAP H.chosen) ∧ HeapAt m aπ (encPerm (H.F.bank.perm i)))
          (fun _ _ => encGtL (SubcubicFile.payGates H) ++ encPay8 (SubcubicFile.payPins H))
          (fun _ => tailWork C₀ n p i cpay jpay) fun _ =>
          (H.base + H.front.length + tailWork C₀ n p i cpay jpay).size + cpay * (tailSmall C₀ n p i + 1))
  (Tread : LProg) (cread : ℕ)
  (hread :
    ∀ (b K : ℕ) (tag : List ℕ) (ps : Fin 8 → List ℕ) (aR aZ : ℕ),
      3 ≤ tag.length →
        (∀ (j : Fin 8), (ps j).length = K) →
          IsTwin Tread 5
            (fun xs m => xs = [↑b, ↑K, ↑aR, ↑aZ, 3] ∧ HeapAt m aR (encPay8 ps) ∧ HeapAt m aZ (encL (List.take 3 tag)))
            (fun _ _ => encGtL (RecordDispatchKinds.mux b tag ps).code) (fun _ => cread * (K + 1)) fun _ =>
            (b + 24 * K + 11).size + cread)
  (c : ℕ) (hc_def : c = 200 * (Cf + Cp + Cc + Caff + cpay + cread + 1)) (C₀ n p : ℕ) (R : Recipe (final C₀ n p))
  (i aK aU : ℕ) (hi : i < (final C₀ n p).J) 
  (H : ChildFrame C₀ n p i (final C₀ n p)) (hok : FrontOK H)
  (fc : (SubcubicFile.bodies R i).code = H.front ++ SubcubicFile.payGates H ++ (readC R i).code)
  (hrows : H.ds = H.F.bank.codes i) (idn' : Bilinear.BaseIdentity H.recipe.formula)
:
  IsTwin (bodyP Tf Tp Tc Taff Tpay Tread) 64
    (fun xs m => ∃ _ : Unit, xs = frontArgs H aK aU ++ pubArgs C₀ n p i ∧ FrontHeap H aK aU m)
    (fun _ _ =>
      let b := H.base + H.front.length + (SubcubicFile.payGates H).length
      let K := AssembledBit.K (final C₀ n p)
      let read := RecordDispatchKinds.mux b (tagPins (final C₀ n p) (exponent C₀ n p) (i+1)) (SubcubicFile.payPins H)
      encGtL H.front ++ (encGtL (SubcubicFile.payGates H) ++ (encGtL read.code ++
        ([(H.active : ℤ), (H.flag : ℤ), (K : ℤ)] ++ (encL H.winner ++ ([(K : ℤ)] ++
          (encL ((List.range K).map fun t => b + 18*K + 2 + 3*t) ++ ([(H.fullChild.length : ℤ)] ++ encL H.fullChild)))))))) (fun _ => c * (frontWork H + 1) + tailWork C₀ n p i c (jpay + 2))
    fun _ =>
    (frontNum H + width (final C₀ n p) (exponent C₀ n p) (i + 1) + (SubcubicFile.bodies R i).code.length +
              c * (frontWork H + 1) +
            tailWork C₀ n p i c (jpay + 2)).size +
        frontLit H +
      c * (tailSmall C₀ n p i + 1) := by
  -- the frame is now a variable
  obtain ⟨NB, hNB⟩ : ∃ NB, NB = frontNum H + width (final C₀ n p) (exponent C₀ n p) (i+1) +
      (SubcubicFile.bodies R i).code.length + c * (frontWork H + 1) + tailWork C₀ n p i c (jpay + 2) :=
    ⟨_, rfl⟩
  rw [← hNB]
  have hct : ComplexWireChain.Certified H.F.K := hok.cert
  have hwin : H.winner.length = AssembledBit.K (final C₀ n p) := winner_length H hi hct
  have hpinsL : ∀ j, (SubcubicFile.payPins H j).length = AssembledBit.K (final C₀ n p) :=
    payPins_length H hi hct idn' hrows hok.perm
  obtain ⟨htake, htagl⟩ := tag_take (dim (final C₀ n p) (i+1)) (AssembledBit.W (final C₀ n p))
    (exponent C₀ n p (i+1)) (W_ge _)
  have hv1e : encL (portList H) = [((H.base + H.front.length : ℕ) : ℤ), (H.active : ℤ), (H.flag : ℤ)] ++
      encL H.winner ++ encL H.fullChild := by
    simp only [portList, encL, List.map_append, List.map_cons, List.map_nil]
  have hv3p : encPerm (H.F.bank.perm i) =
      encL ((List.range (dim (final C₀ n p) i)).map fun t => (final C₀ n p).drop (i+1) + 1 * t) ++
        encL ((List.range ((final C₀ n p).drop (i+1))).map fun t => 0 + 1 * t) := by
    rw [show H.F.bank.perm i = GateFactor.front (final C₀ n p) i from congrFun hok.perm i, encPerm_front]
  have hq4 : (encPay8 (SubcubicFile.payPins H)).length = 8 * AssembledBit.K (final C₀ n p) := by
    rw [encPay8_eq]; simp [encL, hpinsL]; ring
  have hcode : H.front.length + (SubcubicFile.payGates H).length ≤ (SubcubicFile.bodies R i).code.length := by
    rw [fc]; simp only [List.length_append]; omega
  -- out ≤ work: the ports, the chosen array, the payload
  obtain ⟨aK0, aU0, m0, hm0⟩ := frontHeap_ex H
  have hv1W : (encL (portList H)).length ≤ Cp * frontWork H :=
    out_le_work' (hp C₀ n p i H aK0 aU0 hok) (frontArgs_length H aK0 aU0) ⟨rfl, hm0⟩
  have hv2W : (encAP H.chosen).length ≤ Cc * frontWork H :=
    out_le_work' (hc C₀ n p i H aK0 aU0 hok) (frontArgs_length H aK0 aU0) ⟨rfl, hm0⟩
  have hm4 := heapAt_self [] (encAP H.chosen ++ encPerm (H.F.bank.perm i))
  have hm4' := TW5.heapAt_drop hm4
  rw [Nat.zero_add] at hm4'
  have hv4W : (encGtL (SubcubicFile.payGates H) ++ encPay8 (SubcubicFile.payPins H)).length ≤
      tailWork C₀ n p i cpay jpay :=
    out_le_work' (hpay C₀ n p i H 0 (encAP H.chosen).length hi) (payArgs_length H _ _)
      ⟨rfl, TW5.heapAt_take hm4, hm4'⟩
  rw [hv1e] at hv1W
  simp only [List.length_append, List.length_cons, List.length_nil, encL, List.length_map,
    hwin] at hv1W
  simp only [List.length_append, encGtL_length, hq4] at hv4W
  -- the sizes
  have hS : AssembledBit.K (final C₀ n p) ≤ tailSmall C₀ n p i := by unfold tailSmall; dsimp only; omega
  have hd : dim (final C₀ n p) i + (final C₀ n p).drop (i+1) = dim (final C₀ n p) (i+1) := rfl
  have hP1 : 1 ≤ (tailSmall C₀ n p i + 1) ^ (jpay + 2) := Nat.one_le_pow _ _ (by omega)
  have hP2 : 1 ≤ (dim (final C₀ n p) (i+1) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hPd : dim (final C₀ n p) (i+1) + 2 ≤
      2 * ((dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ (jpay + 2)) := by
    have : dim (final C₀ n p) (i+1) + 1 ≤ (dim (final C₀ n p) (i+1) + 1) ^ 2 :=
      Nat.le_self_pow (by omega) _
    have := Nat.le_mul_of_pos_right ((dim (final C₀ n p) (i+1) + 1) ^ 2) hP1
    omega
  have hPS : tailSmall C₀ n p i + 1 ≤
      (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ (jpay + 2) :=
    le_trans (Nat.le_self_pow (by omega) _) (Nat.le_mul_of_pos_left _ hP2)
  have hPp : (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ jpay ≤
      (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ (jpay + 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hc200 : 200 ≤ c := by omega
  have htw := tailWork_eq C₀ n p i c (jpay + 2)
  have htwp := tailWork_eq C₀ n p i cpay jpay
  have htwm := tailWork_mono (C₀ := C₀) (n := n) (p := p) (i := i) (show cpay ≤ c by omega)
    (show jpay ≤ jpay + 2 by omega)
  have htwK : 24 * AssembledBit.K (final C₀ n p) + 11 + dim (final C₀ n p) (i+1) ≤ tailWork C₀ n p i c (jpay + 2) := by
    rw [htw]
    have := Nat.mul_le_mul_right ((dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ (jpay + 2)) hc200
    omega
  have hwB : width (final C₀ n p) (exponent C₀ n p) (i+1) = H.base := rfl
  have hN : H.base + H.front.length + (SubcubicFile.payGates H).length + 24 * AssembledBit.K (final C₀ n p) + 11
      ≤ NB := by rw [hNB, hwB]; omega
  have hBfit : ∀ Z, NB.size + frontLit H + c * (tailSmall C₀ n p i + 1) ≤ Z → ∀ v Cx, v ≤ NB → Cx ≤ c →
      v.size + Cx ≤ Z := fun Z hZ v Cx hv hC => fit_of hv hC hZ
  have hBG : ∀ Z, NB.size + frontLit H + c * (tailSmall C₀ n p i + 1) ≤ Z → ∀ Cx, Cx ≤ c →
      (frontNum H + Cx * frontWork H).size + frontLit H + Cx ≤ Z := fun Z hZ Cx hC => by
    have h1 : Cx * frontWork H ≤ c * (frontWork H + 1) :=
      le_trans (Nat.mul_le_mul_right _ hC) (Nat.mul_le_mul_left _ (by omega))
    have h3 := Nat.size_le_size (show frontNum H + Cx * frontWork H ≤ NB by rw [hNB]; omega)
    have h4 : Cx ≤ c * (tailSmall C₀ n p i + 1) := le_trans hC (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hB3 : ∀ Z, NB.size + frontLit H + c * (tailSmall C₀ n p i + 1) ≤ Z → 3 ≤ Z := fun Z hZ => by
    have : c ≤ c * (tailSmall C₀ n p i + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- the generic body twin at this level
  have G := stageB (Tf := Tf) (Tp := Tp) (Tc := Tc) (Taff := Taff) (Tpay := Tpay) (Tread := Tread) haff
    (FA := frontArgs H aK aU) (PA := pubArgs C₀ n p i) (gF := encGtL H.front) (v2 := encAP H.chosen)
    (g4 := encGtL (SubcubicFile.payGates H)) (q4 := encPay8 (SubcubicFile.payPins H))
    (gR := encGtL (RecordDispatchKinds.mux (H.base + H.front.length + (SubcubicFile.payGates H).length)
      (tagPins (final C₀ n p) (exponent C₀ n p) (i+1)) (SubcubicFile.payPins H)).code)
    (win := encL H.winner) (ch := encL H.fullChild) (FH := FrontHeap H aK aU)
    (act := (H.active : ℤ)) (flag := (H.flag : ℤ)) (base := H.base + H.front.length)
    (K := AssembledBit.K (final C₀ n p)) (cl := H.fullChild.length)
    (PG := (SubcubicFile.payGates H).length) (di := dim (final C₀ n p) i)
    (dr := (final C₀ n p).drop (i+1))
    (B := NB.size + frontLit H + c * (tailSmall C₀ n p i + 1)) (N := NB)
    (W := c * (frontWork H + 1) + tailWork C₀ n p i c (jpay + 2))
    (frontArgs_length H aK aU) (pubArgs_length C₀ n p i) rfl rfl rfl
    (fun _ _ _ ht h => ⟨heapAt_grow ht h.1, heapAt_grow ht h.2⟩)
    (hf C₀ n p i H aK aU hok)
    ((hp C₀ n p i H aK aU hok).mono (fun _ _ _ h => h) (fun _ _ _ _ => hv1e) (fun _ => le_rfl)
      (fun _ => le_rfl))
    (hc C₀ n p i H aK aU hok)
    (by simp [encL, hwin]) (by simp [encL]) (encGtL_length _) hq4
    (fun aC aπ => by
      have h := hpay C₀ n p i H aC aπ hi
      rw [hv3p] at h
      exact h)
    (fun aR aZ => (hread (H.base + H.front.length + (SubcubicFile.payGates H).length)
        (AssembledBit.K (final C₀ n p)) (tagPins (final C₀ n p) (exponent C₀ n p) (i+1))
        (SubcubicFile.payPins H) aR aZ htagl hpinsL).mono
      (fun _ _ _ hx => ⟨hx.1, hx.2.1, by
        have e : (tagPins (final C₀ n p) (exponent C₀ n p) (i+1)).take 3 = [2, 3, 4] := htake
        rw [e]
        exact hx.2.2⟩) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl))
    hB3 (fun Z hZ => lt_two_pow_of_size_le (by omega)) hN
    (fun Z hZ => hBG Z hZ Cf (by omega)) (fun Z hZ => hBG Z hZ Cp (by omega))
    (fun Z hZ => hBG Z hZ Cc (by omega))
    (fun Z hZ => hBfit Z hZ _ _ (by rw [hNB]; omega) (by omega))
    (fun Z hZ => hBfit Z hZ _ _ (by rw [hNB]; omega) (by omega))
    (fun Z hZ => by
      have h2 : cpay * (tailSmall C₀ n p i + 1) ≤ c * (tailSmall C₀ n p i + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 := Nat.size_le_size (show H.base + H.front.length + tailWork C₀ n p i cpay jpay ≤ NB by
        rw [hNB, hwB]; omega)
      omega)
    (fun Z hZ => hBfit Z hZ _ _ (by omega) (by omega))
    (fun Z hZ => hBfit Z hZ _ _ (by omega) (by omega))
    (by
      have := cost_arith (Cf := Cf) (Cp := Cp) (Cc := Cc) (Caff := Caff) (cpay := cpay) (cread := cread)
        (fw := frontWork H) (K := AssembledBit.K (final C₀ n p)) (cl := H.fullChild.length)
        (v2 := (encAP H.chosen).length) (di := dim (final C₀ n p) i) (dr := (final C₀ n p).drop (i+1))
        (PG := (SubcubicFile.payGates H).length)
        (P := (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ (jpay + 2))
        (Pp := (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ jpay)
        (by omega) hv2W (le_of_le_of_eq hv4W htwp) hPp (by omega) (by omega)
      rw [htw, htwp, hc_def]
      linarith [this])
  exact G


end BodyTwin
end RandomSubcubic
end LinearQuerySynthesis
