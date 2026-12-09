import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.BenPf
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`ph_facts`, `phS`, `phQ`, `ph_core`). -/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW10L Elem Elem.GenQ SLC Refined Refined.LX Refined.RS TwinRC

namespace TW10

/-- **The work bound** of `phP`. -/
theorem ph_facts {CL CO CW CP n Wd G L g : ℕ} (hW : 1 ≤ Wd)
    (hg : 3 * g ≤ CL * (n + L + 1) * (Wd + 1) ^ 2) :
    CL * (n + L + 1) * (Wd + 1) ^ 2 + 21 * g + CO * (n + L + 1 + 1) * (Wd + 1) ^ 2 +
      CW * (n * Wd + g + 1) + 7 * (n * Wd) + 7 * g + CP * (g + 1) + 100 ≤
    200 * (1 + CL + CO + CW + CP) ^ 2 * (n * Wd + Wd + G + L + 1) ^ 3 := by
  have hn : n ≤ n * Wd := Nat.le_mul_of_pos_right n hW
  have h2 : (Wd + 1) ^ 2 ≤ (n * Wd + Wd + G + L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hP1 : (n + L + 1) * (Wd + 1) ^ 2 ≤ (n * Wd + Wd + G + L + 1) ^ 3 := by
    calc (n + L + 1) * (Wd + 1) ^ 2
        ≤ (n * Wd + Wd + G + L + 1) * (n * Wd + Wd + G + L + 1) ^ 2 := Nat.mul_le_mul (by omega) h2
      _ = _ := by ring
  have hP2 : (n + L + 1 + 1) * (Wd + 1) ^ 2 ≤ (n * Wd + Wd + G + L + 1) ^ 3 := by
    calc (n + L + 1 + 1) * (Wd + 1) ^ 2
        ≤ (n * Wd + Wd + G + L + 1) * (n * Wd + Wd + G + L + 1) ^ 2 := Nat.mul_le_mul (by omega) h2
      _ = _ := by ring
  have hNb : n * Wd + Wd + G + L + 1 ≤ (n * Wd + Wd + G + L + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  rw [Nat.mul_assoc 200]
  generalize (n * Wd + Wd + G + L + 1) ^ 3 = P at hP1 hP2 hNb ⊢
  have hL : CL * (n + L + 1) * (Wd + 1) ^ 2 ≤ CL * P := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hP1
  have hO : CO * (n + L + 1 + 1) * (Wd + 1) ^ 2 ≤ CO * P := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hP2
  have hgP : g ≤ CL * P := by omega
  have hWW : CW * (n * Wd + g + 1) ≤ CW * P + CW * (CL * P) := by
    rw [show n * Wd + g + 1 = (n * Wd + 1) + g by ring, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ hgP)
  have hPP : CP * (g + 1) ≤ CP * (CL * P) + CP * P := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hgP) (Nat.le_mul_of_pos_right _ (by omega))
  have hX : P + CL * P + CO * P + CW * P + CP * P + CW * (CL * P) + CP * (CL * P) ≤
      (1 + CL + CO + CW + CP) ^ 2 * P := by
    nlinarith [Nat.zero_le (CL * P), Nat.zero_le (CO * P), Nat.zero_le (CW * P), Nat.zero_le (CP * P),
      Nat.zero_le (CL * CL * P), Nat.zero_le (CO * CO * P), Nat.zero_le (CW * CW * P),
      Nat.zero_le (CP * CP * P), Nat.zero_le (CL * CO * P), Nat.zero_le (CO * CW * P),
      Nat.zero_le (CO * CP * P), Nat.zero_le (CW * CP * P)]
  omega

/-- **The 29 bound values of `phP`.** -/
def phS {W : Type*} (Wd K n G : ℕ) (inW : Fin (n * K) ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (dflt a : W) (xs : List LE) (o : ℕ × ℕ) (ν : W → ℕ) (aD aP aW aX : ℕ) :
    List Slot :=
  [.val Wd, .val K, .val n, .val G, .val ((ν dflt : ℕ) : ℤ), .val ((ν a : ℕ) : ℤ),
    .adr aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))),
    .adr aP (encL ((List.finRange n).flatMap fun i =>
      (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))),
    .adr aW (encL (List.ofFn fun g : Fin G => ν (work g))),
    .adr aX (encLEs xs), .val (encLEs xs).length, .val (o.1 : ℤ), .val (o.2 : ℤ),
    .val ((n * Wd : ℕ) : ℤ),
    .val (encGtL (lwcirc Wd n (lletsProg n xs))).length, .any,
    .tab (encGtL (lwcirc Wd n (lletsProg n xs))) 0,
    .val ((lwcirc Wd n (lletsProg n xs)).length : ℤ),
    .val ((n * Wd + (lwcirc Wd n (lletsProg n xs)).length : ℕ) : ℤ),
    .val (TwinRC.encPr [o]).length, .any, .tab (TwinRC.encPr [o]) 0,
    .val (encL ([o].map (lpo Wd n xs))).length, .any, .tab (encL ([o].map (lpo Wd n xs))) 0,
    .val (lpo Wd n xs o : ℤ),
    .val (tbl (n * Wd + (lwcirc Wd n (lletsProg n xs)).length)
      (lwordPos Wd K (fB inW pad work ν) (ν dflt))).length, .any,
    .tab (tbl (n * Wd + (lwcirc Wd n (lletsProg n xs)).length)
      (lwordPos Wd K (fB inW pad work ν) (ν dflt))) 0]

/-- The hypotheses of `lwordPhaseC_twin` the steps use. -/
def phQ (Wd n : ℕ) (xs : List LE) (o : ℕ × ℕ) : Prop :=
  LLetsOK xs n ∧ 1 ≤ Wd ∧ o.1 < n + xs.length ∧ o.2 < Wd

/-- **`phP` is a twin** of the phase circuit of the numbered wire map, from the component twins. -/
theorem ph_core {TL TO TW TP : LProg} {CL CO CW CP : ℕ}
    (hL : ∀ (W nIn : ℕ) (xs : List LE) (a : ℕ),
      IsTwin TL 4 (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧
          HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn ∧ 1 ≤ W)
        (fun _ _ => encGtL (lwcirc W nIn (lletsProg nIn xs)))
        (fun _ => CL * (nIn + (encLEs xs).length + 1) * (W + 1) ^ 2) (fun _ => CL))
    (hO : ∀ (Wd n : ℕ) (xs : List LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TO 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ),
          (aO : ℤ), (o.length : ℤ)] ∧ HeapAt m a (encLEs xs) ∧ HeapAt m aO (TwinRC.encPr o) ∧
          LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (lpo Wd n xs)))
        (fun _ => CO * (n + (encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CO))
    (hW : ∀ (Wd K n G N : ℕ) (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ)
      (dflt aD aP aW : ℕ),
      IsTwin TW 9 (fun ys m => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ), (N : ℤ), (dflt : ℤ),
          (aD : ℤ), (aP : ℤ), (aW : ℤ)] ∧
          HeapAt m aD (encL (List.ofFn fun d : Fin (n * K) => f (.inl d))) ∧
          HeapAt m aP (encL ((List.finRange n).flatMap fun i =>
            (List.finRange (Wd - K)).map fun j => f (.inr (.inl (i, j))))) ∧
          HeapAt m aW (encL (List.ofFn fun g : Fin G => f (.inr (.inr g)))))
        (fun _ _ => tbl N (lwordPos Wd K f dflt)) (fun _ => CW * (N + 1)) (fun _ => CW))
    (hP : ∀ (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (o a aP aG : ℕ),
      IsTwin TP 6 (fun xs m => xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ), (o : ℤ), (a : ℤ)] ∧
          HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧ WF k gs ∧ k + gs.length ≤ N ∧ o < N)
        (fun _ _ => encC (phaseC pos k gs o a))
        (fun _ => CP * (gs.length + 1)) (fun _ => CP))
    {W : Type*} (Wd K n G : ℕ) (inW : Fin (n * K) ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (dflt a : W) (xs : List LE) (o : ℕ × ℕ) (ν : W → ℕ) (aD aP aW aX : ℕ) :
    IsTwin (phP TL TO TW TP) 13
      (fun ys M => phQ Wd n xs o ∧
        SlotsOK ((phS Wd K n G inW pad work dflt a xs o ν aD aP aW aX).take 13) ys M)
      (fun _ _ => encC (phaseC (lwordPos Wd K (fB inW pad work ν) (ν dflt)) (n * Wd)
        (lwcirc Wd n (lletsProg n xs)) (lpo Wd n xs o) (ν a)))
      (fun _ => 200 * (1 + CL + CO + CW + CP) ^ 2 * (n * Wd + Wd + G + (encLEs xs).length + 1) ^ 3)
      (fun _ => CL + CO + CW + CP + 5) := by
  set S := phS Wd K n G inW pad work dflt a xs o ν aD aP aW aX with hS
  set Q := phQ Wd n xs o with hQ
  have hBc5 : 5 ≤ CL + CO + CW + CP + 5 := by omega
  -- (29) the phase circuit
  have cP := twin_call_slot (Q := Q) (S := S.take 29) (d := 29)
    (args := [.var 13, .var 28, .var 16, .var 17, .var 25, .var 5])
    (TW10L.IsTwin.exists (α := ℕ × ℕ) fun p =>
      hP (lwordPos Wd K (fB inW pad work ν) (ν dflt)) (n * Wd + (lwcirc Wd n (lletsProg n xs)).length)
        (n * Wd) (lwcirc Wd n (lletsProg n xs)) (lpo Wd n xs o) (ν a) p.1 p.2)
    rfl (by simp [Atom.WS])
    (fun ys mm _ hq h => by
      have e13 := slot_val h (j := 13) rfl
      obtain ⟨a28, e28, h28⟩ := slot_tab h (j := 28) rfl
      obtain ⟨a16, e16, h16⟩ := slot_tab h (j := 16) rfl
      have e17 := slot_val h (j := 17) rfl
      have e25 := slot_val h (j := 25) rfl
      have e5 := slot_val h (j := 5) rfl
      refine ⟨(a28, a16), ?_, h28, h16, TW4.lletsCirc_wf hq.2.1 hq.1, le_rfl,
        TW4.lpo_lt hq.2.1 hq.1 hq.2.2.1⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e13, e28, e16, e17, e25, e5,
        Nat.add_zero])
    (by omega) (by simp [Atom.lmax]) hBc5
  -- (26) the wire map
  have cW := twin_call_slot (Q := Q) (S := S.take 26) (d := 26)
    (args := [.var 0, .var 1, .var 2, .var 3, .var 18, .var 4, .var 6, .var 7, .var 8])
    (hW Wd K n G (n * Wd + (lwcirc Wd n (lletsProg n xs)).length) (fB inW pad work ν) (ν dflt)
      aD aP aW)
    rfl (by simp [Atom.WS])
    (fun ys mm _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      have e3 := slot_val h (j := 3) rfl
      have e18 := slot_val h (j := 18) rfl
      have e4 := slot_val h (j := 4) rfl
      obtain ⟨e6, h6⟩ := slot_adr h (j := 6) rfl
      obtain ⟨e7, h7⟩ := slot_adr h (j := 7) rfl
      obtain ⟨e8, h8⟩ := slot_adr h (j := 8) rfl
      refine ⟨?_, h6, h7, h8⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e0, e1, e2, e3, e18, e4, e6, e7, e8])
    (by omega) (by simp [Atom.lmax]) hBc5
  have mW := twin_mat_slotV (S := S.take 26) cW cP
  -- (25) the output wire, read back
  have g25 := twin_hget_slot (S := S.take 25) (s := .val (lpo Wd n xs o : ℤ)) (a := .var 24)
    (by simp [Atom.WS]) mW
    (fun ys mm _ _ h => by
      obtain ⟨a24, e24, h24⟩ := slot_tab h (j := 24) rfl
      have hl : 0 < (encL ([o].map (lpo Wd n xs))).length := by simp [encL]
      simp only [Atom.ev, e24, Nat.add_zero, Int.toNat_natCast]
      refine ⟨?_, by simpa using heapAt_lt h24 hl⟩
      show mm.heap.getD a24 0 = (lpo Wd n xs o : ℤ)
      simpa [encL] using heapAt_get h24 hl)
  -- (22) the output wire list
  have cO := twin_call_slot (Q := Q) (S := S.take 22) (d := 22)
    (args := [.var 0, .var 2, .var 9, .var 10, .var 21, .lit 1])
    (TW10L.IsTwin.exists (α := ℕ) fun aq => hO Wd n xs [o] aX aq)
    rfl (by simp [Atom.WS])
    (fun ys mm _ hq h => by
      have e0 := slot_val h (j := 0) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e9, h9⟩ := slot_adr h (j := 9) rfl
      have e10 := slot_val h (j := 10) rfl
      obtain ⟨a21, e21, h21⟩ := slot_tab h (j := 21) rfl
      refine ⟨a21, ?_, h9, h21, hq.1, hq.2.1, ?_⟩
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e0, e2, e9, e10, e21, Nat.add_zero,
          List.length_singleton, Nat.cast_one]
      · intro q hqm
        simp only [List.mem_singleton] at hqm
        subst hqm
        exact hq.2.2)
    (by omega) (by simp [Atom.lmax]) hBc5
  have mO := twin_mat_slotV (S := S.take 22) cO g25
  -- (19) the pair `o` to the heap
  have cQ : IsTwin (outsP [.var 11, .var 12]) 19 (fun ys m => Q ∧ SlotsOK (S.take 19) ys m)
      (fun _ _ => TwinRC.encPr [o]) (fun _ => 2 * [Atom.var 11, Atom.var 12].length)
      (fun _ => CL + CO + CW + CP + 5) :=
    (isTwin_outs (k := 19) (pre := fun ys m => Q ∧ SlotsOK (S.take 19) ys m)
      (B := fun _ => CL + CO + CW + CP + 5) [.var 11, .var 12] (by simp [Atom.WS])
      (fun _ _ _ x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> trivial)).mono (fun _ _ _ h => h)
      (fun ys mm _ hp => by
        have e11 := slot_val hp.2 (j := 11) rfl
        have e12 := slot_val hp.2 (j := 12) rfl
        simp only [List.map_cons, List.map_nil, Atom.ev, e11, e12, TwinRC.encPr, List.flatMap_cons,
          List.flatMap_nil, List.append_nil])
      (fun _ => le_rfl) (fun _ => le_rfl)
  have mQ := twin_mat_slotV (S := S.take 19) cQ mO
  -- (18) N, (17) |gs|
  have b18 := twin_bind_slotW (S := S.take 18)
    (s := .val ((n * Wd + (lwcirc Wd n (lletsProg n xs)).length : ℕ) : ℤ))
    .add (a := .var 13) (b := .var 17) (by simp [Atom.WS]) (by simp [Atom.WS]) mQ
    (fun ys mm _ _ h => by
      have e13 := slot_val h (j := 13) rfl
      have e17 := slot_val h (j := 17) rfl
      simp only [Slot.ok, Atom.ev, e13, e17, Op.app]
      push_cast; ring)
    (fun Z ys mm _ _ h _ _ h1 => by
      have e13 := slot_val h (j := 13) rfl
      have e17 := slot_val h (j := 17) rfl
      simp only [Atom.ev, e13, e17, Op.app]
      rw [← Nat.cast_add]
      refine fit_of_le ?_ h1
      simp only [length_tbl]
      omega)
  have b17 := twin_bind_slotW (S := S.take 17)
    (s := .val ((lwcirc Wd n (lletsProg n xs)).length : ℤ))
    .div (a := .var 14) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) b18
    (fun ys mm _ _ h => by
      have e14 := slot_val h (j := 14) rfl
      simp only [Slot.ok, Atom.ev, e14, length_encGtL]
      exact div3 _)
    (fun Z ys mm _ _ h _ _ h1 => by
      have e14 := slot_val h (j := 14) rfl
      simp only [Atom.ev, e14, length_encGtL]
      rw [div3]
      refine fit_of_le ?_ h1
      simp only [length_tbl]
      omega)
  -- (14) the compiled circuit
  have cL := twin_call_slot (Q := Q) (S := S.take 14) (d := 14)
    (args := [.var 0, .var 2, .var 9, .var 10])
    (hL Wd n xs aX)
    rfl (by simp [Atom.WS])
    (fun ys mm _ hq h => by
      have e0 := slot_val h (j := 0) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e9, h9⟩ := slot_adr h (j := 9) rfl
      have e10 := slot_val h (j := 10) rfl
      refine ⟨?_, h9, hq.1, hq.2.1⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e0, e2, e9, e10])
    (by omega) (by simp [Atom.lmax]) hBc5
  have mL := twin_mat_slotV (S := S.take 14) cL b17
  -- (13) n Wd
  have b13 := twin_bind_slotW (S := S.take 13) (s := .val ((n * Wd : ℕ) : ℤ))
    .mul (a := .var 2) (b := .var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) mL
    (fun ys mm _ _ h => by
      have e2 := slot_val h (j := 2) rfl
      have e0 := slot_val h (j := 0) rfl
      simp only [Slot.ok, Atom.ev, e2, e0, Op.app]
      push_cast; ring)
    (fun Z ys mm _ _ h _ _ h1 => by
      have e2 := slot_val h (j := 2) rfl
      have e0 := slot_val h (j := 0) rfl
      simp only [Atom.ev, e2, e0, Op.app]
      rw [← Nat.cast_mul]
      refine fit_of_le ?_ h1
      simp only [length_tbl]
      omega)
  refine TW10L.IsTwin.monoP b13 (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ (fun _ _ _ _ => le_rfl)
  rintro ys mm - ⟨hq, -⟩
  have hg := out_len_le (hL Wd n xs 0) (xs := [(Wd : ℤ), (n : ℤ), ((0 : ℕ) : ℤ),
    ((encLEs xs).length : ℤ)]) (m := ⟨[], encLEs xs⟩) rfl ⟨rfl, heapAt_zero _, hq.1, hq.2.1⟩ rfl
  rw [length_encGtL] at hg
  have hf := ph_facts (CO := CO) (CW := CW) (CP := CP) (G := G) hq.2.1 hg
  simp only [length_tbl, length_encGtL, length_encL, length_encPr, List.length_map,
    List.length_cons, List.length_nil, Nat.zero_add]
  omega

end TW10

end TwinLX

end LinearQuerySynthesis
