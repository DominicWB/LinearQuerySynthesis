import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.Prog
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`ben_facts`, `fB`, `lB`, `length_lB`, `benS`, `benQ`, ...). -/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW10L Elem Elem.GenQ SLC Refined Refined.LX Refined.RS TwinRC

namespace TW10

/-! ### Lengths and small arithmetic -/

export _root_.LinearQuerySynthesis.TwinRC (length_encGtL)

export _root_.LinearQuerySynthesis.TwinRC (length_tbl)

export _root_.LinearQuerySynthesis.TwinLX.TW9 (length_encL)

export _root_.LinearQuerySynthesis.TwinRC (length_encPr)

/-- **The work bound**: every term of the composed work below `200 X² N³`. -/
theorem ben_facts {CL CO CW CB n Wd m G L g : ℕ} (hW : 1 ≤ Wd)
    (hg : 3 * g ≤ CL * (n + L + 1) * (Wd + 1) ^ 2) :
    CL * (n + L + 1) * (Wd + 1) ^ 2 + 21 * g + CO * (n + L + m + 1) * (Wd + 1) ^ 2 + 40 * m +
      CW * (n * Wd + g + 1) + 7 * (n * Wd) + 7 * g + CB * (g + m + 1) + 100 ≤
    200 * (1 + CL + CO + CW + CB) ^ 2 * (n * Wd + Wd + m + G + L + 1) ^ 3 := by
  have hn : n ≤ n * Wd := Nat.le_mul_of_pos_right n hW
  have h2 : (Wd + 1) ^ 2 ≤ (n * Wd + Wd + m + G + L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hP1 : (n + L + 1) * (Wd + 1) ^ 2 ≤ (n * Wd + Wd + m + G + L + 1) ^ 3 := by
    calc (n + L + 1) * (Wd + 1) ^ 2
        ≤ (n * Wd + Wd + m + G + L + 1) * (n * Wd + Wd + m + G + L + 1) ^ 2 :=
          Nat.mul_le_mul (by omega) h2
      _ = _ := by ring
  have hP2 : (n + L + m + 1) * (Wd + 1) ^ 2 ≤ (n * Wd + Wd + m + G + L + 1) ^ 3 := by
    calc (n + L + m + 1) * (Wd + 1) ^ 2
        ≤ (n * Wd + Wd + m + G + L + 1) * (n * Wd + Wd + m + G + L + 1) ^ 2 :=
          Nat.mul_le_mul (by omega) h2
      _ = _ := by ring
  have hNb : n * Wd + Wd + m + G + L + 1 ≤ (n * Wd + Wd + m + G + L + 1) ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  rw [Nat.mul_assoc 200]
  generalize (n * Wd + Wd + m + G + L + 1) ^ 3 = P at hP1 hP2 hNb ⊢
  have hL : CL * (n + L + 1) * (Wd + 1) ^ 2 ≤ CL * P := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hP1
  have hO : CO * (n + L + m + 1) * (Wd + 1) ^ 2 ≤ CO * P := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hP2
  have hgP : g ≤ CL * P := by omega
  have hWW : CW * (n * Wd + g + 1) ≤ CW * P + CW * (CL * P) := by
    rw [show n * Wd + g + 1 = (n * Wd + 1) + g by ring, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ hgP)
  have hBB : CB * (g + m + 1) ≤ CB * (CL * P) + CB * P := by
    rw [show g + m + 1 = g + (m + 1) by ring, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hgP) (Nat.mul_le_mul_left _ (by omega))
  have hX : P + CL * P + CO * P + CW * P + CB * P + CW * (CL * P) + CB * (CL * P) ≤
      (1 + CL + CO + CW + CB) ^ 2 * P := by
    nlinarith [Nat.zero_le (CL * P), Nat.zero_le (CO * P), Nat.zero_le (CW * P), Nat.zero_le (CB * P),
      Nat.zero_le (CL * CL * P), Nat.zero_le (CO * CO * P), Nat.zero_le (CW * CW * P),
      Nat.zero_le (CB * CB * P), Nat.zero_le (CL * CO * P), Nat.zero_le (CO * CW * P),
      Nat.zero_le (CO * CB * P), Nat.zero_le (CW * CB * P)]
  omega

/-! ### The slots -/

/-- The numbering of the word wires. -/
def fB {W : Type*} {Wd K n G : ℕ} (inW : Fin (n * K) ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (ν : W → ℕ) : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ :=
  Sum.elim (fun d => ν (inW d)) (Sum.elim (fun p => ν (pad p)) (fun g => ν (work g)))

/-- The pairs of the numbered Bennett circuit. -/
def lB {W : Type*} (Wd n : ℕ) (xs : List LE) {m : ℕ} (o : Fin m → ℕ × ℕ) (outW : Fin m ↪ W)
    (ν : W → ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun j => (lpo Wd n xs (o j), ν (outW j))

theorem length_lB {W : Type*} (Wd n : ℕ) (xs : List LE) {m : ℕ} (o : Fin m → ℕ × ℕ)
    (outW : Fin m ↪ W) (ν : W → ℕ) : (lB Wd n xs o outW ν).length = m := by
  simp [lB]

/-- **The 28 bound values of `benP`.** -/
def benS {W : Type*} (Wd K n m G : ℕ) (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xs : List LE)
    (o : Fin m → ℕ × ℕ) (ν : W → ℕ) (aD aP aW aO aX aQ : ℕ) : List Slot :=
  [.val Wd, .val K, .val n, .val m, .val G, .val ((ν dflt : ℕ) : ℤ),
    .adr aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))),
    .adr aP (encL ((List.finRange n).flatMap fun i =>
      (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))),
    .adr aW (encL (List.ofFn fun g : Fin G => ν (work g))),
    .adr aO (encL (List.ofFn fun j : Fin m => ν (outW j))),
    .adr aX (encLEs xs), .val (encLEs xs).length, .adr aQ (TwinRC.encPr (List.ofFn o)),
    .val ((n * Wd : ℕ) : ℤ),
    .val (encGtL (lwcirc Wd n (lletsProg n xs))).length, .any,
    .tab (encGtL (lwcirc Wd n (lletsProg n xs))) 0,
    .val ((lwcirc Wd n (lletsProg n xs)).length : ℤ),
    .val ((n * Wd + (lwcirc Wd n (lletsProg n xs)).length : ℕ) : ℤ),
    .val (encL ((List.ofFn o).map (lpo Wd n xs))).length, .any,
    .tab (encL ((List.ofFn o).map (lpo Wd n xs))) 0,
    .val (TwinRC.encPr (lB Wd n xs o outW ν)).length, .any, .tab (TwinRC.encPr (lB Wd n xs o outW ν)) 0,
    .val (tbl (n * Wd + (lwcirc Wd n (lletsProg n xs)).length)
      (lwordPos Wd K (fB inW pad work ν) (ν dflt))).length, .any,
    .tab (tbl (n * Wd + (lwcirc Wd n (lletsProg n xs)).length)
      (lwordPos Wd K (fB inW pad work ν) (ν dflt))) 0]

/-- The hypotheses of `lwordBen_twin` the steps use. -/
def benQ (Wd n : ℕ) (xs : List LE) {m : ℕ} (o : Fin m → ℕ × ℕ) : Prop :=
  LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q, (o q).1 < n + xs.length ∧ (o q).2 < Wd


/-! ### The core -/

/-- **`benP` is a twin** of the Bennett circuit of the numbered wire map, from the component
twins. -/
theorem ben_core {TL TO TW TB : LProg} {CL CO CW CB : ℕ}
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
    (hB : ∀ (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (l : List (ℕ × ℕ)) (aP aG aL : ℕ),
      IsTwin TB 6 (fun xs m => xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ), (aL : ℤ),
          (l.length : ℤ)] ∧ HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧
          HeapAt m aL (TwinRC.encPr l) ∧ WF k gs ∧ k + gs.length ≤ N ∧ ∀ o ∈ l, o.1 < N)
        (fun _ _ => encC (RCirc.lower (bennett pos k gs l)))
        (fun _ => CB * (gs.length + l.length + 1)) (fun _ => CB))
    {W : Type*} (Wd K n m G : ℕ) (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xs : List LE)
    (o : Fin m → ℕ × ℕ) (ν : W → ℕ) (aD aP aW aO aX aQ : ℕ) :
    IsTwin (benP TL TO TW TB) 13
      (fun ys M => benQ Wd n xs o ∧
        SlotsOK ((benS Wd K n m G inW outW pad work dflt xs o ν aD aP aW aO aX aQ).take 13) ys M)
      (fun _ _ => encC (RCirc.lower (bennett (lwordPos Wd K (fB inW pad work ν) (ν dflt)) (n * Wd)
        (lwcirc Wd n (lletsProg n xs)) (lB Wd n xs o outW ν))))
      (fun _ => 200 * (1 + CL + CO + CW + CB) ^ 2 *
        (n * Wd + Wd + m + G + (encLEs xs).length + 1) ^ 3)
      (fun _ => CL + CO + CW + CB + 5) := by
  set S := benS Wd K n m G inW outW pad work dflt xs o ν aD aP aW aO aX aQ with hS
  set Q := benQ Wd n xs o with hQ
  have hBc5 : 5 ≤ CL + CO + CW + CB + 5 := by omega
  -- (28) the Bennett circuit
  have cB := twin_call_slot (Q := Q) (S := S.take 28) (d := 28)
    (args := [.var 13, .var 27, .var 16, .var 17, .var 24, .var 3])
    (TW10L.IsTwin.exists (α := ℕ × ℕ × ℕ) fun p =>
      hB (lwordPos Wd K (fB inW pad work ν) (ν dflt)) (n * Wd + (lwcirc Wd n (lletsProg n xs)).length)
        (n * Wd) (lwcirc Wd n (lletsProg n xs)) (lB Wd n xs o outW ν) p.1 p.2.1 p.2.2)
    rfl (by simp [Atom.WS])
    (fun ys mm _ hq h => by
      have e13 := slot_val h (j := 13) rfl
      obtain ⟨a27, e27, h27⟩ := slot_tab h (j := 27) rfl
      obtain ⟨a16, e16, h16⟩ := slot_tab h (j := 16) rfl
      have e17 := slot_val h (j := 17) rfl
      obtain ⟨a24, e24, h24⟩ := slot_tab h (j := 24) rfl
      have e3 := slot_val h (j := 3) rfl
      refine ⟨(a27, a16, a24), ?_, h27, h16, h24, TW4.lletsCirc_wf hq.2.1 hq.1, le_rfl, ?_⟩
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e13, e27, e16, e17, e24, e3,
          Nat.add_zero, length_lB]
      · intro q hqm
        simp only [lB, List.mem_ofFn] at hqm
        obtain ⟨j, rfl⟩ := hqm
        exact TW4.lpo_lt hq.2.1 hq.1 (hq.2.2 j).1)
    (by omega) (by simp [Atom.lmax]) hBc5
  -- (25) the wire map
  have cW := twin_call_slot (Q := Q) (S := S.take 25) (d := 25)
    (args := [.var 0, .var 1, .var 2, .var 4, .var 18, .var 5, .var 6, .var 7, .var 8])
    (hW Wd K n G (n * Wd + (lwcirc Wd n (lletsProg n xs)).length) (fB inW pad work ν) (ν dflt)
      aD aP aW)
    rfl (by simp [Atom.WS])
    (fun ys mm _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      have e4 := slot_val h (j := 4) rfl
      have e18 := slot_val h (j := 18) rfl
      have e5 := slot_val h (j := 5) rfl
      obtain ⟨e6, h6⟩ := slot_adr h (j := 6) rfl
      obtain ⟨e7, h7⟩ := slot_adr h (j := 7) rfl
      obtain ⟨e8, h8⟩ := slot_adr h (j := 8) rfl
      refine ⟨?_, h6, h7, h8⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e0, e1, e2, e4, e18, e5, e6, e7, e8])
    (by omega) (by simp [Atom.lmax]) hBc5
  have mW := twin_mat_slotV (S := S.take 25) cW cB
  -- (22) the pair list
  have cZ := twin_call_slot (Q := Q) (S := S.take 22) (d := 22)
    (args := [.var 21, .var 9, .var 3])
    (TW10L.IsTwin.exists (α := ℕ) fun a =>
      (zip_twin (encL ((List.ofFn o).map (lpo Wd n xs))) (encL (List.ofFn fun j : Fin m => ν (outW j)))
        a aO (by simp [encL])).mono (fun _ _ _ h => h)
        (fun _ _ _ _ => by
          show _ = TwinRC.encPr (lB Wd n xs o outW ν)
          rw [lB, encPr_ofFn, List.map_ofFn]
          simp [encL])
        (fun _ => le_rfl) (fun _ => le_rfl))
    rfl (by simp [Atom.WS])
    (fun ys mm _ _ h => by
      obtain ⟨a21, e21, h21⟩ := slot_tab h (j := 21) rfl
      obtain ⟨e9, h9⟩ := slot_adr h (j := 9) rfl
      have e3 := slot_val h (j := 3) rfl
      refine ⟨a21, ?_, h21, h9⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e21, e9, e3, Nat.add_zero, length_encL,
        List.length_map, List.length_ofFn])
    (by omega) (by simp [Atom.lmax]) hBc5
  have mZ := twin_mat_slotV (S := S.take 22) cZ mW
  -- (19) the output wires
  have cO := twin_call_slot (Q := Q) (S := S.take 19) (d := 19)
    (args := [.var 0, .var 2, .var 10, .var 11, .var 12, .var 3])
    (hO Wd n xs (List.ofFn o) aX aQ)
    rfl (by simp [Atom.WS])
    (fun ys mm _ hq h => by
      have e0 := slot_val h (j := 0) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e10, h10⟩ := slot_adr h (j := 10) rfl
      have e11 := slot_val h (j := 11) rfl
      obtain ⟨e12, h12⟩ := slot_adr h (j := 12) rfl
      have e3 := slot_val h (j := 3) rfl
      refine ⟨?_, h10, h12, hq.1, hq.2.1, ?_⟩
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e0, e2, e10, e11, e12, e3,
          List.length_ofFn]
      · intro q hqm
        simp only [List.mem_ofFn] at hqm
        obtain ⟨j, rfl⟩ := hqm
        exact hq.2.2 j)
    (by omega) (by simp [Atom.lmax]) hBc5
  have mO := twin_mat_slotV (S := S.take 19) cO mZ
  -- (18) N, (17) |gs|
  have b18 := twin_bind_slotW (S := S.take 18)
    (s := .val ((n * Wd + (lwcirc Wd n (lletsProg n xs)).length : ℕ) : ℤ))
    .add (a := .var 13) (b := .var 17) (by simp [Atom.WS]) (by simp [Atom.WS]) mO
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
      exact TwinRC.div3 _)
    (fun Z ys mm _ _ h _ _ h1 => by
      have e14 := slot_val h (j := 14) rfl
      simp only [Atom.ev, e14, length_encGtL]
      rw [TwinRC.div3]
      refine fit_of_le ?_ h1
      simp only [length_tbl]
      omega)
  -- (14) the compiled circuit
  have cL := twin_call_slot (Q := Q) (S := S.take 14) (d := 14)
    (args := [.var 0, .var 2, .var 10, .var 11])
    (hL Wd n xs aX)
    rfl (by simp [Atom.WS])
    (fun ys mm _ hq h => by
      have e0 := slot_val h (j := 0) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e10, h10⟩ := slot_adr h (j := 10) rfl
      have e11 := slot_val h (j := 11) rfl
      refine ⟨?_, h10, hq.1, hq.2.1⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e0, e2, e10, e11])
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
  have hf := ben_facts (CO := CO) (CW := CW) (CB := CB) (m := m) (G := G) hq.2.1 hg
  simp only [length_tbl, length_encGtL, length_encL, length_encPr, length_lB, List.length_map,
    List.length_ofFn]
  omega

end TW10

end TwinLX

end LinearQuerySynthesis
