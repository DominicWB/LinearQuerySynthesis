import LinearQuerySynthesis.Consistency.TerminalRows.W5t.CapLib
set_option autoImplicit false

/-!
`WiredArrayCap.gates base w e P = link base pins (WiredOverflow.gates W (2^(e+1)) (N d))`. The core
twin `coreGP` (over `[base, W, W - 1, n, cap, u, a]`) copies to the heap, in turn, the resized words
(`capRzP`), the encoded guard expression (`encP`) and the canonical circuit (`wcircLets_twin`),
then links (`link_twin`). The top twin `capGP` computes `W = w + e + 5`, `W - 1`, `n = N d` and
`cap = 2^(e+1)` (a table of `2^t`) and calls the core.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GuardTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-- The arguments `matP` binds after copying `o` to the heap at `h`. -/
def env3 (L : List ℤ) (o : List ℤ) (h : ℕ) : List ℤ := L ++ [(o.length : ℤ), ((h + o.length : ℕ) : ℤ), (h : ℤ)]

theorem pt_mat3 {T body : LProg} {L : List ℤ} {Q : Mem → Prop} {oT ob : List ℤ} {WT BT Wb Bb : ℕ}
    (hQ : HS Q) (hT : PT T L Q oT WT BT)
    (hb : ∀ h : ℕ, PT body (env3 L oT h) (fun m => Q m ∧ HeapAt m h oT) ob Wb Bb) :
    PT (matP L.length (shiftP T L.length 1) body) L Q ob (WT + 7 * oT.length + Wb + 10) (max BT Bb) :=
  pt_mat hQ hT hb

theorem natAbs_lt_of {X Y Z K : ℕ} (hX : X ≤ Y) (hZ : Y.size + K ≤ Z) : ((X : ℕ) : ℤ).natAbs < 2 ^ Z := by
  have := lt_of_size_le hZ; simp only [Int.natAbs_natCast]; omega

/-- **The core of the guard twin** over `[base, W, W - 1, n, cap, u, a]`. -/
def coreGP (TW TL : LProg) : LProg :=
  .bind .mul (.var 3) (.var 1) <|
  matP 8 (shiftP (capRzP.call 4 8 [.var 3, .var 5, .var 1, .var 6]) 8 1) <|
  matP 11 (shiftP (encP.call 3 11 [.var 2, .var 4, .var 3]) 11 1) <|
  matP 14 (shiftP (TW.call 4 14 [.var 1, .var 3, .var 13, .var 11]) 14 1) <|
  .bind .div (.var 14) (.lit 3) <|
  TL.call 5 18 [.var 0, .var 10, .var 8, .var 16, .var 17]

/-- The arguments of the core after `n W`. -/
def gE1 (base W n cap u a : ℕ) : List ℤ :=
  [(base : ℤ), (W : ℤ), ((W - 1 : ℕ) : ℤ), (n : ℤ), (cap : ℤ), (u : ℤ), (a : ℤ)] ++ [((n * W : ℕ) : ℤ)]

/-- The work of the core. -/
def coreGW (CW CL n W g : ℕ) : ℕ :=
  1 + ((2 + n * (4 + 13 * W)) + 7 * (n * W) +
    ((18 + 98 * n) + 7 * (48 * n + 8) +
      (CW * (n + (48 * n + 8) + 1) * (W + 1) ^ 2 + 7 * (3 * g) + (1 + CL * (n * W + g + 1)) + 10) + 10) + 10)

theorem coreG_pt (TW TL : LProg) (CW CL : ℕ) (hWc : WcSpec TW CW) (hLk : LinkSpec TL CL)
    (base W n cap u a : ℕ) (f : ℕ → List ℕ) (hf : ∀ t < n, (f t).length = u) (hW2 : 2 ≤ W)
    (hcap : cap < 2 ^ (W - 1)) :
    PT (coreGP TW TL) [(base : ℤ), (W : ℤ), ((W - 1 : ℕ) : ℤ), (n : ℤ), (cap : ℤ), (u : ℤ), (a : ℤ)]
      (fun m => HeapAt m a (TermTwin.encWords n f))
      (encGtL (WiredProduct.link base ((List.range n).flatMap fun t => WiredScreen.resize (f t) W)
        (WiredOverflow.gates W cap n)))
      (coreGW CW CL n W (WiredOverflow.gates W cap n).length)
      ((base + (n * W + (WiredOverflow.gates W cap n).length)).size + CL + CW + 12) := by
  set gs := WiredOverflow.gates W cap n with hgs
  set pins := (List.range n).flatMap fun t => WiredScreen.resize (f t) W with hpins
  set oP := TermTwin.encWords n fun t => WiredScreen.resize (f t) W with hoP
  set oE := TwinLX.encLEs ([WiredOverflow.expr W cap n].map Refined.LX.LE.e) with hoE
  set oG := encGtL gs with hoG
  set Bc := (base + (n * W + gs.length)).size + CL + CW + 12 with hBc
  obtain ⟨hwf, -⟩ := cap_gates_facts W cap n hW2 hcap
  have hreads := reads_of_WF hwf
  have hpl : pins.length = n * W := flatMap_range_length _ W n (fun t _ => WiredScreen.resize_length _ _)
  have hoPe : oP = encL pins := rfl
  have hoPl : oP.length = n * W := by rw [hoPe, encL, List.length_map, hpl]
  have hoEl : oE.length = 48 * n + 8 := encLEs_cap_length W cap n
  have hoGl : oG.length = 3 * gs.length := encGtL_length gs
  have hQ0 := hs_heapAt a (TermTwin.encWords n f)
  -- the link
  have hlink : ∀ h1 h2 h3 : ℕ, PT (TL.call 5 18 [.var 0, .var 10, .var 8, .var 16, .var 17])
      (env3 (env3 (env3 (gE1 base W n cap u a) oP h1) oE h2) oG h3 ++ [((gs.length : ℕ) : ℤ)])
      (fun m => ((HeapAt m a (TermTwin.encWords n f) ∧ HeapAt m h1 oP) ∧ HeapAt m h2 oE) ∧ HeapAt m h3 oG)
      (encGtL (WiredProduct.link base pins gs)) (CL * (pins.length + gs.length + 1)) Bc := by
    intro h1 h2 h3
    refine pt_mono (pt_call (L := env3 (env3 (env3 (gE1 base W n cap u a) oP h1) oE h2) oG h3 ++ [((gs.length : ℕ) : ℤ)])
      (Q := fun m => ((HeapAt m a (TermTwin.encWords n f) ∧ HeapAt m h1 oP) ∧ HeapAt m h2 oE) ∧ HeapAt m h3 oG)
      (hLk base (n * W + gs.length) pins gs h1 h3 hreads) [.var 0, .var 10, .var 8, .var 16, .var 17] rfl
      (by simp [Atom.WS, env3, gE1]) ?_) le_rfl ?_
    · intro m hm
      refine ⟨?_, hm.1.1.2, hm.2⟩
      simp [argVals, env3, gE1, Atom.ev, hoPl, hpl]
    · simp [argsLmax, Atom.lmax, hBc]; omega
  -- the number of gates
  have h5 : ∀ h1 h2 h3 : ℕ, PT (.bind .div (.var 14) (.lit 3) (TL.call 5 18 [.var 0, .var 10, .var 8, .var 16, .var 17]))
      (env3 (env3 (env3 (gE1 base W n cap u a) oP h1) oE h2) oG h3)
      (fun m => ((HeapAt m a (TermTwin.encWords n f) ∧ HeapAt m h1 oP) ∧ HeapAt m h2 oE) ∧ HeapAt m h3 oG)
      (encGtL (WiredProduct.link base pins gs)) (1 + CL * (pins.length + gs.length + 1)) Bc := by
    intro h1 h2 h3
    refine pt_bind .div (.var 14) (.lit 3) (by simp [Atom.WS, env3, gE1]) trivial (x := ((gs.length : ℕ) : ℤ))
      ?_ (hlink h1 h2 h3) (fun Z m hB _ _ _ _ => natAbs_lt_of (Y := base + (n * W + gs.length))
        (K := CL + CW + 12) (by omega) (by omega))
    simp only [env3, gE1, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Op.app, hoGl]
    omega
  -- the canonical circuit
  have h4 : ∀ h1 h2 : ℕ, PT (matP 14 (shiftP (TW.call 4 14 [.var 1, .var 3, .var 13, .var 11]) 14 1)
      (.bind .div (.var 14) (.lit 3) (TL.call 5 18 [.var 0, .var 10, .var 8, .var 16, .var 17])))
      (env3 (env3 (gE1 base W n cap u a) oP h1) oE h2)
      (fun m => (HeapAt m a (TermTwin.encWords n f) ∧ HeapAt m h1 oP) ∧ HeapAt m h2 oE)
      (encGtL (WiredProduct.link base pins gs))
      (CW * (n + oE.length + 1) * (W + 1) ^ 2 + 7 * oG.length + (1 + CL * (pins.length + gs.length + 1)) + 10)
      Bc := by
    intro h1 h2
    refine pt_mono (pt_mat3 (hs_and (hs_and hQ0 (hs_heapAt _ _)) (hs_heapAt _ _))
      (pt_call (L := env3 (env3 (gE1 base W n cap u a) oP h1) oE h2)
        (Q := fun m => (HeapAt m a (TermTwin.encWords n f) ∧ HeapAt m h1 oP) ∧ HeapAt m h2 oE)
        (hWc W n [WiredOverflow.expr W cap n] h2) [.var 1, .var 3, .var 13, .var 11] rfl
        (by simp [Atom.WS, env3, gE1]) ?_) (fun h3 => h5 h1 h2 h3)) le_rfl ?_
    · intro m hm
      refine ⟨?_, hm.2, cap_letsOK W cap n, by omega⟩
      simp [argVals, env3, gE1, Atom.ev, hoE]
    · simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
  -- the encoded expression
  have h3 : ∀ h1 : ℕ, PT (matP 11 (shiftP (encP.call 3 11 [.var 2, .var 4, .var 3]) 11 1)
      (matP 14 (shiftP (TW.call 4 14 [.var 1, .var 3, .var 13, .var 11]) 14 1)
        (.bind .div (.var 14) (.lit 3) (TL.call 5 18 [.var 0, .var 10, .var 8, .var 16, .var 17]))))
      (env3 (gE1 base W n cap u a) oP h1) (fun m => HeapAt m a (TermTwin.encWords n f) ∧ HeapAt m h1 oP)
      (encGtL (WiredProduct.link base pins gs))
      ((18 + 98 * n) + 7 * oE.length +
        (CW * (n + oE.length + 1) * (W + 1) ^ 2 + 7 * oG.length + (1 + CL * (pins.length + gs.length + 1)) + 10)
        + 10) Bc := by
    intro h1
    refine pt_mono (pt_mat3 (hs_and hQ0 (hs_heapAt _ _))
      (pt_call (L := env3 (gE1 base W n cap u a) oP h1)
        (Q := fun m => HeapAt m a (TermTwin.encWords n f) ∧ HeapAt m h1 oP)
        (encP_pt W cap n) [.var 2, .var 4, .var 3] rfl (by simp [Atom.WS, env3, gE1]) ?_)
      (fun h2 => h4 h1 h2)) le_rfl ?_
    · intro m _
      refine ⟨?_, trivial⟩
      simp [argVals, env3, gE1, Atom.ev]
    · simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
  -- the resized words
  have h2 : PT (matP 8 (shiftP (capRzP.call 4 8 [.var 3, .var 5, .var 1, .var 6]) 8 1)
      (matP 11 (shiftP (encP.call 3 11 [.var 2, .var 4, .var 3]) 11 1)
        (matP 14 (shiftP (TW.call 4 14 [.var 1, .var 3, .var 13, .var 11]) 14 1)
          (.bind .div (.var 14) (.lit 3) (TL.call 5 18 [.var 0, .var 10, .var 8, .var 16, .var 17])))))
      (gE1 base W n cap u a) (fun m => HeapAt m a (TermTwin.encWords n f))
      (encGtL (WiredProduct.link base pins gs))
      ((2 + n * (4 + 13 * W)) + 7 * oP.length + ((18 + 98 * n) + 7 * oE.length +
        (CW * (n + oE.length + 1) * (W + 1) ^ 2 + 7 * oG.length + (1 + CL * (pins.length + gs.length + 1)) + 10)
        + 10) + 10) Bc := by
    refine pt_mono (pt_mat3 hQ0
      (pt_call (L := gE1 base W n cap u a) (Q := fun m => HeapAt m a (TermTwin.encWords n f))
        (capRz_pt n u W a f hf) [.var 3, .var 5, .var 1, .var 6] rfl (by simp [Atom.WS, gE1]) ?_)
      (fun h1 => h3 h1)) le_rfl ?_
    · intro m hm
      refine ⟨?_, hm⟩
      simp [argVals, Atom.ev, gE1]
    · simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, max_le_iff]
      omega
  refine pt_mono (pt_bind .mul (.var 3) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((n * W : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) h2 (fun Z m hB _ _ _ _ => natAbs_lt_of (Y := base + (n * W + gs.length))
      (K := CL + CW + 12) (by omega) (by omega))) (le_of_eq ?_) le_rfl
  rw [coreGW, hoPl, hoEl, hoGl, hpl]

/-! ## The top of the guard twin -/

/-- **The guard twin** over `[base, d, w, e, u, a]`. -/
def capGP (TW TL : LProg) : LProg :=
  .bind .add (.var 2) (.var 3) <| .bind .add (.var 6) (.lit 5) <| .bind .sub (.var 7) (.lit 1) <|
  .bind .mul (.var 1) (.var 1) <| .bind .mul (.var 9) (.lit 2) <| .bind .add (.var 3) (.lit 1) <|
  tabP .mul 2 (.lit 1) (.var 11) 12 <|
  .bind .add (.var 12) (.var 11) <| .hget (.var 13) <|
  (coreGP TW TL).call 7 15 [.var 0, .var 7, .var 8, .var 10, .var 14, .var 4, .var 5]

/-- The constant of the guard twins. -/
def capC (CW CL : ℕ) : ℕ := 5000 + 200 * CW + 200 * CL

theorem capG_work (CW CL d w e u g : ℕ) (hg : g ≤ 2 + 6 * (w + e + 5) ^ 2 * (12 * (d * (d * 2)) + 1)) :
    6 + ((1 + (2 + coreGW CW CL (d * (d * 2)) (w + e + 5) g)) + 8 * (e + 1) + 5) ≤
      capC CW CL * (d * d + 1) * (w + e + u + 6) ^ 3 := by
  have hn : d * (d * 2) = 2 * (d * d) := by ring
  rw [hn] at hg ⊢
  set X := d * d with hX
  set U := w + e + u + 6 with hU
  set M := (X + 1) * U ^ 3 with hM
  have hU1 : 1 ≤ U := by omega
  have hU3 : 1 ≤ U ^ 3 := Nat.one_le_pow _ _ hU1
  have hV2 : (w + e + 5 + 1) ^ 2 ≤ U ^ 3 :=
    le_trans (Nat.pow_le_pow_left (by omega : w + e + 5 + 1 ≤ U) 2) (Nat.pow_le_pow_right hU1 (by norm_num))
  have hW2 : (w + e + 5) ^ 2 ≤ U ^ 3 := le_trans (Nat.pow_le_pow_left (by omega) 2) hV2
  have hW1 : w + e + 5 ≤ U ^ 3 := le_trans (by nlinarith) hW2
  have hXU : X * U ^ 3 ≤ M := by rw [hM]; nlinarith
  have hUM : U ^ 3 ≤ M := by rw [hM]; nlinarith
  have hXW := Nat.mul_le_mul_left X hW1
  have hXW2 := Nat.mul_le_mul_left X hW2
  have hXV2 := Nat.mul_le_mul_left X hV2
  have hX1 : X ≤ X * U ^ 3 := Nat.le_mul_of_pos_right X hU3
  have a1 : 2 * X * (4 + 13 * (w + e + 5)) ≤ 34 * M := by nlinarith
  have a2 : 2 * X * (w + e + 5) ≤ 2 * M := by nlinarith
  have a3 : 2 * X ≤ 2 * M := by nlinarith
  have a4 : (2 * X + (48 * (2 * X) + 8) + 1) * (w + e + 5 + 1) ^ 2 ≤ 107 * M := by nlinarith
  have a5 : g ≤ 2 + 150 * M := by nlinarith
  have a6 : CL * (2 * X * (w + e + 5) + g + 1) ≤ 155 * (CL * M) := by
    have h := Nat.mul_le_mul_left CL (show 2 * X * (w + e + 5) + g + 1 ≤ 155 * M by nlinarith)
    calc _ ≤ CL * (155 * M) := h
      _ = 155 * (CL * M) := by ring
  have a7 : CW * (2 * X + (48 * (2 * X) + 8) + 1) * (w + e + 5 + 1) ^ 2 ≤ 107 * (CW * M) := by
    have h := Nat.mul_le_mul_left CW a4
    calc _ = CW * ((2 * X + (48 * (2 * X) + 8) + 1) * (w + e + 5 + 1) ^ 2) := by ring
      _ ≤ CW * (107 * M) := h
      _ = 107 * (CW * M) := by ring
  have a8 : e ≤ M := by nlinarith
  have hR : capC CW CL * (X + 1) * U ^ 3 = 5000 * M + 200 * (CW * M) + 200 * (CL * M) := by
    rw [hM, capC]; ring
  rw [hR, coreGW]
  omega

theorem capG_size (CL CW d w e g : ℕ) (hg : g ≤ 2 + 6 * (w + e + 5) ^ 2 * (12 * (d * (d * 2)) + 1)) :
    d * (d * 2) * (w + e + 5) + g ≤ capC CW CL * (d * d + 1) * (w + e + 6) ^ 3 := by
  have hn : d * (d * 2) = 2 * (d * d) := by ring
  rw [hn] at hg ⊢
  set X := d * d with hX
  set V := w + e + 6 with hV
  have hV1 : 1 ≤ V := by omega
  have hV3 : 1 ≤ V ^ 3 := Nat.one_le_pow _ _ hV1
  have hW2 : (w + e + 5) ^ 2 ≤ V ^ 3 :=
    le_trans (Nat.pow_le_pow_left (by omega : w + e + 5 ≤ V) 2) (Nat.pow_le_pow_right hV1 (by norm_num))
  have hW1 : w + e + 5 ≤ V ^ 3 := le_trans (by nlinarith) hW2
  have hXW := Nat.mul_le_mul_left X hW1
  have hXW2 := Nat.mul_le_mul_left X hW2
  have h1 : 2 * X * (w + e + 5) + g ≤ 160 * ((X + 1) * V ^ 3) := by nlinarith
  have h2 : 160 * ((X + 1) * V ^ 3) ≤ capC CW CL * (X + 1) * V ^ 3 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by unfold capC; omega)
  omega

theorem cap_bnd {d w e C : ℕ} (hC : 1 ≤ C) (base : ℕ) :
    (d * d + 1) * (w + e + 6) ≤ base + C * (d * d + 1) * (w + e + 6) ^ 3 := by
  have h1 : w + e + 6 ≤ (w + e + 6) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h2 := Nat.mul_le_mul_left (d * d + 1) h1
  have h3 : (d * d + 1) * (w + e + 6) ^ 3 ≤ C * (d * d + 1) * (w + e + 6) ^ 3 := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hC
  omega

/-- The arguments of the guard twin after the table address `h0`. -/
def gT (base d w e u a h0 : ℕ) : List ℤ :=
  [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ), (u : ℤ), (a : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++ [((w + e + 5 : ℕ) : ℤ)] ++
    [((w + e + 5 - 1 : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [((WiredArrayCap.N d : ℕ) : ℤ)] ++
    [((e + 1 : ℕ) : ℤ)] ++ [(h0 : ℤ)]

/-- The body of the guard twin after the table of `2^t`. -/
theorem capTop_body (TW TL : LProg) (CW CL : ℕ) (hWc : WcSpec TW CW) (hLk : LinkSpec TL CL)
    (base d w e u : ℕ) (P : ComplexFeedbackInput.ArrayPins d) (a : ℕ) (hP : ∀ i j k, (P i j k).length = u)
    (h0 : ℕ) :
    PT (.bind .add (.var 12) (.var 11) (.hget (.var 13) ((coreGP TW TL).call 7 15
        [.var 0, .var 7, .var 8, .var 10, .var 14, .var 4, .var 5])))
      (gT base d w e u a h0)
      (fun m => HeapAt m a (TermTwin.encAP P) ∧ HeapAt m h0 ((List.range (e + 1 + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)))
      (encGtL (WiredArrayCap.gates base w e P))
      (1 + (2 + coreGW CW CL (WiredArrayCap.N d) (w + e + 5)
        (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d)).length))
      ((base + capC CW CL * (d * d + 1) * (w + e + 6) ^ 3).size + capC CW CL * (e + 2)) := by
  have hC1 : 1 ≤ capC CW CL := by unfold capC; omega
  have hCe : CL + CW + 12 ≤ capC CW CL * (e + 2) := by
    have : capC CW CL ≤ capC CW CL * (e + 2) := Nat.le_mul_of_pos_right _ (by omega)
    unfold capC at this ⊢; omega
  have hW2 : 2 ≤ w + e + 5 := by omega
  have hcap : 2 ^ (e + 1) < 2 ^ (w + e + 5 - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨-, hglen⟩ := cap_gates_facts (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d) hW2 hcap
  have hf : ∀ t < WiredArrayCap.N d, (capWord P t).length = u := fun t ht => capWord_length P hP t ht
  have hcore := coreG_pt TW TL CW CL hWc hLk base (w + e + 5) (WiredArrayCap.N d) (2 ^ (e + 1)) u a (capWord P)
    hf hW2 hcap
  have hsz : base + (WiredArrayCap.N d * (w + e + 5) +
      (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d)).length) ≤
      base + capC CW CL * (d * d + 1) * (w + e + 6) ^ 3 := by
    have := capG_size CL CW d w e _ hglen
    have hNd : WiredArrayCap.N d = d * (d * 2) := rfl
    simp only [hNd] at this ⊢; omega
  have hcall := pt_mono (pt_eq (pt_call (L := gT base d w e u a h0 ++ [((h0 + (e + 1) : ℕ) : ℤ)] ++
      [((2 ^ (e + 1) : ℕ) : ℤ)])
    (Q := fun m => HeapAt m a (TermTwin.encAP P) ∧
      HeapAt m h0 ((List.range (e + 1 + 1)).map fun i => ((2 ^ i : ℕ) : ℤ))) hcore
    [.var 0, .var 7, .var 8, .var 10, .var 14, .var 4, .var 5] rfl (by simp [Atom.WS, gT]) (fun m hm => ⟨by
      simp [argVals, Atom.ev, gT], by rw [← encAP_eq]; exact hm.1⟩))
    (show _ = encGtL (WiredArrayCap.gates base w e P) by rw [WiredArrayCap.gates, capPins]; rfl))
    le_rfl (B' := (base + capC CW CL * (d * d + 1) * (w + e + 6) ^ 3).size + capC CW CL * (e + 2)) (by
      simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        Nat.max_zero]
      have := Nat.size_le_size hsz
      omega)
  refine pt_bind .add (.var 12) (.var 11) (by simp [Atom.WS, gT]) (by simp [Atom.WS, gT])
    (x := ((h0 + (e + 1) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, gT])
    (pt_hget (.var 13) (by simp [Atom.WS, gT]) (x := ((2 ^ (e + 1) : ℕ) : ℤ)) (fun m hq => ?_) (fun m hq => ?_) hcall)
    (fun Z m _ _ hM hq _ => ?_)
  · simp only [gT, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Int.toNat_natCast]
    rw [hq.2.2 _ (by simp), (show ((List.range (e + 1 + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)) = powTab (e + 1) from rfl),
      powTab_getD le_rfl]
  · simp only [gT, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Int.toNat_natCast]
    have := hq.2.1; simp at this; omega
  · have := hq.2.1; have := hM.2.2.2; simp at *; omega

/--  **(g1) The entry guard**, explicit constant `capC CW CL` (from the two twins). -/
theorem capGates_pt (TW TL : LProg) (CW CL : ℕ) (hWc : WcSpec TW CW) (hLk : LinkSpec TL CL)
    (base d w e u : ℕ) (P : ComplexFeedbackInput.ArrayPins d) (a : ℕ) (hP : ∀ i j k, (P i j k).length = u) :
    PT (capGP TW TL) [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ), (u : ℤ), (a : ℤ)]
      (fun m => HeapAt m a (TermTwin.encAP P))
      (encGtL (WiredArrayCap.gates base w e P))
      (capC CW CL * (d * d + 1) * (w + e + u + 6) ^ 3)
      ((base + capC CW CL * (d * d + 1) * (w + e + 6) ^ 3).size + capC CW CL * (e + 2)) := by
  have hC1 : 1 ≤ capC CW CL := by unfold capC; omega
  have hCe : e + 2 ≤ capC CW CL * (e + 2) := Nat.le_mul_of_pos_left _ hC1
  have hY := cap_bnd (d := d) (w := w) (e := e) hC1 base
  have hW2 : 2 ≤ w + e + 5 := by omega
  have hcap : 2 ^ (e + 1) < 2 ^ (w + e + 5 - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨-, hglen⟩ := cap_gates_facts (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d) hW2 hcap
  have htab := pt_tab (o := .mul) (v := 2) (x0 := .lit 1) (c := .var 11) (k := 12)
    (L := [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ), (u : ℤ), (a : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++
      [((w + e + 5 : ℕ) : ℤ)] ++ [((w + e + 5 - 1 : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++
      [((WiredArrayCap.N d : ℕ) : ℤ)] ++ [((e + 1 : ℕ) : ℤ)])
    (Q := fun m => HeapAt m a (TermTwin.encAP P)) rfl (hs_heapAt _ _) trivial (by simp [Atom.WS]) rfl
    (fun i => ((2 ^ i : ℕ) : ℤ)) (K := e + 1) (by simp [Atom.ev]) (by simp [Atom.ev])
    (fun i => by simp only [Op.app]; push_cast; ring) (Bt := e + 2)
    (fun Z hB _ i hi => by
      have h1 : 2 ^ (i + 1) ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) hi
      have h2 : 2 ^ (e + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
      simp only [Int.natAbs_natCast]; omega)
    (fun h => capTop_body TW TL CW CL hWc hLk base d w e u P a hP h)
  have hnum : ∀ X : ℕ, X ≤ (d * d + 1) * (w + e + 6) → ∀ Z,
      (base + capC CW CL * (d * d + 1) * (w + e + 6) ^ 3).size + capC CW CL * (e + 2) ≤ Z →
      ((X : ℕ) : ℤ).natAbs < 2 ^ Z :=
    fun X hX Z hZ => natAbs_lt_of (Y := base + capC CW CL * (d * d + 1) * (w + e + 6) ^ 3)
      (K := capC CW CL * (e + 2)) (by omega) hZ
  have hN : WiredArrayCap.N d ≤ (d * d + 1) * (w + e + 6) := by unfold WiredArrayCap.N; nlinarith
  have hWb : w + e + 6 ≤ (d * d + 1) * (w + e + 6) := Nat.le_mul_of_pos_left _ (by omega)
  have hdd : d * d + 1 ≤ (d * d + 1) * (w + e + 6) := Nat.le_mul_of_pos_right _ (by omega)
  refine pt_mono (pt_bind .add (.var 2) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((w + e : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app])
    (pt_bind .add (.var 6) (.lit 5) (by simp [Atom.WS]) trivial (x := ((w + e + 5 : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app])
    (pt_bind .sub (.var 7) (.lit 1) (by simp [Atom.WS]) trivial (x := ((w + e + 5 - 1 : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; omega)
    (pt_bind .mul (.var 1) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d * d : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app])
    (pt_bind .mul (.var 9) (.lit 2) (by simp [Atom.WS]) trivial (x := ((WiredArrayCap.N d : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app, WiredArrayCap.N]; ring)
    (pt_bind .add (.var 3) (.lit 1) (by simp [Atom.WS]) trivial (x := ((e + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
      (pt_mono htab le_rfl (by simp [Atom.lmax]; omega))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB))
      (fun Z m hB _ _ _ _ => hnum _ hN Z hB))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB)) ?_ le_rfl
  have := capG_work CW CL d w e u _ hglen
  have hNd : WiredArrayCap.N d = d * (d * 2) := rfl
  simp only [hNd] at this ⊢
  omega

/--  **(g1) The entry guard** (`capGates_twin'` with an explicit constant from the twins). -/
theorem capGates_twin' : ∃ (T : LProg) (C : ℕ), ∀ (base d w e u : ℕ) (P : ComplexFeedbackInput.ArrayPins d)
    (a : ℕ), (∀ i j k, (P i j k).length = u) →
    IsTwin T 6 (fun xs m => xs = [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ), (u : ℤ), (a : ℤ)] ∧
        HeapAt m a (TermTwin.encAP P))
      (fun _ _ => encGtL (WiredArrayCap.gates base w e P))
      (fun _ => C * (d * d + 1) * (w + e + u + 6) ^ 3)
      (fun _ => (base + C * (d * d + 1) * (w + e + 6) ^ 3).size + C * (e + 2)) := by
  obtain ⟨TW, CW, hWc⟩ := GateTwin.wcircLets_twin
  obtain ⟨TL, CL, hLk⟩ := GateTwin.link_twin
  exact ⟨capGP TW TL, capC CW CL, fun base d w e u P a hP => capGates_pt TW TL CW CL hWc hLk base d w e u P a hP⟩

end GuardTwin

end RandomSubcubic

end LinearQuerySynthesis
