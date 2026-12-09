import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Enc
set_option autoImplicit false

/-! Supporting definitions and lemmas (`blkV`, `size_boundary`, `encWE_preCount`, `enableS`, `halfS`, `evenS`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5

/-! ## The index program -/

/-- The cells of one boundary step `j` of the prefix counter. -/
def blkV (W j : ℕ) : List ℤ :=
  [1, 1, 0, 0, 3, 0, ((2 + (j + 1) : ℕ) : ℤ), 0, 5, -1, ((W - 1 : ℕ) : ℤ), 0, 2, -3, -1, 0, 2, -5, -1, 0]

theorem size_boundary (W k : ℕ) : (RecordTerminalIndex.boundary W k).size = 4 := by
  simp [RecordTerminalIndex.boundary, WExp.geZ, WExp.size]

theorem encWE_preCount (W : ℕ) : ∀ k : ℕ, TwinLX.encWE (RecordTerminalIndex.preCount W k) =
    [1, 0, 0, 0] ++ (List.range k).flatMap (blkV W)
  | 0 => by simp [RecordTerminalIndex.preCount, TwinLX.encWE]
  | k + 1 => by
    have hop : TwinLX.opd (1 + 4) (RecordTerminalIndex.preCount W k) = -5 := by
      cases k <;> simp [RecordTerminalIndex.preCount, TwinLX.opd]
    rw [RecordTerminalIndex.preCount, TwinLX.encWE, encWE_preCount W k, size_boundary, hop,
      List.range_succ, List.flatMap_append]
    simp [blkV, RecordTerminalIndex.boundary, WExp.geZ, TwinLX.encWE, TwinLX.opd, WExp.size]

/-- The enable test, levels `[W, d, Q, W - 1, 2 + d, 2 d]`. -/
def enableS : SE := .add (.cst (al 1)) (.sar (.sub (.cst (av 2)) (.var (av 4))) (av 3))

def halfS : SE := .sar (.var (al 1)) (al 1)

def evenS : SE := .add (.cst (al 1)) (.sar (.sub (.mul (.cst (al 2)) halfS) (.var (al 1))) (av 3))

def smallS : SE := .add (.cst (al 1)) (.sar (.sub (.sub (.cst (av 5)) (.cst (al 1))) (.var (al 1))) (av 3))

def hitS : SE := .mul evenS smallS

/-- The second index. -/
def secondS : SE := .add (.mul hitS halfS) (.mul (.sub (.cst (al 1)) hitS) (.cst (av 1)))

def idxEnv (W d Q : ℕ) : List ℤ := [(W : ℤ), (d : ℤ), (Q : ℤ), ((W - 1 : ℕ) : ℤ), ((2 + d : ℕ) : ℤ), ((2 * d : ℕ) : ℤ)]

theorem enableS_inst (W d Q : ℕ) : enableS.inst (idxEnv W d Q) = RecordTerminalIndex.enable W d Q := by
  have h : ((2 : ℤ) + (d : ℤ)).toNat = 2 + d := by omega
  simp [enableS, SE.inst, idxEnv, Atom.ev, RecordTerminalIndex.enable, WExp.geZ, h]

theorem secondS_inst (W d Q : ℕ) : secondS.inst (idxEnv W d Q) = RecordTerminalIndex.secondIndex W d := by
  simp [secondS, hitS, evenS, smallS, halfS, SE.inst, idxEnv, Atom.ev, RecordTerminalIndex.secondIndex,
    RecordTerminalIndex.evenFlag, RecordTerminalIndex.small, RecordTerminalIndex.half, WExp.geZ]

theorem enableS_nn (W d Q : ℕ) : enableS.NN (idxEnv W d Q) := by
  simp [enableS, SE.NN, idxEnv, Atom.ev]
  omega

theorem secondS_nn (W d Q : ℕ) : secondS.NN (idxEnv W d Q) := by
  simp [secondS, hitS, evenS, smallS, halfS, SE.NN, idxEnv, Atom.ev]

/-- The tail template: the counter's end token, the enable test, the second index. -/
def idxTailT : List Atom := [al 6, al (-1), al 0, al 0] ++ entT enableS ++ entT secondS

theorem idxTailT_ev (W d Q : ℕ) :
    idxTailT.map (Atom.ev (idxEnv W d Q)) =
      [6, -1, 0, 0] ++ TwinLX.encLE (.e (RecordTerminalIndex.enable W d Q)) ++
        TwinLX.encLE (.e (RecordTerminalIndex.secondIndex W d)) := by
  rw [idxTailT, List.map_append, List.map_append, entT_ev _ _ (enableS_nn W d Q), entT_ev _ _ (secondS_nn W d Q),
    enableS_inst, secondS_inst]
  rfl

theorem encIdx_eq (W d Q : ℕ) :
    TwinLX.encLEs ((RecordTerminalIndex.es W d Q).map Refined.LX.LE.e) =
      [1, 0, 0, 0] ++ ((List.range d).flatMap (blkV W) ++ idxTailT.map (Atom.ev (idxEnv W d Q))) := by
  have hop : TwinLX.opd 1 (RecordTerminalIndex.preCount W d) = -1 := by
    cases d <;> simp [RecordTerminalIndex.preCount, TwinLX.opd]
  rw [idxTailT_ev]
  simp only [RecordTerminalIndex.es, List.map_cons, List.map_nil, TwinLX.encLEs, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [TwinLX.encLE, encWE_preCount, hop]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem idxTailT_ws : ∀ x ∈ idxTailT, x.WS 6 :=
  SE.ws_append (SE.ws_append (SE.ws4 trivial trivial trivial trivial)
    (entT_ws (by simp [enableS, SE.AtWS, Atom.WS])))
    (entT_ws (by simp [secondS, hitS, evenS, smallS, halfS, SE.AtWS, Atom.WS]))

set_option maxRecDepth 100000 in
theorem idxTailT_len : idxTailT.length = 180 := by decide

set_option maxRecDepth 100000 in
theorem idxTailT_lmax : TW5.argsLmax idxTailT ≤ 64 := by decide

/-- One step `j` (level 6) of the prefix counter over `[W, d, Q, W - 1, 2 + d, 2 d]`. -/
def idxB : LProg := .bind .add (av 6) (al 3) (outs [al 1, al 1, al 0, al 0, al 3, al 0, av 7, al 0, al 5,
  al (-1), av 3, al 0, al 2, al (-3), al (-1), al 0, al 2, al (-5), al (-1), al 0])

/-- `[W, d, Q]`: write `encLEs ((es W d Q).map LE.e)`. -/
def encIdxP : LProg :=
  .bind .monus (av 0) (al 1) (.bind .add (av 1) (al 2) (.bind .mul (al 2) (av 1)
    (.seq (outs [al 1, al 0, al 0, al 0]) (.seq (.loop (av 1) idxB) (outs idxTailT)))))

theorem encIdx_twin : ∃ (T : LProg) (C : ℕ), ∀ (W d Q : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(W : ℤ), (d : ℤ), (Q : ℤ)])
      (fun _ _ => TwinLX.encLEs ((RecordTerminalIndex.es W d Q).map Refined.LX.LE.e))
      (fun _ => C * (d + 1)) (fun _ => (2 * d + 3).size + C) := by
  refine ⟨encIdxP, 512, fun W d Q => ?_⟩
  let p0 : List ℤ → Mem → Prop := fun xs _ => xs = [(W : ℤ), (d : ℤ), (Q : ℤ)]
  have m0 : Mono p0 := mono_eq _
  let s1 : ℤ := ((W - 1 : ℕ) : ℤ)
  let s2 : ℤ := ((2 + d : ℕ) : ℤ)
  let s3 : ℤ := ((2 * d : ℕ) : ℤ)
  let p3 := ExtS (ExtS (ExtS p0 3 s1) 4 s2) 5 s3
  have m3 : Mono p3 := ((m0.extS 3 s1).extS 4 s2).extS 5 s3
  have env : ∀ ys m, p3 ys m → ys = idxEnv W d Q := by
    rintro ys m ⟨y2, rfl, -, y1, rfl, -, y0, rfl, -, rfl⟩; rfl
  -- the loop body
  have hb : IsTwin idxB 7 (LoopPre p3 6 d) (fun ys _ => blkV W (ys.getD 6 0).toNat) (fun _ => 41)
      (fun _ => (2 * d + 3).size + 8) := by
    refine ofFits (by simp [idxB, outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [idxB, outs, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨xs, i, rfl, -, -, hp⟩
      rw [env xs m hp]
      simp [idxB, LProg.run, outs_run, Atom.ev, Op.app, blkV, idxEnv]
      ring
    · rintro ys m - ⟨xs, i, rfl, -, -, hp⟩
      rw [env xs m hp]; simp [idxB, LProg.work, outs_work]
    · rintro Z ys m - ⟨xs, i, rfl, -, hi, hp⟩ hB - - h1 -
      rw [env xs m hp]
      have hc : 2 * d + 3 < 2 ^ Z := lt_of_size_le hB
      simp only [idxB, LProg.Fits, Atom.ev, Op.app, idxEnv, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      refine ⟨by omega, outs_fits _ _ _ (by simp; omega)⟩
  have hl := loopC m3 d (av 1) (by simp [Atom.WS]) rfl
    (fun ys m _ hp => by rw [env ys m hp]; simp [Atom.ev, idxEnv]) (blkV W) 41 _ hb
  have ho1 := outsC (k := 6) (pre := p3) [al 1, al 0, al 0, al 0] (by simp [Atom.WS])
    (v := [1, 0, 0, 0]) (fun _ _ _ _ => by simp [Atom.ev])
  have ho2 := outsC (k := 6) (pre := p3) idxTailT idxTailT_ws (v := idxTailT.map (Atom.ev (idxEnv W d Q)))
    (fun ys m _ hp => by rw [env ys m hp])
  have hs := seqC m3 ho1 (seqC m3 hl ho2)
  have h3 := bindS (pre := ExtS (ExtS p0 3 s1) 4 s2) .mul (al 2) (av 1) trivial (by simp [Atom.WS])
    (s := s3) (fun ys m _ hp => by
      obtain ⟨y1, rfl, -, y0, rfl, -, rfl⟩ := hp
      show (2 : ℤ) * (d : ℤ) = ((2 * d : ℕ) : ℤ); push_cast; ring) hs
  have h2 := bindS (pre := ExtS p0 3 s1) .add (av 1) (al 2) (by simp [Atom.WS]) trivial
    (s := s2) (fun ys m _ hp => by
      obtain ⟨y0, rfl, -, rfl⟩ := hp
      show (d : ℤ) + 2 = ((2 + d : ℕ) : ℤ); push_cast; ring) h3
  have h1 := bindV (pre := p0) .monus (av 0) (al 1) (by simp [Atom.WS]) trivial
    (s := s1) (fun ys m _ hp => by
      rw [hp]; show max ((W : ℤ) - 1) 0 = ((W - 1 : ℕ) : ℤ); omega) (bV := 0)
    (fun Z ys m _ hp _ hE => by
      rw [hp] at hE; have := hE (W : ℤ) (by simp); simp only [Int.natAbs_natCast, s1] at this ⊢; omega) h2
  refine weakC h1 (fun _ _ _ hp => hp) ?_ ?_ ?_
  · rw [encIdx_eq]
  · simp only [idxTailT_len, List.length_cons, List.length_nil]; nlinarith
  · have e2 : (2 + d).size ≤ (2 * d + 3).size := size_mono (by omega)
    have e3 : (2 * d).size ≤ (2 * d + 3).size := size_mono (by omega)
    have e4 := idxTailT_lmax
    have e5 : TW5.argsLmax [al 1, al 0, al 0, al 0] ≤ 1 := by decide
    simp only [max_le_iff, s2, s3, Int.natAbs_natCast]
    omega

/-! ## The payload program -/

/-- `⌊u / m⌋` by the offset, the multiplier and the shift (levels of `encPayP`). -/
def divS (u : SE) (om mult : Atom) : SE := .sub (.sar (.mul (.add u (.cst om)) (.cst mult)) (av 7)) (.cst (av 4))

def remS (m om mult : Atom) (u : SE) : SE := .sub u (.mul (.cst m) (divS u om mult))

def satS (u : SE) : SE := .mul (.add (.cst (al 1)) (.sar u (av 6))) u

/-- The payload, levels `[W, a, Q, B, 2^a, 2^(5a), W - 1, 5a, Q + 1, 2^a B, 2^a (Q+1), _, _, mB, _, mQ]`. -/
def payS : SE :=
  .add (remS (av 3) (av 9) (av 13) (.var (al 2)))
    (.mul (.cst (av 3)) (.add (remS (av 8) (av 10) (av 15) (satS (.sub (.var (al 1)) (.var (al 0)))))
      (.mul (.cst (av 8)) (remS (av 8) (av 10) (av 15) (.var (al 0))))))

def payEnv (W a Q B : ℕ) (x y z : ℤ) : List ℤ :=
  [(W : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ), ((W - 1 : ℕ) : ℤ),
    ((5 * a : ℕ) : ℤ), ((Q + 1 : ℕ) : ℤ), ((2 ^ a * B : ℕ) : ℤ), ((2 ^ a * (Q + 1) : ℕ) : ℤ), x, y,
    (((2 ^ (5 * a) + B - 1) / B : ℕ) : ℤ), z, (((2 ^ (5 * a) + (Q + 1) - 1) / (Q + 1) : ℕ) : ℤ)]

theorem payS_inst (W a Q B : ℕ) (x y z : ℤ) :
    payS.inst (payEnv W a Q B x y z) = RecordTerminalPayload.payload W a Q B := by
  have h : ((5 : ℤ) * (a : ℤ)).toNat = 5 * a := by omega
  simp [payS, remS, divS, satS, SE.inst, payEnv, Atom.ev, RecordTerminalPayload.payload,
    RecordTerminalPayload.remE, RecordTerminalPayload.sat, WExp.divE, WExp.geZ, h]

theorem payS_nn (W a Q B : ℕ) (x y z : ℤ) : payS.NN (payEnv W a Q B x y z) := by
  simp [payS, remS, divS, satS, SE.NN, payEnv, Atom.ev]

def payT : List Atom := entT payS

theorem payT_ws : ∀ x ∈ payT, x.WS 16 :=
  entT_ws (by simp [payS, remS, divS, satS, SE.AtWS, Atom.WS])

set_option maxRecDepth 100000 in
theorem payT_len : payT.length = 196 := by decide

set_option maxRecDepth 100000 in
theorem payT_lmax : TW5.argsLmax payT ≤ 64 := by decide

theorem encPay_eq (W a Q B : ℕ) (x y z : ℤ) :
    TwinLX.encLEs ([RecordTerminalPayload.payload W a Q B].map Refined.LX.LE.e) =
      payT.map (Atom.ev (payEnv W a Q B x y z)) := by
  rw [payT, entT_ev _ _ (payS_nn W a Q B x y z), payS_inst]
  simp [TwinLX.encLEs]

/-- The ten binds of the payload twin, then `tl`. -/
def payBinds (tl : LProg) : LProg :=
  .bind .monus (av 0) (al 1) <| .bind .mul (al 5) (av 1) <| .bind .add (av 2) (al 1) <|
  .bind .mul (av 4) (av 3) <| .bind .mul (av 4) (av 8) <| .bind .add (av 5) (av 3) <|
  .bind .sub (av 11) (al 1) <| .bind .div (av 12) (av 3) <| .bind .add (av 5) (av 2) <|
  .bind .div (av 14) (av 8) <| tl

/-- `[W, a, Q, B, 2^a, 2^(5a)]`: write the payload's encoding. -/
def encPayP : LProg := payBinds (outs payT)

/-- The parameters of the payload twin. -/
def payX (W a Q B : ℕ) : List ℤ :=
  [(W : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ)]

/-- The environment after the binds. -/
def payE (W a Q B : ℕ) : List ℤ :=
  payEnv W a Q B ((2 ^ (5 * a) + B : ℕ) : ℤ) ((2 ^ (5 * a) + B - 1 : ℕ) : ℤ) ((2 ^ (5 * a) + Q : ℕ) : ℤ)

section PayV

variable (W a Q B : ℕ)

theorem pv6 : Op.app .monus (W : ℤ) 1 = ((W - 1 : ℕ) : ℤ) := by simp only [Op.app]; omega
theorem pv7 : Op.app .mul 5 (a : ℤ) = ((5 * a : ℕ) : ℤ) := by simp only [Op.app]; push_cast; ring
theorem pv8 : Op.app .add (Q : ℤ) 1 = ((Q + 1 : ℕ) : ℤ) := by simp only [Op.app]; push_cast; ring
theorem pv9 : Op.app .mul ((2 ^ a : ℕ) : ℤ) (B : ℤ) = ((2 ^ a * B : ℕ) : ℤ) := by
  simp only [Op.app]; push_cast; ring
theorem pv11 : Op.app .add ((2 ^ (5 * a) : ℕ) : ℤ) (B : ℤ) = ((2 ^ (5 * a) + B : ℕ) : ℤ) := by
  simp only [Op.app]; push_cast; ring
theorem pv12 : Op.app .sub ((2 ^ (5 * a) + B : ℕ) : ℤ) 1 = ((2 ^ (5 * a) + B - 1 : ℕ) : ℤ) := by
  have : 1 ≤ 2 ^ (5 * a) := Nat.one_le_two_pow
  simp only [Op.app]; omega
theorem pv13 : Op.app .div ((2 ^ (5 * a) + B - 1 : ℕ) : ℤ) (B : ℤ) = (((2 ^ (5 * a) + B - 1) / B : ℕ) : ℤ) := by
  simp only [Op.app]; rw [Int.natCast_div]
theorem pv15 : Op.app .div ((2 ^ (5 * a) + Q : ℕ) : ℤ) ((Q + 1 : ℕ) : ℤ) =
    (((2 ^ (5 * a) + (Q + 1) - 1) / (Q + 1) : ℕ) : ℤ) := by
  simp only [Op.app]; rw [Int.natCast_div]; congr 2

theorem payBinds_run (tl : LProg) (m : Mem) : (payBinds tl).run (payX W a Q B) m = tl.run (payE W a Q B) m := by
  simp only [payBinds, payX, LProg.run, Atom.ev, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, pv6, pv7, pv8, pv9, pv11, pv12, pv13, pv15]
  rfl

theorem payBinds_work (tl : LProg) (m : Mem) :
    (payBinds tl).work (payX W a Q B) m = 10 + tl.work (payE W a Q B) m := by
  simp only [payBinds, payX, LProg.work, Atom.ev, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, pv6, pv7, pv8, pv9, pv11, pv12, pv13, pv15]
  simp only [payE, payEnv]; omega

theorem payBinds_ws (tl : LProg) (h : tl.WS 16) : (payBinds tl).WS 6 := by
  simp [payBinds, LProg.WS, Atom.WS, h]

theorem payBinds_lmax (tl : LProg) : (payBinds tl).lmax ≤ tl.lmax + 5 := by
  simp [payBinds, LProg.lmax, Atom.lmax]

/-- The bound on every number the payload twin computes. -/
def payCap : ℕ := 2 ^ (5 * a) * (Q + B + 2) + W + 5 * a

theorem payBinds_fits (tl : LProg) (Z : ℕ) (m : Mem) (hB : (payCap W a Q B).size ≤ Z)
    (ht : tl.Fits Z (payE W a Q B) m) : (payBinds tl).Fits Z (payX W a Q B) m := by
  have hPa : 2 ^ a ≤ 2 ^ (5 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP1 : 1 ≤ 2 ^ (5 * a) := Nat.one_le_two_pow
  have hV : ∀ x, x ≤ payCap W a Q B → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun x hx => by
    rw [Int.natAbs_natCast]; exact lt_pow_of_size (c := 0) hx (by omega)
  have c0 : 2 ^ (5 * a) * (Q + B + 2) ≤ payCap W a Q B := by unfold payCap; omega
  have c1 : W - 1 ≤ payCap W a Q B := by unfold payCap; omega
  have c2 : 5 * a ≤ payCap W a Q B := by unfold payCap; omega
  have c3 : Q + 1 ≤ payCap W a Q B := le_trans (by nlinarith) c0
  have c4 : 2 ^ a * B ≤ payCap W a Q B := le_trans (by nlinarith) c0
  have c5 : 2 ^ a * (Q + 1) ≤ payCap W a Q B := le_trans (by nlinarith) c0
  have c6 : 2 ^ (5 * a) + B ≤ payCap W a Q B := le_trans (by nlinarith) c0
  have c7 : 2 ^ (5 * a) + B - 1 ≤ payCap W a Q B := le_trans (Nat.sub_le _ _) c6
  have c8 : (2 ^ (5 * a) + B - 1) / B ≤ payCap W a Q B := le_trans (Nat.div_le_self _ _) c7
  have c9 : 2 ^ (5 * a) + Q ≤ payCap W a Q B := le_trans (by nlinarith) c0
  have c10 : (2 ^ (5 * a) + (Q + 1) - 1) / (Q + 1) ≤ payCap W a Q B :=
    le_trans (Nat.div_le_self _ _) (by omega)
  simp only [payBinds, payX, LProg.Fits, Atom.ev, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, pv6, pv7, pv8, pv9, pv11, pv12, pv13, pv15]
  exact ⟨hV _ c1, hV _ c2, hV _ c3, hV _ c4, hV _ c5, hV _ c6, hV _ c7, hV _ c8, hV _ c9, hV _ c10, ht⟩

end PayV

theorem encPay_twin : ∃ (T : LProg) (C : ℕ), ∀ (W a Q B : ℕ),
    IsTwin T 6 (fun xs _ => xs = [(W : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ)])
      (fun _ _ => TwinLX.encLEs ([RecordTerminalPayload.payload W a Q B].map Refined.LX.LE.e))
      (fun _ => C) (fun _ => (payCap W a Q B).size + C) := by
  refine ⟨encPayP, 512, fun W a Q B => ?_⟩
  have hlm : (outs payT).lmax ≤ 64 := by rw [TW5.outs_lmax]; exact payT_lmax
  refine ofFits (payBinds_ws _ (TW5.outs_ws _ payT_ws)) ?_ ?_ ?_
    (fun _ => le_trans (payBinds_lmax _) (by omega))
  · rintro ys m - rfl
    rw [encPayP, show ([(W : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ)])
      = payX W a Q B from rfl, payBinds_run, TW5.outs_run, encPay_eq W a Q B ((2 ^ (5 * a) + B : ℕ) : ℤ)
      ((2 ^ (5 * a) + B - 1 : ℕ) : ℤ) ((2 ^ (5 * a) + Q : ℕ) : ℤ)]
    rfl
  · rintro ys m - rfl
    rw [encPayP, show ([(W : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ)])
      = payX W a Q B from rfl, payBinds_work, TW5.outs_work, payT_len]
    omega
  · rintro Z ys m - rfl hB - - h1 -
    rw [encPayP, show ([(W : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ)])
      = payX W a Q B from rfl]
    exact payBinds_fits W a Q B _ Z m (by omega) (outs_fits _ _ _ (by rw [payT_len]; omega))

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

