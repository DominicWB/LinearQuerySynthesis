import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Leaf4
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.CapG
set_option autoImplicit false

/-!
`WiredArrayCap.flag base d w e = base + min f (N d · W + |gates|)` with `f` the first wire of the
result word of the guard expression (`WiredOverflow.flag`). The core twin `coreFP` (over
`[base, W, W - 1, n, cap]`) copies the encoded expression and the canonical circuit to the heap (its
length gives `|gates|`), then the source table `srcTab n (inWords W) (n W) (n W + 1) = [0, …, n W + 1]`
and the variable list `[n]`, and calls `compLetsOut_twin` at the first free wire `n W + 2`; by
definition this is `wout W n …`, whose first cell is read back. The top twin is the guard's prefix.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GuardTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-! ## Lists and words -/

theorem comp_snd_length {W z0 z1 : ℕ} : ∀ (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (prog : List WIns),
    (∀ i, (R i).length = W) → ∀ j, ((SLC.comp W z0 z1 k R n prog).2 j).length = W
  | k, R, n, [], hR, j => by simp [SLC.comp, hR]
  | k, R, n, ins :: is, hR, j => by
    simp only [SLC.comp]
    refine comp_snd_length _ _ _ is (fun i => ?_) j
    by_cases h : i = n
    · subst h; rw [Function.update_self]; exact Gen.compIns_snd_length hR ins
    · rw [Function.update_of_ne h]; exact hR i

theorem wout_length : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.wout_len :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.wout_len

theorem range_words : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.ConnTwin.flatMap_inWords :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.ConnTwin.flatMap_inWords

theorem srcTab_eq (W n : ℕ) : encL (GateTwin.srcTab n (inWords W) (n * W) (n * W + 1)) =
    (List.range (n * W + 2)).flatMap fun i : ℕ => [(i : ℤ)] := by
  rw [GateTwin.srcTab, range_words, flatMap_single, encL]
  simp [List.range_succ]

/-! ## The last step: `base + min f M` -/

/-- Compare the value `x` with level `13` (`M`) and write `base + min x M` (depth `dpt`). -/
def contP (x : Atom) (dpt : ℕ) : LProg :=
  .bind .lt x (.var 13) (.ite (.var dpt) (.bind .add (.var 0) x (outs [.var (dpt + 1)]))
    (.bind .add (.var 0) (.var 13) (outs [.var (dpt + 1)])))

theorem contP_pt (L : List ℤ) (hL : L.length = 26) (v base M : ℕ) (hx : L.getD 25 0 = (v : ℤ))
    (h0 : L.getD 0 0 = (base : ℤ)) (h13 : L.getD 13 0 = (M : ℤ)) {Q : Mem → Prop} (B : ℕ)
    (hB : ∀ Z, B ≤ Z → base + M < 2 ^ Z ∧ 1 < 2 ^ Z) :
    PT (contP (.var 25) 26) L Q [((base + min v M : ℕ) : ℤ)] 5 B := by
  have ev25 : (Atom.var 25).ev L = (v : ℤ) := hx
  have ev0 : ∀ y : ℤ, (Atom.var 0).ev (L ++ [y]) = (base : ℤ) := fun y => by
    simp only [Atom.ev]; rw [getD_append_lt (by omega), h0]
  have ev13 : ∀ y : ℤ, (Atom.var 13).ev (L ++ [y]) = (M : ℤ) := fun y => by
    simp only [Atom.ev]; rw [getD_append_lt (by omega), h13]
  have ev25' : ∀ y : ℤ, (Atom.var 25).ev (L ++ [y]) = (v : ℤ) := fun y => by
    simp only [Atom.ev]; rw [getD_append_lt (by omega), hx]
  have ev27 : ∀ y z : ℤ, (Atom.var 27).ev (L ++ [y] ++ [z]) = z := fun y z => by
    simp only [Atom.ev]; rw [getD_snoc_len (by simp [hL])]
  have ev26 : ∀ y : ℤ, (Atom.var 26).ev (L ++ [y]) = y := fun y => by
    simp only [Atom.ev]; rw [getD_snoc_len (by simp [hL])]
  by_cases hv : v < M
  · refine pt_mono (W := 1 + (1 + (1 + 2))) ?_ (by norm_num) le_rfl
    refine pt_bind .lt (.var 25) (.var 13) (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) (x := 1)
      (by rw [ev25, Atom.ev, h13]; simp [Op.app, hv]) ?_ (fun Z m hB' _ _ _ _ => by simpa using (hB Z hB').2)
    refine pt_iteT (.var 26) (by simp [Atom.WS, hL]) (by rw [ev26]; norm_num) ?_
      (by simp [outs, LProg.WS, Atom.WS, hL])
    refine pt_bind .add (.var 0) (.var 25) (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL])
      (x := ((base + v : ℕ) : ℤ)) (by rw [ev0, ev25']; simp [Op.app]) ?_
      (fun Z m hB' _ _ _ _ => by have := (hB Z hB').1; simp only [Int.natAbs_natCast]; omega)
    refine pt_eq (pt_mono (pt_outs [.var 27] (by simp [Atom.WS, hL])) (by simp)
      (by simp [argsLmax, Atom.lmax])) ?_
    simp only [List.map_cons, List.map_nil, ev27, Nat.min_eq_left hv.le]
  · refine pt_mono (W := 1 + (1 + (1 + 2))) ?_ (by norm_num) le_rfl
    refine pt_bind .lt (.var 25) (.var 13) (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) (x := 0)
      (by rw [ev25, Atom.ev, h13]; simp [Op.app, hv]) ?_ (fun Z m hB' _ _ _ _ => by simp)
    refine pt_iteF (.var 26) (by simp [Atom.WS, hL]) (by rw [ev26]) ?_
      (by simp [outs, LProg.WS, Atom.WS, hL])
    refine pt_bind .add (.var 0) (.var 13) (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL])
      (x := ((base + M : ℕ) : ℤ)) (by rw [ev0, ev13]; simp [Op.app]) ?_
      (fun Z m hB' _ _ _ _ => by have := (hB Z hB').1; simp only [Int.natAbs_natCast]; omega)
    refine pt_eq (pt_mono (pt_outs [.var 27] (by simp [Atom.WS, hL])) (by simp)
      (by simp [argsLmax, Atom.lmax])) ?_
    simp only [List.map_cons, List.map_nil, ev27, Nat.min_eq_right (by omega : M ≤ v)]

/-! ## The core -/

/-- **The core of the flag twin** over `[base, W, W - 1, n, cap]`. -/
def coreFP (TW TO : LProg) : LProg :=
  .bind .mul (.var 3) (.var 1) <|
  matP 6 (shiftP (encP.call 3 6 [.var 2, .var 4, .var 3]) 6 1) <|
  matP 9 (shiftP (TW.call 4 9 [.var 1, .var 3, .var 8, .var 6]) 9 1) <|
  .bind .div (.var 9) (.lit 3) <| .bind .add (.var 5) (.var 12) <| .bind .add (.var 5) (.lit 2) <|
  matP 15 (shiftP (.loop (.var 14) (outs [.var 15])) 15 1) <|
  .bind .add (.var 5) (.lit 1) <|
  matP 19 (shiftP (outs [.var 3]) 19 1) <|
  matP 22 (shiftP (TO.call 10 22 [.var 1, .var 3, .var 14, .var 5, .var 18, .var 8, .var 6, .var 17, .var 21, .lit 1])
    22 1) <|
  .hget (.var 24) (contP (.var 25) 26)

/-- The arguments of the core after `n W`. -/
def fE1 (base W n cap : ℕ) : List ℤ :=
  [(base : ℤ), (W : ℤ), ((W - 1 : ℕ) : ℤ), (n : ℤ), (cap : ℤ)] ++ [((n * W : ℕ) : ℤ)]


/-- The encoded guard expression. -/
def fOE (W cap n : ℕ) : List ℤ := TwinLX.encLEs ([WiredOverflow.expr W cap n].map Refined.LX.LE.e)

theorem encLEs_cap_length' (W cap n : ℕ) :
    (TwinLX.encLEs [Refined.LX.LE.e (WiredOverflow.expr W cap n)]).length = 48 * n + 8 :=
  encLEs_cap_length W cap n

/-- The source table. -/
def fOR (W n : ℕ) : List ℤ := encL (GateTwin.srcTab n (inWords W) (n * W) (n * W + 1))

/-- The result word of the guard expression. -/
def fOO (W cap n : ℕ) : List ℤ :=
  encL ([n].flatMap fun u => (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n
    (letsProg n [WiredOverflow.expr W cap n])).2 (letsReg n [WiredOverflow.expr W cap n] u))

theorem fOO_eq (W cap n : ℕ) : fOO W cap n = encL (wout W n (letsProg n [WiredOverflow.expr W cap n])
    (letsReg n [WiredOverflow.expr W cap n] n)) := by
  simp [fOO, wout]

/-- The arguments after the number of gates `g`. -/
def fE4' (base W n cap h1 h2 : ℕ) : List ℤ :=
  env3 (env3 (fE1 base W n cap) (fOE W cap n) h1) (encGtL (WiredOverflow.gates W cap n)) h2 ++
    [((WiredOverflow.gates W cap n).length : ℤ)] ++
    [((n * W + (WiredOverflow.gates W cap n).length : ℕ) : ℤ)] ++ [((n * W + 2 : ℕ) : ℤ)]


theorem coreF_pt (TW TO : LProg) (CW CO : ℕ) (hWc : WcSpec TW CW) (hOut : OutSpec TO CO)
    (base W n cap : ℕ) (hW2 : 2 ≤ W) :
    ∃ Wk, PT (coreFP TW TO) [(base : ℤ), (W : ℤ), ((W - 1 : ℕ) : ℤ), (n : ℤ), (cap : ℤ)] (fun _ => True)
      [((base + min (WiredOverflow.flag W cap n) (n * W + (WiredOverflow.gates W cap n).length) : ℕ) : ℤ)]
      Wk
      ((base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12) ∧
      Wk ≤ 1 + ((18 + 98 * n) + 7 * (48 * n + 8) +
        (CW * (n + (48 * n + 8) + 1) * (W + 1) ^ 2 + 7 * (3 * (WiredOverflow.gates W cap n).length) +
          (1 + (1 + (1 + ((2 + (n * W + 2) * 4) + 7 * (n * W + 2) +
            (1 + (2 + 7 * 1 + ((CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3 + 7 * W + (2 + 5) + 10)) + 10)) + 10))))
          + 10) + 10) := by
  have hoEl : (fOE W cap n).length = 48 * n + 8 := encLEs_cap_length W cap n
  have hoGl : (encGtL (WiredOverflow.gates W cap n)).length = 3 * (WiredOverflow.gates W cap n).length :=
    encGtL_length _
  have hoRl : (fOR W n).length = n * W + 2 := by rw [fOR, srcTab_eq]; simp [flatMap_single]
  have hoOl : (fOO W cap n).length = W := by rw [fOO_eq, encL, List.length_map, wout_length]
  have hoUl : (encL [n]).length = 1 := rfl
  have hval : ∀ X : ℕ, X ≤ base + (n * W + (WiredOverflow.gates W cap n).length) +
      (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3) → ∀ Z,
      (base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12 ≤ Z →
      ((X : ℕ) : ℤ).natAbs < 2 ^ Z := fun X hX Z hZ =>
    natAbs_lt_of (Y := base + (n * W + (WiredOverflow.gates W cap n).length) +
      (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)) (K := CO + CW + 12) hX (by omega)
  -- the last step
  have hcont : ∀ h1 h2 h3 h4 h5 : ℕ, PT (.hget (.var 24) (contP (.var 25) 26))
      (env3 (env3 (env3 (fE4' base W n cap h1 h2) (fOR W n) h3 ++ [((n * W + 1 : ℕ) : ℤ)]) (encL [n]) h4)
        (fOO W cap n) h5)
      (fun m => (((((True ∧ HeapAt m h1 (fOE W cap n)) ∧ HeapAt m h2 (encGtL (WiredOverflow.gates W cap n))) ∧
        HeapAt m h3 (fOR W n)) ∧ HeapAt m h4 (encL [n])) ∧ HeapAt m h5 (fOO W cap n)))
      [((base + min (WiredOverflow.flag W cap n) (n * W + (WiredOverflow.gates W cap n).length) : ℕ) : ℤ)]
      (2 + 5) ((base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12) := by
    intro h1 h2 h3 h4 h5
    have hf : (fOO W cap n).getD 0 0 = ((WiredOverflow.flag W cap n : ℕ) : ℤ) := by
      rw [fOO_eq, encL_getD]; rfl
    refine pt_hget (.var 24) (by simp [Atom.WS, env3, fE4', fE1]) (x := ((WiredOverflow.flag W cap n : ℕ) : ℤ))
      (fun m hq => ?_) (fun m hq => ?_) ?_
    · simp only [env3, fE4', fE1, Atom.ev, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      have := hq.2.2 0 (by rw [hoOl]; omega)
      rw [Nat.add_zero] at this; rw [this, hf]
    · simp only [env3, fE4', fE1, Atom.ev, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      have := hq.2.1; rw [hoOl] at this; omega
    · refine contP_pt _ (by simp [env3, fE4', fE1]) _ base _ (by simp [env3, fE4', fE1])
        (by simp [env3, fE4', fE1]) (by simp [env3, fE4', fE1]) _ (fun Z hZ => ⟨?_, ?_⟩)
      · have := hval (base + (n * W + (WiredOverflow.gates W cap n).length)) (by omega) Z hZ
        simp only [Int.natAbs_natCast] at this; exact this
      · have := hval 1 (by omega) Z hZ
        simp only [Nat.cast_one, Int.natAbs_one] at this; exact this
  have hBo : ∀ X : ℕ, X ≤ base + (n * W + (WiredOverflow.gates W cap n).length) +
      (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3) →
      X.size ≤ (base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size := fun X hX => Nat.size_le_size hX
  -- the result word
  have hout : ∀ h1 h2 h3 h4 : ℕ, PT (matP 22 (shiftP (TO.call 10 22 [.var 1, .var 3, .var 14, .var 5, .var 18, .var 8,
        .var 6, .var 17, .var 21, .lit 1]) 22 1) (.hget (.var 24) (contP (.var 25) 26)))
      (env3 (env3 (fE4' base W n cap h1 h2) (fOR W n) h3 ++ [((n * W + 1 : ℕ) : ℤ)]) (encL [n]) h4)
      (fun m => ((((True ∧ HeapAt m h1 (fOE W cap n)) ∧ HeapAt m h2 (encGtL (WiredOverflow.gates W cap n))) ∧
        HeapAt m h3 (fOR W n)) ∧ HeapAt m h4 (encL [n])))
      [((base + min (WiredOverflow.flag W cap n) (n * W + (WiredOverflow.gates W cap n).length) : ℕ) : ℤ)]
      (CO * (n + (fOE W cap n).length + [n].length + 1) * (W + 1) ^ 3 + 7 * (fOO W cap n).length + (2 + 5) + 10)
      ((base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12) := by
    intro h1 h2 h3 h4
    refine pt_mono (pt_mat3 (hs_and (hs_and (hs_and (hs_and hs_true (hs_heapAt _ _)) (hs_heapAt _ _))
      (hs_heapAt _ _)) (hs_heapAt _ _))
      (pt_eq (pt_call (L := env3 (env3 (fE4' base W n cap h1 h2) (fOR W n) h3 ++ [((n * W + 1 : ℕ) : ℤ)])
          (encL [n]) h4)
        (Q := fun m => ((((True ∧ HeapAt m h1 (fOE W cap n)) ∧ HeapAt m h2 (encGtL (WiredOverflow.gates W cap n))) ∧
          HeapAt m h3 (fOR W n)) ∧ HeapAt m h4 (encL [n])))
        (hOut W n (n * W + 2) (n * W) (n * W + 1) (inWords W) [WiredOverflow.expr W cap n] [n] h1 h3 h4)
        [.var 1, .var 3, .var 14, .var 5, .var 18, .var 8, .var 6, .var 17, .var 21, .lit 1] rfl
        (by simp [Atom.WS, env3, fE4', fE1]) ?_) (rfl : _ = fOO W cap n))
      (fun h5 => hcont h1 h2 h3 h4 h5)) le_rfl ?_
    · intro m hm
      refine ⟨?_, hm.1.1.1.2, hm.1.2, hm.2, cap_letsOK W cap n, by omega, fun i _ => by simp [inWords],
        fun u hu => by simp at hu; simp [hu]⟩
      simp [argVals, env3, fE4', fE1, Atom.ev, fOE]
    · simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, max_le_iff]
      have := hBo (n * W + 2 + CO * (n + (TwinLX.encLEs [Refined.LX.LE.e (WiredOverflow.expr W cap n)]).length +
        [n].length + 1) * (W + 1) ^ 3) (by rw [encLEs_cap_length']; simp only [List.length_singleton]; omega)
      refine ⟨by omega, by simp⟩
  -- the variable list `[n]`, after `n W + 1`
  have hus : ∀ h1 h2 h3 : ℕ, PT (.bind .add (.var 5) (.lit 1) (matP 19 (shiftP (outs [.var 3]) 19 1)
        (matP 22 (shiftP (TO.call 10 22 [.var 1, .var 3, .var 14, .var 5, .var 18, .var 8,
        .var 6, .var 17, .var 21, .lit 1]) 22 1) (.hget (.var 24) (contP (.var 25) 26)))))
      (env3 (fE4' base W n cap h1 h2) (fOR W n) h3)
      (fun m => (((True ∧ HeapAt m h1 (fOE W cap n)) ∧ HeapAt m h2 (encGtL (WiredOverflow.gates W cap n))) ∧
        HeapAt m h3 (fOR W n)))
      [((base + min (WiredOverflow.flag W cap n) (n * W + (WiredOverflow.gates W cap n).length) : ℕ) : ℤ)]
      (1 + (2 * 1 + 7 * (encL [n]).length +
        (CO * (n + (fOE W cap n).length + [n].length + 1) * (W + 1) ^ 3 + 7 * (fOO W cap n).length + (2 + 5) + 10)
        + 10))
      ((base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12) := by
    intro h1 h2 h3
    refine pt_bind .add (.var 5) (.lit 1) (by simp [Atom.WS, env3, fE4', fE1]) trivial (x := ((n * W + 1 : ℕ) : ℤ))
      (by simp [env3, fE4', fE1, Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => hval _ (by omega) Z hB)
    refine pt_mono (pt_mat3 (hs_and (hs_and (hs_and hs_true (hs_heapAt _ _)) (hs_heapAt _ _)) (hs_heapAt _ _))
      (pt_eq (pt_outs [.var 3] (by simp [Atom.WS, env3, fE4', fE1])) (by simp [env3, fE4', fE1, Atom.ev, encL] :
        _ = encL [n]))
      (fun h4 => hout h1 h2 h3 h4)) (by simp) ?_
    simp [argsLmax, Atom.lmax]
  -- the source table
  have hrange : ∀ h1 h2 : ℕ, PT (matP 15 (shiftP (.loop (.var 14) (outs [.var 15])) 15 1)
        (.bind .add (.var 5) (.lit 1) (matP 19 (shiftP (outs [.var 3]) 19 1)
        (matP 22 (shiftP (TO.call 10 22 [.var 1, .var 3, .var 14, .var 5, .var 18, .var 8,
        .var 6, .var 17, .var 21, .lit 1]) 22 1) (.hget (.var 24) (contP (.var 25) 26))))))
      (fE4' base W n cap h1 h2)
      (fun m => ((True ∧ HeapAt m h1 (fOE W cap n)) ∧ HeapAt m h2 (encGtL (WiredOverflow.gates W cap n))))
      [((base + min (WiredOverflow.flag W cap n) (n * W + (WiredOverflow.gates W cap n).length) : ℕ) : ℤ)]
      ((2 + (n * W + 2) * 4) + 7 * (fOR W n).length + (1 + (2 * 1 + 7 * (encL [n]).length +
        (CO * (n + (fOE W cap n).length + [n].length + 1) * (W + 1) ^ 3 + 7 * (fOO W cap n).length + (2 + 5) + 10)
        + 10)) + 10)
      ((base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12) := by
    intro h1 h2
    have hS : StableM (fun m => ((True ∧ HeapAt m h1 (fOE W cap n)) ∧
        HeapAt m h2 (encGtL (WiredOverflow.gates W cap n)))) :=
      (hs_and (hs_and hs_true (hs_heapAt _ _)) (hs_heapAt _ _)).stable
    have hl := pt_loop (L := fE4' base W n cap h1 h2)
      (Q := fun m => ((True ∧ HeapAt m h1 (fOE W cap n)) ∧ HeapAt m h2 (encGtL (WiredOverflow.gates W cap n))))
      (.var 14) (by simp [Atom.WS, fE4', env3, fE1]) rfl (C := n * W + 2) (by simp only [Atom.ev, fE4', env3, fE1,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]) hS
      (by simp [outs, LProg.WS, Atom.WS, fE4', env3, fE1]) (fun i => [(i : ℤ)]) (fun _ => 2) 0
      (fun i _ => pt_eq (pt_outs [.var 15] (by simp [Atom.WS, fE4', env3, fE1])) (by simp [Atom.ev, fE4', env3, fE1]))
    refine pt_mono (pt_mat3 (hs_and (hs_and hs_true (hs_heapAt _ _)) (hs_heapAt _ _))
      (pt_eq (pt_mono hl (by simp) le_rfl) (by rw [fOR, srcTab_eq] : _ = fOR W n))
      (fun h3 => hus h1 h2 h3)) le_rfl (by simp)
  -- the number of gates, `n W + g`, `n W + 2`
  have hdiv : ∀ h1 h2 : ℕ, PT (.bind .div (.var 9) (.lit 3) <| .bind .add (.var 5) (.var 12) <|
        .bind .add (.var 5) (.lit 2) <| matP 15 (shiftP (.loop (.var 14) (outs [.var 15])) 15 1)
        (.bind .add (.var 5) (.lit 1) (matP 19 (shiftP (outs [.var 3]) 19 1)
        (matP 22 (shiftP (TO.call 10 22 [.var 1, .var 3, .var 14, .var 5, .var 18, .var 8,
        .var 6, .var 17, .var 21, .lit 1]) 22 1) (.hget (.var 24) (contP (.var 25) 26))))))
      (env3 (env3 (fE1 base W n cap) (fOE W cap n) h1) (encGtL (WiredOverflow.gates W cap n)) h2)
      (fun m => ((True ∧ HeapAt m h1 (fOE W cap n)) ∧ HeapAt m h2 (encGtL (WiredOverflow.gates W cap n))))
      [((base + min (WiredOverflow.flag W cap n) (n * W + (WiredOverflow.gates W cap n).length) : ℕ) : ℤ)]
      (1 + (1 + (1 + ((2 + (n * W + 2) * 4) + 7 * (fOR W n).length + (1 + (2 * 1 + 7 * (encL [n]).length +
        (CO * (n + (fOE W cap n).length + [n].length + 1) * (W + 1) ^ 3 + 7 * (fOO W cap n).length + (2 + 5) + 10)
        + 10)) + 10))))
      ((base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12) := by
    intro h1 h2
    refine pt_bind .div (.var 9) (.lit 3) (by simp [Atom.WS, env3, fE1]) trivial
      (x := ((WiredOverflow.gates W cap n).length : ℤ)) ?_ ?_ (fun Z m hB _ _ _ _ => by
        have := hval (WiredOverflow.gates W cap n).length (by omega) Z hB
        simpa using this)
    · simp only [env3, fE1, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, Op.app, hoGl]
      omega
    refine pt_bind .add (.var 5) (.var 12) (by simp [Atom.WS, env3, fE1]) (by simp [Atom.WS, env3, fE1])
      (x := ((n * W + (WiredOverflow.gates W cap n).length : ℕ) : ℤ)) (by simp [env3, fE1, Atom.ev, Op.app]) ?_
      (fun Z m hB _ _ _ _ => hval _ (by omega) Z hB)
    refine pt_bind .add (.var 5) (.lit 2) (by simp [Atom.WS, env3, fE1]) trivial
      (x := ((n * W + 2 : ℕ) : ℤ)) (by simp [env3, fE1, Atom.ev, Op.app]) (hrange h1 h2)
      (fun Z m hB _ _ _ _ => hval _ (by omega) Z hB)
  -- the canonical circuit
  have hwc : ∀ h1 : ℕ, PT (matP 9 (shiftP (TW.call 4 9 [.var 1, .var 3, .var 8, .var 6]) 9 1) <|
        .bind .div (.var 9) (.lit 3) <| .bind .add (.var 5) (.var 12) <|
        .bind .add (.var 5) (.lit 2) <| matP 15 (shiftP (.loop (.var 14) (outs [.var 15])) 15 1)
        (.bind .add (.var 5) (.lit 1) (matP 19 (shiftP (outs [.var 3]) 19 1)
        (matP 22 (shiftP (TO.call 10 22 [.var 1, .var 3, .var 14, .var 5, .var 18, .var 8,
        .var 6, .var 17, .var 21, .lit 1]) 22 1) (.hget (.var 24) (contP (.var 25) 26))))))
      (env3 (fE1 base W n cap) (fOE W cap n) h1)
      (fun m => (True ∧ HeapAt m h1 (fOE W cap n)))
      [((base + min (WiredOverflow.flag W cap n) (n * W + (WiredOverflow.gates W cap n).length) : ℕ) : ℤ)]
      (CW * (n + (TwinLX.encLEs ([WiredOverflow.expr W cap n].map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2 +
        7 * (encGtL (WiredOverflow.gates W cap n)).length +
        (1 + (1 + (1 + ((2 + (n * W + 2) * 4) + 7 * (fOR W n).length + (1 + (2 * 1 + 7 * (encL [n]).length +
        (CO * (n + (fOE W cap n).length + [n].length + 1) * (W + 1) ^ 3 + 7 * (fOO W cap n).length + (2 + 5) + 10)
        + 10)) + 10)))) + 10)
      ((base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12) := by
    intro h1
    refine pt_mono (pt_mat3 (hs_and hs_true (hs_heapAt _ _))
      (pt_eq (pt_call (L := env3 (fE1 base W n cap) (fOE W cap n) h1)
        (Q := fun m => (True ∧ HeapAt m h1 (fOE W cap n)))
        (hWc W n [WiredOverflow.expr W cap n] h1) [.var 1, .var 3, .var 8, .var 6] rfl
        (by simp [Atom.WS, env3, fE1]) (fun m hm => ⟨by simp [argVals, env3, fE1, Atom.ev, fOE], hm.2,
          cap_letsOK W cap n, by omega⟩)) (rfl : _ = encGtL (WiredOverflow.gates W cap n)))
      (fun h2 => hdiv h1 h2)) le_rfl ?_
    simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, max_le_iff]
    omega
  -- the encoded expression
  have henc : PT (matP 6 (shiftP (encP.call 3 6 [.var 2, .var 4, .var 3]) 6 1) <|
        matP 9 (shiftP (TW.call 4 9 [.var 1, .var 3, .var 8, .var 6]) 9 1) <|
        .bind .div (.var 9) (.lit 3) <| .bind .add (.var 5) (.var 12) <|
        .bind .add (.var 5) (.lit 2) <| matP 15 (shiftP (.loop (.var 14) (outs [.var 15])) 15 1)
        (.bind .add (.var 5) (.lit 1) (matP 19 (shiftP (outs [.var 3]) 19 1)
        (matP 22 (shiftP (TO.call 10 22 [.var 1, .var 3, .var 14, .var 5, .var 18, .var 8,
        .var 6, .var 17, .var 21, .lit 1]) 22 1) (.hget (.var 24) (contP (.var 25) 26))))))
      (fE1 base W n cap) (fun _ => True)
      [((base + min (WiredOverflow.flag W cap n) (n * W + (WiredOverflow.gates W cap n).length) : ℕ) : ℤ)]
      ((18 + 98 * n) + 7 * (fOE W cap n).length +
        (CW * (n + (TwinLX.encLEs ([WiredOverflow.expr W cap n].map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2 +
        7 * (encGtL (WiredOverflow.gates W cap n)).length +
        (1 + (1 + (1 + ((2 + (n * W + 2) * 4) + 7 * (fOR W n).length + (1 + (2 * 1 + 7 * (encL [n]).length +
        (CO * (n + (fOE W cap n).length + [n].length + 1) * (W + 1) ^ 3 + 7 * (fOO W cap n).length + (2 + 5) + 10)
        + 10)) + 10)))) + 10) + 10)
      ((base + (n * W + (WiredOverflow.gates W cap n).length) +
        (n * W + 2 + CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3)).size + CO + CW + 12) := by
    refine pt_mono (pt_mat3 hs_true
      (pt_eq (pt_call (L := fE1 base W n cap) (Q := fun _ => True) (encP_pt W cap n) [.var 2, .var 4, .var 3] rfl
        (by simp [Atom.WS, fE1]) (fun m _ => ⟨by simp [argVals, fE1, Atom.ev], trivial⟩))
        (rfl : _ = fOE W cap n))
      (fun h1 => hwc h1)) le_rfl ?_
    simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, max_le_iff]
    omega
  refine ⟨_, pt_bind .mul (.var 3) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((n * W : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) henc (fun Z m hB _ _ _ _ => hval _ (by omega) Z hB), ?_⟩
  simp only [hoEl, hoGl, hoRl, hoUl, hoOl, encLEs_cap_length, List.length_singleton]
  omega


/-! ## The top of the flag twin -/

/-- **The flag twin** over `[base, d, w, e]`. -/
def capFP (TW TO : LProg) : LProg :=
  .bind .add (.var 2) (.var 3) <| .bind .add (.var 4) (.lit 5) <| .bind .sub (.var 5) (.lit 1) <|
  .bind .mul (.var 1) (.var 1) <| .bind .mul (.var 7) (.lit 2) <| .bind .add (.var 3) (.lit 1) <|
  tabP .mul 2 (.lit 1) (.var 9) 10 <|
  .bind .add (.var 10) (.var 9) <| .hget (.var 11) <|
  (coreFP TW TO).call 5 13 [.var 0, .var 5, .var 6, .var 8, .var 12]

/-- The constant of the flag twin. -/
def capCF (CW CO : ℕ) : ℕ := 5000 + 200 * CW + 200 * CO

/-- The work bound of the flag core. -/
def coreFB (CW CO n W g : ℕ) : ℕ :=
  1 + ((18 + 98 * n) + 7 * (48 * n + 8) +
    (CW * (n + (48 * n + 8) + 1) * (W + 1) ^ 2 + 7 * (3 * g) +
      (1 + (1 + (1 + ((2 + (n * W + 2) * 4) + 7 * (n * W + 2) +
        (1 + (2 + 7 * 1 + ((CO * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3 + 7 * W + (2 + 5) + 10)) + 10)) + 10))))
      + 10) + 10)

theorem capF_arith (CW CO d w e g : ℕ) (hg : g ≤ 2 + 6 * (w + e + 5) ^ 2 * (12 * (d * (d * 2)) + 1)) :
    6 + ((1 + (2 + coreFB CW CO (d * (d * 2)) (w + e + 5) g)) + 8 * (e + 1) + 5) ≤
      capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3 ∧
    d * (d * 2) * (w + e + 5) + g + (d * (d * 2) * (w + e + 5) + 2 +
        CO * (d * (d * 2) + (48 * (d * (d * 2)) + 8) + 1 + 1) * (w + e + 5 + 1) ^ 3) ≤
      capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3 := by
  unfold coreFB
  have hn : d * (d * 2) = 2 * (d * d) := by ring
  have hV : w + e + 5 + 1 = w + e + 6 := by ring
  rw [hn] at hg ⊢
  rw [hV]
  set X := d * d with hX
  set V := w + e + 6 with hVdef
  set M := (X + 1) * V ^ 3 with hM
  have hV1 : 1 ≤ V := by omega
  have hV3 : 1 ≤ V ^ 3 := Nat.one_le_pow _ _ hV1
  have hW2 : (w + e + 5) ^ 2 ≤ V ^ 3 :=
    le_trans (Nat.pow_le_pow_left (by omega : w + e + 5 ≤ V) 2) (Nat.pow_le_pow_right hV1 (by norm_num))
  have hV2 : V ^ 2 ≤ V ^ 3 := Nat.pow_le_pow_right hV1 (by norm_num)
  have hW1 : w + e + 5 ≤ V ^ 3 := le_trans (by nlinarith) hW2
  have hXV : X * V ^ 3 ≤ M := by rw [hM]; nlinarith
  have hVM : V ^ 3 ≤ M := by rw [hM]; nlinarith
  have hXW := Nat.mul_le_mul_left X hW1
  have hXW2 := Nat.mul_le_mul_left X hW2
  have hXV2 := Nat.mul_le_mul_left X hV2
  have hX1 : X ≤ X * V ^ 3 := Nat.le_mul_of_pos_right X hV3
  have a2 : 2 * X * (w + e + 5) ≤ 2 * M := by nlinarith
  have a3 : 2 * X ≤ 2 * M := by nlinarith
  have a4 : (2 * X + (48 * (2 * X) + 8) + 1) * V ^ 2 ≤ 107 * M := by nlinarith
  have a4' : (2 * X + (48 * (2 * X) + 8) + 1 + 1) * V ^ 3 ≤ 108 * M := by nlinarith
  have a5 : g ≤ 2 + 150 * M := by nlinarith
  have a7 : CW * (2 * X + (48 * (2 * X) + 8) + 1) * V ^ 2 ≤ 107 * (CW * M) := by
    have h := Nat.mul_le_mul_left CW a4
    calc _ = CW * ((2 * X + (48 * (2 * X) + 8) + 1) * V ^ 2) := by ring
      _ ≤ CW * (107 * M) := h
      _ = 107 * (CW * M) := by ring
  have a8 : CO * (2 * X + (48 * (2 * X) + 8) + 1 + 1) * V ^ 3 ≤ 108 * (CO * M) := by
    have h := Nat.mul_le_mul_left CO a4'
    calc _ = CO * ((2 * X + (48 * (2 * X) + 8) + 1 + 1) * V ^ 3) := by ring
      _ ≤ CO * (108 * M) := h
      _ = 108 * (CO * M) := by ring
  have a9 : e ≤ M := by nlinarith
  have a10 : w + e + 5 ≤ M := le_trans hW1 hVM
  have hR : capCF CW CO * (X + 1) * V ^ 3 = 5000 * M + 200 * (CW * M) + 200 * (CO * M) := by
    rw [hM, capCF]; ring
  rw [hR]
  constructor <;> omega

theorem capTopF_body (TW TO : LProg) (CW CO : ℕ) (hWc : WcSpec TW CW) (hOut : OutSpec TO CO)
    (base d w e h0 : ℕ) :
    PT (.bind .add (.var 10) (.var 9) (.hget (.var 11) ((coreFP TW TO).call 5 13
        [.var 0, .var 5, .var 6, .var 8, .var 12])))
      ([(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++ [((w + e + 5 : ℕ) : ℤ)] ++
        [((w + e + 5 - 1 : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [((WiredArrayCap.N d : ℕ) : ℤ)] ++
        [((e + 1 : ℕ) : ℤ)] ++ [(h0 : ℤ)])
      (fun m => True ∧ HeapAt m h0 ((List.range (e + 1 + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)))
      [(WiredArrayCap.flag base d w e : ℤ)]
      (1 + (2 + coreFB CW CO (WiredArrayCap.N d) (w + e + 5)
        (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d)).length))
      ((base + capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3).size + capCF CW CO * (e + 2)) := by
  have hC1 : 1 ≤ capCF CW CO := by unfold capCF; omega
  have hCe : CO + CW + 12 ≤ capCF CW CO * (e + 2) := by
    have : capCF CW CO ≤ capCF CW CO * (e + 2) := Nat.le_mul_of_pos_right _ (by omega)
    unfold capCF at this ⊢; omega
  have hW2 : 2 ≤ w + e + 5 := by omega
  have hcap : 2 ^ (e + 1) < 2 ^ (w + e + 5 - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨-, hglen⟩ := cap_gates_facts (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d) hW2 hcap
  obtain ⟨Wk, hcore, hWk⟩ := coreF_pt TW TO CW CO hWc hOut base (w + e + 5) (WiredArrayCap.N d) (2 ^ (e + 1)) hW2
  have harith := capF_arith CW CO d w e _ hglen
  have hNd : WiredArrayCap.N d = d * (d * 2) := rfl
  have hsz : base + (WiredArrayCap.N d * (w + e + 5) +
      (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d)).length) +
      (WiredArrayCap.N d * (w + e + 5) + 2 + CO * (WiredArrayCap.N d + (48 * WiredArrayCap.N d + 8) + 1 + 1) *
        (w + e + 5 + 1) ^ 3) ≤ base + capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3 := by
    have := harith.2
    simp only [hNd] at this ⊢; omega
  have hcall := pt_mono (pt_eq (pt_call (L := [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++
      [((w + e + 5 : ℕ) : ℤ)] ++ [((w + e + 5 - 1 : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++
      [((WiredArrayCap.N d : ℕ) : ℤ)] ++ [((e + 1 : ℕ) : ℤ)] ++ [(h0 : ℤ)] ++ [((h0 + (e + 1) : ℕ) : ℤ)] ++
      [((2 ^ (e + 1) : ℕ) : ℤ)])
    (Q := fun m => True ∧ HeapAt m h0 ((List.range (e + 1 + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)))
    (pt_mono hcore (W' := coreFB CW CO (WiredArrayCap.N d) (w + e + 5)
      (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d)).length) hWk le_rfl)
    [.var 0, .var 5, .var 6, .var 8, .var 12] rfl (by simp [Atom.WS]) (fun m _ => ⟨by simp [argVals, Atom.ev], trivial⟩))
    (show _ = [(WiredArrayCap.flag base d w e : ℤ)] by rfl))
    le_rfl (B' := (base + capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3).size + capCF CW CO * (e + 2)) (by
      simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        Nat.max_zero]
      have := Nat.size_le_size hsz
      omega)
  refine pt_bind .add (.var 10) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (e + 1) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
    (pt_hget (.var 11) (by simp [Atom.WS]) (x := ((2 ^ (e + 1) : ℕ) : ℤ)) (fun m hq => ?_) (fun m hq => ?_) hcall)
    (fun Z m _ _ hM hq _ => ?_)
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Int.toNat_natCast]
    rw [hq.2.2 _ (by simp), (show ((List.range (e + 1 + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)) = powTab (e + 1) from rfl),
      powTab_getD le_rfl]
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Int.toNat_natCast]
    have := hq.2.1; simp at this; omega
  · have := hq.2.1; have := hM.2.2.2; simp at *; omega

/-- **(g2) The flag wire of the entry guard**, explicit constant `capCF CW CO`. -/
theorem capFlag_pt (TW TO : LProg) (CW CO : ℕ) (hWc : WcSpec TW CW) (hOut : OutSpec TO CO) (base d w e : ℕ) :
    PT (capFP TW TO) [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)] (fun _ => True)
      [(WiredArrayCap.flag base d w e : ℤ)]
      (capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3)
      ((base + capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3).size + capCF CW CO * (e + 2)) := by
  have hC1 : 1 ≤ capCF CW CO := by unfold capCF; omega
  have hCe : e + 2 ≤ capCF CW CO * (e + 2) := Nat.le_mul_of_pos_left _ hC1
  have hY := cap_bnd (d := d) (w := w) (e := e) hC1 base
  have hW2 : 2 ≤ w + e + 5 := by omega
  have hcap : 2 ^ (e + 1) < 2 ^ (w + e + 5 - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨-, hglen⟩ := cap_gates_facts (w + e + 5) (2 ^ (e + 1)) (WiredArrayCap.N d) hW2 hcap
  have htab := pt_tab (o := .mul) (v := 2) (x0 := .lit 1) (c := .var 9) (k := 10)
    (L := [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++
      [((w + e + 5 : ℕ) : ℤ)] ++ [((w + e + 5 - 1 : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++
      [((WiredArrayCap.N d : ℕ) : ℤ)] ++ [((e + 1 : ℕ) : ℤ)])
    (Q := fun _ => True) rfl hs_true trivial (by simp [Atom.WS]) rfl
    (fun i => ((2 ^ i : ℕ) : ℤ)) (K := e + 1) (by simp [Atom.ev]) (by simp [Atom.ev])
    (fun i => by simp only [Op.app]; push_cast; ring) (Bt := e + 2)
    (fun Z hB _ i hi => by
      have h1 : 2 ^ (i + 1) ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) hi
      have h2 : 2 ^ (e + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
      simp only [Int.natAbs_natCast]; omega)
    (fun h => capTopF_body TW TO CW CO hWc hOut base d w e h)
  have hnum : ∀ X : ℕ, X ≤ (d * d + 1) * (w + e + 6) → ∀ Z,
      (base + capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3).size + capCF CW CO * (e + 2) ≤ Z →
      ((X : ℕ) : ℤ).natAbs < 2 ^ Z :=
    fun X hX Z hZ => natAbs_lt_of (Y := base + capCF CW CO * (d * d + 1) * (w + e + 6) ^ 3)
      (K := capCF CW CO * (e + 2)) (by omega) hZ
  have hN : WiredArrayCap.N d ≤ (d * d + 1) * (w + e + 6) := by unfold WiredArrayCap.N; nlinarith
  have hWb : w + e + 6 ≤ (d * d + 1) * (w + e + 6) := Nat.le_mul_of_pos_left _ (by omega)
  have hdd : d * d + 1 ≤ (d * d + 1) * (w + e + 6) := Nat.le_mul_of_pos_right _ (by omega)
  refine pt_mono (pt_bind .add (.var 2) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((w + e : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app])
    (pt_bind .add (.var 4) (.lit 5) (by simp [Atom.WS]) trivial (x := ((w + e + 5 : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app])
    (pt_bind .sub (.var 5) (.lit 1) (by simp [Atom.WS]) trivial (x := ((w + e + 5 - 1 : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; omega)
    (pt_bind .mul (.var 1) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d * d : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app])
    (pt_bind .mul (.var 7) (.lit 2) (by simp [Atom.WS]) trivial (x := ((WiredArrayCap.N d : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app, WiredArrayCap.N]; ring)
    (pt_bind .add (.var 3) (.lit 1) (by simp [Atom.WS]) trivial (x := ((e + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
      (pt_mono htab le_rfl (by simp [Atom.lmax]; omega))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB))
      (fun Z m hB _ _ _ _ => hnum _ hN Z hB))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB))
      (fun Z m hB _ _ _ _ => hnum _ (by omega) Z hB)) ?_ le_rfl
  have := (capF_arith CW CO d w e _ hglen).1
  have hNd : WiredArrayCap.N d = d * (d * 2) := rfl
  simp only [hNd] at this ⊢
  omega

/--  **(g2) The flag wire** (`capFlag_twin'` with an explicit constant from the two twins). -/
theorem capFlag_twin' : ∃ (T : LProg) (C : ℕ), ∀ (base d w e : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)])
      (fun _ _ => [(WiredArrayCap.flag base d w e : ℤ)])
      (fun _ => C * (d * d + 1) * (w + e + 6) ^ 3)
      (fun _ => (base + C * (d * d + 1) * (w + e + 6) ^ 3).size + C * (e + 2)) := by
  obtain ⟨TW, CW, hWc⟩ := GateTwin.wcircLets_twin
  obtain ⟨TO, CO, hOut⟩ := GateTwin.compLetsOut_twin
  exact ⟨capFP TW TO, capCF CW CO, fun base d w e => pt_true (capFlag_pt TW TO CW CO hWc hOut base d w e)⟩

end GuardTwin

end RandomSubcubic

end LinearQuerySynthesis
