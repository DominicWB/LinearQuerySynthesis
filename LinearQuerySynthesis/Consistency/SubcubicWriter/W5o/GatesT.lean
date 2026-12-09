import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgJ
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.PatchT
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.G0Clean

set_option autoImplicit false

/-!
# Kernel gate-word emission twin (`gates_twin_proved`)

Proves `gates_twin_of` and instantiates it with `KernelTwin.wcircLets_twin_clean` to obtain `gates_twin_proved`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC Bilinear BilinearEmit BooleanLower ComplexWireChain GateTwin

/-! ## Pure bounds on `progEnc` length and `gates0` length -/

def lineLen (k r : ℕ) : ℕ := k * (12 * k + 4) + 4 * k + 12 * r + 40

theorem addsEnc_len (n σ : ℕ) : (addsEnc n σ).length = 4 * n := by
  unfold addsEnc; rw [List.length_flatMap]; simp; ring

theorem dotEnc_len (n : ℕ) (c : ℕ → ℤ) (x : ℕ → ℕ) : (dotEnc n c x).length = 12 * n + 4 := by
  unfold dotEnc
  rw [List.length_append, List.length_append, List.length_flatMap, addsEnc_len]
  simp [termEnc]; ring

theorem formEnc_len (n : ℕ) (c : ℕ → ℕ → ℤ) (x : ℕ → ℕ → ℕ) :
    (formEnc n c x).length = n * (12 * n + 4) + 4 + 4 * n := by
  unfold formEnc
  rw [List.length_append, List.length_append, List.length_flatMap, addsEnc_len]
  simp [dotEnc_len]

theorem emitT_len_le {k r : ℕ} (q : Scheme k r) (h : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ) :
    (emitT q h st).length ≤ lineLen k r := by
  unfold emitT; dsimp only
  split_ifs
  · simp [mulEnc, lineLen]
  · simp only [formLineEnc, List.length_append, formEnc_len, endEnc, List.length_cons, List.length_nil, lineLen]
    omega
  · simp only [outLineEnc, List.length_append, dotEnc_len, endEnc, List.length_cons, List.length_nil, lineLen]
    omega

theorem divEnc_len (i t : ℕ) : (divEnc i t).length = 32 := rfl

private theorem flatMap_range_len_le {α : Type} (f : ℕ → List α) (M : ℕ) (hf : ∀ i, (f i).length ≤ M) :
    ∀ n, ((List.range n).flatMap f).length ≤ M * n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
    have ih := flatMap_range_len_le f M hf n
    have h1 := hf n
    have : M * (n + 1) = M * n + M := by ring
    omega

theorem progEnc_len_le (K : Kernel) :
    (TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e)).length ≤
      lineLen K.k K.r * (count K.k K.r K.h + cells K.k K.h) := by
  rw [← progEnc_eq K, progEnc, List.length_append]
  have h1 := flatMap_range_len_le (fun x => emitT K.q K.h ((dstep (k := K.k) (r := K.r) K.h)^[K.h]
    (0, x, 0, cells K.k K.h, kb K))) (lineLen K.k K.r) (fun _ => emitT_len_le K.q K.h _) (count K.k K.r K.h)
  have h2 := flatMap_range_len_le (fun l => divEnc (outBase K.k K.r K.h (kb K) + l) (5 * kd K))
    (lineLen K.k K.r) (fun _ => by rw [divEnc_len]; unfold lineLen; omega) (cells K.k K.h)
  have : lineLen K.k K.r * (count K.k K.r K.h + cells K.k K.h) =
      lineLen K.k K.r * count K.k K.r K.h + lineLen K.k K.r * cells K.k K.h := by ring
  omega

theorem cells_mul_blk_le (K : Kernel) : cells K.k K.h * blk K.W ≤ (gates0 K).length := by
  have hg0 : gates0 K = wcirc K.W (kb K) (letsProg (kb K)
      (expressions (generate K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
        (IndexCost.contiguous K.k K.h (cells K.k K.h))) ++
       (ExactProduct.divs (kd K) (kD K) (outBase K.k K.r K.h (kb K)) (cells K.k K.h)).map zeroCst)) := rfl
  have hpre : (expressions (generate K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
      (IndexCost.contiguous K.k K.h (cells K.k K.h)))).length = count K.k K.r K.h := by
    simp [expressions, generate_length]
  have htl : ExactProduct.divs (kd K) (kD K) (outBase K.k K.r K.h (kb K)) (cells K.k K.h) =
      (List.range (cells K.k K.h)).map
        (fun j => SignedDivision.divExpr (kd K) (kD K) (outBase K.k K.r K.h (kb K) + 0 + j)) := by
    simp only [ExactProduct.divs, Nat.add_zero]
    exact ofFn_val (fun j => SignedDivision.divExpr (kd K) (kD K) (outBase K.k K.r K.h (kb K) + j)) _
  have hout := out_end' K.k K.r K.h (kb K)
  have hR0 : ∀ i, (inWords K.W i).length = K.W := fun i => by simp [inWords]
  rw [hg0]
  unfold wcirc letsProg
  rw [letsComp_append, letsComp_zeroCst, htl,
    letsComp_divs _ _ _ _ 0 _ _ _ (by rw [hpre]; omega), linesI_zero, comp_append]
  set P := (letsComp (expressions (generate K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
    (IndexCost.contiguous K.k K.h (cells K.k K.h)))) id (kb K) (kb K)).1
  set n1 := kb K + P.length
  set c1 := SLC.comp K.W (kb K * K.W) (kb K * K.W + 1) (kb K * K.W + 2) (inWords K.W) (kb K) P
  set xfn : ℕ → ℕ := fun j =>
    (letsComp (expressions (generate K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
      (IndexCost.contiguous K.k K.h (cells K.k K.h)))) id (kb K) (kb K)).2
      (outBase K.k K.r K.h (kb K) + 0 + j)
  have hE2 := (lines_patch K.W (kb K * K.W) (kb K * K.W + 1) [] 0 0 0 (5 * kd K)
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
    (cells K.k K.h) xfn (kb K * K.W + 2 + c1.1.length) c1.2 n1
    (comp_snd_len _ _ _ _ hR0)).2
  simp only [List.length_cons, List.length_append]
  rw [hE2]
  omega

theorem blk_le (W : ℕ) : blk W ≤ 20 * (W + 1) ^ 2 := by
  have : W * (W + 1) / 2 ≤ W * (W + 1) := Nat.div_le_self _ _
  simp only [blk, mulLen]; nlinarith

theorem heapAt_mat_new (m : Mem) (T : LProg) (env v : List ℤ) :
    HeapAt (matMem m (T.run env m) v) (T.run env m).heap.length v :=
  heapAt_end m.buf (T.run env m).heap v

/-! ## Gate-word emission programs -/

/-- Final patching stage at depth 15 (`[h, aE, lenE, W, d, c, kb, blkW, ntail, lenG3, endG, aG, lenB, endB, aB]`). -/
def gatesEnd : LProg :=
  .bind .div (.var 9) (.lit 3) <|
  .bind .sub (.var 15) (.var 8) <|
  patchP.call 5 17 [.var 3, .var 16, .var 11, .var 15, .var 14]

/-- Division-constant bit-table stage at depth 12. -/
def gatesBits (den : ℕ) : LProg :=
  .bind .mul (.lit 3) (.var 0) (bitsP.call 4 13 [.var 3, .var 4, .lit den, .var 12])

/-- Middle stage at depth 9 (`[h, aE, lenE, W, d, c, kb, blkW, ntail]`): compile `gates0`, compute `btabS`, patch. -/
def gatesMid (T_WC : LProg) (den : ℕ) : LProg :=
  matP 9 (shiftP (T_WC.call 4 9 [.var 3, .var 6, .var 1, .var 2]) 9 1) <|
  matP 12 (shiftP (gatesBits den) 12 1) <|
  gatesEnd

/-- Setup stage 3 at depth 6 (`[h, aE, lenE, c, kb, d]`): compute `W, blk W, ntail` and call `gatesMid`. -/
def gatesSetup3 (T_WC : LProg) (den : ℕ) : LProg :=
  chain [(.mul, .lit 11, .var 5), (.add, .var 6, .lit 1), (.add, .var 7, .lit 1), (.mul, .var 7, .var 8),
    (.div, .var 9, .lit 2), (.mul, .var 7, .var 7), (.mul, .lit 5, .var 11), (.add, .var 10, .var 12),
    (.mul, .lit 14, .var 7), (.add, .var 14, .var 13), (.mul, .var 3, .var 15)] <|
  (gatesMid T_WC den).call 9 17 [.var 0, .var 1, .var 2, .var 7, .var 5, .var 3, .var 4, .var 15, .var 16]

/-- Setup stage 2 at depth 8 (`[h, C, w, s, aE, lenE, c, kb]`): compute `d = kd K` and call `gatesSetup3`. -/
def gatesSetup2 {k r : ℕ} (q : Scheme k r) (T_WC : LProg) : LProg :=
  chain [(.mul, .var 3, .var 0), (.mul, .lit 3, .var 8), (.mul, .lit 2, .var 2), (.add, .var 10, .var 9),
    (.mul, .lit 2, .var 11), (.mul, .lit ((1 + r + k + k * k : ℕ) : ℤ), .var 1), (.add, .var 12, .var 13),
    (.mul, .lit ((3 * q.den : ℕ) : ℤ), .var 0), (.add, .var 14, .var 15), (.add, .var 16, .lit 4)] <|
  (gatesSetup3 T_WC q.den).call 6 18 [.var 0, .var 4, .var 5, .var 6, .var 7, .var 17]

/-- Setup stage 1 at depth 10 (`[h, C, w, s, lenE, endE, aE, lenT, endT, aT]`): read `k^h`, compute `c, kb`. -/
def gatesSetup1 {k r : ℕ} (q : Scheme k r) (T_WC : LProg) : LProg :=
  .bind .add (.var 0) (.var 0) <|
  .bind .add (.var 9) (.var 10) <|
  .hget (.var 11) <|
  .bind .mul (.var 12) (.var 12) <|
  .bind .add (.var 13) (.var 13) <|
  (gatesSetup2 q T_WC).call 8 15 [.var 0, .var 1, .var 2, .var 3, .var 6, .var 4, .var 13, .var 14]

/-- Full gate-word emission twin at depth 4 (`[h, C, w, s]`). -/
def gatesP {k r : ℕ} (q : Scheme k r) (T_WC : LProg) : LProg :=
  matP 4 (shiftP (progP q) 4 1) <|
  matP 7 (shiftP ((levP k r).call 1 7 [.var 0]) 7 1) <|
  gatesSetup1 q T_WC

/-- Scheme-dependent constant for `gates_twin_proved`. -/
def gatesC {k r : ℕ} (q : Scheme k r) (CW : ℕ) : ℕ :=
  (50 * CW + 10) * (lineLen k r + 4) + progC q + 20 * q.den + 2000

/-! ## Modular stage proofs -/

private def gEnv9 (K : Kernel) (E : List ℤ) (aE : ℕ) : List ℤ :=
  [(K.h : ℤ), (aE : ℤ), (E.length : ℤ), (K.W : ℤ), (kd K : ℤ), ((cells K.k K.h : ℕ) : ℤ),
   ((kb K : ℕ) : ℤ), ((blk K.W : ℕ) : ℤ), ((cells K.k K.h * blk K.W : ℕ) : ℤ)]

private def gEnv12 (K : Kernel) (E : List ℤ) (aE endG aG : ℕ) : List ℤ :=
  gEnv9 K E aE ++ [((3 * (gates0 K).length : ℕ) : ℤ), (endG : ℤ), (aG : ℤ)]

private def gEnv15 (K : Kernel) (E : List ℤ) (p : ℕ × ℕ × ℕ × ℕ × ℕ) : List ℤ :=
  gEnv12 K E p.1 p.2.1 p.2.2.1 ++ [((3 * K.W : ℕ) : ℤ), (p.2.2.2.1 : ℤ), (p.2.2.2.2 : ℤ)]

private theorem gatesEnd_twin (K : Kernel) (E : List ℤ) (B0 : ℕ)
    (hcap : ∀ Z, B0 ≤ Z → 25 * (K.W + 1) ^ 2 + 3 * (gates0 K).length + 30 < 2 ^ Z)
    (hBpatch : patchB K.W (gates0 K).length ≤ B0) :
    IsTwin gatesEnd 15
      (fun ys m => ∃ p, ys = gEnv15 K E p ∧ HeapAt m p.2.2.1 (encGtL (gates0 K)) ∧
        HeapAt m p.2.2.2.2 (encL (btab K.W (kd K) (kD K))))
      (fun _ _ => encGtL K.gs)
      (fun _ => 40 * ((gates0 K).length + 1) + 2) (fun _ => B0) := by
  have hWge := kW_ge K
  have hntail_le := cells_mul_blk_le K
  have hbt_len : (btab K.W (kd K) (kD K)).length = 3 * K.W := btab_len K.W (kd K) (kD K)
  have hPat : IsTwin patchP 5
      (fun xs m => ∃ (aG aB : ℕ), xs = [(K.W : ℤ), (npre K : ℤ), (aG : ℤ), ((gates0 K).length : ℤ), (aB : ℤ)] ∧
        HeapAt m aG (encGtL (gates0 K)) ∧ HeapAt m aB (encL (btab K.W (kd K) (kD K))))
      (fun _ _ => encGtL K.gs) (fun _ => 40 * ((gates0 K).length + 1)) (fun _ => patchB K.W (gates0 K).length) := by
    have hex := isTwin_ex (ι := ℕ × ℕ) (0, 0) fun ab =>
      patch_twin K.W (npre K) ab.1 (gates0 K).length ab.2 (gates0 K) (btab K.W (kd K) (kD K))
        (by omega) rfl (by simp [npre]) hbt_len (btab_lt2 K.W (kd K) (kD K))
    exact hex.mono (by rintro xs m - ⟨aG, aB, hx, hG, hB⟩; exact ⟨(aG, aB), hx, hG, hB⟩)
      (fun _ _ _ _ => by rw [gs_eq K]) (fun _ => le_refl _) (fun _ => le_refl _)
  have hEndCall := TW5.callS (k := 17)
    (pre := fun ys m => ∃ p, ys = gEnv15 K E p ++ [((gates0 K).length : ℤ), (npre K : ℤ)] ∧
      HeapAt m p.2.2.1 (encGtL (gates0 K)) ∧ HeapAt m p.2.2.2.2 (encL (btab K.W (kd K) (kD K))))
    hPat [.var 3, .var 16, .var 11, .var 15, .var 14] rfl (by simp [Atom.WS])
    (by
      rintro ys m - ⟨p, rfl, hG, hB⟩
      exact ⟨p.2.2.1, p.2.2.2.2, by simp [argVals, gEnv15, gEnv12, gEnv9, Atom.ev], hG, hB⟩)
  have hEnd16 := TW5.bind (k := 16) .sub (.var 15) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS]) hEndCall
    (pre := fun ys m => ∃ p, ys = gEnv15 K E p ++ [((gates0 K).length : ℤ)] ∧
      HeapAt m p.2.2.1 (encGtL (gates0 K)) ∧ HeapAt m p.2.2.2.2 (encL (btab K.W (kd K) (kD K))))
    (W := fun _ => 40 * ((gates0 K).length + 1) + 1) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hG, hB⟩
      refine ⟨p, ?_, hG, hB⟩
      simp only [gEnv15, gEnv12, gEnv9, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, true_and]
      have : npre K = (gates0 K).length - cells K.k K.h * blk K.W := rfl
      omega)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => by
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
        max_le_iff, Nat.zero_le, and_true]
      exact hBpatch)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcap Z hB
      simp only [gEnv15, gEnv12, gEnv9, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((gates0 K).length : ℤ) - ((cells K.k K.h * blk K.W : ℕ) : ℤ) =
          (((gates0 K).length - cells K.k K.h * blk K.W : ℕ) : ℤ) by omega, Int.natAbs_natCast]
      omega)
  exact TW5.bind (k := 15) .div (.var 9) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) hEnd16
    (pre := fun ys m => ∃ p, ys = gEnv15 K E p ∧
      HeapAt m p.2.2.1 (encGtL (gates0 K)) ∧ HeapAt m p.2.2.2.2 (encL (btab K.W (kd K) (kD K))))
    (W := fun _ => 40 * ((gates0 K).length + 1) + 2) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hG, hB⟩
      refine ⟨p, ?_, hG, hB⟩
      simp only [gEnv15, gEnv12, gEnv9, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, true_and]
      omega)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcap Z hB
      simp only [gEnv15, gEnv12, gEnv9, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((3 * (gates0 K).length : ℕ) : ℤ) / 3 = ((gates0 K).length : ℤ) by omega, Int.natAbs_natCast]
      omega)

private theorem gatesMid_twin (K : Kernel) {T_WC : LProg} {CW : ℕ}
    (hWCT : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin T_WC 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CW * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CW))
    (B0 : ℕ)
    (hcap : ∀ Z, B0 ≤ Z → 25 * (K.W + 1) ^ 2 + 3 * (gates0 K).length + 3 * K.h + 30 < 2 ^ Z)
    (hBpatch : patchB K.W (gates0 K).length ≤ B0)
    (hBbits : bitsB K.W K.q.den (3 * K.h) ≤ B0)
    (hBden : K.q.den ≤ B0)
    (hBCW : CW ≤ B0) :
    let E := TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e)
    IsTwin (gatesMid T_WC K.q.den) 9
      (fun ys m => ∃ aE : ℕ, ys = gEnv9 K E aE ∧ HeapAt m aE E)
      (fun _ _ => encGtL K.gs)
      (fun _ => CW * (kb K + E.length + 1) * (K.W + 1) ^ 2 + 7 * (3 * (gates0 K).length) +
        (1 + 400 * ((3 * K.h + 1) * (K.W + 1)) + 7 * (3 * K.W) + (40 * ((gates0 K).length + 1) + 2) + 10) + 10)
      (fun _ => B0) := by
  dsimp only
  set E := TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e) with hE
  have hWge := kW_ge K
  have hkdge := kd_ge K
  have hden := K.q.den_pos
  have hkDlt := kD_lt_pow K
  have hbt_eq : btabS K.W (kd K) K.q.den (3 * K.h) = encL (btab K.W (kd K) (kD K)) := by
    have h1 := btabS_eq K.W (kd K) K.q.den (3 * K.h) hden (by simpa [kD, ExactProduct.denominator] using hkDlt)
    simpa [encL, kD, ExactProduct.denominator] using h1
  have hbt_len : (btab K.W (kd K) (kD K)).length = 3 * K.W := btab_len K.W (kd K) (kD K)
  have hEnd := gatesEnd_twin K E B0 (fun Z hZ => by have := hcap Z hZ; omega) hBpatch
  have hBitsCall := TW5.callS (k := 13)
    (pre := fun ys m => ∃ (aE endG aG : ℕ), ys = gEnv12 K E aE endG aG ++ [((3 * K.h : ℕ) : ℤ)] ∧
      HeapAt m aG (encGtL (gates0 K)))
    (bits_twin_at K.W (kd K) K.q.den (3 * K.h) (by omega) hden hWge.2.2)
    [.var 3, .var 4, .lit K.q.den, .var 12] rfl (by simp [Atom.WS])
    (by rintro ys m - ⟨aE, endG, aG, rfl, -⟩; simp [argVals, gEnv12, gEnv9, Atom.ev])
  have hBits12 : IsTwin (gatesBits K.q.den) 12
      (fun ys m => ∃ (aE endG aG : ℕ), ys = gEnv12 K E aE endG aG ∧ HeapAt m aG (encGtL (gates0 K)))
      (fun _ _ => btabS K.W (kd K) K.q.den (3 * K.h))
      (fun _ => 1 + 400 * ((3 * K.h + 1) * (K.W + 1))) (fun _ => B0) :=
    TW5.bind (k := 12) .mul (.lit 3) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) hBitsCall
      (by
        rintro ys m - ⟨aE, endG, aG, rfl, hG⟩
        refine ⟨aE, endG, aG, ?_, hG⟩
        simp only [gEnv12, gEnv9, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_zero,
          List.cons.injEq, and_true, true_and]
        push_cast; ring)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
      (fun _ _ _ _ => by
        simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
          Int.natAbs_natCast, max_le_iff, Nat.zero_le, and_true]
        exact ⟨hBbits, trivial, trivial, hBden⟩)
      (by
        rintro Z ys m - ⟨aE, endG, aG, rfl, -⟩ hB _ _ _ _
        have := hcap Z hB
        simp only [gEnv12, gEnv9, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_zero]
        rw [show (3 : ℤ) * (K.h : ℤ) = ((3 * K.h : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        omega)
  have hM12 := IsTwin.mat hBits12 hEnd
    (by
      rintro ys m - ⟨aE, endG, aG, rfl, hG⟩
      have hG1 : HeapAt ((gatesBits K.q.den).run (gEnv12 K E aE endG aG) m) aG (encGtL (gates0 K)) :=
        TW5.heapAt_run hG _ _
      generalize (gatesBits K.q.den).run (gEnv12 K E aE endG aG) m = m1 at hG1 ⊢
      refine ⟨(aE, endG, aG, m1.heap.length + 3 * K.W, m1.heap.length), ?_,
        heapAt_app hG1 m.buf _, ?_⟩
      · simp only [gEnv15, matEnv, hbt_eq, encL, List.length_map, hbt_len]
      · rw [← hbt_eq]; exact heapAt_end m.buf m1.heap _)
    (fun _ => 1 + 400 * ((3 * K.h + 1) * (K.W + 1)) + 7 * (3 * K.W) + (40 * ((gates0 K).length + 1) + 2) + 10)
    (fun _ => B0)
    (fun _ _ _ _ => by rw [hbt_eq]; simp [encL, hbt_len]) (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  have hWCCall := TW5.callS (k := 9)
    (pre := fun ys m => ∃ aE : ℕ, ys = gEnv9 K E aE ∧ HeapAt m aE E)
    (isTwin_ex (ι := ℕ) 0 fun aE => hWCT K.W (kb K) (prog0 K) aE)
    [.var 3, .var 6, .var 1, .var 2] rfl (by simp [Atom.WS])
    (by
      rintro ys m - ⟨aE, rfl, hEa⟩
      exact ⟨aE, by simp [argVals, gEnv9, Atom.ev, hE], hEa, prog0_ok K, by omega⟩)
  exact IsTwin.mat hWCCall hM12
    (by
      rintro ys m - ⟨aE, rfl, -⟩
      generalize (T_WC.call 4 9 [.var 3, .var 6, .var 1, .var 2]).run (gEnv9 K E aE) m = m1
      refine ⟨aE, m1.heap.length + 3 * (gates0 K).length, m1.heap.length, ?_, heapAt_end m.buf m1.heap _⟩
      simp only [gEnv12, matEnv, encGtL_len, gates0])
    (fun _ => CW * (kb K + E.length + 1) * (K.W + 1) ^ 2 + 7 * (3 * (gates0 K).length) +
      (1 + 400 * ((3 * K.h + 1) * (K.W + 1)) + 7 * (3 * K.W) + (40 * ((gates0 K).length + 1) + 2) + 10) + 10)
    (fun _ => B0)
    (fun _ _ _ _ => by rw [encGtL_len]; rfl)
    (fun _ _ _ _ => by
      refine ⟨?_, le_refl _⟩
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
        max_le_iff, Nat.zero_le, and_true]
      exact hBCW)

private theorem gatesSetup3_twin (K : Kernel) {T_WC : LProg} {WMid B0 : ℕ}
    (hMid : IsTwin (gatesMid T_WC K.q.den) 9
      (fun ys m => ∃ aE : ℕ, ys = gEnv9 K (TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e)) aE ∧
        HeapAt m aE (TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e)))
      (fun _ _ => encGtL K.gs) (fun _ => WMid) (fun _ => B0))
    (hcap : ∀ Z, B0 ≤ Z → 25 * (K.W + 1) ^ 2 + 3 * (gates0 K).length + 30 < 2 ^ Z) :
    let E := TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e)
    IsTwin (gatesSetup3 T_WC K.q.den) 6
      (fun ys m => ∃ aE : ℕ, ys = [(K.h : ℤ), (aE : ℤ), (E.length : ℤ), ((cells K.k K.h : ℕ) : ℤ),
        ((kb K : ℕ) : ℤ), (kd K : ℤ)] ∧ HeapAt m aE E)
      (fun _ _ => encGtL K.gs) (fun _ => 11 + WMid) (fun _ => B0) := by
  dsimp only
  set E := TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e)
  have hkW := kW_eq K
  have hntail_le := cells_mul_blk_le K
  set ops3 : List (IBC.Op × Atom × Atom) :=
    [(.mul, .lit 11, .var 5), (.add, .var 6, .lit 1), (.add, .var 7, .lit 1), (.mul, .var 7, .var 8),
     (.div, .var 9, .lit 2), (.mul, .var 7, .var 7), (.mul, .lit 5, .var 11), (.add, .var 10, .var 12),
     (.mul, .lit 14, .var 7), (.add, .var 14, .var 13), (.mul, .var 3, .var 15)] with hops3
  have hlen3 : ops3.length = 11 := by rw [hops3]; rfl
  let xs6 (aE : ℕ) : List ℤ :=
    [(K.h : ℤ), (aE : ℤ), (E.length : ℤ), ((cells K.k K.h : ℕ) : ℤ), ((kb K : ℕ) : ℤ), (kd K : ℤ)]
  have e0 : (11 : ℤ) * (kd K : ℤ) = ((11 * kd K : ℕ) : ℤ) := by push_cast; ring
  have e1 : ((11 * kd K : ℕ) : ℤ) + 1 = (K.W : ℤ) := by rw [hkW]; push_cast; ring
  have e2 : (K.W : ℤ) + 1 = ((K.W + 1 : ℕ) : ℤ) := by push_cast; ring
  have e3 : (K.W : ℤ) * ((K.W + 1 : ℕ) : ℤ) = ((K.W * (K.W + 1) : ℕ) : ℤ) := by push_cast; ring
  have e4 : ((K.W * (K.W + 1) : ℕ) : ℤ) / 2 = ((K.W * (K.W + 1) / 2 : ℕ) : ℤ) := by push_cast; rfl
  have e5 : (K.W : ℤ) * (K.W : ℤ) = ((K.W ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have e6 : (5 : ℤ) * ((K.W ^ 2 : ℕ) : ℤ) = ((5 * K.W ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have e7 : ((K.W * (K.W + 1) / 2 : ℕ) : ℤ) + ((5 * K.W ^ 2 : ℕ) : ℤ) = ((mulLen K.W : ℕ) : ℤ) := by
    unfold mulLen; push_cast; ring
  have e8 : (14 : ℤ) * (K.W : ℤ) = ((14 * K.W : ℕ) : ℤ) := by push_cast; ring
  have e9 : ((14 * K.W : ℕ) : ℤ) + ((mulLen K.W : ℕ) : ℤ) = ((blk K.W : ℕ) : ℤ) := by
    unfold blk; push_cast; ring
  have e10 : ((cells K.k K.h : ℕ) : ℤ) * ((blk K.W : ℕ) : ℤ) = ((cells K.k K.h * blk K.W : ℕ) : ℤ) := by
    push_cast; ring
  have hC3 := TW5.callS (k := 6 + ops3.length)
    (pre := fun ys m => ∃ aE, ys = xs6 aE ++ chainVals ops3 (xs6 aE) ∧ HeapAt m aE E) hMid
    [.var 0, .var 1, .var 2, .var 7, .var 5, .var 3, .var 4, .var 15, .var 16] rfl (by rw [hlen3]; simp [Atom.WS])
    (by
      rintro ys m - ⟨aE, rfl, hEa⟩
      refine ⟨aE, ?_, hEa⟩
      simp only [argVals, chainVals, xs6, gEnv9, Atom.ev, Op.app, hops3, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
        e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10])
  have hch3 := chain_twin ops3 (k := 6)
    (pre := fun ys m => ∃ aE, ys = xs6 aE ∧ HeapAt m aE E) (B := fun _ => B0)
    (by rw [hops3]; simp [ChainWS, Atom.WS]) hC3
    (by rintro ys m - ⟨aE, rfl, hEa⟩; exact ⟨aE, rfl, hEa⟩)
    (by rintro ys m - -; simp [TW5.argsLmax, Atom.lmax])
    (by
      rintro Z ys m - ⟨aE, rfl, -⟩ hB _ v' hv'
      have hZ := hcap Z hB
      have hblk := blk_le K.W
      have hdiv : K.W * (K.W + 1) / 2 ≤ K.W * (K.W + 1) := Nat.div_le_self _ _
      have hWsq : K.W * (K.W + 1) ≤ (K.W + 1) ^ 2 := by nlinarith
      have hW2 : K.W ^ 2 ≤ (K.W + 1) ^ 2 := by nlinarith
      have hW1 : K.W + 1 ≤ (K.W + 1) ^ 2 := by nlinarith
      have hmul : mulLen K.W ≤ 6 * (K.W + 1) ^ 2 := by unfold mulLen; omega
      simp only [chainVals, xs6, Atom.ev, Op.app, hops3, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false,
        e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rw [Int.natAbs_natCast]; omega)
  exact hch3.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => by rw [hlen3]) (fun _ => le_refl _)

private theorem gatesSetup2_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) (h C w s : ℕ)
    {T_WC : LProg} {WMid B0 : ℕ}
    (hS3 : IsTwin (gatesSetup3 T_WC q.den) 6
      (fun ys m => ∃ aE : ℕ, ys = [(h : ℤ), (aE : ℤ),
        ((TwinLX.encLEs ((prog0 (kern q hk hr h C w s)).map Refined.LX.LE.e)).length : ℤ),
        ((cells k h : ℕ) : ℤ), ((kb (kern q hk hr h C w s) : ℕ) : ℤ),
        (kd (kern q hk hr h C w s) : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs ((prog0 (kern q hk hr h C w s)).map Refined.LX.LE.e)))
      (fun _ _ => encGtL (kern q hk hr h C w s).gs) (fun _ => 11 + WMid) (fun _ => B0))
    (hkd_cap : ∀ Z, B0 ≤ Z → kd (kern q hk hr h C w s) < 2 ^ Z) :
    let K := kern q hk hr h C w s
    let E := TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e)
    IsTwin (gatesSetup2 q T_WC) 8
      (fun ys m => ∃ aE : ℕ, ys = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (aE : ℤ), (E.length : ℤ),
        ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ)] ∧ HeapAt m aE E)
      (fun _ _ => encGtL K.gs) (fun _ => 21 + WMid) (fun _ => B0) := by
  dsimp only
  set K := kern q hk hr h C w s
  set E := TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e)
  have hkd := kd_eq K
  set ops2 : List (IBC.Op × Atom × Atom) :=
    [(.mul, .var 3, .var 0), (.mul, .lit 3, .var 8), (.mul, .lit 2, .var 2), (.add, .var 10, .var 9),
     (.mul, .lit 2, .var 11), (.mul, .lit ((1 + r + k + k * k : ℕ) : ℤ), .var 1), (.add, .var 12, .var 13),
     (.mul, .lit ((3 * q.den : ℕ) : ℤ), .var 0), (.add, .var 14, .var 15), (.add, .var 16, .lit 4)] with hops2
  have hlen2 : ops2.length = 10 := by rw [hops2]; rfl
  let xs8 (aE : ℕ) : List ℤ :=
    [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (aE : ℤ), (E.length : ℤ), ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ)]
  set v0 := s * h
  set v1 := 3 * v0
  set v2 := 2 * w
  set v3 := v2 + v1
  set v4 := 2 * v3
  set v5 := (1 + r + k + k * k) * C
  set v6 := v4 + v5
  set v7 := (3 * q.den) * h
  set v8 := v6 + v7
  set v9 := v8 + 4
  have hv9 : v9 = kd K := by simp only [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0]; rw [hkd]; rfl
  have e0 : (s : ℤ) * (h : ℤ) = (v0 : ℤ) := by push_cast [v0]; ring
  have e1 : 3 * (v0 : ℤ) = (v1 : ℤ) := by push_cast [v1]; ring
  have e2 : 2 * (w : ℤ) = (v2 : ℤ) := by push_cast [v2]; ring
  have e3 : (v2 : ℤ) + (v1 : ℤ) = (v3 : ℤ) := by push_cast [v3]; ring
  have e4 : 2 * (v3 : ℤ) = (v4 : ℤ) := by push_cast [v4]; ring
  have e5 : ((1 + r + k + k * k : ℕ) : ℤ) * (C : ℤ) = (v5 : ℤ) := by push_cast [v5]; ring
  have e6 : (v4 : ℤ) + (v5 : ℤ) = (v6 : ℤ) := by push_cast [v6]; ring
  have e7 : ((3 * q.den : ℕ) : ℤ) * (h : ℤ) = (v7 : ℤ) := by push_cast [v7]; ring
  have e8 : (v6 : ℤ) + (v7 : ℤ) = (v8 : ℤ) := by push_cast [v8]; ring
  have e9 : (v8 : ℤ) + 4 = (v9 : ℤ) := by push_cast [v9]; ring
  have hC2 := TW5.callS (k := 8 + ops2.length)
    (pre := fun ys m => ∃ aE, ys = xs8 aE ++ chainVals ops2 (xs8 aE) ∧ HeapAt m aE E) hS3
    [.var 0, .var 4, .var 5, .var 6, .var 7, .var 17] rfl (by rw [hlen2]; simp [Atom.WS])
    (by
      rintro ys m - ⟨aE, rfl, hEa⟩
      refine ⟨aE, ?_, hEa⟩
      simp only [argVals, chainVals, xs8, Atom.ev, Op.app, hops2, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
        e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, hv9])
  have hch2 := chain_twin ops2 (k := 8)
    (pre := fun ys m => ∃ aE, ys = xs8 aE ∧ HeapAt m aE E) (B := fun _ => B0)
    (by rw [hops2]; simp [ChainWS, Atom.WS]) hC2
    (by rintro ys m - ⟨aE, rfl, hEa⟩; exact ⟨aE, rfl, hEa⟩)
    (by rintro ys m - -; simp [TW5.argsLmax, Atom.lmax])
    (by
      rintro Z ys m - ⟨aE, rfl, -⟩ hB _ v' hv'
      have hkdZ := hkd_cap Z hB
      simp only [chainVals, xs8, Atom.ev, Op.app, hops2, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false,
        e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, hv9] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rw [Int.natAbs_natCast]; omega)
  exact hch2.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => by rw [hlen2]; omega) (fun _ => le_refl _)

/-! ## Proof of `gates_twin_of` -/

set_option maxHeartbeats 600000 in
theorem gates_twin_of {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (hWC : ∃ (T : LProg) (C : ℕ), ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin T 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => C)) :
    ∃ (T : LProg) (Cst : ℕ), ∀ (h C w s : ℕ),
      IsTwin T 4 (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
        (fun _ _ => encGtL (kern q hk hr h C w s).gs)
        (fun _ => Cst * kWork (kern q hk hr h C w s))
        (fun _ => (Cst * kWork (kern q hk hr h C w s)).size + Cst) := by
  obtain ⟨T_WC, CW, hWCT⟩ := hWC
  refine ⟨gatesP q T_WC, gatesC q CW, fun h C w s => ?_⟩
  let K := kern q hk hr h C w s
  set E := TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e) with hE
  set gs0 := gates0 K with hgs0
  have hKk : K.k = k := rfl
  have hKr : K.r = r := rfl
  have hKh : K.h = h := rfl
  have hKq : K.q = q := rfl
  have hKW := kWork_ge K
  have hWge := kW_ge K
  rw [hKk, hKr, hKh] at hKW
  rw [hKh] at hWge
  have hcg : h + 1 ≤ count k r h := count_ge hk hr h
  have hElen : E.length ≤ lineLen k r * (count k r h + cells k h) := by
    simpa [hE, hKk, hKr, hKh] using progEnc_len_le K
  have hN_le : kb K + E.length + 1 ≤ (lineLen k r + 3) * (count k r h + cells k h + 1) := by
    have hkb : kb K = 2 * cells k h := rfl
    nlinarith
  have hWC_work : CW * (kb K + E.length + 1) * (K.W + 1) ^ 2 ≤ CW * (lineLen k r + 3) * kWork K := by
    calc CW * (kb K + E.length + 1) * (K.W + 1) ^ 2
        ≤ CW * ((lineLen k r + 3) * (count k r h + cells k h + 1)) * (K.W + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN_le)
      _ = CW * (lineLen k r + 3) * ((count k r h + cells k h + 1) * (K.W + 1) ^ 2) := by ring
      _ ≤ CW * (lineLen k r + 3) * kWork K := Nat.mul_le_mul_left _ hKW.2.2.2.2
  have hG3len : 3 * gs0.length ≤ CW * (lineLen k r + 3) * kWork K := by
    have hself : HeapAt ⟨[], E⟩ 0 E :=
      ⟨by simp, fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩
    have h1 := out_le_work (hWCT K.W (kb K) (prog0 K) 0)
      (xs := [(K.W : ℤ), (kb K : ℤ), 0, (E.length : ℤ)]) (m := ⟨[], E⟩) rfl
      ⟨rfl, hself, prog0_ok K, by omega⟩
    rw [encGtL_len] at h1
    exact le_trans h1 hWC_work
  let B0 := (gatesC q CW * kWork K).size + gatesC q CW
  have hcapZ : ∀ Z, B0 ≤ Z → gatesC q CW * kWork K < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold B0 at hZ; omega))
  have hCW_le : 50 * CW * (lineLen k r + 3) + progC q + 20 * q.den + 2000 ≤ gatesC q CW := by
    unfold gatesC; nlinarith
  have hgs_lt : 25 * (K.W + 1) ^ 2 + 3 * gs0.length + 3 * h + 30 ≤ gatesC q CW * kWork K := by
    have hW2 : 25 * (K.W + 1) ^ 2 ≤ 25 * kWork K := by
      have : (K.W + 1) ^ 2 ≤ kWork K := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hKW.2.2.2.2
      omega
    have h3h : 3 * h ≤ 3 * kWork K := by have := hKW.2.2.1; omega
    have hC1 : CW * (lineLen k r + 3) + 60 ≤ gatesC q CW := by nlinarith [hCW_le]
    have hC2 : (CW * (lineLen k r + 3) + 60) * kWork K ≤ gatesC q CW * kWork K :=
      Nat.mul_le_mul_right _ hC1
    have hadd : (CW * (lineLen k r + 3) + 60) * kWork K =
        CW * (lineLen k r + 3) * kWork K + 60 * kWork K := Nat.add_mul _ _ _
    have h1 := hKW.1
    omega
  have hBpatch : patchB K.W gs0.length ≤ B0 := by
    unfold patchB B0
    have hsz := Nat.size_le_size (show 25 * (K.W + 1) ^ 2 + 3 * gs0.length + 30 ≤ gatesC q CW * kWork K by omega)
    omega
  have hBbits : bitsB K.W q.den (3 * h) ≤ B0 := by
    unfold bitsB B0
    have hcap : 2 * q.den + 2 * ((3 * h + 1) * (K.W + 1)) + 3 ≤ gatesC q CW * kWork K := by
      have h1 : (3 * h + 1) * (K.W + 1) ≤ 3 * ((count k r h + cells k h + 1) * (K.W + 1)) := by
        have : 3 * h + 1 ≤ 3 * (count k r h + cells k h + 1) := by omega
        calc (3 * h + 1) * (K.W + 1) ≤ (3 * (count k r h + cells k h + 1)) * (K.W + 1) :=
              Nat.mul_le_mul_right _ this
          _ = 3 * ((count k r h + cells k h + 1) * (K.W + 1)) := by ring
      have h2 : (2 * q.den + 10) * kWork K ≤ gatesC q CW * kWork K :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * q.den + 10 ≤ (2 * q.den + 10) * kWork K := Nat.le_mul_of_pos_right _ hKW.1
      have h4 : 2 * ((3 * h + 1) * (K.W + 1)) ≤ 6 * kWork K := by have := hKW.2.2.2.1; omega
      have h5 : (2 * q.den + 10) * kWork K = 2 * q.den * kWork K + 10 * kWork K := Nat.add_mul _ _ _
      have h6 : 2 * q.den ≤ 2 * q.den * kWork K := Nat.le_mul_of_pos_right _ hKW.1
      have := hKW.1
      omega
    have := Nat.size_le_size hcap
    omega
  have hBden : q.den ≤ B0 := by unfold B0; omega
  have hBCW : CW ≤ B0 := by
    unfold B0; have : CW ≤ gatesC q CW := by unfold gatesC; nlinarith
    omega
  -- Compose modular stages
  have hMid := gatesMid_twin K hWCT B0 (fun Z hZ => by
    have := hcapZ Z hZ; have := hgs_lt; rw [hgs0] at this; omega) hBpatch hBbits hBden hBCW
  have hS3 := gatesSetup3_twin K hMid (fun Z hZ => by
    have := hcapZ Z hZ; have := hgs_lt; rw [hgs0] at this; omega)
  have hS2 := gatesSetup2_twin q hk hr h C w s hS3 (fun Z hZ => by
    show kd K < 2 ^ Z
    have hZ := hcapZ Z hZ
    have h1 : kd K < K.W := by have := hWge.2.2; omega
    have h2 : K.W + 1 ≤ gatesC q CW * kWork K :=
      le_trans hKW.2.1 (Nat.le_mul_of_pos_left _ (by omega))
    omega)
  dsimp only at hS2
  change IsTwin (gatesSetup2 q T_WC) 8
      (fun ys m => ∃ aE : ℕ, ys = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (aE : ℤ), (E.length : ℤ),
        ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ)] ∧ HeapAt m aE E)
      (fun _ _ => encGtL K.gs)
      (fun _ => 21 + (CW * (kb K + E.length + 1) * (K.W + 1) ^ 2 + 7 * (3 * gs0.length) +
        (1 + 400 * ((3 * h + 1) * (K.W + 1)) + 7 * (3 * K.W) + (40 * (gs0.length + 1) + 2) + 10) + 10))
      (fun _ => B0) at hS2
  set WMid := CW * (kb K + E.length + 1) * (K.W + 1) ^ 2 + 7 * (3 * gs0.length) +
    (1 + 400 * ((3 * h + 1) * (K.W + 1)) + 7 * (3 * K.W) + (40 * (gs0.length + 1) + 2) + 10) + 10
  -- Stage 1: gatesSetup1 at depth 10 (`[h, C, w, s, lenE, endE, aE, lenT, endT, aT]`)
  let base10 (p : ℕ × ℕ × ℕ × ℕ) : List ℤ :=
    [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (E.length : ℤ), (p.1 : ℤ), (p.2.1 : ℤ),
     ((2 * (h + 1) : ℕ) : ℤ), (p.2.2.1 : ℤ), (p.2.2.2 : ℤ)]
  let Q10 (p : ℕ × ℕ × ℕ × ℕ) (m : Mem) : Prop :=
    HeapAt m p.2.1 E ∧ HeapAt m p.2.2.2 (pf (levPairs k r h))
  have hTl : ∀ aT m, HeapAt m aT (pf (levPairs k r h)) → aT + 2 * (h + 1) ≤ m.heap.length := fun aT m hT => by
    have := hT.1; simpa [pf_length, levPairs] using this
  have hS1Call := TW5.callS (k := 15)
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ),
       ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ)] ∧ Q10 p m)
    hS2 [.var 0, .var 1, .var 2, .var 3, .var 6, .var 4, .var 13, .var 14] rfl (by simp [Atom.WS])
    (by
      rintro ys m - ⟨p, rfl, hEa, -⟩
      exact ⟨p.2.1, by simp [argVals, base10, Atom.ev], hEa⟩)
  have h14 := TW5.bind (k := 14) .add (.var 13) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS]) hS1Call
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 22 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and, kb, K, kern]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by simp [TW5.argsLmax, Atom.lmax])
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show (cells k h : ℤ) + (cells k h : ℤ) = ((2 * cells k h : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have : 2 * cells k h ≤ 2 * kWork K := by have := hKW.2.2.1; omega
      have : 2 * kWork K ≤ gatesC q CW * kWork K := Nat.mul_le_mul_right _ (by omega)
      omega)
  have h13 := TW5.bind (k := 13) .mul (.var 12) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS]) h14
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 23 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and, cells]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((k ^ h : ℕ) : ℤ) * ((k ^ h : ℕ) : ℤ) = ((cells k h : ℕ) : ℤ) by push_cast [cells]; ring,
        Int.natAbs_natCast]
      have : cells k h ≤ kWork K := by have := hKW.2.2.1; omega
      have : kWork K ≤ gatesC q CW * kWork K := Nat.le_mul_of_pos_left _ (by omega)
      omega)
  have h12 := TW5.hget (k := 12) (.var 11) (by simp [Atom.WS]) h13
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 25 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      have hr1 := (lev_read hQ.2 le_rfl).1
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, hr1])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      have := hTl p.2.2.2 m hQ.2
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      omega)
  have h11 := TW5.bind (k := 11) .add (.var 9) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS]) h12
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 26 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, hQ⟩ _ _ hM _ _
      have := hTl p.2.2.2 m hQ.2; have := hM.2.2.2
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      omega)
  have hS1 := TW5.bind (k := 10) .add (.var 0) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) h11
    (pre := fun ys m => ∃ p, ys = base10 p ∧ Q10 p m)
    (W := fun _ => 27 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.cons.injEq, and_true, true_and]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.getD_cons_zero]
      rw [show (h : ℤ) + (h : ℤ) = ((2 * h : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have : 2 * h ≤ 2 * kWork K := by have := hKW.2.2.1; omega
      have : 2 * kWork K ≤ gatesC q CW * kWork K := Nat.mul_le_mul_right _ (by omega)
      omega)
  -- Mat 2: materialize levPairs at depth 7
  have hLev7 := TW5.callS (k := 7)
    (pre := fun xs m => ∃ (endE aE : ℕ), xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (E.length : ℤ),
      (endE : ℤ), (aE : ℤ)] ∧ HeapAt m aE E)
    (lev_twin k r h hk hr) [.var 0] rfl (by simp [Atom.WS])
    (by rintro xs m - ⟨endE, aE, rfl, -⟩; simp [argVals, Atom.ev])
  have hM7 := IsTwin.mat hLev7 hS1
    (by
      rintro xs m - ⟨endE, aE, rfl, hEa⟩
      have hpf : (pf (levPairs k r h)).length = 2 * (h + 1) := by simp [pf_length, levPairs]
      have hEa1 := TW5.heapAt_run hEa ((levP k r).call 1 7 [.var 0])
        [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (E.length : ℤ), (endE : ℤ), (aE : ℤ)]
      generalize ((levP k r).call 1 7 [.var 0]).run
        [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (E.length : ℤ), (endE : ℤ), (aE : ℤ)] m = m1 at hEa1 ⊢
      refine ⟨(endE, aE, m1.heap.length + 2 * (h + 1), m1.heap.length), ?_,
        heapAt_app hEa1 m.buf _, heapAt_end m.buf m1.heap _⟩
      simp only [base10, matEnv, hpf]; rfl)
    (fun _ => 32 * (h + 1) + 3 + 7 * (2 * (h + 1)) + (27 + WMid) + 10) (fun _ => B0)
    (fun _ _ _ _ => by simp [pf_length, levPairs])
    (fun _ _ _ _ => by
      refine ⟨?_, le_refl _⟩
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
        max_le_iff, Nat.zero_le, and_true]
      unfold levB' B0
      have hcap : count k r h + cells k h + k + 2 * r + 2 ≤ gatesC q CW * kWork K := by
        have h1 : (k + 2 * r + 10) * (count k r h + cells k h + 1) ≤ gatesC q CW * kWork K :=
          Nat.mul_le_mul (by unfold gatesC progC; omega) hKW.2.2.1
        have h2 : (k + 2 * r + 10) * (count k r h + cells k h + 1) =
            (k + 2 * r + 9) * (count k r h + cells k h + 1) + (count k r h + cells k h + 1) := by ring
        have h3 : k + 2 * r + 9 ≤ (k + 2 * r + 9) * (count k r h + cells k h + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have := Nat.size_le_size hcap
      have : k + 2 * r + 2 ≤ gatesC q CW := by unfold gatesC progC; omega
      omega)
  -- Mat 1: materialize E via progP q at depth 4
  have hProg : IsTwin (progP q) 4 (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
      (fun _ _ => E) (fun _ => progC q * kWork K) (fun _ => (progC q * kWork K).size + progC q) :=
    progP_twin q hk hr h C w s
  exact IsTwin.mat hProg hM7
    (by
      rintro xs m - rfl
      generalize (progP q).run [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)] m = m1
      exact ⟨m1.heap.length + E.length, m1.heap.length, by simp [matEnv], heapAt_end m.buf m1.heap _⟩)
    (fun _ => gatesC q CW * kWork K) (fun _ => B0)
    (fun _ _ _ _ => by
      have h1 : (3 * h + 1) * (K.W + 1) ≤ 3 * kWork K := by
        have : 3 * h + 1 ≤ 3 * (count k r h + cells k h + 1) := by omega
        calc (3 * h + 1) * (K.W + 1) ≤ (3 * (count k r h + cells k h + 1)) * (K.W + 1) :=
              Nat.mul_le_mul_right _ this
          _ = 3 * ((count k r h + cells k h + 1) * (K.W + 1)) := by ring
          _ ≤ 3 * kWork K := Nat.mul_le_mul_left 3 hKW.2.2.2.1
      have h2 : 40 * gs0.length + 21 * gs0.length ≤ 21 * (3 * gs0.length) := by omega
      have h3 : 7 * E.length ≤ 7 * lineLen k r * kWork K := by
        have hE1 : E.length ≤ lineLen k r * kWork K :=
          le_trans hElen (Nat.mul_le_mul_left _ (by have := hKW.2.2.1; omega))
        calc 7 * E.length ≤ 7 * (lineLen k r * kWork K) := Nat.mul_le_mul_left 7 hE1
          _ = 7 * lineLen k r * kWork K := by ring
      have h4 : ((22 * CW + 7) * (lineLen k r + 3) + progC q + 1500) * kWork K ≤ gatesC q CW * kWork K := by
        refine Nat.mul_le_mul_right _ ?_
        have h5a : 22 * CW * (lineLen k r + 3) ≤ 50 * CW * (lineLen k r + 3) :=
          Nat.mul_le_mul_right _ (by omega)
        have h5b : 7 * (lineLen k r + 3) ≤ 10 * (lineLen k r + 4) := by omega
        have h5c : (50 * CW + 10) * (lineLen k r + 4) =
            50 * CW * (lineLen k r + 3) + 50 * CW + 10 * (lineLen k r + 4) := by ring
        have h5d : (22 * CW + 7) * (lineLen k r + 3) =
            22 * CW * (lineLen k r + 3) + 7 * (lineLen k r + 3) := by ring
        unfold gatesC; omega
      have h5 : ((22 * CW + 7) * (lineLen k r + 3) + progC q + 1500) * kWork K =
          22 * (CW * (lineLen k r + 3) * kWork K) + 7 * lineLen k r * kWork K +
          21 * kWork K + progC q * kWork K + 1500 * kWork K := by ring
      simp only [WMid]
      have := hKW.1; have := hKW.2.1; have := hKW.2.2.1
      omega)
    (fun _ _ _ _ => by
      refine ⟨?_, le_refl _⟩
      unfold B0
      have hsz := Nat.size_le_size (Nat.mul_le_mul_right (kWork K) (show progC q ≤ gatesC q CW by unfold gatesC; omega))
      have : progC q ≤ gatesC q CW := by unfold gatesC; omega
      omega)

/-- **The kernel gate-word twin `gates_twin_proved`** (proved via `gates_twin_of` and `wcircLets_twin_clean`). -/
theorem gates_twin_proved {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) :
    ∃ (T : LProg) (Cst : ℕ), ∀ (h C w s : ℕ),
      IsTwin T 4 (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
        (fun _ _ => encGtL (kern q hk hr h C w s).gs)
        (fun _ => Cst * kWork (kern q hk hr h C w s))
        (fun _ => (Cst * kWork (kern q hk hr h C w s)).size + Cst) :=
  gates_twin_of q hk hr wcircLets_twin_clean

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
