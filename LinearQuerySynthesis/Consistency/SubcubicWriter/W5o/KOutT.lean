import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.GatesT

set_option autoImplicit false

/-!
# Kernel output-wire table and emission twins (`kout_twin_proved`, `kernel_twin_proved`)

Proves `kout_twin_of` and instantiates it with `KernelTwin.woutLets_twin_clean` to obtain
`kout_twin_proved` and `kernel_twin_proved` (exact
signatures of `G1kIface`, standard axioms only).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC Bilinear BilinearEmit BooleanLower ComplexWireChain HornerTwin GateTwin

/-! ## Pure list identities for `kUs` -/

theorem prog0_len (K : Kernel) : (prog0 K).length = count K.k K.r K.h + cells K.k K.h := by
  simp [prog0, expressions, generate_length, ExactProduct.divs]

theorem kUs_len (K : Kernel) : (kUs K).length = cells K.k K.h := by
  simp [kUs]

theorem kUs_lt (K : Kernel) : ∀ u ∈ kUs K, u < kb K + (prog0 K).length := by
  intro u hu
  simp only [kUs, List.mem_range'] at hu
  rw [prog0_len]
  omega

theorem encL_range' (a m : ℕ) : encL (List.range' a m) = (List.range m).flatMap (fun i => [((a + i : ℕ) : ℤ)]) := by
  rw [List.range'_eq_map_range, encL, List.map_map]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih, List.flatMap_singleton]
    simp

/-! ## Output-table emission programs -/

/-- Loop emitting `kUs = range' u0 c` at depth 6 (`[W, kb, aE, lenE, u0, c]`). -/
def koutUloop : LProg := .loop (.var 5) (.bind .add (.var 4) (.var 6) (.out (.var 7)))

/-- Middle stage at depth 6 (`[W, kb, aE, lenE, u0, c]`): materialize `kUs = range' u0 c`, call `T_WO`. -/
def koutMid (T_WO : LProg) : LProg :=
  matP 6 (shiftP koutUloop 6 1) <|
  T_WO.call 6 9 [.var 0, .var 1, .var 2, .var 3, .var 8, .var 5]

/-- Setup stage 2 at depth 9 (`[h, C, w, s, aE, lenE, u0, c, kb]`): compute `d = kd K` and `W = 11 d + 1`. -/
def koutSetup2 {k r : ℕ} (q : Scheme k r) (T_WO : LProg) : LProg :=
  chain [(.mul, .var 3, .var 0), (.mul, .lit 3, .var 9), (.mul, .lit 2, .var 2), (.add, .var 11, .var 10),
    (.mul, .lit 2, .var 12), (.mul, .lit ((1 + r + k + k * k : ℕ) : ℤ), .var 1), (.add, .var 13, .var 14),
    (.mul, .lit ((3 * q.den : ℕ) : ℤ), .var 0), (.add, .var 15, .var 16), (.add, .var 17, .lit 4),
    (.mul, .lit 11, .var 18), (.add, .var 19, .lit 1)] <|
  (koutMid T_WO).call 6 21 [.var 20, .var 8, .var 4, .var 5, .var 6, .var 7]

/-- Setup stage 1 at depth 10 (`[h, C, w, s, lenE, endE, aE, lenT, endT, aT]`): read `k^h, count`, compute `c, kb, u0`. -/
def koutSetup1 {k r : ℕ} (q : Scheme k r) (T_WO : LProg) : LProg :=
  .bind .add (.var 0) (.var 0) <|
  .bind .add (.var 9) (.var 10) <|
  .hget (.var 11) <|
  .bind .add (.var 11) (.lit 1) <|
  .hget (.var 13) <|
  .bind .mul (.var 12) (.var 12) <|
  .bind .add (.var 15) (.var 15) <|
  .bind .add (.var 16) (.var 14) <|
  (koutSetup2 q T_WO).call 9 18 [.var 0, .var 1, .var 2, .var 3, .var 6, .var 4, .var 17, .var 15, .var 16]

/-- Full output-table emission twin at depth 4 (`[h, C, w, s]`). -/
def koutP {k r : ℕ} (q : Scheme k r) (T_WO : LProg) : LProg :=
  matP 4 (shiftP (progP q) 4 1) <|
  matP 7 (shiftP ((levP k r).call 1 7 [.var 0]) 7 1) <|
  koutSetup1 q T_WO

/-- Scheme-dependent constant for `kout_twin_proved`. -/
def koutC {k r : ℕ} (q : Scheme k r) (CO : ℕ) : ℕ :=
  (CO + 20) * (lineLen k r + 6) + progC q + 500

/-! ## Proof of `kout_twin_of` -/

set_option maxHeartbeats 1200000 in
theorem kout_twin_of {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (hWO : ∃ (T : LProg) (C : ℕ), ∀ (W n : ℕ) (es : List WExp) (us : List ℕ) (aE aU : ℕ),
      IsTwin T 6 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aU (encL us) ∧
          LetsOK es n ∧ 1 ≤ W ∧ ∀ u ∈ us, u < n + es.length)
        (fun _ _ => encL (us.flatMap fun u => wout W n (letsProg n es) (letsReg n es u)))
        (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
        (fun _ => (C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
          (W + 1) ^ 3).size + C)) :
    ∃ (T : LProg) (Cst : ℕ), ∀ (h C w s : ℕ),
      IsTwin T 4 (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
        (fun _ _ => encPort (kern q hk hr h C w s).W (kOut (kern q hk hr h C w s)))
        (fun _ => Cst * kWork (kern q hk hr h C w s))
        (fun _ => (Cst * kWork (kern q hk hr h C w s)).size + Cst) := by
  obtain ⟨T_WO, CO, hWOT⟩ := hWO
  refine ⟨koutP q T_WO, koutC q CO, fun h C w s => ?_⟩
  let K := kern q hk hr h C w s
  set E := TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e) with hE
  set u0 := kb K + count k r h with hu0
  have hKk : K.k = k := rfl
  have hKr : K.r = r := rfl
  have hKh : K.h = h := rfl
  have hKW := kWork_ge K
  have hWge := kW_ge K
  have hkd := kd_eq K
  have hkdge := kd_ge K
  have hkW := kW_eq K
  rw [hKk, hKr, hKh] at hKW
  rw [hKh] at hWge
  have hcg : h + 1 ≤ count k r h := count_ge hk hr h
  have hcc : cells k h ≤ count k r h := cells_le_count h
  have hkb : kb K = 2 * cells k h := rfl
  have hElen : E.length ≤ lineLen k r * (count k r h + cells k h) := by
    simpa [hE, hKk, hKr, hKh] using progEnc_len_le K
  have hN_le : kb K + E.length + cells k h + 1 ≤ (lineLen k r + 4) * (count k r h + cells k h + 1) := by nlinarith
  have hus : (kUs K).length = cells k h := by simpa [hKk, hKh] using kUs_len K
  have hWO_work : CO * (kb K + E.length + (kUs K).length + 1) * (K.W + 1) ^ 3 ≤
      CO * (lineLen k r + 4) * kWork K := by
    rw [hus]
    calc CO * (kb K + E.length + cells k h + 1) * (K.W + 1) ^ 3
        ≤ CO * ((lineLen k r + 4) * (count k r h + cells k h + 1)) * (K.W + 1) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN_le)
      _ = CO * (lineLen k r + 4) * ((count k r h + cells k h + 1) * (K.W + 1) ^ 3) := by ring
      _ = CO * (lineLen k r + 4) * kWork K := rfl
  let B0 := (koutC q CO * kWork K).size + koutC q CO
  have hcapZ : ∀ Z, B0 ≤ Z → koutC q CO * kWork K < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold B0 at hZ; omega))
  -- Stage 3: koutMid at depth 6
  let env6 (aE : ℕ) : List ℤ :=
    [(K.W : ℤ), ((kb K : ℕ) : ℤ), (aE : ℤ), (E.length : ℤ), (u0 : ℤ), ((cells k h : ℕ) : ℤ)]
  let env9 (p : ℕ × ℕ × ℕ) : List ℤ :=
    env6 p.1 ++ [((cells k h : ℕ) : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)]
  have hWOex := isTwin_ex (ι := ℕ × ℕ) (0, 0) fun a =>
    hWOT K.W (kb K) (prog0 K) (kUs K) a.1 a.2
  have hWOcall : IsTwin (T_WO.call 6 9 [.var 0, .var 1, .var 2, .var 3, .var 8, .var 5]) 9
      (fun ys m => ∃ p : ℕ × ℕ × ℕ, ys = env9 p ∧ HeapAt m p.1 E ∧ HeapAt m p.2.2 (encL (kUs K)))
      (fun _ _ => encPort K.W (kOut K))
      (fun _ => CO * (kb K + E.length + (kUs K).length + 1) * (K.W + 1) ^ 3)
      (fun _ => max ((CO * (kb K + E.length + (kUs K).length + 1) * (K.W + 1) ^ 3).size + CO)
        (TW5.argsLmax [.var 0, .var 1, .var 2, .var 3, .var 8, .var 5])) := by
    have hc := TW5.call (k := 9) hWOex [.var 0, .var 1, .var 2, .var 3, .var 8, .var 5] rfl (by simp [Atom.WS])
      (fun ys m => ∃ p : ℕ × ℕ × ℕ, ys = env9 p ∧ HeapAt m p.1 E ∧ HeapAt m p.2.2 (encL (kUs K)))
      (by
        rintro ys m - ⟨p, rfl, hEa, hUa⟩
        refine ⟨(p.1, p.2.2), ?_, hEa, hUa, prog0_ok K, by omega, kUs_lt K⟩
        simp [argVals, env9, env6, Atom.ev, hus, hE])
    exact TW5.weaken hc (fun _ _ _ hp => hp) (fun _ _ _ _ => by rw [kOut_eq K]; rfl)
      (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
  -- Loop emitting kUs = range' u0 (cells k h) at depth 6
  have hUbody : IsTwin (.bind .add (.var 4) (.var 6) (.out (.var 7))) 7
      (fun ys m => ∃ (aE i : ℕ), ys = env6 aE ++ [(i : ℤ)] ∧ i < cells k h ∧ HeapAt m aE E)
      (fun ys _ => [((u0 + (ys.getD 6 0).toNat : ℕ) : ℤ)]) (fun _ => 3) (fun _ => B0) := by
    refine TW5.ofFits (by simp [LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨aE, i, rfl, hi, -⟩)
      | (rintro Z ys m - ⟨aE, i, rfl, hi, -⟩ hB _ _ h1 _)
    · simp only [env6, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, Int.toNat_natCast]
      rfl
    · simp [LProg.work]
    · have hZ := hcapZ Z hB
      simp only [env6, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      refine ⟨?_, by omega⟩
      rw [show (u0 : ℤ) + (i : ℤ) = ((u0 + i : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have : u0 + i ≤ 4 * kWork K := by have := hKW.2.2.1; omega
      have : 4 * kWork K ≤ koutC q CO * kWork K := Nat.mul_le_mul_right _ (by unfold koutC; omega)
      omega
  have hSU : TW5.Stable (fun ys m => ∃ aE, ys = env6 aE ∧ HeapAt m aE E) :=
    fun _ _ P env ⟨aE, hy, hEa⟩ => ⟨aE, hy, TW5.heapAt_run hEa P env⟩
  have hUloop0 := TW5.loopS (k := 6) (B := fun _ => B0) (.var 5) (by simp [Atom.WS]) rfl hSU hUbody
    (by rintro ys m i - ⟨aE, rfl, hEa⟩ hi; simp [env6, Atom.ev] at hi; exact ⟨aE, i, rfl, hi, hEa⟩)
    (fun _ _ _ _ _ _ => le_refl _)
  have hUloop : IsTwin koutUloop 6
      (fun ys m => ∃ aE, ys = env6 aE ∧ HeapAt m aE E)
      (fun _ _ => encL (kUs K)) (fun _ => 2 + cells k h * 5) (fun _ => B0) :=
    TW5.weaken hUloop0 (fun _ _ _ hp => hp)
      (by
        rintro ys m - ⟨aE, rfl, -⟩
        symm
        show encL (List.range' u0 (cells k h)) = _
        rw [encL_range']
        simp [env6, Atom.ev])
      (by rintro ys m - ⟨aE, rfl, -⟩; simp [env6, Atom.ev]) (fun _ _ _ _ => le_refl _)
  set WMid := 2 + cells k h * 5 + 7 * cells k h + CO * (kb K + E.length + (kUs K).length + 1) * (K.W + 1) ^ 3 + 10
  have hMid : IsTwin (koutMid T_WO) 6
      (fun ys m => ∃ aE, ys = env6 aE ∧ HeapAt m aE E)
      (fun _ _ => encPort K.W (kOut K)) (fun _ => WMid) (fun _ => B0) :=
    IsTwin.mat hUloop hWOcall
      (by
        rintro ys m - ⟨aE, rfl, hEa⟩
        have hlen : (encL (kUs K)).length = cells k h := by simp [encL, hus]
        have hEa1 := TW5.heapAt_run hEa koutUloop (env6 aE)
        generalize koutUloop.run (env6 aE) m = m1 at hEa1 ⊢
        refine ⟨(aE, m1.heap.length + cells k h, m1.heap.length),
          ?_, heapAt_app hEa1 m.buf _, heapAt_end m.buf m1.heap _⟩
        simp only [env9, matEnv, hlen])
      (fun _ => WMid) (fun _ => B0)
      (fun _ _ _ _ => by simp [encL, hus, WMid])
      (fun _ _ _ _ => by
        refine ⟨le_refl _, ?_⟩
        simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
          max_le_iff, Nat.zero_le, and_true]
        unfold B0
        have h1 : CO * (kb K + E.length + (kUs K).length + 1) * (K.W + 1) ^ 3 ≤ koutC q CO * kWork K := by
          refine le_trans hWO_work (Nat.mul_le_mul_right _ ?_)
          have : CO * (lineLen k r + 4) ≤ (CO + 20) * (lineLen k r + 6) :=
            Nat.mul_le_mul (by omega) (by omega)
          unfold koutC; omega
        have hsz := Nat.size_le_size h1
        have : CO ≤ koutC q CO := by
          have : CO ≤ (CO + 20) * (lineLen k r + 6) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
          unfold koutC; omega
        omega)
  -- Stage 2: koutSetup2 at depth 9
  let ops2 : List (IBC.Op × Atom × Atom) :=
    [(.mul, .var 3, .var 0), (.mul, .lit 3, .var 9), (.mul, .lit 2, .var 2), (.add, .var 11, .var 10),
     (.mul, .lit 2, .var 12), (.mul, .lit ((1 + r + k + k * k : ℕ) : ℤ), .var 1), (.add, .var 13, .var 14),
     (.mul, .lit ((3 * q.den : ℕ) : ℤ), .var 0), (.add, .var 15, .var 16), (.add, .var 17, .lit 4),
     (.mul, .lit 11, .var 18), (.add, .var 19, .lit 1)]
  let base9 (aE : ℕ) : List ℤ :=
    [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (aE : ℤ), (E.length : ℤ), (u0 : ℤ),
     ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ)]
  have hS2_call := TW5.callS (k := 21)
    (pre := fun ys m => ∃ aE, ys = base9 aE ++ chainVals ops2 (base9 aE) ∧ HeapAt m aE E)
    hMid [.var 20, .var 8, .var 4, .var 5, .var 6, .var 7] rfl (by simp [Atom.WS])
    (by
      rintro ys m - ⟨aE, rfl, hEa⟩
      refine ⟨aE, ?_, hEa⟩
      simp only [argVals, Atom.ev, ops2, base9, chainVals, Op.app, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, env6, List.cons.injEq, and_true]
      have : ((K.W : ℕ) : ℤ) = 11 * ((kd K : ℕ) : ℤ) + 1 := by exact_mod_cast hkW
      have : ((kd K : ℕ) : ℤ) = 2 * (2 * (w : ℤ) + 3 * ((s : ℤ) * (h : ℤ))) +
          ((1 + r + k + k * k : ℕ) : ℤ) * (C : ℤ) + ((3 * q.den : ℕ) : ℤ) * (h : ℤ) + 4 := by
        have := hkd; simp only [hKk, hKr, hKh] at this; exact_mod_cast this
      linarith)
  have hS2 : IsTwin (koutSetup2 q T_WO) 9
      (fun ys m => ∃ aE, ys = base9 aE ∧ HeapAt m aE E)
      (fun _ _ => encPort K.W (kOut K)) (fun _ => 12 + WMid) (fun _ => B0) :=
    chain_twin ops2 (k := 9) (by simp [ops2, ChainWS, Atom.WS]) hS2_call
      (by rintro ys m - ⟨aE, rfl, hEa⟩; exact ⟨aE, rfl, hEa⟩)
      (fun _ _ _ _ => le_refl _)
      (by
        rintro Z ys m - ⟨aE, rfl, -⟩ hB _ v hv
        have hZ := hcapZ Z hB
        have hWlt : K.W < 2 ^ Z := by
          have : K.W + 1 < 2 ^ Z :=
            lt_of_le_of_lt (le_trans hKW.2.1 (Nat.le_mul_of_pos_left _ (by unfold koutC; omega))) hZ
          omega
        have hkd' : kd K = 2 * (2 * w + 3 * (s * h)) + (1 + r + k + k * k) * C + (3 * q.den) * h + 4 := hkd
        have hdlt : kd K < 2 ^ Z := by omega
        have h1 : 2 * (2 * w + 3 * (s * h)) ≤ kd K := by omega
        have h2 : (1 + r + k + k * k) * C ≤ kd K := by omega
        have h3 : 3 * q.den * h ≤ kd K := by omega
        have h4 : 2 * (2 * w + 3 * (s * h)) + (1 + r + k + k * k) * C + 3 * q.den * h ≤ kd K := by omega
        simp only [ops2, base9, chainVals, Atom.ev, Op.app, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  -- Stage 1: koutSetup1 at depth 10
  let base10 (p : ℕ × ℕ × ℕ × ℕ) : List ℤ :=
    [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (E.length : ℤ), (p.1 : ℤ), (p.2.1 : ℤ),
     ((2 * (h + 1) : ℕ) : ℤ), (p.2.2.1 : ℤ), (p.2.2.2 : ℤ)]
  let Q10 (p : ℕ × ℕ × ℕ × ℕ) (m : Mem) : Prop :=
    HeapAt m p.2.1 E ∧ HeapAt m p.2.2.2 (pf (levPairs k r h))
  have hTl : ∀ aT m, HeapAt m aT (pf (levPairs k r h)) → aT + 2 * (h + 1) ≤ m.heap.length := by
    intro aT m hT; have := hT.1; simp [pf_length, levPairs] at this; exact this
  have hTr1 : ∀ aT m, HeapAt m aT (pf (levPairs k r h)) →
      m.heap.getD (aT + 2 * h) 0 = ((k ^ h : ℕ) : ℤ) := fun aT m hT => (lev_read hT le_rfl).1
  have hTr2 : ∀ aT m, HeapAt m aT (pf (levPairs k r h)) →
      m.heap.getD (aT + 2 * h + 1) 0 = ((count k r h : ℕ) : ℤ) := fun aT m hT => by
    have := (lev_read hT le_rfl).2; rw [← Nat.add_assoc] at this; exact this
  have hS1_call := TW5.callS (k := 18)
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ),
      ((k ^ h : ℕ) : ℤ), ((p.2.2.2 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ),
      ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ), (u0 : ℤ)] ∧ Q10 p m)
    hS2 [.var 0, .var 1, .var 2, .var 3, .var 6, .var 4, .var 17, .var 15, .var 16] rfl (by simp [Atom.WS])
    (by
      rintro ys m - ⟨p, rfl, hEa, -⟩
      exact ⟨p.2.1, by simp [argVals, Atom.ev, base10, base9], hEa⟩)
  have h17 := TW5.bind (k := 17) .add (.var 16) (.var 14) (by simp [Atom.WS]) (by simp [Atom.WS]) hS1_call
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ),
      ((k ^ h : ℕ) : ℤ), ((p.2.2.2 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ),
      ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 13 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and, hu0]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((kb K : ℕ) : ℤ) + ((count k r h : ℕ) : ℤ) = ((kb K + count k r h : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      have : kb K + count k r h ≤ 3 * kWork K := by have := hKW.2.2.1; omega
      have : 3 * kWork K ≤ koutC q CO * kWork K := Nat.mul_le_mul_right _ (by unfold koutC; omega)
      omega)
  have h16 := TW5.bind (k := 16) .add (.var 15) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS]) h17
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ),
      ((k ^ h : ℕ) : ℤ), ((p.2.2.2 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ),
      ((cells k h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 14 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and, hkb]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((cells k h : ℕ) : ℤ) + ((cells k h : ℕ) : ℤ) = ((2 * cells k h : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      have : 2 * cells k h ≤ 2 * kWork K := by have := hKW.2.2.1; omega
      have : 2 * kWork K ≤ koutC q CO * kWork K := Nat.mul_le_mul_right _ (by unfold koutC; omega)
      omega)
  have h15 := TW5.bind (k := 15) .mul (.var 12) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS]) h16
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ),
      ((k ^ h : ℕ) : ℤ), ((p.2.2.2 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 15 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and]
      show ((k ^ h : ℕ) : ℤ) * ((k ^ h : ℕ) : ℤ) = ((cells k h : ℕ) : ℤ)
      rw [cells]; push_cast; rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((k ^ h : ℕ) : ℤ) * ((k ^ h : ℕ) : ℤ) = ((cells k h : ℕ) : ℤ) by rw [cells]; push_cast; rfl,
        Int.natAbs_natCast]
      have : cells k h ≤ koutC q CO * kWork K :=
        le_trans (by have := hKW.2.2.1; omega) (Nat.le_mul_of_pos_left _ (by unfold koutC; omega))
      omega)
  have h14 := TW5.hget (k := 14) (.var 13) (by simp [Atom.WS]) h15
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ),
      ((k ^ h : ℕ) : ℤ), ((p.2.2.2 + 2 * h + 1 : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 17 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      have hr := hTr2 p.2.2.2 m hQ.2
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, hr])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      have := hTl p.2.2.2 m hQ.2
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      omega)
  have h13 := TW5.bind (k := 13) .add (.var 11) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) h14
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ),
      ((k ^ h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 18 + WMid) (B := fun _ => B0)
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
  have h12 := TW5.hget (k := 12) (.var 11) (by simp [Atom.WS]) h13
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ), ((p.2.2.2 + 2 * h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 20 + WMid) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      have hr := hTr1 p.2.2.2 m hQ.2
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, hr])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      have := hTl p.2.2.2 m hQ.2
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      omega)
  have h11 := TW5.bind (k := 11) .add (.var 9) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS]) h12
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ)] ∧ Q10 p m)
    (W := fun _ => 21 + WMid) (B := fun _ => B0)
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
    (W := fun _ => 22 + WMid) (B := fun _ => B0)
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
      have : 2 * kWork K ≤ koutC q CO * kWork K := Nat.mul_le_mul_right _ (by unfold koutC; omega)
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
    (fun _ => 32 * (h + 1) + 3 + 7 * (2 * (h + 1)) + (22 + WMid) + 10) (fun _ => B0)
    (fun _ _ _ _ => by simp [pf_length, levPairs])
    (fun _ _ _ _ => by
      refine ⟨?_, le_refl _⟩
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
        max_le_iff, Nat.zero_le, and_true]
      unfold levB' B0
      have hcap : count k r h + cells k h + k + 2 * r + 2 ≤ koutC q CO * kWork K := by
        have h1 : (k + 2 * r + 10) * (count k r h + cells k h + 1) ≤ koutC q CO * kWork K :=
          Nat.mul_le_mul (by unfold koutC progC; omega) hKW.2.2.1
        have h2 : (k + 2 * r + 10) * (count k r h + cells k h + 1) =
            (k + 2 * r + 9) * (count k r h + cells k h + 1) + (count k r h + cells k h + 1) := by ring
        have h3 : k + 2 * r + 9 ≤ (k + 2 * r + 9) * (count k r h + cells k h + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have := Nat.size_le_size hcap
      have : k + 2 * r + 2 ≤ koutC q CO := by unfold koutC progC; omega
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
    (fun _ => koutC q CO * kWork K) (fun _ => B0)
    (fun _ _ _ _ => by
      have h3 : 7 * E.length ≤ 7 * lineLen k r * kWork K := by
        have hE1 : E.length ≤ lineLen k r * kWork K :=
          le_trans hElen (Nat.mul_le_mul_left _ (by have := hKW.2.2.1; omega))
        calc 7 * E.length ≤ 7 * (lineLen k r * kWork K) := Nat.mul_le_mul_left 7 hE1
          _ = 7 * lineLen k r * kWork K := by ring
      have h4 : ((CO + 10) * (lineLen k r + 4) + progC q + 200) * kWork K ≤ koutC q CO * kWork K := by
        refine Nat.mul_le_mul_right _ ?_
        have : (CO + 10) * (lineLen k r + 4) ≤ (CO + 20) * (lineLen k r + 6) :=
          Nat.mul_le_mul (by omega) (by omega)
        unfold koutC; omega
      have h5 : ((CO + 10) * (lineLen k r + 4) + progC q + 200) * kWork K =
          CO * (lineLen k r + 4) * kWork K + 10 * lineLen k r * kWork K + 40 * kWork K +
          progC q * kWork K + 200 * kWork K := by ring
      have hxle : 7 * lineLen k r * kWork K ≤ 10 * lineLen k r * kWork K :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [WMid]
      have := hKW.1; have := hKW.2.2.1
      omega)
    (fun _ _ _ _ => by
      refine ⟨?_, le_refl _⟩
      unfold B0
      have hsz := Nat.size_le_size (Nat.mul_le_mul_right (kWork K) (show progC q ≤ koutC q CO by unfold koutC; omega))
      have : progC q ≤ koutC q CO := by unfold koutC; omega
      omega)

/-- **The kernel output-wire table twin `kout_twin_proved`** (proved via `kout_twin_of` and `woutLets_twin_clean`). -/
theorem kout_twin_proved {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) :
    ∃ (T : LProg) (Cst : ℕ), ∀ (h C w s : ℕ),
      IsTwin T 4 (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
        (fun _ _ => encPort (kern q hk hr h C w s).W (kOut (kern q hk hr h C w s)))
        (fun _ => Cst * kWork (kern q hk hr h C w s))
        (fun _ => (Cst * kWork (kern q hk hr h C w s)).size + Cst) :=
  kout_twin_of q hk hr woutLets_twin_clean

/-- **The kernel emission twin `kernel_twin_proved`** (combining `gates_twin_proved` and `kout_twin_proved`). -/
theorem kernel_twin_proved {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) :
    ∃ (T : LProg) (Cst : ℕ), ∀ (h C w s : ℕ),
      IsTwin T 4 (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
        (fun _ _ => encGtL (kern q hk hr h C w s).gs ++
          encPort (kern q hk hr h C w s).W (kOut (kern q hk hr h C w s)))
        (fun _ => Cst * kWork (kern q hk hr h C w s))
        (fun _ => (Cst * kWork (kern q hk hr h C w s)).size + Cst) := by
  obtain ⟨TG, CG, hG⟩ := gates_twin_proved q hk hr
  obtain ⟨TO, CO, hO⟩ := kout_twin_proved q hk hr
  refine ⟨.seq TG TO, CG + CO, fun h C w s => ?_⟩
  have hS : TW5.Stable (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)]) := fun _ _ _ _ hp => hp
  have hs := TW5.seqS hS (hG h C w s) (hO h C w s)
  refine hs.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
    (fun _ => by ring_nf; omega)
    (fun _ => by
      simp only [max_le_iff]
      have s1 := Nat.size_le_size (Nat.mul_le_mul_right (kWork (kern q hk hr h C w s)) (show CG ≤ CG + CO by omega))
      have s2 := Nat.size_le_size (Nat.mul_le_mul_right (kWork (kern q hk hr h C w s)) (show CO ≤ CG + CO by omega))
      omega)

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
