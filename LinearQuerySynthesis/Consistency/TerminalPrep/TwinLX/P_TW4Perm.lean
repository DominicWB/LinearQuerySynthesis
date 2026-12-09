import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassCT
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19DispC
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassC
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Reg
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassB
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassA
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Rv
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Prog
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Math
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.Iface
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW9Pos
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Stmt
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9OutP
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Circ
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircC
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircR
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircK
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircS
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircP
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircM
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4PermA
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-!
`permP` computes the sizes `n K`, `n Wd`, `n (Wd - K)` and the block starts, writes the four index
tables (ranges, `rangeT_twin`), the two compiled circuits (`lcircLE_twin_of`), their wire maps
(`lwordPos_twin`) and output wires (`TwinLX.TW9.lprogOut_twin_of`), the lowered permutation circuit on wire numbers
(`perm_twin`), and relabels it through the table `labels.map ν` with padding (`relab_twin`);
`lpermCan_map` identifies the result. The environment is tracked by slots (`permS`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem SLC Refined Refined.LX Refined.RS TwinRC

namespace TW4

/-- **The program of `lpermCan_twin`** over
`[Wd, K, n, G, idx dflt, z, aν, aF, |F|, aI, |I|, aoF, aoI]`. -/
def permP (TL TW TO TQ : LProg) : LProg :=
  .bind .mul (.var 2) (.var 1) <| .bind .mul (.var 2) (.var 0) <| .bind .monus (.var 0) (.var 1) <|
  .bind .mul (.var 2) (.var 15) <| .bind .add (.var 13) (.var 13) <| .bind .add (.var 17) (.var 16) <|
  .bind .add (.var 18) (.var 3) <|
  matP 20 (shiftP (rangeP.call 3 20 [.lit 0, .var 13, .var 19]) 20 1) <|
  matP 23 (shiftP (rangeP.call 3 23 [.var 13, .var 13, .var 19]) 23 1) <|
  matP 26 (shiftP (rangeP.call 3 26 [.var 17, .var 16, .var 19]) 26 1) <|
  matP 29 (shiftP (rangeP.call 3 29 [.var 18, .var 3, .var 19]) 29 1) <|
  matP 32 (shiftP (TL.call 4 32 [.var 0, .var 2, .var 7, .var 8]) 32 1) <|
  .bind .div (.var 32) (.lit 3) <| .bind .add (.var 14) (.var 35) <|
  matP 37 (shiftP (TL.call 4 37 [.var 0, .var 2, .var 9, .var 10]) 37 1) <|
  .bind .div (.var 37) (.lit 3) <| .bind .add (.var 14) (.var 40) <|
  matP 42 (shiftP (TW.call 9 42
    [.var 0, .var 1, .var 2, .var 3, .var 36, .var 4, .var 22, .var 28, .var 31]) 42 1) <|
  matP 45 (shiftP (TW.call 9 45
    [.var 0, .var 1, .var 2, .var 3, .var 41, .var 4, .var 25, .var 28, .var 31]) 45 1) <|
  matP 48 (shiftP (TO.call 6 48 [.var 0, .var 2, .var 7, .var 8, .var 11, .var 13]) 48 1) <|
  matP 51 (shiftP (TO.call 6 51 [.var 0, .var 2, .var 9, .var 10, .var 12, .var 13]) 51 1) <|
  matP 54 (shiftP (TQ.call 13 54 [.var 13, .var 22, .var 25, .var 14, .var 44, .var 34, .var 35,
    .var 50, .var 14, .var 47, .var 39, .var 40, .var 53]) 54 1) <|
  .bind .div (.var 54) (.lit 3) <|
  relabP.call 4 58 [.var 56, .var 57, .var 6, .var 5]

export _root_.LinearQuerySynthesis.TwinRC (length_encGtL)

export _root_.LinearQuerySynthesis.TwinRC (length_tbl)

export _root_.LinearQuerySynthesis.TwinLX.TW9 (length_encL)


/-- A twin writes at most its work bound. -/
theorem out_len_le {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {v : List ℤ} {Wc : ℕ}
    {B : List ℤ → ℕ} (h : IsTwin T k pre (fun _ _ => v) (fun _ => Wc) B) {xs : List ℤ} {m : Mem}
    (hl : xs.length = k) (hp : pre xs m) (hm : m.buf = []) : v.length ≤ Wc := by
  have hr := h.run xs m hl hp
  have h1 := run_len_work T xs m
  have h2 := h.work xs m hl hp
  rw [hr, hm] at h1
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at h1
  omega

theorem heapAt_zero : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.heapAt_self :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.heapAt_self

noncomputable section

variable (Wd K n G : ℕ) (dflt : LocW Wd K n G) (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ)
  (ν : LocW Wd K n G → ℕ) (z aν aF aI aoF aoI : ℕ)

/-- The circuit compiled from `xsF`, `xsI`. -/
abbrev gsF : List Gt := lwcirc Wd n (lletsProg n xsF)
abbrev gsI : List Gt := lwcirc Wd n (lletsProg n xsI)

/-- The wire-map table sizes. -/
abbrev nFv : ℕ := n * Wd + (gsF Wd n xsF).length
abbrev nIv : ℕ := n * Wd + (gsI Wd n xsI).length

/-- The four index tables. -/
abbrev tD0 : List ℤ := encL (List.range' 0 (n * K))
abbrev tD1 : List ℤ := encL (List.range' (n * K) (n * K))
abbrev tPd : List ℤ := encL (List.range' (n * K + n * K) (n * (Wd - K)))
abbrev tWk : List ℤ := encL (List.range' (n * K + n * K + n * (Wd - K)) G)

abbrev tPF : List ℤ := tbl (nFv Wd n xsF) (lwordPos Wd K (fFE Wd K n G) (lix Wd K n G dflt))
abbrev tPI : List ℤ := tbl (nIv Wd n xsI) (lwordPos Wd K (fIE Wd K n G) (lix Wd K n G dflt))
abbrev tOF : List ℤ := encL ((List.ofFn oF).map (lpo Wd n xsF))
abbrev tOI : List ℤ := encL ((List.ofFn oI).map (lpo Wd n xsI))
abbrev cP : ECirc ℕ := RCirc.lower (permE Wd K n G dflt xsF xsI oF oI)

/-- **The 58 bound values of `permP`.** -/
def permS : List Slot :=
  [.val Wd, .val K, .val n, .val G, .val (lix Wd K n G dflt), .val z,
    .adr aν (encL ((Enum.labels (LocW Wd K n G)).map ν)), .adr aF (encLEs xsF),
    .val (encLEs xsF).length, .adr aI (encLEs xsI), .val (encLEs xsI).length,
    .adr aoF (encPr (List.ofFn oF)), .adr aoI (encPr (List.ofFn oI)),
    .val ((n * K : ℕ) : ℤ), .val ((n * Wd : ℕ) : ℤ), .val ((Wd - K : ℕ) : ℤ),
    .val ((n * (Wd - K) : ℕ) : ℤ), .val ((n * K + n * K : ℕ) : ℤ),
    .val ((n * K + n * K + n * (Wd - K) : ℕ) : ℤ), .val ((n * K + n * K + n * (Wd - K) + G : ℕ) : ℤ),
    .val (tD0 K n).length, .any, .tab (tD0 K n) 0,
    .val (tD1 K n).length, .any, .tab (tD1 K n) 0,
    .val (tPd Wd K n).length, .any, .tab (tPd Wd K n) 0,
    .val (tWk Wd K n G).length, .any, .tab (tWk Wd K n G) 0,
    .val (encGtL (gsF Wd n xsF)).length, .any, .tab (encGtL (gsF Wd n xsF)) 0,
    .val ((gsF Wd n xsF).length : ℤ), .val ((nFv Wd n xsF : ℕ) : ℤ),
    .val (encGtL (gsI Wd n xsI)).length, .any, .tab (encGtL (gsI Wd n xsI)) 0,
    .val ((gsI Wd n xsI).length : ℤ), .val ((nIv Wd n xsI : ℕ) : ℤ),
    .val (tPF Wd K n G dflt xsF).length, .any, .tab (tPF Wd K n G dflt xsF) 0,
    .val (tPI Wd K n G dflt xsI).length, .any, .tab (tPI Wd K n G dflt xsI) 0,
    .val (tOF Wd K n xsF oF).length, .any, .tab (tOF Wd K n xsF oF) 0,
    .val (tOI Wd K n xsI oI).length, .any, .tab (tOI Wd K n xsI oI) 0,
    .val (encC (cP Wd K n G dflt xsF xsI oF oI)).length, .any,
    .tab (encC (cP Wd K n G dflt xsF xsI oF oI)) 0,
    .val ((cP Wd K n G dflt xsF xsI oF oI).length : ℤ)]

/-- The hypotheses of `lpermCan_twin` that are not about the environment or the heap. -/
def permQ : Prop :=
  LLetsOK xsF n ∧ LLetsOK xsI n ∧ 1 ≤ Wd ∧
    (∀ q, (oF q).1 < n + xsF.length ∧ (oF q).2 < Wd) ∧
    (∀ q, (oI q).1 < n + xsI.length ∧ (oI q).2 < Wd)

/-- Auxiliary specification `permN`. -/
abbrev permN : ℕ :=
  n * (Wd + K) + Wd + G + (encLEs xsF).length + (encLEs xsI).length + z + 1

end

theorem cast_monus (a b : ℕ) : Op.monus.app (a : ℤ) (b : ℤ) = ((a - b : ℕ) : ℤ) := by
  simp only [Op.app]
  rw [max_def]
  split_ifs <;> omega


theorem nWd_le (Wd K n : ℕ) : n * Wd ≤ n * K + n * (Wd - K) := by
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

theorem cast_add (a b : ℕ) : Op.add.app (a : ℤ) (b : ℤ) = ((a + b : ℕ) : ℤ) := by
  simp only [Op.app]; push_cast; ring

theorem cast_mul (a b : ℕ) : Op.mul.app (a : ℤ) (b : ℤ) = ((a * b : ℕ) : ℤ) := by
  simp only [Op.app]; push_cast; ring

/-- The lowered permutation circuit is at most `19 (4 |F| + 4 |I| + 5 n K)` gates. -/
theorem perm_len (Wd K n G : ℕ) (dflt : LocW Wd K n G) (xsF xsI : List LE)
    (oF oI : Fin (n * K) → ℕ × ℕ) :
    (cP Wd K n G dflt xsF xsI oF oI).length ≤
      19 * (4 * (gsF Wd n xsF).length + 4 * (gsI Wd n xsI).length + 5 * (n * K)) := by
  have e : (cP Wd K n G dflt xsF xsI oF oI).length =
      (lpermCan Wd K n G dflt xsF xsI oF oI).length := by
    rw [cP, ← lpermCan_index]; simp only [ECirc.map, List.length_map]
  rw [e]
  unfold lpermCan lwordPermRC
  exact (RCirc.length_lower_le _).trans
    (Nat.mul_le_mul_left 19 (length_permRC_le _ _ _ _ _ _ _ _ _ _))

/-- **The work arithmetic of `permP`**: every piece is at most a multiple of
`P = (1 + CL + CW + CO + CQ)² N⁴`. -/
theorem perm_arith {CL CW CO CQ n K Wd G z lF lI g1 g2 c P : ℕ} (hW1 : 1 ≤ Wd)
    (hP : P = (1 + CL + CW + CO + CQ) ^ 2 * (n * (Wd + K) + Wd + G + lF + lI + z + 1) ^ 4)
    (hgF : 3 * g1 ≤ CL * (n + lF + 1) * (Wd + 1) ^ 2)
    (hgI : 3 * g2 ≤ CL * (n + lI + 1) * (Wd + 1) ^ 2)
    (hc : c ≤ 19 * (4 * g1 + 4 * g2 + 5 * (n * K))) :
    1 ≤ P ∧ n * K ≤ P ∧ n * (Wd - K) ≤ P ∧ G ≤ P ∧ n * Wd ≤ P ∧ g1 ≤ P ∧ g2 ≤ P ∧
      c ≤ 250 * P ∧ CL * (n + lF + 1) * (Wd + 1) ^ 2 ≤ P ∧
      CL * (n + lI + 1) * (Wd + 1) ^ 2 ≤ P ∧ CO * (n + lF + n * K + 1) * (Wd + 1) ^ 2 ≤ P ∧
      CO * (n + lI + n * K + 1) * (Wd + 1) ^ 2 ≤ P ∧
      (∀ nF, nF = n * Wd + g1 → CW * (nF + 1) ≤ 2 * P) ∧
      (∀ nI, nI = n * Wd + g2 → CW * (nI + 1) ≤ 2 * P) ∧
      CQ * (g1 + g2 + n * K + 1) ≤ 3 * P ∧ 28 * (c + 1) * (z + 1) ≤ 6944 * P := by
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + CL + CW + CO + CQ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = n * (Wd + K) + Wd + G + lF + lI + z + 1 := ⟨_, rfl⟩
  rw [← hX, ← hN] at hP
  have hnWd : n ≤ n * Wd := Nat.le_mul_of_pos_right n hW1
  have hnP : n * (Wd - K) ≤ n * Wd := Nat.mul_le_mul_left n (Nat.sub_le Wd K)
  have hNe : N = n * Wd + n * K + Wd + G + lF + lI + z + 1 := by rw [hN, Nat.mul_add]
  have hX1 : 1 ≤ X := by omega
  have hN1 : 1 ≤ N := by omega
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow two_ne_zero X
  have hN34 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hNN3 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) N
  have hXN3P : X * N ^ 3 ≤ P := by rw [hP]; exact Nat.mul_le_mul hXX hN34
  have hX2N3P : X ^ 2 * N ^ 3 ≤ P := by rw [hP]; exact Nat.mul_le_mul_left _ hN34
  have hXN4P : X * N ^ 4 ≤ P := by rw [hP]; exact Nat.mul_le_mul_right _ hXX
  have hNP : N ≤ X * N ^ 3 := hNN3.trans (Nat.le_mul_of_pos_left _ hX1)
  have h1 : 1 ≤ X * N ^ 3 := hN1.trans hNP
  have hA : ∀ C a, C ≤ X → a ≤ N → C * a * (Wd + 1) ^ 2 ≤ X * N ^ 3 := fun C a hC ha => by
    calc C * a * (Wd + 1) ^ 2 ≤ X * N * N ^ 2 := by gcongr; omega
      _ = X * N ^ 3 := by ring
  have hA1 := hA CL (n + lF + 1) (by omega) (by omega)
  have hA2 := hA CL (n + lI + 1) (by omega) (by omega)
  have hC1 := hA CO (n + lF + n * K + 1) (by omega) (by omega)
  have hC2 := hA CO (n + lI + n * K + 1) (by omega) (by omega)
  have hB : ∀ g, 3 * g ≤ X * N ^ 3 → ∀ nF, nF = n * Wd + g → CW * (nF + 1) ≤ 2 * P :=
    fun g hg nF hnF => by
      calc CW * (nF + 1) ≤ X * (2 * (X * N ^ 3)) := by gcongr <;> omega
        _ = 2 * (X ^ 2 * N ^ 3) := by ring
        _ ≤ 2 * P := by omega
  have hD : CQ * (g1 + g2 + n * K + 1) ≤ 3 * P := by
    calc _ ≤ X * (3 * (X * N ^ 3)) := by gcongr <;> omega
      _ = 3 * (X ^ 2 * N ^ 3) := by ring
      _ ≤ 3 * P := by omega
  have hcb : c + 1 ≤ 248 * (X * N ^ 3) := by omega
  have hE : 28 * (c + 1) * (z + 1) ≤ 6944 * P := by
    calc _ ≤ 28 * (248 * (X * N ^ 3)) * N := by gcongr; omega
      _ = 6944 * (X * N ^ 4) := by ring
      _ ≤ 6944 * P := by omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, hB g1 (by omega), hB g2 (by omega), hD, hE⟩

/-- **`lpermCan_twin` from the component twins.** -/
theorem perm_core {TL TW TO TQ : LProg} {CL CW CO CQ : ℕ}
    (hL : ∀ (W nIn : ℕ) (xs : List LE) (a : ℕ),
      IsTwin TL 4 (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧
          HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn ∧ 1 ≤ W)
        (fun _ _ => encGtL (lwcirc W nIn (lletsProg nIn xs)))
        (fun _ => CL * (nIn + (encLEs xs).length + 1) * (W + 1) ^ 2) (fun _ => CL))
    (hW : ∀ (Wd K n G N : ℕ) (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ)
      (dflt aD aP aW : ℕ),
      IsTwin TW 9 (fun ys m => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ), (N : ℤ), (dflt : ℤ),
          (aD : ℤ), (aP : ℤ), (aW : ℤ)] ∧
          HeapAt m aD (encL (List.ofFn fun d : Fin (n * K) => f (.inl d))) ∧
          HeapAt m aP (encL ((List.finRange n).flatMap fun i =>
            (List.finRange (Wd - K)).map fun j => f (.inr (.inl (i, j))))) ∧
          HeapAt m aW (encL (List.ofFn fun g : Fin G => f (.inr (.inr g)))))
        (fun _ _ => tbl N (lwordPos Wd K f dflt)) (fun _ => CW * (N + 1)) (fun _ => CW))
    (hO : ∀ (Wd n : ℕ) (xs : List LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TO 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ),
          (aO : ℤ), (o.length : ℤ)] ∧ HeapAt m a (encLEs xs) ∧ HeapAt m aO (encPr o) ∧
          LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (lpo Wd n xs)))
        (fun _ => CO * (n + (encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CO))
    (hQ : ∀ (mw : ℕ) (inW outW : Fin mw ↪ ℕ) (posF : ℕ → ℕ) (NF kF : ℕ) (gsF : List Gt)
      (oF : Fin mw → ℕ) (posI : ℕ → ℕ) (NI kI : ℕ) (gsI : List Gt) (oI : Fin mw → ℕ)
      (aIn aOut aPF aGF aOF aPI aGI aOI : ℕ),
      IsTwin TQ 13 (fun xs m => xs = [(mw : ℤ), (aIn : ℤ), (aOut : ℤ), (kF : ℤ), (aPF : ℤ),
          (aGF : ℤ), (gsF.length : ℤ), (aOF : ℤ), (kI : ℤ), (aPI : ℤ), (aGI : ℤ),
          (gsI.length : ℤ), (aOI : ℤ)] ∧
          HeapAt m aIn (encL (List.ofFn fun j => inW j)) ∧
          HeapAt m aOut (encL (List.ofFn fun j => outW j)) ∧
          HeapAt m aPF (tbl NF posF) ∧ HeapAt m aGF (encGtL gsF) ∧
          HeapAt m aOF (encL (List.ofFn oF)) ∧
          HeapAt m aPI (tbl NI posI) ∧ HeapAt m aGI (encGtL gsI) ∧
          HeapAt m aOI (encL (List.ofFn oI)) ∧
          WF kF gsF ∧ kF + gsF.length ≤ NF ∧ (∀ j, oF j < NF) ∧
          WF kI gsI ∧ kI + gsI.length ≤ NI ∧ (∀ j, oI j < NI))
        (fun _ _ => encC (RCirc.lower (permRC inW outW posF kF gsF oF posI kI gsI oI)))
        (fun _ => CQ * (gsF.length + gsI.length + mw + 1)) (fun _ => CQ))
    (Wd K n G : ℕ) (dflt : LocW Wd K n G) (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ)
    (ν : LocW Wd K n G → ℕ) (z aν aF aI aoF aoI : ℕ) :
    IsTwin (permP TL TW TO TQ) 13
      (fun ys m => permQ Wd K n xsF xsI oF oI ∧
        SlotsOK ((permS Wd K n G dflt xsF xsI oF oI ν z aν aF aI aoF aoI).take 13) ys m)
      (fun _ _ => encCz z (ECirc.map ν (lpermCan Wd K n G dflt xsF xsI oF oI)))
      (fun _ => 100000 * ((1 + CL + CW + CO + CQ) ^ 2 * permN Wd K n G xsF xsI z ^ 4))
      (fun _ => CL + CW + CO + CQ + 5) := by
  set S := permS Wd K n G dflt xsF xsI oF oI ν z aν aF aI aoF aoI with hS
  set Q := permQ Wd K n xsF xsI oF oI with hQd
  have hBc5 : 5 ≤ CL + CW + CO + CQ + 5 := by omega
  have hav : ∀ (ys : List ℤ) (args : List Atom), argVals ys args = args.map (Atom.ev ys) :=
    fun _ _ => rfl
  -- 58: relabel through the table of `ν`
  have cR := twin_call_slot (Q := Q) (S := S.take 58) (d := 58)
    (args := [.var 56, .var 57, .var 6, .var 5])
    (TW4L.IsTwin.exists (α := ℕ) fun aC => relab_twin (cP Wd K n G dflt xsF xsI oF oI)
      ((Enum.labels (LocW Wd K n G)).map ν) z aC aν (egOK_permE Wd K n G dflt xsF xsI oF oI ν))
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      obtain ⟨a56, e56, h56⟩ := slot_tab h (j := 56) rfl
      have e57 := slot_val h (j := 57) rfl
      obtain ⟨e6, h6⟩ := slot_adr h (j := 6) rfl
      have e5 := slot_val h (j := 5) rfl
      refine ⟨a56, ?_, h56, h6⟩
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e56, e57, e6, e5, Nat.add_zero])
    (by omega) (by simp [Atom.lmax]) hBc5
  -- 57: the gate count of the lowered circuit
  have b57 := twin_bind_slotW (S := S.take 57)
    (s := .val ((cP Wd K n G dflt xsF xsI oF oI).length : ℤ))
    .div (a := .var 54) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) cR
    (fun ys m _ _ h => by
      have e54 := slot_val h (j := 54) rfl
      simp only [Slot.ok, Atom.ev, e54, length_encC]
      exact TwinRC.div3 _)
    (fun Z ys m hl _ h _ hE _ => by
      have e54 := slot_val h (j := 54) rfl
      simp only [Atom.ev, e54, length_encC]
      rw [TwinRC.div3]
      exact fit_of_env hE (j := 54) (by omega) (by rw [e54, length_encC, Int.natAbs_natCast]; omega))
  -- 54: the lowered permutation circuit on wire numbers
  have cQ := twin_call_slot (Q := Q) (S := S.take 54) (d := 54)
    (args := [.var 13, .var 22, .var 25, .var 14, .var 44, .var 34, .var 35, .var 50, .var 14,
      .var 47, .var 39, .var 40, .var 53])
    (TW4L.IsTwin.exists (α := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) fun t =>
      hQ (n * K) (inE Wd K n G) (outE Wd K n G)
        (lwordPos Wd K (fFE Wd K n G) (lix Wd K n G dflt)) (nFv Wd n xsF) (n * Wd)
        (gsF Wd n xsF) (lprogOut Wd n xsF oF)
        (lwordPos Wd K (fIE Wd K n G) (lix Wd K n G dflt)) (nIv Wd n xsI) (n * Wd)
        (gsI Wd n xsI) (lprogOut Wd n xsI oI)
        t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ hq h => by
      obtain ⟨a22, e22, h22⟩ := slot_tab h (j := 22) rfl
      obtain ⟨a25, e25, h25⟩ := slot_tab h (j := 25) rfl
      obtain ⟨a34, e34, h34⟩ := slot_tab h (j := 34) rfl
      obtain ⟨a39, e39, h39⟩ := slot_tab h (j := 39) rfl
      obtain ⟨a44, e44, h44⟩ := slot_tab h (j := 44) rfl
      obtain ⟨a47, e47, h47⟩ := slot_tab h (j := 47) rfl
      obtain ⟨a50, e50, h50⟩ := slot_tab h (j := 50) rfl
      obtain ⟨a53, e53, h53⟩ := slot_tab h (j := 53) rfl
      have e13 := slot_val h (j := 13) rfl
      have e14 := slot_val h (j := 14) rfl
      have e35 := slot_val h (j := 35) rfl
      have e40 := slot_val h (j := 40) rfl
      obtain ⟨hokF, hokI, hW1, hoF, hoI⟩ := hq
      refine ⟨(a22, a25, a44, a34, a50, a47, a39, a53), ?_, ?_, ?_, h44, h34, ?_, h47, h39, ?_,
        lletsCirc_wf hW1 hokF, le_rfl, fun j => lpo_lt hW1 hokF (hoF j).1,
        lletsCirc_wf hW1 hokI, le_rfl, fun j => lpo_lt hW1 hokI (hoI j).1⟩
      · simp only [hav, List.map_cons, List.map_nil, Atom.ev, e13, e14, e22, e25, e34, e35, e39,
          e40, e44, e47, e50, e53, Nat.add_zero]
      · rw [tab_inE]; exact h22
      · rw [tab_outE]; exact h25
      · rw [← lprogOut_tab]; exact h50
      · rw [← lprogOut_tab]; exact h53)
    (by omega) (by simp [Atom.lmax]) hBc5
  have m54 := twin_mat_slotV (k := 54) (Q := Q) (S := S.take 54)
    (v := encC (cP Wd K n G dflt xsF xsI oF oI)) cQ b57
  -- 51, 48: the output wires
  have cOI := twin_call_slot (Q := Q) (S := S.take 51) (d := 51)
    (args := [.var 0, .var 2, .var 9, .var 10, .var 12, .var 13])
    (hO Wd n xsI (List.ofFn oI) aI aoI) rfl (by simp [Atom.WS])
    (fun ys m _ hq h => by
      have e0 := slot_val h (j := 0) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e9, h9⟩ := slot_adr h (j := 9) rfl
      have e10 := slot_val h (j := 10) rfl
      obtain ⟨e12, h12⟩ := slot_adr h (j := 12) rfl
      have e13 := slot_val h (j := 13) rfl
      obtain ⟨-, hokI, hW1, -, hoI⟩ := hq
      refine ⟨?_, h9, h12, hokI, hW1, fun q hq => ?_⟩
      · simp only [hav, List.map_cons, List.map_nil, Atom.ev, e0, e2, e9, e10, e12, e13,
          List.length_ofFn]
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
        exact hoI i)
    (by omega) (by simp [Atom.lmax]) hBc5
  have m51 := twin_mat_slotV (k := 51) (Q := Q) (S := S.take 51) cOI m54
  have cOF := twin_call_slot (Q := Q) (S := S.take 48) (d := 48)
    (args := [.var 0, .var 2, .var 7, .var 8, .var 11, .var 13])
    (hO Wd n xsF (List.ofFn oF) aF aoF) rfl (by simp [Atom.WS])
    (fun ys m _ hq h => by
      have e0 := slot_val h (j := 0) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e7, h7⟩ := slot_adr h (j := 7) rfl
      have e8 := slot_val h (j := 8) rfl
      obtain ⟨e11, h11⟩ := slot_adr h (j := 11) rfl
      have e13 := slot_val h (j := 13) rfl
      obtain ⟨hokF, -, hW1, hoF, -⟩ := hq
      refine ⟨?_, h7, h11, hokF, hW1, fun q hq => ?_⟩
      · simp only [hav, List.map_cons, List.map_nil, Atom.ev, e0, e2, e7, e8, e11, e13,
          List.length_ofFn]
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
        exact hoF i)
    (by omega) (by simp [Atom.lmax]) hBc5
  have m48 := twin_mat_slotV (k := 48) (Q := Q) (S := S.take 48) cOF m51
  -- 45, 42: the wire maps
  have cWI := twin_call_slot (Q := Q) (S := S.take 45) (d := 45)
    (args := [.var 0, .var 1, .var 2, .var 3, .var 41, .var 4, .var 25, .var 28, .var 31])
    (TW4L.IsTwin.exists (α := ℕ × ℕ × ℕ) fun t =>
      hW Wd K n G (nIv Wd n xsI) (fIE Wd K n G) (lix Wd K n G dflt) t.1 t.2.1 t.2.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      have e3 := slot_val h (j := 3) rfl
      have e4 := slot_val h (j := 4) rfl
      have e41 := slot_val h (j := 41) rfl
      obtain ⟨a25, e25, h25⟩ := slot_tab h (j := 25) rfl
      obtain ⟨a28, e28, h28⟩ := slot_tab h (j := 28) rfl
      obtain ⟨a31, e31, h31⟩ := slot_tab h (j := 31) rfl
      refine ⟨(a25, a28, a31), ?_, ?_, ?_, ?_⟩
      · simp only [hav, List.map_cons, List.map_nil, Atom.ev, e0, e1, e2, e3, e4, e41, e25, e28,
          e31, Nat.add_zero]
      · rw [tab_fI_data]; exact h25
      · rw [tab_pad Wd K n G (fIE Wd K n G) (fun _ => rfl)]; exact h28
      · rw [tab_work Wd K n G (fIE Wd K n G) (fun _ => rfl)]; exact h31)
    (by omega) (by simp [Atom.lmax]) hBc5
  have m45 := twin_mat_slotV (k := 45) (Q := Q) (S := S.take 45) cWI m48
  have cWF := twin_call_slot (Q := Q) (S := S.take 42) (d := 42)
    (args := [.var 0, .var 1, .var 2, .var 3, .var 36, .var 4, .var 22, .var 28, .var 31])
    (TW4L.IsTwin.exists (α := ℕ × ℕ × ℕ) fun t =>
      hW Wd K n G (nFv Wd n xsF) (fFE Wd K n G) (lix Wd K n G dflt) t.1 t.2.1 t.2.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      have e3 := slot_val h (j := 3) rfl
      have e4 := slot_val h (j := 4) rfl
      have e36 := slot_val h (j := 36) rfl
      obtain ⟨a22, e22, h22⟩ := slot_tab h (j := 22) rfl
      obtain ⟨a28, e28, h28⟩ := slot_tab h (j := 28) rfl
      obtain ⟨a31, e31, h31⟩ := slot_tab h (j := 31) rfl
      refine ⟨(a22, a28, a31), ?_, ?_, ?_, ?_⟩
      · simp only [hav, List.map_cons, List.map_nil, Atom.ev, e0, e1, e2, e3, e4, e36, e22, e28,
          e31, Nat.add_zero]
      · rw [tab_fF_data]; exact h22
      · rw [tab_pad Wd K n G (fFE Wd K n G) (fun _ => rfl)]; exact h28
      · rw [tab_work Wd K n G (fFE Wd K n G) (fun _ => rfl)]; exact h31)
    (by omega) (by simp [Atom.lmax]) hBc5
  have m42 := twin_mat_slotV (k := 42) (Q := Q) (S := S.take 42) cWF m45
  -- 41: the size of the inverse table
  have b41 := twin_bind_slotW (S := S.take 41) (s := .val ((nIv Wd n xsI : ℕ) : ℤ))
    .add (a := .var 14) (b := .var 40) (by simp [Atom.WS]) (by simp [Atom.WS]) m42
    (fun ys m _ _ h => by
      have e14 := slot_val h (j := 14) rfl
      have e40 := slot_val h (j := 40) rfl
      simp only [Slot.ok, Atom.ev, e14, e40]
      exact cast_add _ _)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e14 := slot_val h (j := 14) rfl
      have e40 := slot_val h (j := 40) rfl
      simp only [Atom.ev, e14, e40]
      rw [cast_add]
      refine fit_of_le ?_ hW1
      have : (tbl (nIv Wd n xsI) (lwordPos Wd K (fIE Wd K n G) (lix Wd K n G dflt))).length =
          n * Wd + (gsI Wd n xsI).length := length_tbl _ _
      omega)
  -- 40, 37: the inverse circuit
  have b40 := twin_bind_slotW (S := S.take 40) (s := .val ((gsI Wd n xsI).length : ℤ))
    .div (a := .var 37) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) b41
    (fun ys m _ _ h => by
      have e37 := slot_val h (j := 37) rfl
      simp only [Slot.ok, Atom.ev, e37, length_encGtL]
      exact TwinRC.div3 _)
    (fun Z ys m hl _ h _ hE _ => by
      have e37 := slot_val h (j := 37) rfl
      simp only [Atom.ev, e37, length_encGtL]
      rw [TwinRC.div3]
      exact fit_of_env hE (j := 37) (by omega)
        (by rw [e37, length_encGtL, Int.natAbs_natCast]; omega))
  have cLI := twin_call_slot (Q := Q) (S := S.take 37) (d := 37)
    (args := [.var 0, .var 2, .var 9, .var 10]) (hL Wd n xsI aI) rfl (by simp [Atom.WS])
    (fun ys m _ hq h => by
      have e0 := slot_val h (j := 0) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e9, h9⟩ := slot_adr h (j := 9) rfl
      have e10 := slot_val h (j := 10) rfl
      exact ⟨by simp only [hav, List.map_cons, List.map_nil, Atom.ev, e0, e2, e9, e10], h9,
        hq.2.1, hq.2.2.1⟩)
    (by omega) (by simp [Atom.lmax]) hBc5
  have m37 := twin_mat_slotV (k := 37) (Q := Q) (S := S.take 37) (v := encGtL (gsI Wd n xsI)) cLI b40
  -- 36: the size of the forward table
  have b36 := twin_bind_slotW (S := S.take 36) (s := .val ((nFv Wd n xsF : ℕ) : ℤ))
    .add (a := .var 14) (b := .var 35) (by simp [Atom.WS]) (by simp [Atom.WS]) m37
    (fun ys m _ _ h => by
      have e14 := slot_val h (j := 14) rfl
      have e35 := slot_val h (j := 35) rfl
      simp only [Slot.ok, Atom.ev, e14, e35]
      exact cast_add _ _)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e14 := slot_val h (j := 14) rfl
      have e35 := slot_val h (j := 35) rfl
      simp only [Atom.ev, e14, e35]
      rw [cast_add]
      refine fit_of_le ?_ hW1
      have : (tbl (nFv Wd n xsF) (lwordPos Wd K (fFE Wd K n G) (lix Wd K n G dflt))).length =
          n * Wd + (gsF Wd n xsF).length := length_tbl _ _
      omega)
  -- 35, 32: the forward circuit
  have b35 := twin_bind_slotW (S := S.take 35) (s := .val ((gsF Wd n xsF).length : ℤ))
    .div (a := .var 32) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) b36
    (fun ys m _ _ h => by
      have e32 := slot_val h (j := 32) rfl
      simp only [Slot.ok, Atom.ev, e32, length_encGtL]
      exact TwinRC.div3 _)
    (fun Z ys m hl _ h _ hE _ => by
      have e32 := slot_val h (j := 32) rfl
      simp only [Atom.ev, e32, length_encGtL]
      rw [TwinRC.div3]
      exact fit_of_env hE (j := 32) (by omega)
        (by rw [e32, length_encGtL, Int.natAbs_natCast]; omega))
  have cLF := twin_call_slot (Q := Q) (S := S.take 32) (d := 32)
    (args := [.var 0, .var 2, .var 7, .var 8]) (hL Wd n xsF aF) rfl (by simp [Atom.WS])
    (fun ys m _ hq h => by
      have e0 := slot_val h (j := 0) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e7, h7⟩ := slot_adr h (j := 7) rfl
      have e8 := slot_val h (j := 8) rfl
      exact ⟨by simp only [hav, List.map_cons, List.map_nil, Atom.ev, e0, e2, e7, e8], h7,
        hq.1, hq.2.2.1⟩)
    (by omega) (by simp [Atom.lmax]) hBc5
  have m32 := twin_mat_slotV (k := 32) (Q := Q) (S := S.take 32) (v := encGtL (gsF Wd n xsF)) cLF b35
  -- 29, 26, 23, 20: the four index tables
  have cR29 := twin_call_slot (Q := Q) (S := S.take 29) (d := 29)
    (args := [.var 18, .var 3, .var 19])
    (rangeT_twin (n * K + n * K + n * (Wd - K)) G (n * K + n * K + n * (Wd - K) + G) le_rfl)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e18 := slot_val h (j := 18) rfl
      have e3 := slot_val h (j := 3) rfl
      have e19 := slot_val h (j := 19) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e18, e3, e19])
    (by omega) (by simp [Atom.lmax]) hBc5
  have m29 := twin_mat_slotV (k := 29) (Q := Q) (S := S.take 29) cR29 m32
  have cR26 := twin_call_slot (Q := Q) (S := S.take 26) (d := 26)
    (args := [.var 17, .var 16, .var 19])
    (rangeT_twin (n * K + n * K) (n * (Wd - K)) (n * K + n * K + n * (Wd - K) + G) (by omega))
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e17 := slot_val h (j := 17) rfl
      have e16 := slot_val h (j := 16) rfl
      have e19 := slot_val h (j := 19) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e17, e16, e19])
    (by omega) (by simp [Atom.lmax]) hBc5
  have m26 := twin_mat_slotV (k := 26) (Q := Q) (S := S.take 26) cR26 m29
  have cR23 := twin_call_slot (Q := Q) (S := S.take 23) (d := 23)
    (args := [.var 13, .var 13, .var 19])
    (rangeT_twin (n * K) (n * K) (n * K + n * K + n * (Wd - K) + G) (by omega))
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e13 := slot_val h (j := 13) rfl
      have e19 := slot_val h (j := 19) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e13, e19])
    (by omega) (by simp [Atom.lmax]) hBc5
  have m23 := twin_mat_slotV (k := 23) (Q := Q) (S := S.take 23) cR23 m26
  have cR20 := twin_call_slot (Q := Q) (S := S.take 20) (d := 20)
    (args := [.lit 0, .var 13, .var 19])
    (rangeT_twin 0 (n * K) (n * K + n * K + n * (Wd - K) + G) (by omega))
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e13 := slot_val h (j := 13) rfl
      have e19 := slot_val h (j := 19) rfl
      simp only [hav, List.map_cons, List.map_nil, Atom.ev, e13, e19, Nat.cast_zero])
    (by omega) (by simp [Atom.lmax]) hBc5
  have m20 := twin_mat_slotV (k := 20) (Q := Q) (S := S.take 20) cR20 m23
  -- 19 .. 13: sizes and block starts
  have b19 := twin_bind_slotW (S := S.take 19)
    (s := .val ((n * K + n * K + n * (Wd - K) + G : ℕ) : ℤ))
    .add (a := .var 18) (b := .var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) m20
    (fun ys m _ _ h => by
      have e18 := slot_val h (j := 18) rfl
      have e3 := slot_val h (j := 3) rfl
      simp only [Slot.ok, Atom.ev, e18, e3]
      exact cast_add _ _)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e18 := slot_val h (j := 18) rfl
      have e3 := slot_val h (j := 3) rfl
      simp only [Atom.ev, e18, e3]
      rw [cast_add]
      exact fit_of_le (by omega) hW1)
  have b18 := twin_bind_slotW (S := S.take 18)
    (s := .val ((n * K + n * K + n * (Wd - K) : ℕ) : ℤ))
    .add (a := .var 17) (b := .var 16) (by simp [Atom.WS]) (by simp [Atom.WS]) b19
    (fun ys m _ _ h => by
      have e17 := slot_val h (j := 17) rfl
      have e16 := slot_val h (j := 16) rfl
      simp only [Slot.ok, Atom.ev, e17, e16]
      exact cast_add _ _)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e17 := slot_val h (j := 17) rfl
      have e16 := slot_val h (j := 16) rfl
      simp only [Atom.ev, e17, e16]
      rw [cast_add]
      exact fit_of_le (by omega) hW1)
  have b17 := twin_bind_slotW (S := S.take 17) (s := .val ((n * K + n * K : ℕ) : ℤ))
    .add (a := .var 13) (b := .var 13) (by simp [Atom.WS]) (by simp [Atom.WS]) b18
    (fun ys m _ _ h => by
      have e13 := slot_val h (j := 13) rfl
      simp only [Slot.ok, Atom.ev, e13]
      exact cast_add _ _)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e13 := slot_val h (j := 13) rfl
      simp only [Atom.ev, e13]
      rw [cast_add]
      exact fit_of_le (by omega) hW1)
  have b16 := twin_bind_slotW (S := S.take 16) (s := .val ((n * (Wd - K) : ℕ) : ℤ))
    .mul (a := .var 2) (b := .var 15) (by simp [Atom.WS]) (by simp [Atom.WS]) b17
    (fun ys m _ _ h => by
      have e2 := slot_val h (j := 2) rfl
      have e15 := slot_val h (j := 15) rfl
      simp only [Slot.ok, Atom.ev, e2, e15]
      exact cast_mul _ _)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e2 := slot_val h (j := 2) rfl
      have e15 := slot_val h (j := 15) rfl
      simp only [Atom.ev, e2, e15]
      rw [cast_mul]
      exact fit_of_le (by omega) hW1)
  have b15 := twin_bind_slotW (S := S.take 15) (s := .val ((Wd - K : ℕ) : ℤ))
    .monus (a := .var 0) (b := .var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b16
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [Slot.ok, Atom.ev, e0, e1]
      exact cast_monus _ _)
    (fun Z ys m hl _ h _ hE _ => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [Atom.ev, e0, e1]
      rw [cast_monus]
      exact fit_of_env hE (j := 0) (by omega) (by rw [e0, Int.natAbs_natCast]; omega))
  have b14 := twin_bind_slotW (S := S.take 14) (s := .val ((n * Wd : ℕ) : ℤ))
    .mul (a := .var 2) (b := .var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) b15
    (fun ys m _ _ h => by
      have e2 := slot_val h (j := 2) rfl
      have e0 := slot_val h (j := 0) rfl
      simp only [Slot.ok, Atom.ev, e2, e0]
      exact cast_mul _ _)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e2 := slot_val h (j := 2) rfl
      have e0 := slot_val h (j := 0) rfl
      simp only [Atom.ev, e2, e0]
      rw [cast_mul]
      have := nWd_le Wd K n
      exact fit_of_le (by omega) hW1)
  have b13 := twin_bind_slotW (S := S.take 13) (s := .val ((n * K : ℕ) : ℤ))
    .mul (a := .var 2) (b := .var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b14
    (fun ys m _ _ h => by
      have e2 := slot_val h (j := 2) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [Slot.ok, Atom.ev, e2, e1]
      exact cast_mul _ _)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e2 := slot_val h (j := 2) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [Atom.ev, e2, e1]
      rw [cast_mul]
      exact fit_of_le (by omega) hW1)
  refine TW4L.IsTwin.monoP b13 (fun _ _ _ h => h)
    (fun _ _ _ _ => congrArg (encCz z) (lpermCan_map Wd K n G dflt xsF xsI oF oI ν).symm)
    (fun _ _ _ hp => ?_) (fun _ _ _ _ => le_rfl)
  clear cR b57 cQ m54 cOI m51 cOF m48 cWI m45 cWF m42 b41 b40 cLI m37 b36 b35 cLF m32 cR29 m29
    cR26 m26 cR23 m23 cR20 m20 b19 b18 b17 b16 b15 b14 b13 hav
  obtain ⟨hokF, hokI, hW1, -, -⟩ := hp.1
  have hgF : (encGtL (gsF Wd n xsF)).length ≤ CL * (n + (encLEs xsF).length + 1) * (Wd + 1) ^ 2 :=
    out_len_le (hL Wd n xsF 0)
      (xs := [(Wd : ℤ), (n : ℤ), ((0 : ℕ) : ℤ), ((encLEs xsF).length : ℤ)])
      (m := ⟨[], encLEs xsF⟩) rfl ⟨rfl, heapAt_zero _, hokF, hW1⟩ rfl
  have hgI : (encGtL (gsI Wd n xsI)).length ≤ CL * (n + (encLEs xsI).length + 1) * (Wd + 1) ^ 2 :=
    out_len_le (hL Wd n xsI 0)
      (xs := [(Wd : ℤ), (n : ℤ), ((0 : ℕ) : ℤ), ((encLEs xsI).length : ℤ)])
      (m := ⟨[], encLEs xsI⟩) rfl ⟨rfl, heapAt_zero _, hokI, hW1⟩ rfl
  rw [length_encGtL] at hgF hgI
  have hc := perm_len Wd K n G dflt xsF xsI oF oI
  have hnF : nFv Wd n xsF = n * Wd + (gsF Wd n xsF).length := rfl
  have hnI : nIv Wd n xsI = n * Wd + (gsI Wd n xsI).length := rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ :=
    perm_arith (P := (1 + CL + CW + CO + CQ) ^ 2 * permN Wd K n G xsF xsI z ^ 4) (CW := CW)
      (CO := CO) (CQ := CQ) (G := G) (z := z) hW1 rfl hgF hgI hc
  have a13' := a13 _ hnF
  have a14' := a14 _ hnI
  clear a13 a14 hL hW hO hQ hp hokF hokI hgF hgI
  simp only [length_encGtL, length_tbl, length_encC, List.length_ofFn, length_encL, List.length_map,
    List.length_range']
  omega

/-- **`lpermCan_twin`**, relative to the target component twins. -/
theorem lpermCan_twin : ∃ (T : LProg) (C j : ℕ), ∀ (Wd K n G : ℕ) (dflt : LocW Wd K n G)
    (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ) (ν : LocW Wd K n G → ℕ)
    (z aν aF aI aoF aoI : ℕ),
    IsTwin T 13 (fun ys m => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ),
        (((Enum.equiv dflt : Fin (Enum.card (LocW Wd K n G))) : ℕ) : ℤ), (z : ℤ), (aν : ℤ), (aF : ℤ),
        ((encLEs xsF).length : ℤ), (aI : ℤ), ((encLEs xsI).length : ℤ), (aoF : ℤ), (aoI : ℤ)] ∧
        HeapAt m aν (encL ((Enum.labels (LocW Wd K n G)).map ν)) ∧
        HeapAt m aF (encLEs xsF) ∧ HeapAt m aI (encLEs xsI) ∧
        HeapAt m aoF (encPr (List.ofFn oF)) ∧ HeapAt m aoI (encPr (List.ofFn oI)) ∧
        LLetsOK xsF n ∧ LLetsOK xsI n ∧ 1 ≤ Wd ∧
        (∀ q, (oF q).1 < n + xsF.length ∧ (oF q).2 < Wd) ∧
        (∀ q, (oI q).1 < n + xsI.length ∧ (oI q).2 < Wd))
      (fun _ _ => encCz z (ECirc.map ν (lpermCan Wd K n G dflt xsF xsI oF oI)))
      (fun _ => C * (n * (Wd + K) + Wd + G + (encLEs xsF).length + (encLEs xsI).length + z + 1) ^ j)
      (fun _ => C) := by
  obtain ⟨TL, CL, hL⟩ := TW9.lcircLE_twin_of TW19.lletsProg_twin
  obtain ⟨TW, CW, hW⟩ := TW9.lwordPos_twin
  obtain ⟨TO, CO, hO⟩ := TW9.lprogOut_twin_of TW19.lletsProg_twin TW19.lletsReg_twin
  obtain ⟨TQ, CQ, hQ⟩ := TwinRC.perm_twin
  refine ⟨permP TL TW TO TQ, 100000 * (1 + CL + CW + CO + CQ) ^ 2, 4,
    fun Wd K n G dflt xsF xsI oF oI ν z aν aF aI aoF aoI => ?_⟩
  refine TW4L.IsTwin.monoP
    (perm_core hL hW hO hQ Wd K n G dflt xsF xsI oF oI ν z aν aF aI aoF aoI)
    (fun ys m _ hp => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ _ => (Nat.mul_assoc _ _ _).symm.le)
    (fun _ _ _ _ => ?_)
  · obtain ⟨hys, hν, hF, hI, hoF, hoI, hokF, hokI, hW1, hqF, hqI⟩ := hp
    subst hys
    exact ⟨⟨hokF, hokI, hW1, hqF, hqI⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, hν⟩, ⟨rfl, hF⟩, rfl,
      ⟨rfl, hI⟩, rfl, ⟨rfl, hoF⟩, ⟨rfl, hoI⟩, trivial⟩
  · have : 1 + CL + CW + CO + CQ ≤ (1 + CL + CW + CO + CQ) ^ 2 := Nat.le_self_pow two_ne_zero _
    omega

end TW4

end TwinLX

end LinearQuerySynthesis
