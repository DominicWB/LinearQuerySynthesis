import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1LeafLib
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Point
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.Kit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGrid

set_option autoImplicit false

/-!
# B1a: `seedIn_twin` — the seed's input table `srcTab (P.n + 1) G.inPins zp op`
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput W5at

namespace B1a

/-! ## Pure facts on `encAP`, `encRoute`, and `Route.pins` -/

theorem encAP_length {d W : ℕ} (a : ArrayPins d) (ha : ∀ i j k, (a i j k).length = W) :
    (encAP a).length = d * d * 2 * W := by
  unfold encAP
  have l2 : ∀ i j : Fin d, ((List.finRange 2).flatMap fun k => encL (a i j k)).length = 2 * W := by
    intro i j
    rw [length_flatMap_const (n := W) _ _ (fun k _ => by simp [encL, ha i j k])]
    simp
  have l1 : ∀ i : Fin d, ((List.finRange d).flatMap fun j =>
      (List.finRange 2).flatMap fun k => encL (a i j k)).length = d * (2 * W) := by
    intro i
    rw [length_flatMap_const (n := 2 * W) _ _ (fun j _ => l2 i j)]
    simp
  rw [length_flatMap_const (n := d * (2 * W)) _ _ (fun i _ => l1 i)]
  simp; ring

theorem heapAt_encAP_at {d W aA : ℕ} {a : ArrayPins d} {m : Mem}
    (ha : ∀ i j k, (a i j k).length = W) (h : HeapAt m aA (encAP a))
    (i j : Fin d) (q : Fin 2) :
    HeapAt m (aA + ((i.val * d + j.val) * 2 + q.val) * W) (encL (a i j q)) :=
  heapAt_encAP (W := W) a ha h i j q

theorem heapAt_encRoute_getD {m_len d aR : ℕ} {f : Fin m_len → Fin d} {m : Mem}
    (h : HeapAt m aR (encRoute f)) (i : Fin m_len) :
    m.heap.getD (aR + i.val) 0 = ((f i).val : ℤ) ∧ aR + i.val < m.heap.length := by
  unfold encRoute at h
  have hlen : (encL (List.ofFn fun j : Fin m_len => (f j).val)).length = m_len := by
    simp [encL]
  have hlt : aR + i.val < m.heap.length := by have := h.1; omega
  have hg := h.2 i.val (by omega)
  simp only [encL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.map_some, Option.getD_some] at hg
  exact ⟨by simpa [List.getD_eq_getElem?_getD] using hg, hlt⟩

theorem heapAt_empty {m : Mem} {a : ℕ} (ha : a ≤ m.heap.length) : HeapAt m a (encL []) :=
  ⟨by simpa [encL] using ha, fun _ hj => by simp [encL] at hj⟩

theorem range_mul_flatMap {α : Type} (m n : ℕ) (f : ℕ → List α) :
    (List.range (m * n)).flatMap f =
      (List.range m).flatMap fun i => (List.range n).flatMap fun j => f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]

theorem seedIn_eq (P : Shape) (d : ℕ) (R : Route P d) (ea ez e w zp op : ℕ)
    (a : ArrayPins d) (z : ArrayPins P.s) (reg : List ℕ) :
    encL (srcTab (P.n + 1)
        (R.pins (WiredScreen.resize reg w) (aligned ea e w zp a) (aligned ez e w zp z)) zp op) =
      encL (WiredScreen.resize reg w) ++
      ((List.range P.s).flatMap fun l =>
        if hl : l < P.s then
          encL (WiredGridRound.output ez e w zp (z ⟨l, hl⟩ ⟨l, hl⟩ 0)) ++
          encL (WiredGridRound.output ez e w zp (z ⟨l, hl⟩ ⟨l, hl⟩ 1))
        else []) ++
      ((List.range P.s).flatMap fun l =>
        if hl : l < P.s then
          ((List.range P.s).flatMap fun c =>
            if hc : c < P.s then
              encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (R.dr ⟨c, hc⟩) 0)) ++
              encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (R.dr ⟨c, hc⟩) 1))
            else []) ++
          ((List.range P.k).flatMap fun b =>
            if hb : b < P.k then
              encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (R.cr ⟨b, hb⟩) 0)) ++
              encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (R.cr ⟨b, hb⟩) 1))
            else [])
        else []) ++
      [(zp : ℤ), (op : ℤ)] := by
  rw [encL_srcTab]
  set pins := R.pins (WiredScreen.resize reg w) (aligned ea e w zp a) (aligned ez e w zp z) with hpins
  have hn : P.n + 1 = 1 + (2 * P.s + P.s * P.stride) := by unfold Shape.n; omega
  rw [hn, List.range_add, List.flatMap_append, List.flatMap_map]
  simp only [List.range_one, List.flatMap_singleton]
  have h0 : pins 0 = WiredScreen.resize reg w := by
    simp [hpins, Route.pins, Seed.gather]
  rw [h0]
  simp only [List.append_assoc]
  congr 1
  rw [List.range_add, List.flatMap_append, List.flatMap_map, List.append_assoc]
  congr 1
  · rw [show 2 * P.s = P.s * 2 by ring, range_mul_flatMap]
    refine List.flatMap_congr fun l hl => ?_
    have hls : l < P.s := List.mem_range.1 hl
    rw [dite_eq_left hls, show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e0 : 1 + (l * 2 + 0) = Seed.diag (⟨l, hls⟩ : Fin P.s).val (0 : Fin 2).val := by unfold Seed.diag; dsimp; omega
    have e1 : 1 + (l * 2 + 1) = Seed.diag (⟨l, hls⟩ : Fin P.s).val (1 : Fin 2).val := by unfold Seed.diag; dsimp; omega
    rw [e0, e1, hpins]
    unfold Route.pins
    rw [Seed.phase_at P _ _ _ _ _ ⟨l, hls⟩ 0, Seed.phase_at P _ _ _ _ _ ⟨l, hls⟩ 1]
    rfl
  · congr 1
    rw [range_mul_flatMap]
    refine List.flatMap_congr fun l hl => ?_
    have hls : l < P.s := List.mem_range.1 hl
    rw [dite_eq_left hls]
    have hst : P.stride = P.cols * 2 := by unfold Shape.stride; ring
    rw [hst, range_mul_flatMap]
    have hcols : P.cols = P.s + P.k := rfl
    rw [hcols, List.range_add, List.flatMap_append, List.flatMap_map]
    congr 1
    · refine List.flatMap_congr fun c hc => ?_
      have hcs : c < P.s := List.mem_range.1 hc
      rw [dite_eq_left hcs, show List.range 2 = [0, 1] from rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have em0 : 1 + (2 * P.s + (l * ((P.s + P.k) * 2) + (c * 2 + 0))) =
          P.mat (⟨l, hls⟩ : Fin P.s).val (⟨c, hcs⟩ : Fin P.s).val (0 : Fin 2).val + 1 := by
        unfold Shape.mat Shape.stride Shape.cols; dsimp; ring
      have em1 : 1 + (2 * P.s + (l * ((P.s + P.k) * 2) + (c * 2 + 1))) =
          P.mat (⟨l, hls⟩ : Fin P.s).val (⟨c, hcs⟩ : Fin P.s).val (1 : Fin 2).val + 1 := by
        unfold Shape.mat Shape.stride Shape.cols; dsimp; ring
      rw [em0, em1, hpins]
      unfold Route.pins
      rw [Seed.d_at P _ _ _ _ _ ⟨l, hls⟩ ⟨c, hcs⟩ 0, Seed.d_at P _ _ _ _ _ ⟨l, hls⟩ ⟨c, hcs⟩ 1]
      rfl
    · refine List.flatMap_congr fun b hb => ?_
      have hbk : b < P.k := List.mem_range.1 hb
      rw [dite_eq_left hbk, show List.range 2 = [0, 1] from rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have em0 : 1 + (2 * P.s + (l * ((P.s + P.k) * 2) + ((P.s + b) * 2 + 0))) =
          P.mat (⟨l, hls⟩ : Fin P.s).val (P.s + (⟨b, hbk⟩ : Fin P.k).val) (0 : Fin 2).val + 1 := by
        unfold Shape.mat Shape.stride Shape.cols; dsimp; ring
      have em1 : 1 + (2 * P.s + (l * ((P.s + P.k) * 2) + ((P.s + b) * 2 + 1))) =
          P.mat (⟨l, hls⟩ : Fin P.s).val (P.s + (⟨b, hbk⟩ : Fin P.k).val) (1 : Fin 2).val + 1 := by
        unfold Shape.mat Shape.stride Shape.cols; dsimp; ring
      rw [em0, em1, hpins]
      unfold Route.pins
      rw [Seed.c_at P _ _ _ _ _ ⟨l, hls⟩ ⟨b, hbk⟩ 0, Seed.c_at P _ _ _ _ _ ⟨l, hls⟩ ⟨b, hbk⟩ 1]
      rfl

/-! ## The program -/

/- Params (18):
    `0=s, 1=k, 2=d, 3=ea, 4=ez, 5=e, 6=w, 7=zp, 8=op, 9=wa, 10=wz,`
    `11=aA, 12=aZ, 13=aR, 14=reg.length, 15=aRR, 16=aDR, 17=aCR`. -/

/-- Phase diagonal loop `l < s` (counter `18=l`, depth 19 → 25):
    `19=l*s, 20=l*s+l, 21=(l*s+l)*2, 22=off0, 23=addr0, 24=addr1`. -/
def siZStp : List Stp :=
  [.bd .mul (.var 18) (.var 0), .bd .add (.var 19) (.var 18), .bd .mul (.var 20) (.lit 2),
   .bd .mul (.var 21) (.var 10), .bd .add (.var 12) (.var 22), .bd .add (.var 23) (.var 10)]

def siZBody : LProg :=
  chain siZStp (.seq (gridP.call 6 25 [.var 4, .var 5, .var 6, .var 7, .var 23, .var 10])
    (gridP.call 6 25 [.var 4, .var 5, .var 6, .var 7, .var 24, .var 10]))

/-- Outer row loop `l < s` (counter `18=l`, depth 19 → 21):
    `19=aRR+l`, `20=r_l = heap[aRR+l]`. -/
def siRStp : List Stp :=
  [.bd .add (.var 15) (.var 18), .hg (.var 19)]

/-- Inner entry body (counter `21=c`, depth 22 → 24):
    `22=aCol+c`, `23=col_c = heap[aCol+c]`.
    Then branch on `wa` (`.var 9`):
    - if `wa ≠ 0`: `24=r_l*d, 25=r_l*d+col_c, 26=(r_l*d+col_c)*2, 27=off0, 28=addr0, 29=addr1`, call `gridP` twice;
    - if `wa = 0`: call `gridP` twice at `aA` (`.var 11`) with width `0` (`.var 9`). -/
def siCStp (aCol : Atom) : List Stp :=
  [.bd .add aCol (.var 21), .hg (.var 22)]

def siAStp : List Stp :=
  [.bd .mul (.var 20) (.var 2), .bd .add (.var 24) (.var 23), .bd .mul (.var 25) (.lit 2),
   .bd .mul (.var 26) (.var 9), .bd .add (.var 11) (.var 27), .bd .add (.var 28) (.var 9)]

def siEntryBody (aCol : Atom) : LProg :=
  chain (siCStp aCol) (.ite (.var 9)
    (chain siAStp (.seq (gridP.call 6 30 [.var 3, .var 5, .var 6, .var 7, .var 28, .var 9])
      (gridP.call 6 30 [.var 3, .var 5, .var 6, .var 7, .var 29, .var 9])))
    (.seq (gridP.call 6 24 [.var 3, .var 5, .var 6, .var 7, .var 11, .var 9])
      (gridP.call 6 24 [.var 3, .var 5, .var 6, .var 7, .var 11, .var 9])))

def siRowBody : LProg :=
  chain siRStp (.seq (.loop (.var 0) (siEntryBody (.var 16))) (.loop (.var 1) (siEntryBody (.var 17))))

def seedInP (TR : LProg) : LProg :=
  .seq (TR.call 3 18 [.var 13, .var 14, .var 6])
    (.seq (.loop (.var 0) siZBody) (.seq (.loop (.var 0) siRowBody) (outsP [.var 7, .var 8])))

theorem gridP_ws : gridP.WS 6 := (gridRound_twin_explicit 0 0 0 0 [] 0).ws

theorem siZBody_ws : siZBody.WS 19 :=
  chain_ws 19 siZStp _ (by simp [siZStp, cWS, Stp.WS, Atom.WS])
    ⟨callWS gridP_ws rfl (by simp [siZStp, Atom.WS]), callWS gridP_ws rfl (by simp [siZStp, Atom.WS])⟩

theorem siEntryBody_ws {aCol : Atom} (ha : aCol.WS 22) : (siEntryBody aCol).WS 22 :=
  chain_ws 22 (siCStp aCol) _ (by simp only [siCStp, cWS, Stp.WS, and_true]; exact ⟨⟨ha, by simp [Atom.WS]⟩, by simp [Atom.WS]⟩)
    ⟨by simp [siCStp, Atom.WS],
     chain_ws 24 siAStp _ (by simp [siAStp, cWS, Stp.WS, Atom.WS])
       ⟨callWS gridP_ws rfl (by simp [siAStp, Atom.WS]), callWS gridP_ws rfl (by simp [siAStp, Atom.WS])⟩,
     ⟨callWS gridP_ws rfl (by simp [siCStp, Atom.WS]), callWS gridP_ws rfl (by simp [siCStp, Atom.WS])⟩⟩

theorem siRowBody_ws : siRowBody.WS 19 :=
  chain_ws 19 siRStp _ (by simp [siRStp, cWS, Stp.WS, Atom.WS])
    ⟨⟨by simp [siRStp, Atom.WS], siEntryBody_ws (by simp [Atom.WS])⟩,
     ⟨by simp [siRStp, Atom.WS], siEntryBody_ws (by simp [Atom.WS])⟩⟩

set_option maxHeartbeats 800000 in
theorem seedIn_PT {TR : LProg} {cR : ℕ}
    (hR : ∀ (ws : List ℕ) (V a : ℕ), IsTwin TR 3
      (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => cR * (V + 1)) (fun _ => cR))
    (P : Shape) (d : ℕ) (R : Route P d) (ea ez e w zp op wa wz : ℕ)
    (a : ArrayPins d) (z : ArrayPins P.s) (reg : List ℕ) (aA aZ aR aRR aDR aCR : ℕ)
    (haL : ∀ i j k, (a i j k).length = wa) (hzL : ∀ i j k, (z i j k).length = wz) :
    PT (seedInP TR) 18
      [(P.s : ℤ), (P.k : ℤ), (d : ℤ), (ea : ℤ), (ez : ℤ), (e : ℤ), (w : ℤ),
       (zp : ℤ), (op : ℤ), (wa : ℤ), (wz : ℤ), (aA : ℤ), (aZ : ℤ), (aR : ℤ), (reg.length : ℤ),
       (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)]
      (fun m => HeapAt m aA (encAP a) ∧ HeapAt m aZ (encAP z) ∧ HeapAt m aR (encL reg) ∧
        HeapAt m aRR (encRoute R.rr) ∧ HeapAt m aDR (encRoute R.dr) ∧ HeapAt m aCR (encRoute R.cr))
      (encL (srcTab (P.n + 1)
        (R.pins (WiredScreen.resize reg w) (aligned ea e w zp a) (aligned ez e w zp z)) zp op))
      (cR * (w + 1) + ((2 + P.s * ((6 + (8 + w * 12 + (8 + w * 12))) + 2)) +
        ((2 + P.s * ((3 + ((2 + P.s * ((3 + (1 + (6 + (8 + w * 12 + (8 + w * 12))))) + 2)) +
          (2 + P.k * ((3 + (1 + (6 + (8 + w * 12 + (8 + w * 12))))) + 2)))) + 2)) + 4)))
      (((P.s + P.k + 1) ^ 2 + ea + ez + e + w).size + (cR + 10)) := by
  set M := (P.s + P.k + 1) ^ 2 + ea + ez + e + w with hM
  set BF := M.size + (cR + 10) with hBF
  set X18 : List ℤ := [(P.s : ℤ), (P.k : ℤ), (d : ℤ), (ea : ℤ), (ez : ℤ), (e : ℤ), (w : ℤ),
    (zp : ℤ), (op : ℤ), (wa : ℤ), (wz : ℤ), (aA : ℤ), (aZ : ℤ), (aR : ℤ), (reg.length : ℤ),
    (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)] with hX18
  set P0 : Mem → Prop := fun m => HeapAt m aA (encAP a) ∧ HeapAt m aZ (encAP z) ∧
    HeapAt m aR (encL reg) ∧ HeapAt m aRR (encRoute R.rr) ∧ HeapAt m aDR (encRoute R.dr) ∧
    HeapAt m aCR (encRoute R.cr) with hP0
  have hP0H : HMP P0 :=
    hmp_and (hmp_heapAt _ _) (hmp_and (hmp_heapAt _ _) (hmp_and (hmp_heapAt _ _)
      (hmp_and (hmp_heapAt _ _) (hmp_and (hmp_heapAt _ _) (hmp_heapAt _ _)))))
  have hfit : ∀ (v Z : ℕ), v ≤ 4 * M + 8 → BF ≤ Z → ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro v Z hv hZ
    have hpow : 4 * M + 8 < 2 ^ (M.size + 4) := by
      have hm : M < 2 ^ M.size := Nat.lt_size_self M
      have h16 : 2 ^ (M.size + 4) = 2 ^ M.size * 16 := by rw [pow_add]; norm_num
      omega
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt hv (lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hBF_grid_a : (ea + e + w).size + 3 ≤ BF := by
    have := size_mono (show ea + e + w ≤ M by rw [hM]; omega); omega
  have hBF_grid_z : (ez + e + w).size + 3 ≤ BF := by
    have := size_mono (show ez + e + w ≤ M by rw [hM]; omega); omega
  -- Part 1: resize reg
  have hreg : PT (TR.call 3 18 [.var 13, .var 14, .var 6]) 18 X18 P0
      (encL (WiredScreen.resize reg w)) (cR * (w + 1)) BF :=
    PT.call (hR reg w aR) [.var 13, .var 14, .var 6] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, hX18], hm.2.2.1⟩) _ (fun _ _ => rfl) _ BF le_rfl
      (by simp [TW5.argsLmax, Atom.lmax]; omega)
  -- Part 2: diagonal of z
  have hz_loop : PT (.loop (.var 0) siZBody) 18 X18 P0
      ((List.range P.s).flatMap fun l =>
        if hl : l < P.s then
          encL (WiredGridRound.output ez e w zp (z ⟨l, hl⟩ ⟨l, hl⟩ 0)) ++
          encL (WiredGridRound.output ez e w zp (z ⟨l, hl⟩ ⟨l, hl⟩ 1))
        else [])
      (2 + P.s * ((6 + (8 + w * 12 + (8 + w * 12))) + 2)) BF := by
    refine PT.loop hP0H P.s (.var 0) (by simp [Atom.WS]) rfl (by simp [hX18]) (by simp [hX18, Atom.ev])
      siZBody_ws _ (6 + (8 + w * 12 + (8 + w * 12))) BF fun l hl => ?_
    rw [dite_eq_left hl]
    set off0 := ((l * P.s + l) * 2) * wz with hoff0
    set addr0 := aZ + off0 with haddr0
    set addr1 := addr0 + wz with haddr1
    have haddr1_eq : addr1 = aZ + ((l * P.s + l) * 2 + 1) * wz := by rw [haddr1, haddr0, hoff0]; ring
    set X25 := X18 ++ [(l : ℤ)] ++ [((l * P.s : ℕ) : ℤ), ((l * P.s + l : ℕ) : ℤ),
      (((l * P.s + l) * 2 : ℕ) : ℤ), (off0 : ℤ), (addr0 : ℤ), (addr1 : ℤ)]
    have hg0 : PT (gridP.call 6 25 [.var 4, .var 5, .var 6, .var 7, .var 23, .var 10]) (19 + siZStp.length) X25 P0
        (encL (WiredGridRound.output ez e w zp (z ⟨l, hl⟩ ⟨l, hl⟩ 0))) (8 + w * 12) BF :=
      PT.call (gridRound_twin_explicit ez e w zp (z ⟨l, hl⟩ ⟨l, hl⟩ 0) addr0) _ rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, X25, hX18, hzL],
          by simpa [haddr0, hoff0] using heapAt_encAP_at hzL hm.2.1 ⟨l, hl⟩ ⟨l, hl⟩ 0⟩)
        _ (fun _ _ => rfl) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
    have hg1 : PT (gridP.call 6 25 [.var 4, .var 5, .var 6, .var 7, .var 24, .var 10]) (19 + siZStp.length) X25 P0
        (encL (WiredGridRound.output ez e w zp (z ⟨l, hl⟩ ⟨l, hl⟩ 1))) (8 + w * 12) BF :=
      PT.call (gridRound_twin_explicit ez e w zp (z ⟨l, hl⟩ ⟨l, hl⟩ 1) addr1) _ rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, X25, hX18, hzL],
          by rw [haddr1_eq]; exact heapAt_encAP_at hzL hm.2.1 ⟨l, hl⟩ ⟨l, hl⟩ 1⟩)
        _ (fun _ _ => rfl) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
    have hseq := PT.seq hP0H hg0 hg1
    rw [max_self] at hseq
    refine (PT.chain hseq (by simp [siZStp, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m hm hZ hE hM' => ?_)).mono (fun _ h => h) rfl (by simp [cCost, siZStp, Stp.cost]) le_rfl
    · simp only [cEnv, siZStp, Stp.val, Atom.ev, Op.app, X25, hX18, hoff0, haddr0, haddr1,
        List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
        List.cons.injEq, true_and, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring⟩
    · refine cOK_of_env siZStp _ (by simp [siZStp]) ?_
      have he : cEnv m siZStp (X18 ++ [(l : ℤ)]) = X25 := by
        simp only [cEnv, siZStp, Stp.val, Atom.ev, Op.app, X25, hX18, hoff0, haddr0, haddr1,
          List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
          List.cons.injEq, true_and, and_true]
        refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
          by push_cast; ring, by push_cast; ring⟩
      rw [he, List.drop_left]
      have hss : l * P.s + l < P.s * P.s := by
        have h1 : (l + 1) * P.s ≤ P.s * P.s := Nat.mul_le_mul_right _ hl
        rw [Nat.succ_mul] at h1; omega
      have hlenZ := encAP_length z hzL
      have hmZ : aZ + P.s * P.s * 2 * wz ≤ m.heap.length := by have := hm.2.1.1; omega
      have hm_lt : m.heap.length < 2 ^ Z := hM'.2.2.2
      have haZ_lt : aZ < 2 ^ Z := by
        have := hE (aZ : ℤ) (by simp [hX18]); simpa using this
      have hps_le : P.s * P.s ≤ (P.s + P.k + 1) ^ 2 := by
        rw [sq]; nlinarith
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfit _ Z (by rw [hM]; omega) hZ
      · exact hfit _ Z (by rw [hM]; omega) hZ
      · exact hfit _ Z (by rw [hM]; omega) hZ
      · rw [Int.natAbs_natCast, hoff0]
        have : (l * P.s + l) * 2 * wz ≤ P.s * P.s * 2 * wz :=
          Nat.mul_le_mul_right wz (by omega)
        omega
      · rw [Int.natAbs_natCast, haddr0, hoff0]
        by_cases hwz0 : wz = 0
        · subst hwz0; simpa using haZ_lt
        · have : (l * P.s + l) * 2 * wz < P.s * P.s * 2 * wz :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
      · rw [Int.natAbs_natCast, haddr1_eq]
        by_cases hwz0 : wz = 0
        · subst hwz0; simpa using haZ_lt
        · have : ((l * P.s + l) * 2 + 1) * wz < P.s * P.s * 2 * wz :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
  -- Helper for one inner entry loop (either `dr` with `k_len = P.s`, `aCol = .var 16`, or `cr` with `k_len = P.k`, `aCol = .var 17`)
  have hentry : ∀ (m_len : ℕ) (f : Fin m_len → Fin d) (aColN : ℕ) (aColA cLimA : Atom)
      (haColWS : aColA.WS 22) (hcLimWS : cLimA.WS 21) (hcLim0 : cLimA.lmax = 0)
      (hColEv : ∀ (l rl c : ℕ), aColA.ev (X18 ++ [(l : ℤ)] ++ [((aRR + l : ℕ) : ℤ), (rl : ℤ)] ++ [(c : ℤ)]) = (aColN : ℤ))
      (hLimEv : ∀ (l : ℕ) (rl : ℕ), (cLimA.ev (X18 ++ [(l : ℤ)] ++ [((aRR + l : ℕ) : ℤ), (rl : ℤ)])).toNat = m_len)
      (hColHeap : ∀ m, P0 m → HeapAt m aColN (encRoute f))
      (l : ℕ) (hl : l < P.s),
      PT (.loop cLimA (siEntryBody aColA)) 21
        (X18 ++ [(l : ℤ)] ++ [((aRR + l : ℕ) : ℤ), ((R.rr ⟨l, hl⟩).val : ℤ)]) P0
        ((List.range m_len).flatMap fun c =>
          if hc : c < m_len then
            encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (f ⟨c, hc⟩) 0)) ++
            encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (f ⟨c, hc⟩) 1))
          else [])
        (2 + m_len * ((3 + (1 + (6 + (8 + w * 12 + (8 + w * 12))))) + 2)) BF := by
    intro m_len f aColN aColA cLimA haColWS hcLimWS hcLim0 hColEv hLimEv hColHeap l hl
    set r_l := R.rr ⟨l, hl⟩ with hrl
    set X21 := X18 ++ [(l : ℤ)] ++ [((aRR + l : ℕ) : ℤ), (r_l.val : ℤ)] with hX21
    refine PT.loop hP0H m_len cLimA hcLimWS hcLim0 (by simp [hX18]) (hLimEv l r_l.val)
      (siEntryBody_ws haColWS) _ (3 + (1 + (6 + (8 + w * 12 + (8 + w * 12))))) BF fun c hc => ?_
    rw [dite_eq_left hc]
    set fc := f ⟨c, hc⟩ with hfc
    set X24 := X21 ++ [(c : ℤ)] ++ [((aColN + c : ℕ) : ℤ), (fc.val : ℤ)] with hX24
    -- Branch 1: `wa ≠ 0`
    have hbr_pos : wa ≠ 0 →
        PT (chain siAStp (.seq (gridP.call 6 30 [.var 3, .var 5, .var 6, .var 7, .var 28, .var 9])
            (gridP.call 6 30 [.var 3, .var 5, .var 6, .var 7, .var 29, .var 9]))) 24 X24 P0
          (encL (WiredGridRound.output ea e w zp (a r_l fc 0)) ++
           encL (WiredGridRound.output ea e w zp (a r_l fc 1)))
          (6 + (8 + w * 12 + (8 + w * 12))) BF := by
      intro hwa
      set off0 := ((r_l.val * d + fc.val) * 2) * wa with hoff0
      set addr0 := aA + off0 with haddr0
      set addr1 := addr0 + wa with haddr1
      have haddr1_eq : addr1 = aA + ((r_l.val * d + fc.val) * 2 + 1) * wa := by rw [haddr1, haddr0, hoff0]; ring
      set X30 := X24 ++ [((r_l.val * d : ℕ) : ℤ), ((r_l.val * d + fc.val : ℕ) : ℤ),
        (((r_l.val * d + fc.val) * 2 : ℕ) : ℤ), (off0 : ℤ), (addr0 : ℤ), (addr1 : ℤ)]
      have hg0 : PT (gridP.call 6 30 [.var 3, .var 5, .var 6, .var 7, .var 28, .var 9]) (24 + siAStp.length) X30 P0
          (encL (WiredGridRound.output ea e w zp (a r_l fc 0))) (8 + w * 12) BF :=
        PT.call (gridRound_twin_explicit ea e w zp (a r_l fc 0) addr0) _ rfl (by simp [Atom.WS])
          (fun m hm => ⟨by simp [argVals, Atom.ev, X30, hX24, hX21, hX18, haL],
            by simpa [haddr0, hoff0] using heapAt_encAP_at haL hm.1 r_l fc 0⟩)
          _ (fun _ _ => rfl) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
      have hg1 : PT (gridP.call 6 30 [.var 3, .var 5, .var 6, .var 7, .var 29, .var 9]) (24 + siAStp.length) X30 P0
          (encL (WiredGridRound.output ea e w zp (a r_l fc 1))) (8 + w * 12) BF :=
        PT.call (gridRound_twin_explicit ea e w zp (a r_l fc 1) addr1) _ rfl (by simp [Atom.WS])
          (fun m hm => ⟨by simp [argVals, Atom.ev, X30, hX24, hX21, hX18, haL],
            by rw [haddr1_eq]; exact heapAt_encAP_at haL hm.1 r_l fc 1⟩)
          _ (fun _ _ => rfl) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
      have hseq := PT.seq hP0H hg0 hg1
      rw [max_self] at hseq
      refine (PT.chain hseq (by simp [siAStp, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
        (fun Z m hm hZ _ hM' => ?_)).mono (fun _ h => h) rfl (by simp [cCost, siAStp, Stp.cost]) le_rfl
      · simp only [cEnv, siAStp, Stp.val, Atom.ev, Op.app, X30, hX24, hX21, hX18, hoff0, haddr0, haddr1,
          List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
          List.cons.injEq, true_and, and_true]
        refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
          by push_cast; ring, by push_cast; ring⟩
      · refine cOK_of_env siAStp _ (by simp [siAStp]) ?_
        have he : cEnv m siAStp X24 = X30 := by
          simp only [cEnv, siAStp, Stp.val, Atom.ev, Op.app, X30, hX24, hX21, hX18, hoff0, haddr0, haddr1,
            List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
            List.cons.injEq, true_and, and_true]
          refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
            by push_cast; ring, by push_cast; ring⟩
        rw [he, List.drop_left]
        have hdd : r_l.val * d + fc.val < d * d := by
          have h1 : (r_l.val + 1) * d ≤ d * d := Nat.mul_le_mul_right _ r_l.isLt
          rw [Nat.succ_mul] at h1; have := fc.isLt; omega
        have hlenA := encAP_length a haL
        have hmA : aA + d * d * 2 * wa ≤ m.heap.length := by have := hm.1.1; omega
        have hm_lt : m.heap.length < 2 ^ Z := hM'.2.2.2
        have h2dd : d * d * 2 ≤ d * d * 2 * wa := Nat.le_mul_of_pos_right _ (by omega)
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [Int.natAbs_natCast]; omega
        · rw [Int.natAbs_natCast]; omega
        · rw [Int.natAbs_natCast]; omega
        · rw [Int.natAbs_natCast, hoff0]
          have : (r_l.val * d + fc.val) * 2 * wa < d * d * 2 * wa :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        · rw [Int.natAbs_natCast, haddr0, hoff0]
          have : (r_l.val * d + fc.val) * 2 * wa < d * d * 2 * wa :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        · rw [Int.natAbs_natCast, haddr1_eq]
          have : ((r_l.val * d + fc.val) * 2 + 1) * wa < d * d * 2 * wa :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
    -- Branch 2: `wa = 0`
    have hbr_zero : wa = 0 →
        PT (.seq (gridP.call 6 24 [.var 3, .var 5, .var 6, .var 7, .var 11, .var 9])
            (gridP.call 6 24 [.var 3, .var 5, .var 6, .var 7, .var 11, .var 9])) 24 X24 P0
          (encL (WiredGridRound.output ea e w zp (a r_l fc 0)) ++
           encL (WiredGridRound.output ea e w zp (a r_l fc 1)))
          (8 + w * 12 + (8 + w * 12)) BF := by
      intro hwa
      have h0nil : a r_l fc 0 = [] := List.eq_nil_of_length_eq_zero (by rw [haL, hwa])
      have h1nil : a r_l fc 1 = [] := List.eq_nil_of_length_eq_zero (by rw [haL, hwa])
      have hg0 : PT (gridP.call 6 24 [.var 3, .var 5, .var 6, .var 7, .var 11, .var 9]) 24 X24 P0
          (encL (WiredGridRound.output ea e w zp (a r_l fc 0))) (8 + w * 12) BF :=
        PT.call (gridRound_twin_explicit ea e w zp (a r_l fc 0) aA) _ rfl (by simp [Atom.WS])
          (fun m hm => ⟨by simp [argVals, Atom.ev, hX24, hX21, hX18, haL],
            by rw [h0nil]; exact heapAt_empty (by have := hm.1.1; omega)⟩)
          _ (fun _ _ => rfl) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
      have hg1 : PT (gridP.call 6 24 [.var 3, .var 5, .var 6, .var 7, .var 11, .var 9]) 24 X24 P0
          (encL (WiredGridRound.output ea e w zp (a r_l fc 1))) (8 + w * 12) BF :=
        PT.call (gridRound_twin_explicit ea e w zp (a r_l fc 1) aA) _ rfl (by simp [Atom.WS])
          (fun m hm => ⟨by simp [argVals, Atom.ev, hX24, hX21, hX18, haL],
            by rw [h1nil]; exact heapAt_empty (by have := hm.1.1; omega)⟩)
          _ (fun _ _ => rfl) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
      have hseq := PT.seq hP0H hg0 hg1
      rw [max_self] at hseq
      exact hseq
    have hite : PT (.ite (.var 9)
        (chain siAStp (.seq (gridP.call 6 30 [.var 3, .var 5, .var 6, .var 7, .var 28, .var 9])
          (gridP.call 6 30 [.var 3, .var 5, .var 6, .var 7, .var 29, .var 9])))
        (.seq (gridP.call 6 24 [.var 3, .var 5, .var 6, .var 7, .var 11, .var 9])
          (gridP.call 6 24 [.var 3, .var 5, .var 6, .var 7, .var 11, .var 9])))
        (22 + (siCStp aColA).length) X24 P0
        (encL (WiredGridRound.output ea e w zp (a r_l fc 0)) ++
         encL (WiredGridRound.output ea e w zp (a r_l fc 1)))
        (1 + (6 + (8 + w * 12 + (8 + w * 12)))) BF := by
      by_cases hwa : wa = 0
      · exact TW5.ite (.var 9) (by simp [siCStp, Atom.WS])
          (TW5.vac (out := fun _ _ => []) (W := fun _ => 0) (B := fun _ => BF)
            (chain_ws 24 siAStp _ (by simp [siAStp, cWS, Stp.WS, Atom.WS])
              ⟨callWS gridP_ws rfl (by simp [siAStp, Atom.WS]), callWS gridP_ws rfl (by simp [siAStp, Atom.WS])⟩))
          (hbr_zero hwa)
          (fun _ _ _ h hne => by simp [h.1, Atom.ev, hX24, hX21, hX18, hwa] at hne)
          (fun _ _ _ h _ => ⟨h, rfl, by omega, le_rfl⟩)
      · exact TW5.ite (.var 9) (by simp [siCStp, Atom.WS])
          (hbr_pos hwa)
          (TW5.vac (out := fun _ _ => []) (W := fun _ => 0) (B := fun _ => BF)
            ⟨callWS gridP_ws rfl (by simp [siCStp, Atom.WS]), callWS gridP_ws rfl (by simp [siCStp, Atom.WS])⟩)
          (fun _ _ _ h _ => ⟨h, rfl, le_rfl, le_rfl⟩)
          (fun _ _ _ h heq => by simp [h.1, Atom.ev, hX24, hX21, hX18] at heq; exact absurd heq hwa)
    refine (PT.chain hite (by simp only [siCStp, cWS, Stp.WS, and_true]; exact ⟨⟨haColWS, by simp [Atom.WS]⟩, by simp [Atom.WS]⟩) (fun m hm => ?_)
      (fun Z m hm hZ _ hM' => ?_)).mono (fun _ h => h) rfl (by simp [cCost, siCStp, Stp.cost]) le_rfl
    · obtain ⟨hget, -⟩ := heapAt_encRoute_getD (hColHeap m hm) ⟨c, hc⟩
      have hget' : m.heap.getD (aColN + c) 0 = (fc.val : ℤ) := hget
      have haev : aColA.ev (X21 ++ [(c : ℤ)]) = (aColN : ℤ) := hColEv l r_l.val c
      have hc21 : Atom.ev (X21 ++ [(c : ℤ)]) (.var 21) = (c : ℤ) := by simp [Atom.ev, hX21, hX18]
      have h22 : Atom.ev (X21 ++ [(c : ℤ)] ++ [(aColN : ℤ) + (c : ℤ)]) (.var 22) = (aColN : ℤ) + (c : ℤ) := by
        simp [Atom.ev, hX21, hX18]
      simp only [cEnv, siCStp, Stp.val, Op.app, ← hX21, haev, hc21, h22]
      rw [show ((aColN : ℤ) + (c : ℤ)).toNat = aColN + c by omega, hget']
      simp [hX24, List.append_assoc]
    · obtain ⟨-, hlt⟩ := heapAt_encRoute_getD (hColHeap m hm) ⟨c, hc⟩
      change aColN + c < m.heap.length at hlt
      have haev : aColA.ev (X21 ++ [(c : ℤ)]) = (aColN : ℤ) := hColEv l r_l.val c
      have hc21 : Atom.ev (X21 ++ [(c : ℤ)]) (.var 21) = (c : ℤ) := by simp [Atom.ev, hX21, hX18]
      have h22 : Atom.ev (X21 ++ [(c : ℤ)] ++ [(aColN : ℤ) + (c : ℤ)]) (.var 22) = (aColN : ℤ) + (c : ℤ) := by
        simp [Atom.ev, hX21, hX18]
      simp only [cOK, siCStp, Stp.OK, Stp.val, Op.app, ← hX21, haev, hc21, h22, and_true]
      rw [show ((aColN : ℤ) + (c : ℤ)).toNat = aColN + c by omega]
      have hm_lt := hM'.2.2.2
      refine ⟨?_, hlt⟩
      have : ((aColN : ℤ) + (c : ℤ)) = ((aColN + c : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]; omega
  -- Part 3: outer row loop
  have hrow_loop : PT (.loop (.var 0) siRowBody) 18 X18 P0
      ((List.range P.s).flatMap fun l =>
        if hl : l < P.s then
          ((List.range P.s).flatMap fun c =>
            if hc : c < P.s then
              encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (R.dr ⟨c, hc⟩) 0)) ++
              encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (R.dr ⟨c, hc⟩) 1))
            else []) ++
          ((List.range P.k).flatMap fun b =>
            if hb : b < P.k then
              encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (R.cr ⟨b, hb⟩) 0)) ++
              encL (WiredGridRound.output ea e w zp (a (R.rr ⟨l, hl⟩) (R.cr ⟨b, hb⟩) 1))
            else [])
        else [])
      (2 + P.s * ((3 + ((2 + P.s * ((3 + (1 + (6 + (8 + w * 12 + (8 + w * 12))))) + 2)) +
        (2 + P.k * ((3 + (1 + (6 + (8 + w * 12 + (8 + w * 12))))) + 2)))) + 2)) BF := by
    refine PT.loop hP0H P.s (.var 0) (by simp [Atom.WS]) rfl (by simp [hX18]) (by simp [hX18, Atom.ev])
      siRowBody_ws _ _ BF fun l hl => ?_
    rw [dite_eq_left hl]
    have hD := hentry P.s R.dr aDR (.var 16) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
      (fun _ _ _ => by simp [Atom.ev, hX18]) (fun _ _ => by simp [Atom.ev, hX18])
      (fun m hm => hm.2.2.2.2.1) l hl
    have hC := hentry P.k R.cr aCR (.var 17) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
      (fun _ _ _ => by simp [Atom.ev, hX18]) (fun _ _ => by simp [Atom.ev, hX18])
      (fun m hm => hm.2.2.2.2.2) l hl
    have hseq := PT.seq hP0H hD hC
    rw [max_self] at hseq
    refine (PT.chain hseq (by simp [siRStp, cWS, Stp.WS, Atom.WS]) (fun m hm => ?_)
      (fun Z m hm hZ _ hM' => ?_)).mono (fun _ h => h) rfl (by simp [cCost, siRStp, Stp.cost]) le_rfl
    · obtain ⟨hget, -⟩ := heapAt_encRoute_getD hm.2.2.2.1 ⟨l, hl⟩
      simp only [cEnv, siRStp, Stp.val, Atom.ev, Op.app, hX18,
        List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append]
      rw [show ((aRR : ℤ) + (l : ℤ)).toNat = aRR + l by omega, hget]
      push_cast; rfl
    · obtain ⟨-, hlt⟩ := heapAt_encRoute_getD hm.2.2.2.1 ⟨l, hl⟩
      change aRR + l < m.heap.length at hlt
      simp only [cOK, siRStp, Stp.OK, Stp.val, Atom.ev, Op.app, hX18,
        List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, and_true]
      rw [show ((aRR : ℤ) + (l : ℤ)).toNat = aRR + l by omega]
      have hm_lt := hM'.2.2.2
      refine ⟨?_, hlt⟩
      have : ((aRR : ℤ) + (l : ℤ)) = ((aRR + l : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]; omega
  -- Part 4: [zp, op]
  have hend : PT (outsP [.var 7, .var 8]) 18 X18 P0 [(zp : ℤ), (op : ℤ)] (2 * 2) BF :=
    PT.outs [.var 7, .var 8] (by simp [Atom.WS]) BF (by simp [Atom.lmax]) _ (by simp [Atom.ev, hX18])
  have hall := PT.seq hP0H hreg (PT.seq hP0H hz_loop (PT.seq hP0H hrow_loop hend))
  rw [max_self, max_self, max_self] at hall
  exact hall.mono (fun _ h => h) (by rw [seedIn_eq]; simp [List.append_assoc]) le_rfl le_rfl

theorem twin_of_imp {Q : Prop} {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hws : T.WS k) (h : Q → IsTwin T k pre out W B) :
    IsTwin T k (fun xs m => pre xs m ∧ Q) out W B where
  ws := hws
  run xs m hl hp := (h hp.2).run xs m hl hp.1
  work xs m hl hp := (h hp.2).work xs m hl hp.1
  fits Z xs m hl hp := (h hp.2).fits Z xs m hl hp.1

end B1a

/-- **The seed's input table** `srcTab (P.n + 1) G.inPins G.zp G.op`. -/
theorem seedIn_twin : ∃ (T : LProg) (c : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (R : Route P d)
    (ea ez e w zp op wa wz : ℕ) (a : ArrayPins d) (z : ArrayPins P.s) (reg : List ℕ)
    (aA aZ aR aRR aDR aCR : ℕ),
    IsTwin T 18 (fun xs m => xs = [(P.s : ℤ), (P.k : ℤ), (d : ℤ), (ea : ℤ), (ez : ℤ), (e : ℤ), (w : ℤ),
          (zp : ℤ), (op : ℤ), (wa : ℤ), (wz : ℤ), (aA : ℤ), (aZ : ℤ), (aR : ℤ), (reg.length : ℤ),
          (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)] ∧
        HeapAt m aA (encAP a) ∧ HeapAt m aZ (encAP z) ∧ HeapAt m aR (encL reg) ∧
        HeapAt m aRR (encRoute R.rr) ∧ HeapAt m aDR (encRoute R.dr) ∧ HeapAt m aCR (encRoute R.cr) ∧
        (∀ i j k, (a i j k).length = wa) ∧ (∀ i j k, (z i j k).length = wz))
      (fun _ _ => encL (srcTab (P.n + 1)
        (R.pins (WiredScreen.resize reg w) (aligned ea e w zp a) (aligned ez e w zp z)) zp op))
      (fun _ => c * (P.s + P.k + 1) ^ 2 * (w + 1))
      (fun _ => ((P.s + P.k + 1) ^ 2 + ea + ez + e + w).size + c) := by
  obtain ⟨TR, cR, hR⟩ := Kit.resize_twin
  refine ⟨B1a.seedInP TR, 100 + cR, fun P d R ea ez e w zp op wa wz a z reg aA aZ aR aRR aDR aCR => ?_⟩
  have hws : (B1a.seedInP TR).WS 18 :=
    ⟨callWS (hR [] 0 0).ws rfl (by simp [Atom.WS]),
     ⟨⟨by simp [Atom.WS], B1a.siZBody_ws⟩,
      ⟨⟨by simp [Atom.WS], B1a.siRowBody_ws⟩, by simp [outsP, LProg.WS, Atom.WS]⟩⟩⟩
  refine TW5.weaken (B1a.twin_of_imp (Q := (∀ i j k, (a i j k).length = wa) ∧ (∀ i j k, (z i j k).length = wz))
    (pre := fun xs m => xs = [(P.s : ℤ), (P.k : ℤ), (d : ℤ), (ea : ℤ), (ez : ℤ), (e : ℤ), (w : ℤ),
        (zp : ℤ), (op : ℤ), (wa : ℤ), (wz : ℤ), (aA : ℤ), (aZ : ℤ), (aR : ℤ), (reg.length : ℤ),
        (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)] ∧
      HeapAt m aA (encAP a) ∧ HeapAt m aZ (encAP z) ∧ HeapAt m aR (encL reg) ∧
      HeapAt m aRR (encRoute R.rr) ∧ HeapAt m aDR (encRoute R.dr) ∧ HeapAt m aCR (encRoute R.cr)) hws ?_)
    (fun _ _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
      h.2.2.2.2.2.2.2⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  rintro ⟨haL, hzL⟩
  refine TW5.weaken (B1a.seedIn_PT hR P d R ea ez e w zp op wa wz a z reg aA aZ aR aRR aDR aCR haL hzL)
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
  · have hsq : (P.s + P.k + 1) ^ 2 = (P.s + P.k + 1) * (P.s + P.k + 1) := sq _
    have hS1 : 1 ≤ (P.s + P.k + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hc1 : cR * (w + 1) ≤ cR * ((P.s + P.k + 1) ^ 2 * (w + 1)) := by
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have hrest : ((2 + P.s * ((6 + (8 + w * 12 + (8 + w * 12))) + 2)) +
        ((2 + P.s * ((3 + ((2 + P.s * ((3 + (1 + (6 + (8 + w * 12 + (8 + w * 12))))) + 2)) +
          (2 + P.k * ((3 + (1 + (6 + (8 + w * 12 + (8 + w * 12))))) + 2)))) + 2)) + 4)) ≤
        100 * ((P.s + P.k + 1) ^ 2 * (w + 1)) := by
      have : P.s * P.s + P.s * P.k + P.s + 1 ≤ (P.s + P.k + 1) ^ 2 := by rw [hsq]; nlinarith
      nlinarith
    have e2 : (100 + cR) * (P.s + P.k + 1) ^ 2 * (w + 1) =
        100 * ((P.s + P.k + 1) ^ 2 * (w + 1)) + cR * ((P.s + P.k + 1) ^ 2 * (w + 1)) := by ring
    rw [e2]; omega
  · omega

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
