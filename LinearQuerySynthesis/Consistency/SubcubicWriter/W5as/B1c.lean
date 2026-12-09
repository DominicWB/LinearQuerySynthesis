import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1LeafLib
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Point

set_option autoImplicit false

/-!
# B1c: `encCode_twin` — encoding of `P.code L`
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP SLC SLC.WExp TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput W5at

namespace B1c

/-! ## Pure decomposition of `encWE (sumE ...)` and `P.code L` -/

theorem cmulE_size (q r0 r1 m0 m1 : ℕ) :
    (SelC.Par.cmulE q (.var r0) (.var r1) (.var m0) (.var m1)).size = 3 := by
  unfold SelC.Par.cmulE
  split <;> simp [WExp.size]

theorem cmulE_not_var (q r0 r1 m0 m1 : ℕ) (d : ℕ) :
    TwinLX.opd d (SelC.Par.cmulE q (.var r0) (.var r1) (.var m0) (.var m1)) = -(d : ℤ) := by
  unfold SelC.Par.cmulE
  split <;> rfl

theorem sumE_not_var (es : List WExp) (d : ℕ) :
    TwinLX.opd d (sumE es) = -(d : ℤ) := by
  cases es <;> rfl

theorem size_sumE_const3 : ∀ (es : List WExp), (∀ e ∈ es, e.size = 3) →
    (sumE es).size = 4 * es.length + 1
  | [], _ => by simp [sumE, WExp.size]
  | e :: es, h => by
    have he := h e (by simp)
    have ih := size_sumE_const3 es (fun x hx => h x (by simp [hx]))
    simp only [sumE, WExp.size, List.length_cons, he, ih]
    omega

theorem encWE_sumE_const3 : ∀ (es : List WExp),
    (∀ e ∈ es, e.size = 3) → (∀ e ∈ es, ∀ d, TwinLX.opd d e = -(d : ℤ)) →
    TwinLX.encWE (sumE es) =
      es.flatMap TwinLX.encWE ++ [1, 0, 0, 0] ++
      ((List.range es.length).flatMap fun t => [2, -((4 * t + 2 : ℕ) : ℤ), -1, 0])
  | [], _, _ => by simp [sumE, TwinLX.encWE]
  | e :: es, hsz, hnv => by
    have ih := encWE_sumE_const3 es (fun x hx => hsz x (by simp [hx])) (fun x hx => hnv x (by simp [hx]))
    have hss := size_sumE_const3 es (fun x hx => hsz x (by simp [hx]))
    simp only [sumE, TwinLX.encWE, hnv e (by simp), sumE_not_var, hss, ih,
      List.flatMap_cons, List.length_cons, List.range_succ, List.flatMap_append, List.append_assoc]
    congr 1; congr 1; congr 1; congr 1
    simp only [List.flatMap_nil, List.append_nil, List.cons.injEq, true_and, and_true]
    omega

theorem encWE_cmulE0 (r0 r1 m0 m1 : ℕ) :
    TwinLX.encWE (SelC.Par.cmulE 0 (.var r0) (.var r1) (.var m0) (.var m1)) =
      [4, (r0 : ℤ), (m0 : ℤ), 0, 4, (r1 : ℤ), (m1 : ℤ), 0, 3, -2, -1, 0] := by
  simp [SelC.Par.cmulE, TwinLX.encWE, TwinLX.opd, WExp.size]

theorem encWE_cmulE1 (r0 r1 m0 m1 : ℕ) :
    TwinLX.encWE (SelC.Par.cmulE 1 (.var r0) (.var r1) (.var m0) (.var m1)) =
      [4, (r0 : ℤ), (m1 : ℤ), 0, 4, (r1 : ℤ), (m0 : ℤ), 0, 2, -2, -1, 0] := by
  simp [SelC.Par.cmulE, TwinLX.encWE, TwinLX.opd, WExp.size]

theorem encLE_term0 (P : Shape) (j c : ℕ) :
    TwinLX.encLE (.e (P.term j c 0)) =
      ((List.range P.s).flatMap fun l =>
        [4, (P.row j l 0 : ℤ), (P.mat l c 0 : ℤ), 0,
         4, (P.row j l 1 : ℤ), (P.mat l c 1 : ℤ), 0,
         3, -2, -1, 0]) ++
      [1, 0, 0, 0] ++
      ((List.range P.s).flatMap fun t => [2, -((4 * t + 2 : ℕ) : ℤ), -1, 0]) ++
      [5, -1, (P.shift j : ℤ), 0, 6, -1, 0, 0] := by
  unfold Shape.term
  simp only [TwinLX.encLE, TwinLX.encWE]
  rw [sumE_not_var]
  simp only [TwinLX.opd]
  rw [encWE_sumE_const3]
  · simp only [List.flatMap_map, List.length_map, List.length_range, List.append_assoc]
    congr 1
  · intro x hx
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact cmulE_size ..
  · intro x hx d
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact cmulE_not_var ..

theorem encLE_term1 (P : Shape) (j c : ℕ) :
    TwinLX.encLE (.e (P.term j c 1)) =
      ((List.range P.s).flatMap fun l =>
        [4, (P.row j l 0 : ℤ), (P.mat l c 1 : ℤ), 0,
         4, (P.row j l 1 : ℤ), (P.mat l c 0 : ℤ), 0,
         2, -2, -1, 0]) ++
      [1, 0, 0, 0] ++
      ((List.range P.s).flatMap fun t => [2, -((4 * t + 2 : ℕ) : ℤ), -1, 0]) ++
      [5, -1, (P.shift j : ℤ), 0, 6, -1, 0, 0] := by
  unfold Shape.term
  simp only [TwinLX.encLE, TwinLX.encWE]
  rw [sumE_not_var]
  simp only [TwinLX.opd]
  rw [encWE_sumE_const3]
  · simp only [List.flatMap_map, List.length_map, List.length_range, List.append_assoc]
    congr 1
  · intro x hx
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact cmulE_size ..
  · intro x hx d
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact cmulE_not_var ..

theorem encChunk_eq (P : Shape) (j : ℕ) :
    TwinLX.encLEs ((P.chunk j).map Refined.LX.LE.e) =
      (List.range P.cols).flatMap fun c =>
        TwinLX.encLE (.e (P.term j c 0)) ++ TwinLX.encLE (.e (P.term j c 1)) := by
  unfold Shape.chunk
  rw [encLEs_ofFn]
  have hst : P.stride = P.cols * 2 := by unfold Shape.stride; ring
  rw [hst]
  have hrm : ∀ m, (List.range (m * 2)).flatMap (fun u => if h : u < m * 2 then
      TwinLX.encLE (.e (P.term j (u / 2) (u % 2))) else []) =
      (List.range m).flatMap fun c => TwinLX.encLE (.e (P.term j c 0)) ++ TwinLX.encLE (.e (P.term j c 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, List.range_add, List.flatMap_append, List.range_succ (n := m), List.flatMap_append,
        List.flatMap_singleton]
      congr 1
      · rw [← ih]
        refine List.flatMap_congr fun u hu => ?_
        have hu' : u < m * 2 := List.mem_range.1 hu
        rw [dite_eq_left (by omega), dite_eq_left hu']
      · rw [show List.range 2 = [0, 1] from rfl]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map,
          dite_eq_left (show m * 2 + 0 < m * 2 + 2 by omega),
          dite_eq_left (show m * 2 + 1 < m * 2 + 2 by omega),
          show (m * 2 + 0) / 2 = m by omega, show (m * 2 + 0) % 2 = 0 by omega,
          show (m * 2 + 1) / 2 = m by omega, show (m * 2 + 1) % 2 = 1 by omega]
  exact hrm P.cols

theorem encCode_eq (P : Shape) : ∀ L : ℕ,
    TwinLX.encLEs ((P.code L).map Refined.LX.LE.e) =
      (List.range L).flatMap fun j =>
        (List.range P.cols).flatMap fun c =>
          TwinLX.encLE (.e (P.term j c 0)) ++ TwinLX.encLE (.e (P.term j c 1))
  | 0 => by simp [Shape.code, TwinLX.encLEs]
  | L + 1 => by
    rw [Shape.code, List.map_append, encLEs_append, encCode_eq P L, encChunk_eq,
      List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-! ## The program -/

/-- Params: `0=s, 1=k, 2=E, 3=b, 4=L`.
    `cdSS1` (7 steps → depth 12):
    `5=cols=s+k`, `6=stride=2*cols`, `7=2*s`, `8=s*stride`, `9=n=2s+s*stride`, `10=2E=E+E`,
    `11=shift0=(E+E)-b`. -/
def cdSS1 : List Stp :=
  [.bd .add (.var 0) (.var 1), .bd .mul (.lit 2) (.var 5), .bd .mul (.lit 2) (.var 0),
   .bd .mul (.var 0) (.var 6), .bd .add (.var 7) (.var 8), .bd .add (.var 2) (.var 2),
   .bd .monus (.var 10) (.var 3)]
-- Depth 5 + 7 = 12 (slots 5..11 as documented above).
--

/-- At depth 14 (12=rowBase, 13=sh), inside `c < cols` (counter `14=c`):
    `15 = 2*c`, `16 = 2s + 2c`. -/
def cdCStp : List Stp :=
  [.bd .mul (.lit 2) (.var 14), .bd .add (.var 7) (.var 15)]

/-- Inner `l < s` (counter `17=l`) for `q = 0` or `q = 1`:
    `18=2*l`, `19=r0=rowBase+2l`, `20=r1=r0+1`, `21=l*stride`, `22=m0=(2s+2c)+l*stride`, `23=m1=m0+1`. -/
def cdLStp : List Stp :=
  [.bd .mul (.lit 2) (.var 17), .bd .add (.var 12) (.var 18), .bd .add (.var 19) (.lit 1),
   .bd .mul (.var 17) (.var 6), .bd .add (.var 16) (.var 21), .bd .add (.var 22) (.lit 1)]

def cdOutL0 : List Atom :=
  [.lit 4, .var 19, .var 22, .lit 0,
   .lit 4, .var 20, .var 23, .lit 0,
   .lit 3, .lit (-2), .lit (-1), .lit 0]

def cdOutL1 : List Atom :=
  [.lit 4, .var 19, .var 23, .lit 0,
   .lit 4, .var 20, .var 22, .lit 0,
   .lit 2, .lit (-2), .lit (-1), .lit 0]

/-- Sum-add loop `t < s` (counter `17=t`): `18=4*t`, `19=4*t+2`, `20=0-(4*t+2)`. -/
def cdTStp : List Stp :=
  [.bd .mul (.lit 4) (.var 17), .bd .add (.var 18) (.lit 2), .bd .sub (.lit 0) (.var 19)]

def cdOutT : List Atom := [.lit 2, .var 20, .lit (-1), .lit 0]

def cdOutMid : List Atom := [.lit 1, .lit 0, .lit 0, .lit 0]
def cdOutEnd : List Atom := [.lit 5, .lit (-1), .var 13, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

def cdTermBody (outL : List Atom) : LProg :=
  .seq (.loop (.var 0) (chain cdLStp (outsP outL)))
    (.seq (outsP cdOutMid) (.seq (.loop (.var 0) (chain cdTStp (outsP cdOutT))) (outsP cdOutEnd)))

def cdColBody : LProg :=
  chain cdCStp (.seq (cdTermBody cdOutL0) (cdTermBody cdOutL1))

/- Both `j ≠ 0` and `j = 0` branches bind 4 steps (`13..16`) so `15 = rowBase` and `16 = sh` in both. -/

/-- At depth 17 (`15=rowBase, 16=sh`), inside `c < cols` (counter `17=c`):
    `18=2*c`, `19=2s+2c`. -/
def cdCStp17 : List Stp :=
  [.bd .mul (.lit 2) (.var 17), .bd .add (.var 7) (.var 18)]

/-- At depth 20, inside `l < s` (counter `20=l`):
    `21=2*l`, `22=r0=rowBase+2l`, `23=r1=r0+1`, `24=l*stride`, `25=m0=(2s+2c)+l*stride`, `26=m1=m0+1`. -/
def cdLStp20 : List Stp :=
  [.bd .mul (.lit 2) (.var 20), .bd .add (.var 15) (.var 21), .bd .add (.var 22) (.lit 1),
   .bd .mul (.var 20) (.var 6), .bd .add (.var 19) (.var 24), .bd .add (.var 25) (.lit 1)]

def cdOutL0' : List Atom :=
  [.lit 4, .var 22, .var 25, .lit 0,
   .lit 4, .var 23, .var 26, .lit 0,
   .lit 3, .lit (-2), .lit (-1), .lit 0]

def cdOutL1' : List Atom :=
  [.lit 4, .var 22, .var 26, .lit 0,
   .lit 4, .var 23, .var 25, .lit 0,
   .lit 2, .lit (-2), .lit (-1), .lit 0]

/-- At depth 20, inside `t < s` (counter `20=t`): `21=4*t`, `22=4*t+2`, `23=0-(4*t+2)`. -/
def cdTStp20 : List Stp :=
  [.bd .mul (.lit 4) (.var 20), .bd .add (.var 21) (.lit 2), .bd .sub (.lit 0) (.var 22)]

def cdOutT' : List Atom := [.lit 2, .var 23, .lit (-1), .lit 0]
def cdOutEnd' : List Atom := [.lit 5, .lit (-1), .var 16, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

def cdTermBody' (outL : List Atom) : LProg :=
  .seq (.loop (.var 0) (chain cdLStp20 (outsP outL)))
    (.seq (outsP cdOutMid) (.seq (.loop (.var 0) (chain cdTStp20 (outsP cdOutT'))) (outsP cdOutEnd')))

def cdColBody' : LProg :=
  chain cdCStp17 (.seq (cdTermBody' cdOutL0') (cdTermBody' cdOutL1'))

def cdJPos : List Stp :=
  [.bd .sub (.var 12) (.lit 1), .bd .mul (.var 13) (.var 6), .bd .add (.var 9) (.var 14), .bd .add (.var 2) (.lit 0)]

def cdJZero : List Stp :=
  [.bd .add (.lit 0) (.lit 0), .bd .add (.lit 0) (.lit 0), .bd .add (.lit 0) (.lit 0), .bd .add (.var 11) (.lit 0)]

def cdJBody : LProg :=
  .ite (.var 12) (chain cdJPos (.loop (.var 5) cdColBody')) (chain cdJZero (.loop (.var 5) cdColBody'))

def encCodeP : LProg :=
  chain cdSS1 (.loop (.var 4) cdJBody)

theorem cdTermBody'_ws {outL : List Atom} (h : ∀ a ∈ outL, a.WS 27) : (cdTermBody' outL).WS 20 := by
  have h1 : ∀ l : List Atom, (∀ a ∈ l, a.WS 27) → (outsP l).WS 27 := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons a l ih => intro hl; exact ⟨hl a (by simp), ih (fun x hx => hl x (by simp [hx]))⟩
  exact ⟨⟨by simp [Atom.WS], chain_ws 21 cdLStp20 _ (by simp [cdLStp20, cWS, Stp.WS, Atom.WS])
      (by simpa [cdLStp20] using h1 outL h)⟩,
   ⟨by simp [cdOutMid, outsP, LProg.WS, Atom.WS],
    ⟨⟨by simp [Atom.WS], chain_ws 21 cdTStp20 _ (by simp [cdTStp20, cWS, Stp.WS, Atom.WS])
        (by simp [cdTStp20, cdOutT', outsP, LProg.WS, Atom.WS])⟩,
     by simp [cdOutEnd', outsP, LProg.WS, Atom.WS]⟩⟩⟩

theorem cdColBody'_ws : cdColBody'.WS 18 :=
  chain_ws 18 cdCStp17 _ (by simp [cdCStp17, cWS, Stp.WS, Atom.WS])
    ⟨cdTermBody'_ws (by simp [cdOutL0', Atom.WS]), cdTermBody'_ws (by simp [cdOutL1', Atom.WS])⟩

theorem cdJBody_ws : cdJBody.WS 13 :=
  ⟨by simp [Atom.WS],
   chain_ws 13 cdJPos _ (by simp [cdJPos, cWS, Stp.WS, Atom.WS]) ⟨by simp [cdJPos, Atom.WS], cdColBody'_ws⟩,
   chain_ws 13 cdJZero _ (by simp [cdJZero, cWS, Stp.WS, Atom.WS]) ⟨by simp [cdJZero, Atom.WS], cdColBody'_ws⟩⟩

set_option maxHeartbeats 800000 in
theorem encCode_PT (P : Shape) (L : ℕ) :
    PT encCodeP 5 [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (L : ℤ)] (fun _ => True)
      (TwinLX.encLEs ((P.code L).map Refined.LX.LE.e))
      (7 + (2 + L * ((1 + (4 + (2 + P.cols * ((2 + (((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))) +
        ((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))))) + 2)))) + 2)))
      (((L + 1) * (P.s + P.k + 1) ^ 2 + P.E).size + 20) := by
  set M := (L + 1) * (P.s + P.k + 1) ^ 2 + P.E with hM
  set BF := M.size + 20 with hBF
  have hBF20 : 20 ≤ BF := by omega
  have hfit : ∀ (v Z : ℕ), v ≤ 8 * M + 20 → BF ≤ Z → ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro v Z hv hZ
    have hpow : 8 * M + 20 < 2 ^ (M.size + 5) := by
      have hm : M < 2 ^ M.size := Nat.lt_size_self M
      have h32 : 2 ^ (M.size + 5) = 2 ^ M.size * 32 := by rw [pow_add]; norm_num
      omega
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt hv (lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hfitNeg : ∀ (v Z : ℕ), v ≤ 8 * M + 20 → BF ≤ Z → (-((v : ℕ) : ℤ)).natAbs < 2 ^ Z := by
    intro v Z hv hZ
    rw [Int.natAbs_neg]; exact hfit v Z hv hZ
  have hsh0 : P.shift 0 = P.E + P.E - P.b := rfl
  have hshS : ∀ j, j ≠ 0 → P.shift j = P.E := by
    intro j hj; unfold Shape.shift Shape.sc; rw [ite_eq_right hj]; omega
  set X12 : List ℤ := [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (L : ℤ),
    (P.cols : ℤ), (P.stride : ℤ), ((2 * P.s : ℕ) : ℤ), ((P.s * P.stride : ℕ) : ℤ),
    (P.n : ℤ), ((P.E + P.E : ℕ) : ℤ), ((P.E + P.E - P.b : ℕ) : ℤ)] with hX12
  have hn_le : P.n + L * P.stride + 2 * P.s ≤ 4 * M := by
    rw [hM]; unfold Shape.n Shape.stride Shape.cols
    have h1 : 2 * (P.s + P.k) ≤ 2 * (P.s + P.k + 1) ^ 2 := by nlinarith
    have h2 : L * (2 * (P.s + P.k)) ≤ L * (2 * (P.s + P.k + 1) ^ 2) := Nat.mul_le_mul_left L h1
    nlinarith
  have hcols_loop : ∀ (j : ℕ) (hj : j < L) (a13 a14 : ℤ),
      PT (.loop (.var 5) cdColBody') 17
        (X12 ++ [(j : ℤ), a13, a14, ((if j = 0 then 0 else P.t (j - 1) : ℕ) : ℤ), (P.shift j : ℤ)])
        (fun _ => True)
        ((List.range P.cols).flatMap fun c =>
          TwinLX.encLE (.e (P.term j c 0)) ++ TwinLX.encLE (.e (P.term j c 1)))
        (2 + P.cols * ((2 + (((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))) +
          ((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))))) + 2)) BF := by
    intro j hj a13 a14
    set rB := if j = 0 then 0 else P.t (j - 1) with hrB
    set X17 := X12 ++ [(j : ℤ), a13, a14, (rB : ℤ), (P.shift j : ℤ)] with hX17
    have hrB_le : rB + 2 * P.s ≤ 4 * M := by
      rw [hrB]; split
      · omega
      · unfold Shape.t
        have : (j - 1) * P.stride ≤ L * P.stride := Nat.mul_le_mul_right _ (by omega)
        omega
    refine PT.loop hmp_true P.cols (.var 5) (by simp [Atom.WS]) rfl (by simp [hX17, hX12])
      (by simp [hX17, hX12, Atom.ev]) cdColBody'_ws _ _ BF fun c hc => ?_
    set X20 := X17 ++ [(c : ℤ)] ++ [((2 * c : ℕ) : ℤ), ((2 * P.s + 2 * c : ℕ) : ℤ)] with hX20
    have hTloop : PT (.loop (.var 0) (chain cdTStp20 (outsP cdOutT'))) 20 X20 (fun _ => True)
        ((List.range P.s).flatMap fun t => [2, -((4 * t + 2 : ℕ) : ℤ), -1, 0])
        (2 + P.s * (11 + 2)) BF := by
      refine PT.loop hmp_true P.s (.var 0) (by simp [Atom.WS]) rfl (by simp [hX20, hX17, hX12])
        (by simp [hX20, hX17, hX12, Atom.ev])
        (chain_ws 21 cdTStp20 _ (by simp [cdTStp20, cWS, Stp.WS, Atom.WS])
          (by simp [cdTStp20, cdOutT', outsP, LProg.WS, Atom.WS])) _ 11 BF fun t ht => ?_
      set XT := X20 ++ [(t : ℤ)] ++ [((4 * t : ℕ) : ℤ), ((4 * t + 2 : ℕ) : ℤ), -((4 * t + 2 : ℕ) : ℤ)]
      have ho : PT (outsP cdOutT') (21 + cdTStp20.length) XT (fun _ => True)
          [2, -((4 * t + 2 : ℕ) : ℤ), -1, 0] (2 * 4) BF :=
        PT.outs _ (by simp [cdOutT', cdTStp20, Atom.WS]) BF (by simp [cdOutT', Atom.lmax]; omega) _
          (by simp [cdOutT', Atom.ev, XT, hX20, hX17, hX12])
      refine (PT.chain ho (by simp [cdTStp20, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
        (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, cdTStp20, Stp.cost]) le_rfl
      · simp [cEnv, cdTStp20, Stp.val, Atom.ev, Op.app, XT, hX20, hX17, hX12]
      · refine cOK_of_env cdTStp20 _ (by simp [cdTStp20]) ?_
        have he : cEnv m cdTStp20 (X20 ++ [(t : ℤ)]) = XT := by
          simp [cEnv, cdTStp20, Stp.val, Atom.ev, Op.app, XT, hX20, hX17, hX12]
        rw [he, List.drop_left]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hfit _ Z (by rw [hM]; nlinarith) hZ
        · exact hfit _ Z (by rw [hM]; nlinarith) hZ
        · exact hfitNeg _ Z (by rw [hM]; nlinarith) hZ
    have hmid : PT (outsP cdOutMid) 20 X20 (fun _ => True) [1, 0, 0, 0] (2 * 4) BF :=
      PT.outs _ (by simp [cdOutMid, Atom.WS]) BF (by simp [cdOutMid, Atom.lmax]; omega) _
        (by simp [cdOutMid, Atom.ev])
    have hend : PT (outsP cdOutEnd') 20 X20 (fun _ => True) [5, -1, (P.shift j : ℤ), 0, 6, -1, 0, 0] (2 * 8) BF :=
      PT.outs _ (by simp [cdOutEnd', Atom.WS]) BF (by simp [cdOutEnd', Atom.lmax]; omega) _
        (by simp [cdOutEnd', Atom.ev, hX20, hX17, hX12])
    have hLstep : ∀ (outL : List Atom) (houtL_ws : ∀ a ∈ outL, a.WS 27) (houtL_len : outL.length = 12)
        (houtL_lm : ∀ a ∈ outL, a.lmax ≤ BF)
        (f : ℕ → List ℤ)
        (hf : ∀ l < P.s, outL.map (Atom.ev (X20 ++ [(l : ℤ)] ++
          [((2 * l : ℕ) : ℤ), ((P.row j l 0 : ℕ) : ℤ), ((P.row j l 1 : ℕ) : ℤ),
           ((l * P.stride : ℕ) : ℤ), ((P.mat l c 0 : ℕ) : ℤ), ((P.mat l c 1 : ℕ) : ℤ)])) = f l),
        PT (.loop (.var 0) (chain cdLStp20 (outsP outL))) 20 X20 (fun _ => True)
          ((List.range P.s).flatMap f) (2 + P.s * (30 + 2)) BF := by
      intro outL hws hlen hlm f hf
      have hws_out : (outsP outL).WS (21 + cdLStp20.length) := by
        have h1 : ∀ l : List Atom, (∀ a ∈ l, a.WS 27) → (outsP l).WS 27 := by
          intro l; induction l with
          | nil => intro _; trivial
          | cons a l ih => intro hl; exact ⟨hl a (by simp), ih (fun x hx => hl x (by simp [hx]))⟩
        simpa [cdLStp20] using h1 outL hws
      refine PT.loop hmp_true P.s (.var 0) (by simp [Atom.WS]) rfl (by simp [hX20, hX17, hX12])
        (by simp [hX20, hX17, hX12, Atom.ev])
        (chain_ws 21 cdLStp20 _ (by simp [cdLStp20, cWS, Stp.WS, Atom.WS]) hws_out) _ 30 BF fun l hl => ?_
      have hr0 : rB + 2 * l = P.row j l 0 := by rw [hrB]; unfold Shape.row; omega
      have hr1 : rB + 2 * l + 1 = P.row j l 1 := by rw [hrB]; unfold Shape.row; omega
      have hm0 : 2 * P.s + 2 * c + l * P.stride = P.mat l c 0 := by unfold Shape.mat; omega
      have hm1 : 2 * P.s + 2 * c + l * P.stride + 1 = P.mat l c 1 := by unfold Shape.mat; omega
      set XL := X20 ++ [(l : ℤ)] ++ [((2 * l : ℕ) : ℤ), ((P.row j l 0 : ℕ) : ℤ), ((P.row j l 1 : ℕ) : ℤ),
        ((l * P.stride : ℕ) : ℤ), ((P.mat l c 0 : ℕ) : ℤ), ((P.mat l c 1 : ℕ) : ℤ)]
      have ho : PT (outsP outL) (21 + cdLStp20.length) XL (fun _ => True) (f l) (2 * 12) BF :=
        (PT.outs outL (by simpa [cdLStp20] using hws) BF hlm (f l) (hf l hl)).mono (fun _ h => h) rfl
          (by rw [hlen]) le_rfl
      refine (PT.chain ho (by simp [cdLStp20, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
        (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, cdLStp20, Stp.cost]) le_rfl
      · simp only [cEnv, cdLStp20, Stp.val, Atom.ev, Op.app, XL, hX20, hX17, hX12,
          List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
          List.cons.injEq, true_and, and_true]
        refine ⟨by push_cast; ring, by omega, by omega, by push_cast; ring, by omega, by omega⟩
      · refine cOK_of_env cdLStp20 _ (by simp [cdLStp20]) ?_
        have he : cEnv m cdLStp20 (X20 ++ [(l : ℤ)]) = XL := by
          simp only [cEnv, cdLStp20, Stp.val, Atom.ev, Op.app, XL, hX20, hX17, hX12,
            List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
            List.cons.injEq, true_and, and_true]
          refine ⟨by push_cast; ring, by omega, by omega, by push_cast; ring, by omega, by omega⟩
        rw [he, List.drop_left]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hfit _ Z (by rw [hM]; nlinarith) hZ
        · exact hfit _ Z (by omega) hZ
        · exact hfit _ Z (by omega) hZ
        · exact hfit _ Z (by rw [hM]; unfold Shape.stride Shape.cols; nlinarith) hZ
        · exact hfit _ Z (by have := P.mat_lt hl hc (by decide : 0 < 2); omega) hZ
        · exact hfit _ Z (by have := P.mat_lt hl hc (by decide : 1 < 2); omega) hZ
    have hL0 := hLstep cdOutL0' (by simp [cdOutL0', Atom.WS]) rfl (by simp [cdOutL0', Atom.lmax]; omega)
      (fun l => [4, (P.row j l 0 : ℤ), (P.mat l c 0 : ℤ), 0, 4, (P.row j l 1 : ℤ), (P.mat l c 1 : ℤ), 0, 3, -2, -1, 0])
      (fun l _ => by simp [cdOutL0', Atom.ev, hX20, hX17, hX12])
    have hL1 := hLstep cdOutL1' (by simp [cdOutL1', Atom.WS]) rfl (by simp [cdOutL1', Atom.lmax]; omega)
      (fun l => [4, (P.row j l 0 : ℤ), (P.mat l c 1 : ℤ), 0, 4, (P.row j l 1 : ℤ), (P.mat l c 0 : ℤ), 0, 2, -2, -1, 0])
      (fun l _ => by simp [cdOutL1', Atom.ev, hX20, hX17, hX12])
    have ht0 : PT (cdTermBody' cdOutL0') 20 X20 (fun _ => True) (TwinLX.encLE (.e (P.term j c 0)))
        ((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))) BF := by
      have h := PT.seq hmp_true hL0 (PT.seq hmp_true hmid (PT.seq hmp_true hTloop hend))
      rw [max_self, max_self, max_self] at h
      exact h.mono (fun _ h => h) (by rw [encLE_term0]; simp [List.append_assoc]) le_rfl le_rfl
    have ht1 : PT (cdTermBody' cdOutL1') 20 X20 (fun _ => True) (TwinLX.encLE (.e (P.term j c 1)))
        ((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))) BF := by
      have h := PT.seq hmp_true hL1 (PT.seq hmp_true hmid (PT.seq hmp_true hTloop hend))
      rw [max_self, max_self, max_self] at h
      exact h.mono (fun _ h => h) (by rw [encLE_term1]; simp [List.append_assoc]) le_rfl le_rfl
    have hboth := PT.seq hmp_true ht0 ht1
    rw [max_self] at hboth
    refine (PT.chain hboth (by simp [cdCStp17, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, cdCStp17, Stp.cost]) le_rfl
    · simp [cEnv, cdCStp17, Stp.val, Atom.ev, Op.app, hX20, hX17, hX12]
    · refine cOK_of_env cdCStp17 _ (by simp [cdCStp17]) ?_
      have he : cEnv m cdCStp17 (X17 ++ [(c : ℤ)]) = X20 := by
        simp [cEnv, cdCStp17, Stp.val, Atom.ev, Op.app, hX20, hX17, hX12]
      rw [he, List.drop_left]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hfit _ Z (by rw [hM]; unfold Shape.cols at hc; nlinarith) hZ
      · exact hfit _ Z (by rw [hM]; unfold Shape.cols at hc; nlinarith) hZ
  -- Outer loop `j < L`
  have hj_loop : PT (.loop (.var 4) cdJBody) 12 X12 (fun _ => True)
      ((List.range L).flatMap fun j => (List.range P.cols).flatMap fun c =>
        TwinLX.encLE (.e (P.term j c 0)) ++ TwinLX.encLE (.e (P.term j c 1)))
      (2 + L * ((1 + (4 + (2 + P.cols * ((2 + (((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))) +
        ((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))))) + 2)))) + 2)) BF := by
    refine PT.loop hmp_true L (.var 4) (by simp [Atom.WS]) rfl (by simp [hX12]) (by simp [hX12, Atom.ev])
      cdJBody_ws _ _ BF fun j hj => ?_
    by_cases hj0 : j = 0
    · subst hj0
      have hbr0 : PT (chain cdJZero (.loop (.var 5) cdColBody')) 13 (X12 ++ [(0 : ℤ)]) (fun _ => True)
          ((List.range P.cols).flatMap fun c =>
            TwinLX.encLE (.e (P.term 0 c 0)) ++ TwinLX.encLE (.e (P.term 0 c 1)))
          (4 + (2 + P.cols * ((2 + (((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))) +
            ((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))))) + 2))) BF := by
        have hcl := hcols_loop 0 hj 0 0
        simp only [ite_true, hsh0, Nat.cast_zero] at hcl
        refine (PT.chain hcl (by simp [cdJZero, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
          (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, cdJZero, Stp.cost]) le_rfl
        · simp [cEnv, cdJZero, Stp.val, Atom.ev, Op.app, hX12]
        · refine cOK_of_env cdJZero _ (by simp [cdJZero]) ?_
          have he : cEnv m cdJZero (X12 ++ [(0 : ℤ)]) =
              X12 ++ [(0 : ℤ), 0, 0, 0, ((P.E + P.E - P.b : ℕ) : ℤ)] := by
            simp [cEnv, cdJZero, Stp.val, Atom.ev, Op.app, hX12]
          rw [he, show X12 ++ [(0 : ℤ), 0, 0, 0, ((P.E + P.E - P.b : ℕ) : ℤ)] =
            (X12 ++ [(0 : ℤ)]) ++ [0, 0, 0, ((P.E + P.E - P.b : ℕ) : ℤ)] by simp, List.drop_left]
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hfit 0 Z (by omega) hZ
          · exact hfit 0 Z (by omega) hZ
          · exact hfit 0 Z (by omega) hZ
          · exact hfit _ Z (by rw [hM]; omega) hZ
      exact TW5.ite (.var 12) (by simp [Atom.WS])
        (TW5.vac (out := fun _ _ => []) (W := fun _ => 0) (B := fun _ => BF)
          (chain_ws 13 cdJPos _ (by simp [cdJPos, cWS, Stp.WS, Atom.WS])
            ⟨by simp [cdJPos, Atom.WS], cdColBody'_ws⟩))
        hbr0
        (fun _ _ _ h hc => by simp [h.1, Atom.ev, hX12] at hc)
        (fun _ _ _ h _ => ⟨h, rfl, le_rfl, le_rfl⟩)
    · have hbrP : PT (chain cdJPos (.loop (.var 5) cdColBody')) 13 (X12 ++ [(j : ℤ)]) (fun _ => True)
          ((List.range P.cols).flatMap fun c =>
            TwinLX.encLE (.e (P.term j c 0)) ++ TwinLX.encLE (.e (P.term j c 1)))
          (4 + (2 + P.cols * ((2 + (((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))) +
            ((2 + P.s * (30 + 2)) + (8 + ((2 + P.s * (11 + 2)) + 16))))) + 2))) BF := by
        have hcl := hcols_loop j hj ((j - 1 : ℕ) : ℤ) (((j - 1) * P.stride : ℕ) : ℤ)
        simp only [ite_eq_right hj0, hshS j hj0] at hcl
        refine (PT.chain hcl (by simp [cdJPos, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
          (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, cdJPos, Stp.cost]) le_rfl
        · simp only [cEnv, cdJPos, Stp.val, Atom.ev, Op.app, hX12, Shape.t,
            List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
            List.cons.injEq, true_and, and_true]
          have hj1 : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by omega
          refine ⟨hj1, by rw [hj1]; push_cast; ring, by rw [hj1]; push_cast; ring, by ring⟩
        · refine cOK_of_env cdJPos _ (by simp [cdJPos]) ?_
          have he : cEnv m cdJPos (X12 ++ [(j : ℤ)]) =
              (X12 ++ [(j : ℤ)]) ++ [((j - 1 : ℕ) : ℤ), (((j - 1) * P.stride : ℕ) : ℤ),
                ((P.t (j - 1) : ℕ) : ℤ), (P.E : ℤ)] := by
            simp only [cEnv, cdJPos, Stp.val, Atom.ev, Op.app, hX12, Shape.t,
              List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
              List.cons.injEq, true_and, and_true]
            have hj1 : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by omega
            refine ⟨hj1, by rw [hj1]; push_cast; ring, by rw [hj1]; push_cast; ring, by ring⟩
          rw [he, List.drop_left]
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · have h1 : 1 ≤ (P.s + P.k + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
            have h2 : L + 1 ≤ (L + 1) * (P.s + P.k + 1) ^ 2 := Nat.le_mul_of_pos_right _ h1
            exact hfit _ Z (by rw [hM]; omega) hZ
          · have : (j - 1) * P.stride ≤ L * P.stride := Nat.mul_le_mul_right _ (by omega)
            exact hfit _ Z (by omega) hZ
          · unfold Shape.t
            have : (j - 1) * P.stride ≤ L * P.stride := Nat.mul_le_mul_right _ (by omega)
            exact hfit _ Z (by omega) hZ
          · exact hfit _ Z (by rw [hM]; omega) hZ
      exact TW5.ite (.var 12) (by simp [Atom.WS])
        hbrP
        (TW5.vac (out := fun _ _ => []) (W := fun _ => 0) (B := fun _ => BF)
          (chain_ws 13 cdJZero _ (by simp [cdJZero, cWS, Stp.WS, Atom.WS])
            ⟨by simp [cdJZero, Atom.WS], cdColBody'_ws⟩))
        (fun _ _ _ h _ => ⟨h, rfl, le_rfl, le_rfl⟩)
        (fun _ _ _ h hc => by simp [h.1, Atom.ev, hX12] at hc; exact absurd hc hj0)
  -- Prefix `cdSS1`
  refine (PT.chain hj_loop (by simp [cdSS1, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
    (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) (encCode_eq P L).symm (by simp [cCost, cdSS1, Stp.cost]) le_rfl
  · simp [cEnv, cdSS1, Stp.val, Atom.ev, Op.app, hX12, Shape.cols, Shape.stride, Shape.n, monus_cast']
  · refine cOK_of_env cdSS1 _ (by simp [cdSS1]) ?_
    have he : cEnv m cdSS1 [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (L : ℤ)] = X12 := by
      simp [cEnv, cdSS1, Stp.val, Atom.ev, Op.app, hX12, Shape.cols, Shape.stride, Shape.n, monus_cast']
    rw [he]
    have hd : X12.drop 5 = [(P.cols : ℤ), (P.stride : ℤ), ((2 * P.s : ℕ) : ℤ), ((P.s * P.stride : ℕ) : ℤ),
        (P.n : ℤ), ((P.E + P.E : ℕ) : ℤ), ((P.E + P.E - P.b : ℕ) : ℤ)] := rfl
    rw [show ([(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (L : ℤ)] : List ℤ).length = 5 from rfl, hd]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfit _ Z (by rw [hM]; unfold Shape.cols; nlinarith) hZ
    · exact hfit _ Z (by rw [hM]; unfold Shape.stride Shape.cols; nlinarith) hZ
    · exact hfit _ Z (by rw [hM]; nlinarith) hZ
    · exact hfit _ Z (by unfold Shape.n at hn_le; omega) hZ
    · exact hfit _ Z (by omega) hZ
    · exact hfit _ Z (by rw [hM]; omega) hZ
    · exact hfit _ Z (by rw [hM]; omega) hZ

end B1c

/-- **The row-cache program** `P.code L`, encoded for the word compiler. -/
theorem encCode_twin : ∃ (T : LProg) (c : ℕ), ∀ (P : RecordColumn.Shape) (L : ℕ),
    IsTwin T 5 (fun xs _ => xs = [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (L : ℤ)])
      (fun _ _ => TwinLX.encLEs ((P.code L).map Refined.LX.LE.e))
      (fun _ => c * (L + 1) * (P.s + P.k + 1) ^ 2)
      (fun _ => ((L + 1) * (P.s + P.k + 1) ^ 2 + P.E).size + c) := by
  refine ⟨B1c.encCodeP, 200, fun P L => ?_⟩
  refine TW5.weaken (B1c.encCode_PT P L) (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
  · unfold Shape.cols
    set B := (P.s + P.k) * (2 + (2 + P.s * (30 + 2) + (8 + (2 + P.s * (11 + 2) + 16)) +
        (2 + P.s * (30 + 2) + (8 + (2 + P.s * (11 + 2) + 16)))) + 2) with hB
    have hinner : 1 + (4 + (2 + B)) + 2 ≤ 150 * (P.s + P.k + 1) ^ 2 := by rw [hB]; nlinarith
    have hmul : L * (1 + (4 + (2 + B)) + 2) ≤ L * (150 * (P.s + P.k + 1) ^ 2) :=
      Nat.mul_le_mul_left L hinner
    have h1 : 1 ≤ (P.s + P.k + 1) ^ 2 := by nlinarith
    have e1 : 200 * (L + 1) * (P.s + P.k + 1) ^ 2 = 200 * (L * (P.s + P.k + 1) ^ 2) + 200 * (P.s + P.k + 1) ^ 2 := by ring
    have e2 : L * (150 * (P.s + P.k + 1) ^ 2) = 150 * (L * (P.s + P.k + 1) ^ 2) := by ring
    omega
  · omega

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
