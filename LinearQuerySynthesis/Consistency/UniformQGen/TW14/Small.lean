import LinearQuerySynthesis.Consistency.UniformQGen.TW14.Num
import LinearQuerySynthesis.Consistency.UniformQGen.TW14.Util

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`twin_bind_slotE`, `runP`, `flatMap_run`, `run_twin`, `p2Step`, `p2P`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW14

/-- **A binding** whose value fills the slot `s`, its fit read from the environment bound. -/
theorem twin_bind_slotE {k : ℕ} {Q : Prop} {S : List Slot} {out : List ℤ → Mem → List ℤ} {W Bc : ℕ}
    {body : LProg} {s : Slot} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k)
    (h : IsTwin body (k + 1) (fun ys m => Q ∧ SlotsOK (S ++ [s]) ys m) out (fun _ => W) (fun _ => Bc))
    (hok : ∀ ys m, ys.length = k → Q → SlotsOK S ys m → s.ok (o.app (a.ev ys) (b.ev ys)) m)
    (hfit : ∀ Z ys m, ys.length = k → Q → SlotsOK S ys m → Bc ≤ Z → EnvB Z ys → MemB Z m →
      (o.app (a.ev ys) (b.ev ys)).natAbs < 2 ^ Z) :
    IsTwin (.bind o a b body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ [o.app (a.ev ys) (b.ev ys)]) m) (fun _ => 1 + W) (fun _ => Bc) :=
  h.bind o ha hb (fun ys m hl hp => ⟨hp.1, slotsOK_snoc hp.2 (hok ys m hl hp.1 hp.2)⟩) _ _
    (fun _ _ _ _ => le_rfl) (fun Z ys m hl hp hZ hE hM _ _ => ⟨hfit Z ys m hl hp.1 hp.2 hZ hE hM, hZ⟩)

end TW14

end LP

end IBC

namespace Refined

namespace RS

namespace GenA2

namespace TW14

open IBC IBC.LP IBC.LP.TW14 Elem Elem.GenQ PrepGW CoefG TwinLX

/-! ### Runs -/

/-- **A run**: over `[s, l]`, the numbers `s, s + 1, …, s + l - 1`. -/
def runP : LProg := .loop (.var 1) (.bind .add (.var 0) (.var 2) (.out (.var 3)))

theorem flatMap_run (s : ℕ) : ∀ l : ℕ,
    (List.range l).flatMap (fun i : ℕ => [(s : ℤ) + (i : ℤ)]) = encL (List.range' s l)
  | 0 => rfl
  | l + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_run s l, List.range'_concat]
    simp [encL]

theorem run_twin (s l Bc : ℕ) (hs : s + l ≤ 2 ^ Bc) :
    IsTwin runP 2 (fun xs _ => xs = [(s : ℤ), (l : ℤ)]) (fun _ _ => encL (List.range' s l))
      (fun _ => 5 * l + 2) (fun _ => Bc) := by
  have hbody : IsTwin (.bind .add (.var 0) (.var 2) (.out (.var 3))) 3
      (fun ys _ => ∃ i : ℕ, ys = [(s : ℤ), (l : ℤ), (i : ℤ)] ∧ i < l)
      (fun ys _ => [ys.getD 0 0 + ys.getD 2 0]) (fun _ => 3) (fun _ => Bc) := by
    refine ⟨⟨show 0 < 3 by omega, show 2 < 3 by omega, show 3 < 4 by omega⟩, ?_, ?_, ?_⟩
    · rintro ys m - ⟨i, rfl, hi⟩
      rfl
    · rintro ys m - ⟨i, rfl, hi⟩
      simp [LProg.work]
    · rintro Z ys m - ⟨i, rfl, hi⟩ hB hE hM h1 h2
      have hpow : 2 ^ Bc ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hB
      have F : (LProg.bind .add (.var 0) (.var 2) (.out (.var 3))).Fits Z
          [(s : ℤ), (l : ℤ), (i : ℤ)] m := by
        simp only [LProg.Fits, Atom.ev, Op.app, List.getD_cons_zero, List.getD_cons_succ]
        refine ⟨?_, by omega⟩
        rw [show (s : ℤ) + (i : ℤ) = ((s + i : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        omega
      exact ⟨F, memB_run _ _ m ⟨trivial, trivial, trivial⟩ hE hM F⟩
  have hL := IsTwin.loop (pre := fun xs _ => xs = [(s : ℤ), (l : ℤ)]) hbody (.var 1)
    (show 1 < 2 by omega) (fun _ => l) (fun _ => 3) (fun xs m _ hp => by rw [hp]; simp [Atom.ev])
    (fun xs m i _ hp hi => ⟨i, by rw [hp]; rfl, hi⟩) (fun xs m i _ hp _ => hp)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => Bc) (fun _ _ _ _ _ _ => le_refl _)
  refine hL.mono (fun _ _ _ h => h) (fun xs m _ hp => ?_) (fun _ => by omega) (fun _ => le_refl _)
  rw [hp]
  simpa using flatMap_run s l

/-! ### The power `2^r` -/

/-- One step of the fold: the state `[x]` at address `a` becomes `[2 x]`. -/
def p2Step : LProg := .hget (.var 2) (.bind .mul (.var 4) (.lit 2) (.out (.var 5)))

/-- **The power `2^r`** over `[r]`. -/
def p2P : LProg := foldSP 1 (.var 0) (outsP [.lit 1]) p2Step

theorem p2_twin (r Bc : ℕ) (hr : r + 2 ≤ Bc) :
    IsTwin p2P 1 (fun xs _ => xs = [(r : ℤ)]) (fun _ _ => [(2 : ℤ) ^ r]) (fun _ => 44 * r + 48)
      (fun _ => Bc) := by
  have hpowB : ∀ Z, Bc ≤ Z → 2 ^ Bc ≤ 2 ^ Z := fun Z hZ => Nat.pow_le_pow_right (by norm_num) hZ
  have hI : IsTwin (outsP [.lit 1]) 1 (fun xs _ => xs = [(r : ℤ)]) (fun _ _ => [(1 : ℤ)]) (fun _ => 2)
      (fun _ => Bc) :=
    (isTwin_outs [.lit 1] (by simp [Atom.WS]) (fun xs Z hZ a ha => by
      simp only [List.mem_singleton] at ha
      subst ha
      show (1 : ℤ).natAbs < 2 ^ Z
      have : 4 ≤ 2 ^ Z := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp only [Int.natAbs_one]; omega)).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => le_refl _) (fun _ => le_refl _)
  have hS : IsTwin p2Step 4
      (fun ys m => ∃ i a : ℕ, ys = [(r : ℤ), (i : ℤ), (a : ℤ), 1] ∧ i < r ∧ HeapAt m a [(2 : ℤ) ^ i])
      (fun ys m => [m.heap.getD (ys.getD 2 0).toNat 0 * 2]) (fun _ => 5) (fun _ => Bc) := by
    refine ⟨⟨show 2 < 4 by omega, show 4 < 5 by omega, trivial, show 5 < 6 by omega⟩, ?_, ?_, ?_⟩
    · rintro ys m - ⟨i, a, rfl, hi, hH⟩
      rfl
    · rintro ys m - ⟨i, a, rfl, hi, hH⟩
      simp [p2Step, LProg.work]
    · rintro Z ys m - ⟨i, a, rfl, hi, hH⟩ hB hE hM h1 h2
      have hpow := hpowB Z hB
      have hv : m.heap.getD a 0 = (2 : ℤ) ^ i := by simpa using hH.2 0 (by simp)
      have ha : a + 1 ≤ m.heap.length := by simpa using hH.1
      have hx : ((2 : ℤ) ^ i * 2).natAbs < 2 ^ Z := by
        rw [show (2 : ℤ) ^ i * 2 = ((2 ^ (i + 1) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        have : 2 ^ (i + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ r < 2 ^ Bc := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have F : p2Step.Fits Z [(r : ℤ), (i : ℤ), (a : ℤ), 1] m := by
        refine ⟨?_, ?_, ?_⟩
        · show ((a : ℤ)).toNat < m.heap.length
          rw [Int.toNat_natCast]; omega
        · show (m.heap.getD ((a : ℤ)).toNat 0 * 2).natAbs < 2 ^ Z
          rw [Int.toNat_natCast, hv]; exact hx
        · show m.buf.length + 1 < 2 ^ Z
          omega
      refine ⟨F, memB_run _ _ m ⟨trivial, trivial, ?_, trivial⟩ hE hM F⟩
      show (2 : ℤ).natAbs < 2 ^ Z
      have : 4 ≤ 2 ^ Z := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have e2 : (2 : ℤ).natAbs = 2 := rfl
      omega
  have hF := IsTwin.foldS (pre := fun xs _ => xs = [(r : ℤ)]) hI hS (c := .var 0) (show 0 < 1 by omega)
    (fun _ => r) (fun _ i => [(2 : ℤ) ^ i]) (fun _ => 5) (fun _ => 1) (fun _ => Bc)
    (fun xs m _ hp => by rw [hp]; simp [Atom.ev]) (fun _ _ _ _ => by simp)
    (fun xs m t _ hp => hp) (fun xs m _ hp => ⟨hp, by simp⟩)
    (fun xs m i a _ hp hi hH => by
      subst hp
      refine ⟨⟨i, a, rfl, hi, hH⟩, ?_, le_refl _, le_refl _⟩
      have hv : m.heap.getD a 0 = (2 : ℤ) ^ i := by simpa using hH.2 0 (by simp)
      simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, hv, List.length_singleton]
      rw [pow_succ])
    (fun _ => ⟨by omega, le_refl _, by simp [Atom.lmax]⟩)
  exact hF.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => by omega) (fun _ => le_refl _)

/-! ### The let-programs -/

/-- The template of `encLEs (gvTProg K k)` over `[K, k, k + 1]` (140 atoms). -/
def atT : List Atom :=
  [.lit 5, .lit 0, .var 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 1, .var 0,
    .lit 0, .lit 3, .lit 0, .lit 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 2,
    .lit 0, .lit 0, .lit 3, .lit 3, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 1,
    .var 2, .lit 0, .lit 0, .lit 3, .lit 3, .lit (-1), .lit 0, .lit 1, .lit 1, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 3, .lit (-6),
    .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 1, .lit 0, .lit 0, .lit 3,
    .lit 3, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 1, .var 1, .lit 0, .lit 0,
    .lit 3, .lit 3, .lit (-1), .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit (-2),
    .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 3, .lit (-6), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0,
    .lit 0, .lit 7, .lit 1, .lit 6, .lit 4, .lit 7, .lit 1, .lit 5, .lit 6, .lit 3, .lit 3, .lit 7,
    .lit 0, .lit 2, .lit (-1), .lit 8, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 2, .lit 1,
    .lit 7, .lit 0, .lit 3, .lit (-1), .lit 8, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- The template of `encLEs (gvSProg K k r A B)` over `[K, k, |A|, 2^r, |B|, [A < 0], [B < 0]]` (104 atoms). -/
def atS : List Atom :=
  [.lit 1, .var 1, .lit 0, .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0,
    .lit 0, .lit 1, .var 1, .lit 0, .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0, .lit 1, .lit 1,
    .lit 0, .lit 0, .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0,
    .lit 3, .lit (-6), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 2,
    .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 3, .lit 0, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 1, .var 4, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 5, .lit 0,
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 6, .lit 0, .lit 0, .lit 6, .lit (-1),
    .lit 0, .lit 0, .lit 7, .lit 1, .lit 2, .lit 3, .lit 7, .lit 1, .lit 4, .lit 5, .lit 7, .lit 1,
    .lit 6, .lit 5, .lit 7, .lit 1, .lit 7, .lit 5]


set_option maxRecDepth 8000 in
theorem atT_eval (K k : ℕ) :
    atT.map (Atom.ev [(K : ℤ), (k : ℤ), ((k + 1 : ℕ) : ℤ)]) = encLEs (Refined.RS.gvTProg K k) := rfl

theorem atS_eval (K k r : ℕ) (A B : ℤ) :
    atS.map (Atom.ev [(K : ℤ), (k : ℤ), ((A.natAbs : ℕ) : ℤ), (2 : ℤ) ^ r, ((B.natAbs : ℕ) : ℤ),
      (if A < 0 then 1 else 0), (if B < 0 then 1 else 0)]) = encLEs (Refined.RS.gvSProg K k r A B) := rfl

/-- **The exchange's let-program** over `[K, k, k + 1]`. -/
def xTP : LProg := outsP atT

/-- **The selection's let-program** over `[K, k, |A|, 2^r, |B|, [A < 0], [B < 0]]`. -/
def xSP : LProg := outsP atS

theorem xT_twin (K k Bc : ℕ) (hB : 5 ≤ Bc) :
    IsTwin xTP 3 (fun xs _ => xs = [(K : ℤ), (k : ℤ), ((k + 1 : ℕ) : ℤ)])
      (fun _ _ => encLEs (Refined.RS.gvTProg K k)) (fun _ => 280) (fun _ => Bc) :=
  (isTwin_outs (pre := fun xs _ => xs = [(K : ℤ), (k : ℤ), ((k + 1 : ℕ) : ℤ)]) atT
    (by simp [atT, Atom.WS]) (fun xs Z hZ => lits_of (by simp [atT, Atom.lmax]) (hB.trans hZ))).mono
    (fun _ _ _ h => h) (fun xs _ _ h => by subst h; exact atT_eval K k) (fun _ => by simp [atT])
    (fun _ => le_refl _)

theorem xS_twin (K k r : ℕ) (A B : ℤ) (Bc : ℕ) (hB : 5 ≤ Bc) :
    IsTwin xSP 7 (fun xs _ => xs = [(K : ℤ), (k : ℤ), ((A.natAbs : ℕ) : ℤ), (2 : ℤ) ^ r,
        ((B.natAbs : ℕ) : ℤ), (if A < 0 then 1 else 0), (if B < 0 then 1 else 0)])
      (fun _ _ => encLEs (Refined.RS.gvSProg K k r A B)) (fun _ => 208) (fun _ => Bc) :=
  (isTwin_outs (pre := fun xs _ => xs = [(K : ℤ), (k : ℤ), ((A.natAbs : ℕ) : ℤ), (2 : ℤ) ^ r,
      ((B.natAbs : ℕ) : ℤ), (if A < 0 then 1 else 0), (if B < 0 then 1 else 0)]) atS
    (by simp [atS, Atom.WS]) (fun xs Z hZ => lits_of (by simp [atS, Atom.lmax]) (hB.trans hZ))).mono
    (fun _ _ _ h => h) (fun xs _ _ h => by subst h; exact atS_eval K k r A B) (fun _ => by simp [atS])
    (fun _ => le_refl _)

/-! ### The output maps -/

theorem ofFn_gvTO (K : ℕ) :
    List.ofFn (Refined.RS.gvTO K) = (List.range K).map (fun i => (9, i)) ++ [(10, 0)] := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_map, List.length_range,
      List.length_singleton]
    omega
  · intro t h1 h2
    rw [List.getElem_ofFn]
    by_cases ht : t < K
    · rw [List.getElem_append_left (by simpa using ht)]
      simp [Refined.RS.gvTO, ht]
    · rw [List.getElem_append_right (by simpa using ht)]
      have : t = K := by simp at h1; omega
      subst this
      simp [Refined.RS.gvTO]

theorem ofFn_gvSO (r : ℕ) :
    List.ofFn (Refined.RS.gvSO r) = (List.range (r + 1)).map (fun j => (8, j)) ++
      ((List.range (r + 1)).map (fun j => (9, j)) ++ [(10, 0), (11, 0)]) := by
  have l1 : ((List.range (r + 1)).map (fun j => (8, j))).length = r + 1 := by simp
  have l2 : ((List.range (r + 1)).map (fun j => (9, j))).length = r + 1 := by simp
  apply List.ext_getElem?
  intro t
  rw [List.getElem?_ofFn]
  rcases lt_or_ge t (r + 1) with h1 | h1
  · rw [List.getElem?_append_left (by rw [l1]; exact h1)]
    have h4 : t < 2 * r + 4 := by omega
    simp [Refined.RS.gvSO, h1, h4]
  rw [List.getElem?_append_right (by rw [l1]; exact h1), l1]
  rcases lt_or_ge t (2 * r + 2) with h2 | h2
  · rw [List.getElem?_append_left (by rw [l2]; omega)]
    have h4 : t < 2 * r + 4 := by omega
    have h5 : ¬ t < r + 1 := by omega
    have h6 : t - (r + 1) < r + 1 := by omega
    simp [Refined.RS.gvSO, h2, h4, h5, h6]
  rw [List.getElem?_append_right (by rw [l2]; omega), l2]
  rcases lt_or_ge t (2 * r + 4) with h3 | h3
  · have h5 : ¬ t < r + 1 := by omega
    have h6 : ¬ t < 2 * r + 2 := by omega
    rcases (show t = 2 * r + 2 ∨ t = 2 * r + 3 by omega) with h7 | h7
    · subst h7
      have e : 2 * r + 2 - (r + 1) - (r + 1) = 0 := by omega
      have h8 : ¬ (2 * r + 2 ≤ r) := by omega
      rw [e]
      simp [Refined.RS.gvSO, h3, h8]
    · subst h7
      have e : 2 * r + 3 - (r + 1) - (r + 1) = 1 := by omega
      have h8 : ¬ (2 * r + 3 ≤ r) := by omega
      rw [e]
      simp [Refined.RS.gvSO, h3, h8]
  · have h5 : ¬ t < 2 * r + 4 := by omega
    have e : 2 ≤ t - (r + 1) - (r + 1) := by omega
    simp [h5, List.getElem?_eq_none (show [((10 : ℕ), (0 : ℕ)), (11, 0)].length ≤ t - (r + 1) - (r + 1) by simp; omega)]

theorem encPr_append (a b : List (ℕ × ℕ)) : TwinRC.encPr (a ++ b) = TwinRC.encPr a ++ TwinRC.encPr b := by
  simp [TwinRC.encPr]

theorem encPr_map (c : ℕ) (l : List ℕ) :
    TwinRC.encPr (l.map fun i => (c, i)) = l.flatMap fun i : ℕ => [(c : ℤ), (i : ℤ)] := by
  simp [TwinRC.encPr, List.flatMap_map]

/-- A pair `[c, i]` per index below a parameter (level `j` of `k` parameters). -/
theorem pairs_twin {k : ℕ} (c : ℤ) (j : ℕ) (hj : j < k) (K : ℕ) (P : List ℤ → Prop) (Bc : ℕ)
    (hc : c.natAbs ≤ 18) (hB : 5 ≤ Bc) (hK : ∀ xs, xs.length = k → P xs → xs.getD j 0 = K) :
    IsTwin (.loop (.var j) (outsP [.lit c, .var k])) k (fun xs _ => P xs)
      (fun _ _ => (List.range K).flatMap fun i : ℕ => [c, (i : ℤ)]) (fun _ => 6 * K + 2) (fun _ => Bc) := by
  have hb := isTwin_outs (k := k + 1) (pre := fun _ _ => True) (B := fun _ => Bc) [.lit c, .var k]
    (by simp [Atom.WS]) (fun xs Z hZ => lits_of (by simp [Atom.lmax, hc]) (hB.trans hZ))
  have hL := IsTwin.loop (pre := fun xs _ => P xs) hb (.var j) hj (fun _ => K) (fun _ => 4)
    (fun xs m hl hp => by
      show (xs.getD j 0).toNat = K
      rw [hK xs hl hp]; simp)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ hp _ => hp) (fun _ _ _ _ _ _ => by simp) (fun _ => Bc)
    (fun _ _ _ _ _ _ => le_refl _)
  refine hL.mono (fun _ _ _ h => h) (fun xs m hl _ => ?_) (fun _ => by omega) (fun _ => le_refl _)
  congr 1
  funext i
  have e : (xs ++ [(i : ℤ)]).getD k 0 = (i : ℤ) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
    rfl
  simp only [List.map_cons, List.map_nil, Atom.ev, e]

/-- **The exchange's output map** over `[K]`. -/
def oTP : LProg := .seq (.loop (.var 0) (outsP [.lit 9, .var 1])) (outsP [.lit 10, .lit 0])

theorem oT_twin (K Bc : ℕ) (hB : 5 ≤ Bc) :
    IsTwin oTP 1 (fun xs _ => xs = [(K : ℤ)]) (fun _ _ => TwinRC.encPr (List.ofFn (Refined.RS.gvTO K)))
      (fun _ => 6 * K + 6) (fun _ => Bc) := by
  have h1 := pairs_twin (k := 1) 9 0 (by omega) K (fun xs => xs = [(K : ℤ)]) Bc (by norm_num) hB
    (fun xs _ hp => by rw [hp]; rfl)
  have h2 := isTwin_outs (k := 1) (pre := fun xs _ => xs = [(K : ℤ)]) (B := fun _ => Bc)
    [.lit 10, .lit 0] (by simp [Atom.WS]) (fun xs Z hZ => lits_of (by simp [Atom.lmax]) (hB.trans hZ))
  refine (h1.seq h2 (fun _ _ _ h => h)).mono (fun _ _ _ h => h) (fun xs m _ _ => ?_)
    (fun _ => by simp only [List.length_cons, List.length_nil]; omega) (fun _ => le_refl _)
  rw [ofFn_gvTO, encPr_append, encPr_map]
  simp [TwinRC.encPr, Atom.ev]

/-- **The selection's output map** over `[r, r + 1]`. -/
def oSP : LProg :=
  .seq (.loop (.var 1) (outsP [.lit 8, .var 2]))
    (.seq (.loop (.var 1) (outsP [.lit 9, .var 2])) (outsP [.lit 10, .lit 0, .lit 11, .lit 0]))

theorem oS_twin (r Bc : ℕ) (hB : 5 ≤ Bc) :
    IsTwin oSP 2 (fun xs _ => xs = [(r : ℤ), ((r + 1 : ℕ) : ℤ)])
      (fun _ _ => TwinRC.encPr (List.ofFn (Refined.RS.gvSO r))) (fun _ => 12 * r + 24) (fun _ => Bc) := by
  have hK : ∀ xs : List ℤ, xs.length = 2 → xs = [(r : ℤ), ((r + 1 : ℕ) : ℤ)] →
      xs.getD 1 0 = ((r + 1 : ℕ) : ℤ) := fun xs _ hp => by rw [hp]; rfl
  have h1 := pairs_twin (k := 2) 8 1 (by omega) (r + 1) _ Bc (by norm_num) hB hK
  have h2 := pairs_twin (k := 2) 9 1 (by omega) (r + 1) _ Bc (by norm_num) hB hK
  have h3 := isTwin_outs (k := 2) (pre := fun xs _ => xs = [(r : ℤ), ((r + 1 : ℕ) : ℤ)]) (B := fun _ => Bc)
    [.lit 10, .lit 0, .lit 11, .lit 0] (by simp [Atom.WS])
    (fun xs Z hZ => lits_of (by simp [Atom.lmax]) (hB.trans hZ))
  refine (h1.seq (h2.seq h3 (fun _ _ _ h => h)) (fun _ _ _ h => h)).mono (fun _ _ _ h => h)
    (fun xs m _ _ => ?_) (fun _ => by simp only [List.length_cons, List.length_nil]; omega)
    (fun _ => le_refl _)
  rw [ofFn_gvSO, encPr_append, encPr_append, encPr_map, encPr_map]
  simp [TwinRC.encPr, Atom.ev]

end TW14

end GenA2

end RS

end Refined

end LinearQuerySynthesis
