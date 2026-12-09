import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Kit
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.TrmIface

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `lcstP`, `lcst_tw`: over `[A, B]`, the let-program `encLEs (lcstProg A B)` (TwinLX encoding).
* `cstOP`, `cstO_tw`: over `[r]`, its output map `encPr (List.ofFn (cstO r))` (TwinRC encoding).
-/

namespace LinearQuerySynthesis.Refined.RS.GenA2

namespace TW15

open IBC IBC.LP Elem TwinLX LX
open TwinRC hiding V L emit run_emit work_emit fits_emit_iff isTwin_of ev_V ev_L length_encPr ws_emit lmaxL lmax_emit HeapAt.mono HeapAt.run
open IBC.LP.TW15 (emit run_emit work_emit fits_emit_iff isTwin_of V L ev_V ev_L length_encPr ws_emit lmaxL
  lmax_emit)

/-! ### The let-program of the two constants -/

/-- The template of `encLEs (lcstProg A B)` on atoms `|A|`, `|B|`, the two signs. -/
def lcT (a b sa sb : Atom) : List Atom :=
  [L 1, a, L 0, L 0, L 6, L (-1), L 0, L 0, L 1, b, L 0, L 0, L 6, L (-1), L 0, L 0,
    L 1, sa, L 0, L 0, L 6, L (-1), L 0, L 0, L 1, sb, L 0, L 0, L 6, L (-1), L 0, L 0]

/-- Over `[A, B]`: the signs, the magnitudes, the template. -/
def lcstP : LProg :=
  .bind .lt (V 0) (L 0) (.bind .lt (V 1) (L 0) (.bind .monus (V 0) (L 0) (.bind .monus (L 0) (V 0)
    (.bind .add (V 4) (V 5) (.bind .monus (V 1) (L 0) (.bind .monus (L 0) (V 1) (.bind .add (V 7) (V 8)
      (emit (lcT (V 6) (V 9) (V 2) (V 3))))))))))

theorem encLEs_lcst (A B : ℤ) : encLEs (lcstProg A B) =
    [1, (A.natAbs : ℤ), 0, 0, 6, -1, 0, 0, 1, (B.natAbs : ℤ), 0, 0, 6, -1, 0, 0,
      1, (if A < 0 then 1 else 0), 0, 0, 6, -1, 0, 0, 1, (if B < 0 then 1 else 0), 0, 0, 6, -1, 0, 0] := by
  simp [encLEs, lcstProg, encLE, encWE, opd]

theorem length_encLEs_lcst (A B : ℤ) : (encLEs (lcstProg A B)).length = 32 := by
  rw [encLEs_lcst]; rfl

theorem max_abs (A : ℤ) : max (A - 0) 0 + max (0 - A) 0 = (A.natAbs : ℤ) := by
  rcases Int.natAbs_eq A with h | h <;> omega

theorem lcst_tw (A B : ℤ) : IsTwin lcstP 2 (fun xs _ => xs = [A, B]) (fun _ _ => encLEs (lcstProg A B))
    (fun _ => 72) (fun _ => 8) := by
  have hA := max_abs A
  have hB' := max_abs B
  refine isTwin_of (by simp [lcstP, lcT, LProg.WS, Atom.WS, emit]) ?_ ?_ ?_
    (fun _ => by simp [lcstP, lcT, LProg.lmax, Atom.lmax, emit])
  · rintro _ m - rfl
    simp only [lcstP, LProg.run, run_emit, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, lcT, List.map_cons, List.map_nil, hA, hB', encLEs_lcst]
  · rintro _ m - rfl
    simp [lcstP, LProg.work, lcT]
  · rintro Z _ m - rfl hB hE hM hb -
    have hA2 : A.natAbs < 2 ^ Z := hE A (by simp)
    have hB2 : B.natAbs < 2 ^ Z := hE B (by simp)
    have h8 : 8 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hB)
    have hs : ∀ (c : Prop) [Decidable c], (if c then (1 : ℤ) else 0).natAbs ≤ 1 := fun c _ => by
      split <;> simp
    simp only [lcstP, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hA, hB', fits_emit_iff, lcT, List.length_cons,
      List.length_nil]
    have s1 := hs (A < 0)
    have s2 := hs (B < 0)
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, Or.inr (by omega)⟩

/-! ### The output map of the constant program -/

/-- Over `[r]`: `(0, j)`, `j ≤ r`; `(1, j)`, `j ≤ r`; `(2, 0)`, `(3, 0)`. -/
def cstOP : LProg :=
  .bind .add (V 0) (L 1) (.seq (.loop (V 1) (emit [L 0, V 2]))
    (.seq (.loop (V 1) (emit [L 1, V 2])) (emit [L 2, L 0, L 3, L 0])))

theorem cstO_list (r : ℕ) : List.ofFn (cstO r) =
    (List.range (r + 1)).map (fun j => (0, j)) ++ (List.range (r + 1)).map (fun j => (1, j)) ++
      [(2, 0), (3, 0)] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < 2 * r + 4 := by simp at h1; omega
    rw [List.getElem_ofFn]
    simp only [cstO]
    by_cases a1 : i < r + 1
    · simp only [a1, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · simp only [a1, ↓reduceIte]
      by_cases a2 : i < 2 * r + 2
      · simp only [a2, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp
      · simp only [a2, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega)]
        by_cases a3 : i = 2 * r + 2
        · simp [a3, show 2 * r + 2 - (r + 1 + (r + 1)) = 0 by omega]
        · have e : i = 2 * r + 3 := by omega
          simp [e, show 2 * r + 3 - (r + 1 + (r + 1)) = 1 by omega]

theorem encPr_cstO (r : ℕ) : TwinRC.encPr (List.ofFn (cstO r)) =
    (List.range (r + 1)).flatMap (fun j : ℕ => [(0 : ℤ), (j : ℤ)]) ++
      (List.range (r + 1)).flatMap (fun j : ℕ => [(1 : ℤ), (j : ℤ)]) ++ [2, 0, 3, 0] := by
  rw [cstO_list]
  simp [TwinRC.encPr, List.flatMap_append, List.flatMap_map]

theorem length_cstO (r : ℕ) : (TwinRC.encPr (List.ofFn (cstO r))).length = 4 * r + 8 := by
  rw [length_encPr, List.length_ofFn]; ring

/-- **A constant template of atoms.** -/
theorem emit_tw {k : ℕ} {pre : List ℤ → Mem → Prop} (as : List Atom) (hws : ∀ a ∈ as, a.WS k) (B : ℕ)
    (hlit : lmaxL as ≤ B) :
    IsTwin (emit as) k pre (fun xs _ => as.map (Atom.ev xs)) (fun _ => 2 * as.length) (fun _ => B) :=
  isTwin_of (ws_emit as hws) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    (fun Z xs m _ _ _ _ _ h1 _ => by rw [fits_emit_iff]; right; omega)
    (fun _ => by rw [lmax_emit]; exact hlit)

theorem loopE_tw (r : ℕ) (z : ℤ) (Bc : ℕ) (hz : z.natAbs ≤ Bc) :
    IsTwin (.loop (V 1) (emit [L z, V 2])) 2 (fun ys _ => ys = [(r : ℤ), ((r + 1 : ℕ) : ℤ)])
      (fun _ _ => (List.range (r + 1)).flatMap (fun j : ℕ => [z, (j : ℤ)])) (fun _ => 2 + (r + 1) * 6)
      (fun _ => Bc) := by
  have hb : IsTwin (emit [L z, V 2]) 3 (fun ys _ => ∃ j : ℕ, ys = [(r : ℤ), ((r + 1 : ℕ) : ℤ), (j : ℤ)])
      (fun ys _ => [L z, V 2].map (Atom.ev ys)) (fun _ => 2 * [L z, V 2].length) (fun _ => Bc) :=
    emit_tw _ (by simp [Atom.WS]) Bc (by simp [lmaxL, Atom.lmax, hz])
  have hL := IsTwin.loop (pre := fun ys _ => ys = [(r : ℤ), ((r + 1 : ℕ) : ℤ)])
    (outB := fun ys => [L z, V 2].map (Atom.ev ys)) hb (V 1) (show 1 < 2 by omega) (fun _ => r + 1) (fun _ => 4)
    (fun xs m _ hp => by rw [hp]; simp)
    (fun xs m i _ hp hi => ⟨i, by rw [hp]; rfl⟩)
    (fun xs m i _ hp _ => hp) (fun _ _ _ _ _ _ => le_refl _) (fun _ => Bc) (fun _ _ _ _ _ _ => le_refl _)
  refine hL.mono (fun _ _ _ h => h) (fun xs m _ hp => ?_) (fun _ => by omega) (fun _ => le_refl _)
  rw [hp]
  apply List.flatMap_congr
  intro i _
  simp

/-- **The output map of the constant program**, over `[r]`. -/
theorem cstO_tw (r : ℕ) : IsTwin cstOP 1 (fun xs _ => xs = [(r : ℤ)])
    (fun _ _ => TwinRC.encPr (List.ofFn (cstO r))) (fun _ => 12 * r + 30) (fun _ => 4) := by
  have h0 := loopE_tw r 0 4 (by simp)
  have h1 := loopE_tw r 1 4 (by simp)
  have h2 : IsTwin (emit [L 2, L 0, L 3, L 0]) 2 (fun ys _ => ys = [(r : ℤ), ((r + 1 : ℕ) : ℤ)])
      (fun ys _ => [L 2, L 0, L 3, L 0].map (Atom.ev ys)) (fun _ => 2 * [L 2, L 0, L 3, L 0].length)
      (fun _ => 4) := emit_tw _ (by simp [Atom.WS]) 4 (by simp [lmaxL, Atom.lmax])
  have hS := h0.seq (h1.seq h2 (fun _ _ _ h => h)) (fun _ _ _ h => h)
  refine TW5.bind .add (V 0) (L 1) (show 0 < 1 by omega) trivial hS (fun xs _ _ hp => by rw [hp]; simp [Op.app])
    (fun xs m _ hp => ?_) (fun xs _ _ hp => ?_) (fun _ _ _ _ => le_refl _) (fun Z xs _ _ hp hB hE _ h1 _ => ?_)
  · rw [encPr_cstO]; simp
  · simp only [List.length_cons, List.length_nil]; omega
  · rw [hp] at hE ⊢
    have := hE (r : ℤ) (by simp)
    simp only [Op.app, ev_V, ev_L, List.getD_cons_zero]
    have h4 : (16 : ℕ) ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hB)
    omega

end TW15

end LinearQuerySynthesis.Refined.RS.GenA2
