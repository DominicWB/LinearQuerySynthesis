import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aLib
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Basic
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib3
set_option autoImplicit false

/-!
* `padRow_twin`: the first `V` cells of a heap list, padded by `0` (`flat`'s `getD`).
* `resizeRow_twin`: a heap list resized to `V` (`WiredScreen.resize`).
* `portTake_twin`: the first `h` ports `b + min x L` of a heap list (`refs`, `idword`, `loc`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5

theorem flatMap_single'' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.flatMap_single :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.flatMap_single

theorem encL_range_map (V : ℕ) (g : ℕ → ℕ) :
    encL ((List.range V).map g) = (List.range V).flatMap fun t => [((g t : ℕ) : ℤ)] := by
  rw [flatMap_single'' (fun t => ((g t : ℕ) : ℤ))]; simp [encL]

/-! ## Padded rows -/

/-- The read branch (index `t` at level 3, flag at 4) over `[V, aX, nX]`. -/
def padR : LProg := .bind .add (av 1) (av 3) (.hget (av 5) (outs [av 6]))

/-- One cell (index `t` at level 3) over `[V, aX, nX]`. -/
def padB : LProg := .bind .lt (av 3) (av 2) (.ite (av 4) padR (.out (al 0)))

def padP : LProg := .loop (av 0) padB

theorem padRow_twin : ∃ (T : LProg) (C : ℕ), ∀ (V aX : ℕ) (X : List ℕ),
    IsTwin T 3 (fun xs m => xs = [(V : ℤ), (aX : ℤ), (X.length : ℤ)] ∧ HeapAt m aX (encL X))
      (fun _ _ => encL ((List.range V).map fun t => X.getD t 0)) (fun _ => C * (V + 1)) (fun _ => C) := by
  refine ⟨padP, 16, fun V aX X => ?_⟩
  have hH : HM (fun m => HeapAt m aX (encL X)) := hm_heapAt _ _
  have hrw : padR.WS 5 := by simp [padR, outs, LProg.WS, Atom.WS]
  have hb : ∀ t < V, IsTwin padB 4 (Pin [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ)]
      (fun m => HeapAt m aX (encL X))) (fun _ _ => [((X.getD t 0 : ℕ) : ℤ)]) (fun _ => 9) (fun _ => 2) := by
    intro t _
    by_cases hx : t < X.length
    · have hr : IsTwin padR 5 (Pin [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ), ((1 : ℕ) : ℤ)]
          (fun m => HeapAt m aX (encL X))) (fun _ _ => [((X.getD t 0 : ℕ) : ℤ)]) (fun _ => 6) (fun _ => 0) :=
        weakC (bindP (E := [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ), ((1 : ℕ) : ℤ)])
          (H := fun m => HeapAt m aX (encL X)) .add (av 1) (av 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((aX + t : ℕ) : ℤ)) (by exact op_add aX t)
          (fit_addr (fun m hm => TW5.heapAt_encL_lt hm hx))
          (hgetP (av 5) (by simp [Atom.WS]) (by rfl) (s := ((X.getD t 0 : ℕ) : ℤ))
            (by exact fun m hm => hget_encL hm hx) (outsP [av 6] (by simp [Atom.WS]))))
          (fun _ _ _ hp => hp) (by simp [Atom.ev]) (by simp) (by simp [TW5.argsLmax, Atom.lmax])
      exact weakC (bindP (E := [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ)]) (H := fun m => HeapAt m aX (encL X))
        .lt (av 3) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((1 : ℕ) : ℤ))
        ((op_lt t X.length).trans (by simp [hx])) (fit_sz (y := 1) (c := 0) le_rfl)
        (iteP (av 4) (by simp [Atom.WS]) (fun _ => hr) (fun h => absurd h (by simp [Atom.ev]))
          (q := .out (al 0)) (v := [0]) (wq := 2) (bq := 0) hrw (by simp [LProg.WS, Atom.WS])))
        (fun _ _ _ hp => hp) (by simp [Atom.ev]) (by omega) (by simp)
    · have hq : IsTwin (.out (al 0)) 5 (Pin [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ), ((0 : ℕ) : ℤ)]
          (fun m => HeapAt m aX (encL X))) (fun _ _ => [0]) (fun _ => 2) (fun _ => 0) :=
        TW5.out (al 0) trivial _
      exact weakC (bindP (E := [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ)]) (H := fun m => HeapAt m aX (encL X))
        .lt (av 3) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((0 : ℕ) : ℤ))
        ((op_lt t X.length).trans (by simp [hx])) (fit_sz (y := 1) (c := 0) (by omega))
        (iteP (av 4) (by simp [Atom.WS]) (fun h => absurd (by simp [Atom.ev]) h) (fun _ => hq)
          (p := padR) (u := [0]) (wp := 6) (bp := 0) hrw (by simp [LProg.WS, Atom.WS])))
        (fun _ _ _ hp => hp) (by simp [Atom.ev, List.getD_eq_getElem?_getD, hx]) (by omega) (by simp)
  have hl := loopP (hH := hH) (E := [(V : ℤ), (aX : ℤ), (X.length : ℤ)]) V (av 0) (by simp [Atom.WS]) rfl rfl
    (by simp [Atom.ev]) (fun t => [((X.getD t 0 : ℕ) : ℤ)]) 9 2 (by simp [padB, padR, outs, LProg.WS, Atom.WS]) hb
  refine weakC hl (fun _ _ _ hp => hp) ?_ ?_ (by omega)
  · rw [encL_range_map]
  · nlinarith

/-! ## Resized rows -/

theorem resize_getD (X : List ℕ) (V t : ℕ) (ht : t < V) :
    (WiredScreen.resize X V).getD t 0 = if X.length = 0 then 0 else X.getD (min t (X.length - 1)) 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.resize_getD, *]

theorem resize_eq_map (X : List ℕ) (V : ℕ) :
    WiredScreen.resize X V = (List.range V).map fun t => if X.length = 0 then 0 else X.getD (min t (X.length - 1)) 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.resize_eq, *]

/-- The read branch (index `t` at level 3) over `[V, aX, nX]`. -/
def rsR : LProg :=
  .bind .monus (av 2) (al 1) (.bind .monus (av 3) (av 4) (.bind .sub (av 3) (av 5)
    (.bind .add (av 1) (av 6) (.hget (av 7) (outs [av 8])))))

/-- One cell (index `t` at level 3) over `[V, aX, nX]`. -/
def rsB : LProg := .ite (av 2) rsR (.out (al 0))

def rsP : LProg := .loop (av 0) rsB

theorem resizeRow_twin : ∃ (T : LProg) (C : ℕ), ∀ (V aX : ℕ) (X : List ℕ),
    IsTwin T 3 (fun xs m => xs = [(V : ℤ), (aX : ℤ), (X.length : ℤ)] ∧ HeapAt m aX (encL X))
      (fun _ _ => encL (WiredScreen.resize X V)) (fun _ => C * (V + 1)) (fun _ => C) := by
  refine ⟨rsP, 16, fun V aX X => ?_⟩
  have hH : HM (fun m => HeapAt m aX (encL X)) := hm_heapAt _ _
  let g : ℕ → ℕ := fun t => if X.length = 0 then 0 else X.getD (min t (X.length - 1)) 0
  have hrw : rsR.WS 4 := by simp [rsR, outs, LProg.WS, Atom.WS]
  have hb : ∀ t < V, IsTwin rsB 4 (Pin [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ)]
      (fun m => HeapAt m aX (encL X))) (fun _ _ => [((g t : ℕ) : ℤ)]) (fun _ => 12) (fun _ => 1) := by
    intro t _
    by_cases hx : X.length = 0
    · have hq : IsTwin (.out (al 0)) 4 (Pin [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ)]
          (fun m => HeapAt m aX (encL X))) (fun _ _ => [0]) (fun _ => 2) (fun _ => 0) := TW5.out (al 0) trivial _
      exact weakC (iteP (av 2) (by simp [Atom.WS]) (fun h => absurd (by simp [Atom.ev, hx]) h)
        (fun _ => hq) (p := rsR) (u := [0]) (wp := 10) (bp := 1) hrw (by simp [LProg.WS, Atom.WS]))
        (fun _ _ _ hp => hp) (by simp [Atom.ev, hx, g]) (by omega) (by simp)
    · have hm : min t (X.length - 1) < X.length := by omega
      have hp : IsTwin rsR 4 (Pin [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ)] (fun m => HeapAt m aX (encL X)))
          (fun _ _ => [((g t : ℕ) : ℤ)]) (fun _ => 10) (fun _ => 1) :=
        weakC (bindP (E := [(V : ℤ), (aX : ℤ), (X.length : ℤ), (t : ℤ)]) (H := fun m => HeapAt m aX (encL X))
          .monus (av 2) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((X.length - 1 : ℕ) : ℤ))
          (by exact op_monus X.length 1) (fit_nat (y := X.length) (by simp) (Nat.sub_le _ _))
          (bindP .monus (av 3) (av 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
            (s := ((t - (X.length - 1) : ℕ) : ℤ)) (by exact op_monus t (X.length - 1))
            (fit_nat (y := t) (by simp) (Nat.sub_le _ _))
          (bindP .sub (av 3) (av 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
            (s := ((min t (X.length - 1) : ℕ) : ℤ)) (by exact op_min t (X.length - 1))
            (fit_nat (y := t) (by simp) (Nat.min_le_left _ _))
          (bindP .add (av 1) (av 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
            (s := ((aX + min t (X.length - 1) : ℕ) : ℤ)) (by exact op_add aX _)
            (fit_addr (fun m hm' => TW5.heapAt_encL_lt hm' hm))
          (hgetP (av 7) (by simp [Atom.WS]) (by rfl) (s := ((X.getD (min t (X.length - 1)) 0 : ℕ) : ℤ))
            (by exact fun m hm' => hget_encL hm' hm)
            (outsP [av 8] (by simp [Atom.WS])))))))
          (fun _ _ _ hp => hp) (by simp [Atom.ev, g, hx]) (by simp) (by simp [TW5.argsLmax, Atom.lmax])
      exact weakC (iteP (av 2) (by simp [Atom.WS]) (fun _ => hp) (fun h => absurd (by simpa [Atom.ev] using h) hx)
        (q := .out (al 0)) (v := [0]) (wq := 2) (bq := 0) hrw (by simp [LProg.WS, Atom.WS]))
        (fun _ _ _ hp => hp) (by simp [Atom.ev, hx]) (by omega) (by simp)
  have hl := loopP (hH := hH) (E := [(V : ℤ), (aX : ℤ), (X.length : ℤ)]) V (av 0) (by simp [Atom.WS]) rfl rfl
    (by simp [Atom.ev]) (fun t => [((g t : ℕ) : ℤ)]) 12 1 (by simp [rsB, rsR, outs, LProg.WS, Atom.WS]) hb
  refine weakC hl (fun _ _ _ hp => hp) ?_ ?_ (by omega)
  · rw [resize_eq_map, encL_range_map]
  · nlinarith

/-! ## Ports of a heap word -/

/-- One port (index `t` at level 7) over `[b, L, aX, nX, h, h ∸ nX, min h nX]`. -/
def ptB : LProg :=
  .bind .add (av 2) (av 7) (.hget (av 8) (.bind .monus (av 9) (av 1) (.bind .sub (av 9) (av 10)
    (.bind .add (av 0) (av 11) (outs [av 12])))))

def ptP : LProg := .bind .monus (av 4) (av 3) (.bind .sub (av 4) (av 5) (.loop (av 6) ptB))

theorem port_take (b L h : ℕ) (X : List ℕ) :
    encL ((X.map (WiredProduct.port b L)).take h) =
      (List.range (min h X.length)).flatMap fun t => [((b + min (X.getD t 0) L : ℕ) : ℤ)] := by
  rw [flatMap_single'' (fun t => ((b + min (X.getD t 0) L : ℕ) : ℤ))]
  apply List.ext_getElem
  · simp [encL]
  · intro t h1 h2
    simp only [encL, List.getElem_map, List.getElem_take, List.getElem_range, WiredProduct.port]
    simp only [List.length_map, List.length_range] at h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < X.length by omega)]

theorem portTake_twin : ∃ (T : LProg) (C : ℕ), ∀ (b L h aX : ℕ) (X : List ℕ),
    IsTwin T 5 (fun xs m => xs = [(b : ℤ), (L : ℤ), (aX : ℤ), (X.length : ℤ), (h : ℤ)] ∧ HeapAt m aX (encL X))
      (fun _ _ => encL ((X.map (WiredProduct.port b L)).take h)) (fun _ => C * (h + 1))
      (fun _ => (b + L).size + C) := by
  refine ⟨ptP, 32, fun b L h aX X => ?_⟩
  have hH : HM (fun m => HeapAt m aX (encL X)) := hm_heapAt _ _
  have hb : ∀ t < min h X.length, IsTwin ptB 8 (Pin [(b : ℤ), (L : ℤ), (aX : ℤ), (X.length : ℤ), (h : ℤ),
      ((h - X.length : ℕ) : ℤ), ((min h X.length : ℕ) : ℤ), (t : ℤ)] (fun m => HeapAt m aX (encL X)))
      (fun _ _ => [((b + min (X.getD t 0) L : ℕ) : ℤ)]) (fun _ => 12) (fun _ => (b + L).size) := by
    intro t ht
    have htX : t < X.length := by omega
    exact weakC (bindP (E := [(b : ℤ), (L : ℤ), (aX : ℤ), (X.length : ℤ), (h : ℤ),
      ((h - X.length : ℕ) : ℤ), ((min h X.length : ℕ) : ℤ), (t : ℤ)]) (H := fun m => HeapAt m aX (encL X))
      .add (av 2) (av 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((aX + t : ℕ) : ℤ)) (by exact op_add aX t) (fit_addr (fun m hm => TW5.heapAt_encL_lt hm htX))
      (hgetP (av 8) (by simp [Atom.WS]) (by rfl) (s := ((X.getD t 0 : ℕ) : ℤ)) (by exact fun m hm => hget_encL hm htX)
      (bindP .monus (av 9) (av 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((X.getD t 0 - L : ℕ) : ℤ)) (by exact op_monus _ L) (fit_nat (y := X.getD t 0) (by simp) (Nat.sub_le _ _))
      (bindP .sub (av 9) (av 10) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((min (X.getD t 0) L : ℕ) : ℤ)) (by exact op_min _ L) (fit_nat (y := X.getD t 0) (by simp) (Nat.min_le_left _ _))
      (bindP .add (av 0) (av 11) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((b + min (X.getD t 0) L : ℕ) : ℤ)) (by exact op_add b _)
        (fit_sz (y := b + L) (c := 0) (by have := Nat.min_le_right (X.getD t 0) L; omega))
        (outsP [av 12] (by simp [Atom.WS])))))))
      (fun _ _ _ hp => hp) (by simp [Atom.ev]) (by simp) (by simp [TW5.argsLmax, Atom.lmax])
  have hl := loopP (hH := hH) (E := [(b : ℤ), (L : ℤ), (aX : ℤ), (X.length : ℤ), (h : ℤ),
      ((h - X.length : ℕ) : ℤ), ((min h X.length : ℕ) : ℤ)]) (min h X.length) (av 6) (by simp [Atom.WS]) rfl rfl
    (by show ((min h X.length : ℕ) : ℤ).toNat = _; exact Int.toNat_natCast _)
    (fun t => [((b + min (X.getD t 0) L : ℕ) : ℤ)]) 12 _
    (by simp [ptB, outs, LProg.WS, Atom.WS]) hb
  refine weakC (bindP (E := [(b : ℤ), (L : ℤ), (aX : ℤ), (X.length : ℤ), (h : ℤ)])
    (H := fun m => HeapAt m aX (encL X)) .monus (av 4) (av 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
    (s := ((h - X.length : ℕ) : ℤ)) (by exact op_monus h X.length) (fit_nat (y := h) (by simp) (Nat.sub_le _ _))
    (bindP .sub (av 4) (av 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((min h X.length : ℕ) : ℤ)) (by exact op_min h X.length) (fit_nat (y := h) (by simp) (Nat.min_le_left _ _)) hl))
    (fun _ _ _ hp => hp) ?_ ?_ ?_
  · rw [port_take]
  · have : min h X.length ≤ h := Nat.min_le_left _ _
    nlinarith
  · simp

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

