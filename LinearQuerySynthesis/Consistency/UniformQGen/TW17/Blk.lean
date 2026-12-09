import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Tabs
import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Slot
import LinearQuerySynthesis.Consistency.UniformQGen.TW17.PermX

set_option autoImplicit false

/-!
`blkP` over `[E, O, w, m]`: the binds `preBs`; if `m + 1 ≤ E`, the eight tables copied to the heap
(`matsP`) and `permG` on them (`perm_call_twin` here; `blk_twin` writing `encC (blkN E O w m)` is
proved downstream in `TW17/Blk2.lean`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open IBC IBC.LP IBC.LP.TW17 IBC.LP.TW17S Elem SLC TwinRC

/-! ### Branches decided by the precondition -/

section Ite

variable {p q : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ}
  {c : Atom}

theorem ite_pos (hp : IsTwin p k pre out W B) (hq : q.WS k) (hc : c.WS k)
    (hcond : ∀ xs m, xs.length = k → pre xs m → c.ev xs ≠ 0) :
    IsTwin (.ite c p q) k pre out (fun xs => 1 + W xs) B where
  ws := ⟨hc, hp.ws, hq⟩
  run xs m hl hpr := by
    simp only [LProg.run, hcond xs m hl hpr, ne_eq, not_false_eq_true, ↓reduceIte]
    exact hp.run xs m hl hpr
  work xs m hl hpr := by
    simp only [LProg.work, hcond xs m hl hpr, ne_eq, not_false_eq_true, ↓reduceIte]
    have := hp.work xs m hl hpr
    omega
  fits Z xs m hl hpr hB hE hM h1 h2 := by
    have := hp.fits Z xs m hl hpr hB hE hM (by omega) (by omega)
    simp only [LProg.Fits, LProg.run, hcond xs m hl hpr, ne_eq, not_false_eq_true, ↓reduceIte]
    exact this

theorem ite_neg (hq : IsTwin q k pre out W B) (hp : p.WS k) (hc : c.WS k)
    (hcond : ∀ xs m, xs.length = k → pre xs m → c.ev xs = 0) :
    IsTwin (.ite c p q) k pre out (fun xs => 1 + W xs) B where
  ws := ⟨hc, hp, hq.ws⟩
  run xs m hl hpr := by
    simp only [LProg.run, hcond xs m hl hpr, ne_eq, not_true_eq_false, ↓reduceIte]
    exact hq.run xs m hl hpr
  work xs m hl hpr := by
    simp only [LProg.work, hcond xs m hl hpr, ne_eq, not_true_eq_false, ↓reduceIte]
    have := hq.work xs m hl hpr
    omega
  fits Z xs m hl hpr hB hE hM h1 h2 := by
    have := hq.fits Z xs m hl hpr hB hE hM (by omega) (by omega)
    simp only [LProg.Fits, LProg.run, hcond xs m hl hpr, ne_eq, not_true_eq_false, ↓reduceIte]
    exact this

end Ite

/-! ### Slots of known values -/

theorem slotsOK_vals (m : Mem) : ∀ vs : List ℤ, SlotsOK (vs.map Slot.val) vs m
  | [] => trivial
  | _ :: vs => ⟨rfl, slotsOK_vals m vs⟩

theorem slotsOK_prefix {m : Mem} : ∀ (vs : List ℤ) {R : List Slot} {ys : List ℤ},
    SlotsOK (vs.map Slot.val ++ R) ys m → ∃ rest, ys = vs ++ rest
  | [], _, ys, _ => ⟨ys, rfl⟩
  | v :: vs, R, y :: ys, h => by
    obtain ⟨rest, e⟩ := slotsOK_prefix vs h.2
    exact ⟨rest, by rw [show y = v from h.1, e]; rfl⟩
  | _ :: _, _, [], h => h.elim

theorem argVals_slots {m : Mem} (vs : List ℤ) {R : List Slot} {ys : List ℤ}
    (h : SlotsOK (vs.map Slot.val ++ R) ys m) : argVals ys (idArgs vs.length) = vs := by
  obtain ⟨rest, rfl⟩ := slotsOK_prefix vs h
  exact argVals_idArgs rfl

/-! ### The bounds -/

/-- The value bound of the tables of one step. -/
def Vb (E O w m : ℕ) : ℕ := O + 2 * E + w + 8 * m + 16

theorem natAbs_le_of {x : ℤ} {V : ℕ} (h1 : x ≤ V) (h2 : -(V : ℤ) ≤ x) : x.natAbs ≤ V := by omega

theorem envG_le (E O w m : ℕ) : ∀ x ∈ envG E O w m, x.natAbs ≤ Vb E O w m := by
  intro x hx
  simp only [envG, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold Vb
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (split_ifs <;> simp)
    | (apply natAbs_le_of <;> push_cast <;> omega)

theorem slotsOK_append_left {m : Mem} : ∀ (A : List Slot) {B : List Slot} {ys : List ℤ},
    SlotsOK (A ++ B) ys m → ∃ ys1 ys2, ys = ys1 ++ ys2 ∧ SlotsOK A ys1 m
  | [], _, ys, _ => ⟨[], ys, rfl, trivial⟩
  | _ :: A, _, y :: ys, h => by
    obtain ⟨ys1, ys2, e, h1⟩ := slotsOK_append_left A h.2
    exact ⟨y :: ys1, ys2, by rw [e]; rfl, ⟨h.1, h1⟩⟩
  | _ :: _, _, [], h => h.elim

/-- The environment starts with `vs` whenever it matches the slots `S`. -/
def Pref (vs : List ℤ) (S : List Slot) : Prop := ∀ ys m, SlotsOK S ys m → ∃ rest, ys = vs ++ rest

theorem pref_vals (vs : List ℤ) : Pref vs (vs.map Slot.val) := fun _ _ h => by
  have := slotsOK_prefix vs (R := []) (by simpa using h)
  exact this

theorem pref_snoc {vs : List ℤ} {S : List Slot} (h : Pref vs S) (x : List Slot) : Pref vs (S ++ x) := by
  intro ys m hS
  obtain ⟨ys1, ys2, rfl, h1⟩ := slotsOK_append_left S hS
  obtain ⟨rest, rfl⟩ := h ys1 m h1
  exact ⟨rest ++ ys2, by rw [List.append_assoc]⟩

/-! ### The tables, copied to the heap -/

section Mats

variable (E O w m Bc : ℕ)

/-- A table program at depth `d` (reading the `23` numbers of `envG`). -/
def tabP (ss : List (Atom × List Cell)) (d : ℕ) : LProg := (segsP 23 ss).call 23 d (idArgs 23)

theorem tab_twin (ss : List (Atom × List Cell)) (hok : SegsOK 23 ss)
    (hcnt : ∀ s ∈ ss, (s.1.ev (envG E O w m)).toNat ≤ 7 * m + 8) (v : List ℤ)
    (hv : ss.flatMap (segOut 23 (envG E O w m)) = v) (hBc : 64 * (Vb E O w m + 1) ≤ 2 ^ Bc) (h16 : 16 ≤ Bc)
    (d : ℕ) (hd : 23 ≤ d) (S : List Slot) (hS : Pref (envG E O w m) S) :
    IsTwin (tabP ss d) d (fun ys mem => True ∧ SlotsOK S ys mem) (fun _ _ => v) (fun _ => segsW (7 * m + 8) ss)
      (fun _ => Bc) := by
  have h := segs_twin 23 (Vb E O w m) (7 * m + 8) Bc (by unfold Vb; omega) hBc h16 ss hok
  have h' := twin_monoP h (pre' := fun xs _ => xs = envG E O w m) (out' := fun _ _ => v)
    (fun xs _ _ hx => by subst hx; exact ⟨envG_le E O w m, hcnt⟩) (fun xs _ _ hx => by subst hx; exact hv)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  refine twin_call_slot h' (by simp [idArgs]) ?_ ?_ le_rfl ?_ (by omega)
  · intro a ha
    have := @idArgs_ws 23 (d - 23) a ha
    rwa [show 23 + (d - 23) = d by omega] at this
  · intro ys mem _ _ hSl
    obtain ⟨rest, rfl⟩ := hS ys mem hSl
    exact argVals_idArgs (length_envG E O w m)
  · intro a ha
    simp only [idArgs, List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    simp [Atom.lmax]

/-- The values of the eight tables. -/
abbrev vIn : List ℤ := encL (List.ofFn fun j => inWN E O m j)
abbrev vOut : List ℤ := encL (List.ofFn fun j => outWN E O m j)
abbrev vPF : List ℤ := tbl (8 * m + 9) (posFN E O w m)
abbrev vGF : List ℤ := encGtL (GradG.fwdG m)
abbrev vOF : List ℤ := encL (List.ofFn (oFN m))
abbrev vPI : List ℤ := tbl (9 * m + 10) (posIN E O w m)
abbrev vGI : List ℤ := encGtL (GradG.invG m)
abbrev vOI : List ℤ := encL (List.ofFn (oIN m))

/-- The slots after the copies. -/
abbrev S0 : List Slot := (envG E O w m).map Slot.val
abbrev S1 : List Slot := S0 E O w m ++ [.any, .any, .tab (vIn E O m) 0]
abbrev S2 : List Slot := S1 E O w m ++ [.any, .any, .tab (vOut E O m) 0]
abbrev S3 : List Slot := S2 E O w m ++ [.any, .any, .tab (vPF E O w m) 0]
abbrev S4 : List Slot := S3 E O w m ++ [.any, .any, .tab (vGF m) 0]
abbrev S5 : List Slot := S4 E O w m ++ [.any, .any, .tab (vOF m) 0]
abbrev S6 : List Slot := S5 E O w m ++ [.any, .any, .tab (vPI E O w m) 0]
abbrev S7 : List Slot := S6 E O w m ++ [.any, .any, .tab (vGI m) 0]
abbrev S8 : List Slot := S7 E O w m ++ [.any, .any, .tab (vOI m) 0]

/-- The arguments of `permG`. -/
def permArgs : List Atom :=
  [.var 4, .var 25, .var 28, .var 6, .var 31, .var 34, .var 8, .var 37, .var 6, .var 40, .var 43, .var 10, .var 46]

/-- **The copies of the tables, then the adder.** -/
def matsP : LProg :=
  matP 23 (shiftP (tabP tIn 23) 23 1) <| matP 26 (shiftP (tabP tOut 26) 26 1) <|
  matP 29 (shiftP (tabP tPF 29) 29 1) <| matP 32 (shiftP (tabP tGF 32) 32 1) <|
  matP 35 (shiftP (tabP tOF 35) 35 1) <| matP 38 (shiftP (tabP tPI 38) 38 1) <|
  matP 41 (shiftP (tabP tGI 41) 41 1) <| matP 44 (shiftP (tabP tOI 44) 44 1) <|
  permG.call 13 47 permArgs

/-- The work of the adder. -/
def Wp (m : ℕ) : ℕ := 900 * ((GradG.fwdG m).length + (GradG.invG m).length + (m + 1) + 1)

theorem perm_call_twin (hB9 : 900 ≤ Bc) :
    IsTwin (permG.call 13 47 permArgs) 47 (fun ys mem => True ∧ SlotsOK (S8 E O w m) ys mem)
      (fun _ _ => encC (RCirc.lower (permN E O w m))) (fun _ => Wp m) (fun _ => Bc) := by
  have hX := TW17S.IsTwin.exists (α := Fin 8 → ℕ) fun a => permG_twin (m + 1) (inWN E O m) (outWN E O m)
    (posFN E O w m) (8 * m + 9) (2 * m + 2) (GradG.fwdG m) (oFN m) (posIN E O w m) (9 * m + 10) (2 * m + 2)
    (GradG.invG m) (oIN m) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
  refine twin_call_slot hX rfl ?_ ?_ hB9 ?_ (by omega)
  · intro a ha
    simp only [permArgs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Atom.WS]
  · intro ys mem _ _ hS
    have v4 := slot_val hS (j := 4) rfl
    have v6 := slot_val hS (j := 6) rfl
    have v8 := slot_val hS (j := 8) rfl
    have v10 := slot_val hS (j := 10) rfl
    obtain ⟨a0, e0, h0⟩ := slot_tab hS (j := 25) rfl
    obtain ⟨a1, e1, h1⟩ := slot_tab hS (j := 28) rfl
    obtain ⟨a2, e2, h2⟩ := slot_tab hS (j := 31) rfl
    obtain ⟨a3, e3, h3⟩ := slot_tab hS (j := 34) rfl
    obtain ⟨a4, e4, h4⟩ := slot_tab hS (j := 37) rfl
    obtain ⟨a5, e5, h5⟩ := slot_tab hS (j := 40) rfl
    obtain ⟨a6, e6, h6⟩ := slot_tab hS (j := 43) rfl
    obtain ⟨a7, e7, h7⟩ := slot_tab hS (j := 46) rfl
    refine ⟨![a0, a1, a2, a3, a4, a5, a6, a7], ?_, h0, h1, h2, h3, h4, h5, h6, h7, GradG.fwdG_WF m,
      by rw [GradG.length_fwdG]; omega, fun j => ?_, GradG.invG_WF m, by rw [GradG.length_invG]; omega,
      fun j => ?_⟩
    · simp only [argVals, permArgs, List.map_cons, List.map_nil, Atom.ev, v4, v6, v8, v10, e0, e1, e2, e3, e4,
        e5, e6, e7, GradG.length_fwdG, GradG.length_invG]
      simp
      refine ⟨by ring, by ring, by ring, by ring⟩
    · have := GradG.fwdOut_lt m j j.2
      rw [GradG.length_fwdG] at this
      simp only [oFN]
      omega
    · have := GradG.invOut_lt m j j.2
      rw [GradG.length_invG] at this
      simp only [oIN]
      omega
  · intro a ha
    simp only [permArgs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Atom.lmax]

end Mats

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
