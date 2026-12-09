import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Defs
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinGlue
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit

set_option autoImplicit false

/-!
* `isTwin_of`: a twin from its run, work and fits facts (the bit bound of the result from `memB_run`).
* `emit`: a constant template of atoms (`run_emit`, `work_emit`, `fits_emit`, `ws_emit`, `lmax_emit`).
* Reading lists of constant width on the heap: `getD_flatMap_w`, `HeapAt.read`.
* The encodings of the lowered gates as templates (`tH`, `tT`, `tTd`, `tCX`, `tXW`, `tCCX`).
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC




/-! ### Constant templates -/




theorem fits_emit {Z : ℕ} : ∀ (as : List Atom) (env : List ℤ) (m : Mem), m.buf.length + as.length < 2 ^ Z →
    (emit as).Fits Z env m
  | [], _, _, _ => trivial
  | a :: as, env, m, h => by
    simp only [List.length_cons] at h
    refine ⟨by show m.buf.length + 1 < 2 ^ Z; omega, fits_emit as env _ ?_⟩
    simp only [LProg.run, List.length_append, List.length_singleton]
    omega





/-! ### Reading lists of constant width -/















theorem length_encRG (g : RG ℕ) : (encRG g).length = 4 := by cases g <;> rfl

theorem length_encRC (c : RCirc ℕ) : (encRC c).length = 4 * c.length :=
  length_flatMap_w encRG 4 length_encRG c

theorem getD_encRC (c : RCirc ℕ) {j r : ℕ} (hj : j < c.length) (hr : r < 4) :
    (encRC c).getD (4 * j + r) 0 = (encRG (c.getD j (.X 0))).getD r 0 :=
  getD_flatMap_w encRG 4 length_encRG c _ j r hj hr

/-! ### Lowered gates as templates -/







section Tmpl

variable {env : List ℤ} {a b t : Atom} {x y z : ℕ}

theorem ev_tH (h : a.ev env = x) : (tH a).map (Atom.ev env) = encC [EG.H x] := by
  simp [tH, h, encC, IBC.LP.encG]

theorem ev_tCX (ha : a.ev env = x) (hb : b.ev env = y) : (tCX a b).map (Atom.ev env) = encC [EG.CNOT x y] := by
  simp [tCX, ha, hb, encC, IBC.LP.encG]

theorem ev_tXW (h : a.ev env = x) : (tXW a).map (Atom.ev env) = encC (xW x) := by
  simp [tXW, tH, tT, h, encC, IBC.LP.encG, xW]

theorem ev_tCCX (ha : a.ev env = x) (hb : b.ev env = y) (ht : t.ev env = z) :
    (tCCX a b t).map (Atom.ev env) = encC (ccxW x y z) := by
  simp [tCCX, tH, tT, tTd, tCX, ha, hb, ht, encC, IBC.LP.encG, ccxW, cczW, pairW, tripW]

end Tmpl




end TwinRC

end LinearQuerySynthesis
