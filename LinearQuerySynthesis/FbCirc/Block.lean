/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Top

/-!
# One selector–feedback transition as a relocatable block

`FPar.tblock b src`: the transition program (the selector and the feedback update, `tprog`) placed
at position `b` of a larger let-program. Its input words (the numerators of the matrix and the grid
point) are copies of expressions `src u` over earlier words, so a block can read its matrix from the
child words of the block above, or from constants, and its grid point from an address decoder.

* `tblock_ok`: a let-program, when the sources read only words before `b`.
* `tblock_fix`: at a fixed point of a program containing the block, the block's own words
  (`loc G b u = G (u + b)`) are a fixed point of the transition blocks, with input words the
  values of the sources. So every theorem about one transition applies to the block.
* `tblock_allIn`: every expression is in range when the sources are and the transition's setting
  holds; `letsSize_tblock`: the size of the transition plus the sources (copies of variables are
  free).
-/

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC

namespace FPar

variable (F : FPar)

/-- **The transition program is a let-program.** -/
theorem tprog_ok (hK1 : 1 ≤ F.P1.K) : LetsOK F.tprog F.nIn0 := by
  unfold tprog
  refine LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (LetsOK_append (F.S1_ok hK1) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    simp only [List.length_append, S1_length, Meq_length, Mw_length, Phi_length, Xb_length,
      BZb_length, Hb_length]
  · exact letsOK_eq F.Meq_ok (by unfold oM; ring)
  · exact letsOK_eq F.Mw_ok (by unfold oM; ring)
  · exact letsOK_eq F.Phi_ok (by unfold oP oM; ring)
  · exact letsOK_eq F.Xb_ok (by unfold oN oP oM; ring)
  · exact letsOK_eq F.BZb_ok (by unfold oN oP oM; ring)
  · exact letsOK_eq F.Hb_ok (by unfold oH oN oP oM; ring)
  · exact letsOK_eq F.Fb_ok (by unfold oF oH oN oP oM; ring)

/-- **The transition block at position `b`**: copies of its input words from the sources, then the
transition program, shifted to `b`. -/
def tblock (b : ℕ) (src : ℕ → WExp) : List WExp :=
  List.ofFn (fun u : Fin F.nIn0 => src u) ++ F.tprog.map (shift b)

theorem tblock_length (b : ℕ) (src : ℕ → WExp) : (F.tblock b src).length = F.o2 := by
  simp only [tblock, List.length_append, List.length_ofFn, List.length_map]
  exact F.tprog_end

theorem tblock_ok (hK1 : 1 ≤ F.P1.K) {b : ℕ} {src : ℕ → WExp}
    (hsrc : ∀ u < F.nIn0, (src u).VarsLt b) : LetsOK (F.tblock b src) b := by
  refine LetsOK_append (letsOK_ofFn fun u => (hsrc u u.2).mono (by omega)) ?_
  simp only [List.length_ofFn]
  exact letsOK_eq (letsOK_map_shift (F.tprog_ok hK1)) (by ring)

/-- The words of a block, seen from the block. -/
def loc (G : ℕ → ℤ) (b : ℕ) (u : ℕ) : ℤ := G (u + b)

/-- **A block at a fixed point**: its words are a fixed point of the transition blocks, and its
input words are the values of the sources. -/
theorem tblock_fix {G : ℕ → ℤ} {b : ℕ} {src : ℕ → WExp} (h : IsFix (F.tblock b src) G b) :
    F.Fixes (loc G b) ∧ ∀ u < F.nIn0, loc G b u = (src u).eval G := by
  unfold tblock at h
  refine ⟨F.fixes_of_t (isFix_map_shift ?_), fun u hu => ?_⟩
  · have := IsFix.right h
    simp only [List.length_ofFn] at this
    exact IsFix.congr_t this (by ring)
  · have := (IsFix.left h).ofFn ⟨u, hu⟩
    simp only [loc]
    rw [Nat.add_comm]
    exact this

theorem tblock_allIn {G : ℕ → ℤ} {b : ℕ} {src : ℕ → WExp}
    {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC} {z : Grid (2 ^ F.K) F.L}
    {dflt : Fin F.k ⊕ Fin F.s} {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ} {e : ℝ}
    {t : ℕ} (S : F.TSetting (loc G b) V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1))
    (hsrc : ∀ u < F.nIn0, (src u).AllIn F.W G) : ∀ ex ∈ F.tblock b src, ex.AllIn F.W G := by
  intro ex he
  unfold tblock at he
  rw [List.mem_append] at he
  rcases he with h | h
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    exact hsrc u u.2
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
    exact allIn_shift (S.tprog_allIn hQ e' he')

/-- The input words of `Uq` on `Fin (k + s)` represent its view on `Fin k ⊕ Fin s`. -/
theorem inV_submatrix {G : ℕ → ℤ} {Uq : Matrix (Fin (F.k + F.s)) (Fin (F.k + F.s)) QC}
    (h : ∀ i j : Fin (F.k + F.s), ((G (F.vI i j 0) : ℤ) : ℚ) = (Uq i j).re * 2 ^ F.eV ∧
      ((G (F.vI i j 1) : ℤ) : ℚ) = (Uq i j).im * 2 ^ F.eV) :
    F.InV G (Uq.submatrix finSumFinEquiv finSumFinEquiv) := by
  intro i j
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact h i j

/-- **The destination words give the evaluator's permutation**: the destination of row `r` is the
position `p` with `π(p) = r` (`π = execPerm V`), so `π⁻¹` is read off the destination words and `π`
by a masked scan of them. -/
theorem perm_dest {G : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
    {z : Grid (2 ^ F.K) F.L} {dflt : Fin F.k ⊕ Fin F.s}
    {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ} {e : ℝ} {t : ℕ}
    (S : F.TSetting G V z dflt U e t) {r : ℕ} (hr : r < F.k + F.s) :
    0 ≤ G (F.dest r) ∧ ∃ hp : (G (F.dest r)).toNat < F.k + F.s,
      execPerm V dflt (finSumFinEquiv.symm ⟨(G (F.dest r)).toNat, hp⟩) =
        finSumFinEquiv.symm ⟨r, hr⟩ := by
  have hv := S.v1
  have hx := F.frameIn1 S.hf S.hV dflt
  have hfix := F.stage1_fix S.hf
  set I := execRows V dflt with hI
  have h := Par.dest_spec hv hx (r := r) hr
  rw [hfix, ← F.dest_val] at h
  have e' : permRows (allRows F.k F.s) (selRows (execFrame V) (allRows F.k F.s) dflt F.P1.n F.P1.s) =
      permList I := by
    unfold permRows permList
    rw [hI]
    unfold execRows
    congr 1
    apply List.filter_congr
    intro y _
    simp only [List.contains_eq_mem]
    congr 1
    exact decide_eq_decide.2 Iff.rfl
  have hI_nd : I.Nodup := by
    have hspec := selRows_spec hv.hX hv.hs1 (by rw [hv.hcard]; exact hv.h128) hv.hall dflt F.P1.s
      le_rfl
    rw [hv.hcard] at hspec
    exact hspec.1
  refine ⟨h.1, h.2.1, ?_⟩
  have h3 : (permList I).getD (G (F.dest r)).toNat dflt = (allRows F.k F.s).getD r dflt :=
    (congrArg (fun l => List.getD l (G (F.dest r)).toNat dflt) e').symm.trans h.2.2
  rw [show execPerm V dflt = permOfList I from rfl, permOfList_apply hI_nd dflt, h3,
    allRows_getD dflt hr]

theorem letsSize_tblock (b : ℕ) (src : ℕ → WExp) :
    letsSize (F.tblock b src) = letsSize (List.ofFn fun u : Fin F.nIn0 => src u) +
      letsSize F.tprog := by
  unfold tblock
  rw [letsSize_append, letsSize_map_shift]

end FPar

end FbC

end LinearQuerySynthesis
