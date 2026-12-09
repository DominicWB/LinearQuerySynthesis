import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseFinish

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase
abbrev nz (A : Layout) := A.L+1
abbrev pinCount (A : Layout) := nz A * A.W
abbrev roots (A : Layout) := cbits A.W (rootRe A.e A.K) ++ cbits A.W (rootIm A.e A.K)
abbrev bitsFor (A : Layout) := wbits A.W (expressions A)
abbrev encFor (A : Layout) := encPh (nz A) A.s A.K A.e
abbrev baseHeap (_A : Layout) (aW : ℕ) (ws : List ℕ) (m : IBC.LP.Mem) := HeapAt m aW (encL ws)
abbrev widths (A : Layout) : List ℤ := [(A.e : ℤ),(A.W : ℤ)]
abbrev wideArgs (A : Layout) (ws : List ℕ) (aW aX : ℕ) : List ℤ :=
  phArgs A aW ws ++ [((nz A : ℕ) : ℤ),((A.P+1 : ℕ) : ℤ),2,((aX+2 : ℕ) : ℤ),
    (aX : ℤ),(A.e : ℤ),((aX+1 : ℕ) : ℤ),(A.W : ℤ),((pinCount A : ℕ) : ℤ)]
abbrev wideHeap (A : Layout) (ws : List ℕ) (aW aX : ℕ) (m : IBC.LP.Mem) := baseHeap A aW ws m ∧ HeapAt m aX (widths A)
abbrev primitiveArgs (A : Layout) (ws : List ℕ) (aW aX aE aG : ℕ) : List ℤ :=
  wideArgs A ws aW aX ++ [((encFor A).length : ℤ),((aE+(encFor A).length : ℕ) : ℤ),(aE : ℤ),
   ((encGtL (zeroPrim A)).length : ℤ),((aG+(encGtL (zeroPrim A)).length : ℕ) : ℤ),(aG : ℤ),
   ((zeroPrim A).length : ℤ)]
abbrev primitiveHeap (A : Layout) (ws : List ℕ) (aW aX aE aG : ℕ) (m : IBC.LP.Mem) :=
   (wideHeap A ws aW aX m ∧ HeapAt m aE (encFor A)) ∧ HeapAt m aG (encGtL (zeroPrim A))
abbrev patchArgs (A : Layout) (ws : List ℕ) (aW aX aE aG aT aR aD aB : ℕ) : List ℤ :=
  primitiveArgs A ws aW aX aE aG ++ [((tabL (A.P+1) A.K).length : ℤ),((aT+(tabL (A.P+1) A.K).length : ℕ) : ℤ),(aT : ℤ),
   ((encL (roots A)).length : ℤ),((aR+(encL (roots A)).length : ℕ) : ℤ),(aR : ℤ),
   ((encL (cbits A.W (rootRe A.e A.K - 2^A.e))).length : ℤ),((aD+(encL (cbits A.W (rootRe A.e A.K-2^A.e))).length : ℕ) : ℤ),(aD : ℤ),
   ((encL (bitsFor A)).length : ℤ),((aB+(encL (bitsFor A)).length : ℕ) : ℤ),(aB : ℤ)]
abbrev patchHeap (A : Layout) (ws : List ℕ) (aW aX aE aG aT aR aD aB : ℕ) (m : IBC.LP.Mem) :=
  (((primitiveHeap A ws aW aX aE aG m ∧ HeapAt m aT (tabL (A.P+1) A.K)) ∧ HeapAt m aR (encL (roots A))) ∧
    HeapAt m aD (encL (cbits A.W (rootRe A.e A.K-2^A.e)))) ∧ HeapAt m aB (encL (bitsFor A))
def copyCall (k : ℕ) (T : LProg) (n : ℕ) (args : List Atom) (more : LProg) : LProg :=
  matP k (shiftP (T.call n k args) k 1) more
def widthsP (body : LProg) : LProg :=
  .bind .add (.var 1) (.lit 1) (.bind .add (.var 3) (.lit 1)
    (copyCall 11 preP 5 [.var 0,.var 1,.var 2,.var 3,.var 4]
      (.hget (.var 13) (.bind .add (.var 13) (.lit 1) (.hget (.var 15)
         (.bind .mul (.var 9) (.var 16) body))))))

def primitiveP (Tc body : LProg) : LProg :=
  copyCall 18 encP 4 [.var 9,.var 2,.var 0,.var 14]
    (copyCall 21 Tc 4 [.var 16,.var 9,.var 20,.var 18] (.bind .div (.var 21) (.lit 3) body))

def bitProgram (Tr body : LProg) : LProg :=
  copyCall 25 tabP 2 [.var 10,.var 0] (copyCall 28 Tr 3 [.var 14,.var 0,.var 16]
    (copyCall 31 subP 3 [.var 16,.var 14,.var 30]
      (copyCall 34 wbP 10 [.var 16,.var 1,.var 2,.var 0,.var 3,.var 14,.var 27,.var 0,.var 30,.var 33] body)))

def gatesProgram (Tc Tr Tp Tl : LProg) : LProg := widthsP (primitiveP Tc (bitProgram Tr
  ((finishP Tp Tl).call 11 37 [.var 0,.var 1,.var 5,.var 16,.var 6,.var 7,.var 8,.var 23,.var 24,.var 36,.var 34])))

macro "phase_eval" : tactic => `(tactic| (simp only [wideArgs,primitiveArgs,patchArgs,phArgs,
   Atom.ev,Op.app,argVals,List.map_nil,List.map_cons,List.append_assoc,List.cons_append,List.nil_append,
   List.getD_cons_zero,List.getD_cons_succ,List.length_cons,List.length_nil,List.cons.injEq, and_true,true_and]
   <;> first | done | rfl | (push_cast; ring) ))

theorem width_stage (A : Layout) (ws : List ℕ) (aW B : ℕ)
    (hPre : (nPre A.K A.L A.s A.P A.t).size ≤ B)
    (hVals : (nz A + (A.P+1) + pinCount A).size ≤ B)
    {body : LProg} {out : List ℤ} {Wb : ℕ}
    (hb : ∀ aX : ℕ, IsTwin body 18 (fun ys m => ys = wideArgs A ws aW aX ∧ wideHeap A ws aW aX m)
      (fun _ _ => out) (fun _ => Wb) (fun _ => B)) :
    IsTwin (widthsP body) 9 (fun ys m => ys = phArgs A aW ws ∧ baseHeap A aW ws m) (fun _ _ => out)
      (fun _ => 100*(A.K+A.L+A.s+4)+Wb+50) (fun _ => B) := by
  unfold widthsP copyCall
  apply wmono (hB := le_rfl)
  apply bindE (x := ((nz A : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by phase_eval) (natB (by omega) hVals)
  apply bindE (x := ((A.P+1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by phase_eval) (natB (by omega) hVals)
  apply matW (k := 11) (hp_heapAt _ _) rfl (show (widths A).length ≤ 2 by rfl)
    (callW (args := [.var 0,.var 1,.var 2,.var 3,.var 4])
      (pre_pt (hmono_heapAt aW (encL ws)) A.K A.L A.s A.P A.t)
      rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) hPre rfl (fun _ h => h) le_rfl)
  intro aX
  apply hgetE (x := (A.e : ℤ)) (by simp [Atom.WS]) (fun m h => by
    have v := heapAt_cell h.2 (j := 0) (by change 0 < 2; decide)
    simpa [Atom.ev,phArgs,widths] using v)
  apply bindE (x := ((aX+1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by phase_eval) (fun Z m h _ hM => by
    have := h.2.1; have := hM.2.2.2; simp only [widths,List.length_cons,List.length_nil] at *; omega)
  apply hgetE (x := (A.W : ℤ)) (by simp [Atom.WS]) (fun m h => by
    have v := heapAt_cell h.2 (j := 1) (by change 1 < 2; decide)
    simpa [Atom.ev,phArgs,widths] using v)
  apply bindE (x := ((pinCount A : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by phase_eval) (natB (by omega) hVals)
  exact preEq (hb aX) (by simp [wideArgs,widths,List.append_assoc]) (fun _ h => h)
  omega
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
