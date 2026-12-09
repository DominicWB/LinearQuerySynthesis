import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.Loc
set_option autoImplicit false

namespace LinearQuerySynthesis.RandomSubcubic.W5bgF

open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

def pairEnv (W n aE len v₁ k₁ v₂ k₂ pad z : ℕ) : List ℤ :=
  [(W : ℤ), (n : ℤ), (aE : ℤ), (len : ℤ), (v₁ : ℤ), (k₁ : ℤ), (v₂ : ℤ), (k₂ : ℤ), (pad : ℤ), (z : ℤ)]

def pairProg (TL : LProg) : LProg :=
  .seq (.loop (av 8) (outs [av 9])) (.seq
    ((locP TL).call 6 10 [av 0, av 1, av 2, av 3, av 4, av 5])
    ((locP TL).call 6 10 [av 0, av 1, av 2, av 3, av 6, av 7]))

def locWork (C W n len k : ℕ) : ℕ := 2 + 6*k + 7*(2*k) + C*(n+len+k+1)*(W+1)^2 + 10

private theorem flat_repeat {α : Type*} (z : ℤ) : ∀ l : List α,
    l.flatMap (fun _=>[z]) = List.replicate l.length z
  | [] => rfl
  | _::t => by simp [flat_repeat z t,List.replicate_succ]

theorem pair_pt {TL : LProg} {CL : ℕ}
    (hL : ∀ (Wd n : ℕ) (xs : List Refined.LX.LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TL 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((TwinLX.encLEs xs).length : ℤ), (aO : ℤ),
          (o.length : ℤ)] ∧ HeapAt m a (TwinLX.encLEs xs) ∧ HeapAt m aO (encPr o) ∧
          Refined.LX.LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (TwinLX.lpo Wd n xs)))
        (fun _ => CL * (n + (TwinLX.encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CL))
    (W n aE v₁ k₁ v₂ k₂ pad z : ℕ) (xs : List Refined.LX.LE)
    (Q : Mem → Prop) (hQ : HMono Q) (hE : ∀ m, Q m → HeapAt m aE (TwinLX.encLEs xs))
    (hok : Refined.LX.LLetsOK xs n) (hW : 1 ≤ W)
    (hv₁ : v₁ < n + xs.length) (hk₁ : k₁ ≤ W) (hv₂ : v₂ < n + xs.length) (hk₂ : k₂ ≤ W) :
    let len := (TwinLX.encLEs xs).length
    PT (pairProg TL) (pairEnv W n aE len v₁ k₁ v₂ k₂ pad z) Q
      (encL (List.replicate pad z ++ (RowL.prs v₁ k₁).map (TwinLX.lpo W n xs) ++
          (RowL.prs v₂ k₂).map (TwinLX.lpo W n xs)))
      (2+4*pad+(locWork CL W n len k₁+locWork CL W n len k₂)) CL := by
  intro len
  let E := pairEnv W n aE len v₁ k₁ v₂ k₂ pad z
  have hw : E.length = 10 := rfl
  have first := pt_call (L := E) (Q := Q)
    (loc_pt hL W n aE v₁ k₁ xs Q hQ hE hok hW hv₁ hk₁) [av 0,av 1,av 2,av 3,av 4,av 5]
    rfl (by simp [Atom.WS,hw]) (fun m hm => ⟨by simp [E,pairEnv,len,argVals,Atom.ev],hm⟩) (fun _ _ => rfl)
  have second := pt_call (L := E) (Q := Q)
    (loc_pt hL W n aE v₂ k₂ xs Q hQ hE hok hW hv₂ hk₂) [av 0,av 1,av 2,av 3,av 6,av 7]
    rfl (by simp [Atom.WS,hw]) (fun m hm => ⟨by simp [E,pairEnv,len,argVals,Atom.ev],hm⟩) (fun _ _ => rfl)
  have rep := pt_loop (L := E) (Q := Q) (av 8) (by simp [Atom.WS,hw]) rfl
    (C := pad) (by simp [Atom.ev,E,pairEnv]) hQ.stableM (body := outs [av 9])
    (by simp [LProg.WS,outs,Atom.WS,hw]) (fun _ => [(z:ℤ)]) (fun _ => 2) 0 (fun j _ => by
      have o := pt_outs (L := E++[(j:ℤ)]) (Q := Q) [av 9] (by simp [Atom.WS,hw])
      exact pt_mono (pt_eq o (by simp [Atom.ev,E,pairEnv])) (by simp) (by simp [argsLmax,Atom.lmax]))
  have h := pt_seq hQ.stableM rep (pt_seq hQ.stableM first second)
  rw [hw] at h
  refine pt_mono (pt_eq h ?_) ?_ ?_
  · simp [encL,List.map_append,List.append_assoc,flat_repeat]
  · simp [locWork,len,Nat.mul_comm]
  · simp [argsLmax,Atom.lmax]

end LinearQuerySynthesis.RandomSubcubic.W5bgF
