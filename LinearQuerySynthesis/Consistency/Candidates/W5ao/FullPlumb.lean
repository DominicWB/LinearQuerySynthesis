import LinearQuerySynthesis.Consistency.Candidates.W5ao.CompPfx
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin
open IBC IBC.LP IBC.LP.TW5
section
variable {decT rzT cOT : LProg}
  {d m g K s dimL b e E w V base z0 z1 w0 aU aP aR V' : ℕ} {Q0 : Mem→Prop}
  {vG vP vE vS0 vU vF ob : List ℤ} {nG W cells : ℕ}
  {Wd Wp We Ws Wu Wf Wr N C : ℕ}
set_option maxHeartbeats 600000 in
theorem fullP_pt (hQ0 : HMono Q0) (hW : W = w+b+(nG+nG)+4) (hcells : cells=d*d*4)
    (hvG : vG.length=nG*3) (hN : nG+(w+b+(nG+nG)+4)+(E+nG)+d*d*4+(nG+1)*cells+(d*d+d*d)+1≤N)
    (hD : PT decT [(m : ℤ), (g : ℤ), (K : ℤ), (aU : ℤ)] Q0 vG Wd ((N + 64).size + C))
    (hP : ∀ Q : Mem → Prop, HMono Q → PT powP [(m : ℤ)] Q vP Wp ((N + 64).size + C))
    (hE : ∀ (aG aPw : ℕ) (Q : Mem → Prop), HMono Q → (∀ mm, Q mm → HeapAt mm aG vG ∧ HeapAt mm aPw vP) →
      PT elpP [(d : ℤ), (m : ℤ), (nG : ℤ), (aG : ℤ), (aPw : ℤ), ((E + nG : ℕ) : ℤ)] Q vE We ((N + 64).size + C))
    (hS : ∀ Q : Mem → Prop, HMono Q → (∀ mm, Q mm → Q0 mm) →
      PT rzT [(cells : ℤ), (w0 : ℤ), (W : ℤ), (aP : ℤ)] Q vS0 Ws ((N + 64).size + C))
    (hU : ∀ Q : Mem→Prop, HMono Q → PT rangeP [(((nG+1)*cells:ℕ):ℤ),((d*d+d*d:ℕ):ℤ)] Q vU Wu ((N+64).size+C))
    (hF : ∀ (aE aS aUs : ℕ) (Q : Mem → Prop), HMono Q →
      (∀ mm, Q mm → HeapAt mm aE vE ∧ HeapAt mm aS (vS0 ++ [(z0 : ℤ), (z1 : ℤ)]) ∧ HeapAt mm aUs vU) →
      PT cOT [(W : ℤ), (cells : ℤ), (base : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ), (vE.length : ℤ), (aS : ℤ), (aUs : ℤ),
        (vU.length : ℤ)] Q vF Wf ((N + 64).size + C))
    (hR : ∀ (aF : ℕ) (Q : Mem→Prop), HMono Q → (∀ mm, Q mm → HeapAt mm aF vF) →
      PT rzT [((d*d+d*d:ℕ):ℤ),(W:ℤ),(V':ℤ),(aF:ℤ)] Q ob Wr ((N+64).size+C))
    :
    PT (fullP decT rzT cOT) (L0 d m g K s dimL b e E w V base z0 z1 w0 aU aP aR ++ [(V':ℤ)]) Q0 ob
      (8*(Wd+Wp+We+Ws+Wu+Wf)+Wr+180) ((N+64).size+C) := by
  let A : List ℤ := [(d : ℤ), (m : ℤ), (g : ℤ), (K : ℤ), (s : ℤ), (dimL : ℤ), (b : ℤ), (e : ℤ), (E : ℤ), (w : ℤ), (V : ℤ),
    (base : ℤ), (z0 : ℤ), (z1 : ℤ), (w0 : ℤ), (aU : ℤ), (aP : ℤ), (aR : ℤ), (V':ℤ)]
  change PT _ A _ _ _ _
  have hlit : ∀ B : ℕ, argsLmax [Atom.var 0] ≤ B := fun _=>by simp [argsLmax,Atom.lmax]
  refine pt_mono (W:=(8*Wd+(1+(1+(1+(1+(1+(8*Wp+(1+(8*We+(1+(1+(8*(Ws+4)+(1+(1+(1+(8*Wu+(8*Wf+Wr+10)+10))))+10)))+10))+10))))))+10)) ?_ (by omega) le_rfl
  unfold fullP
  -- the gate word
  refine pt_matB (by simp [A]) hQ0 (pt_callW hD [.var 1, .var 2, .var 3, .var 15] rfl rfl rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev, A]) (fun _ h => h) (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (fun aG => ?_)
  have hQ1 := hmono_ext hQ0 aG vG
  refine pt_bindC .div (.var 19) (.lit 3) (by simp [Atom.WS, A]) trivial (x := (nG : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, A, hvG]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 9) (.var 6) (by simp [Atom.WS, A]) (by simp [Atom.WS, A]) (x := ((w + b : ℕ) : ℤ))
    (N := N) (by simp [Atom.ev, Op.app, A]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 22) (.var 22) (by simp [Atom.WS, A]) (by simp [Atom.WS, A])
    (x := ((nG + nG : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, A]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 23) (.var 24) (by simp [Atom.WS, A]) (by simp [Atom.WS, A])
    (x := ((w + b + (nG + nG) : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, A])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 25) (.lit 4) (by simp [Atom.WS, A]) trivial (x := (W : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, A, hW]) (by simp only [Int.natAbs_natCast]; omega) ?_
  -- the powers
  refine pt_matB (by simp [A]) hQ1 (pt_callW (hP _ hQ1) [.var 1] rfl rfl (by simp [A]) (by simp [Atom.WS])
    (by simp [argVals, Atom.ev, A]) (fun _ h => h) (hlit _) le_rfl le_rfl) (fun aPw => ?_)
  have hQ2 := hmono_ext hQ1 aPw vP
  refine pt_bindC .add (.var 8) (.var 22) (by simp [Atom.WS, A]) (by simp [Atom.WS, A])
    (x := ((E + nG : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, A]) (by simp only [Int.natAbs_natCast]; omega) ?_
  -- the zeroed let-program
  refine pt_matB (by simp [A]) hQ2 (pt_callW (hE aG aPw _ hQ2 (fun mm hq => ⟨hq.1.2, hq.2⟩))
    [.var 0, .var 1, .var 22, .var 21, .var 29, .var 30] rfl rfl (by simp [A]) (by simp [Atom.WS])
    (by simp [argVals, Atom.ev, A]) (fun _ h => h) (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (fun aE => ?_)
  have hQ3 := hmono_ext hQ2 aE vE
  refine pt_bindC .mul (.var 0) (.var 0) (by simp [Atom.WS, A]) (by simp [Atom.WS, A])
    (x := ((d * d : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, A]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .mul (.var 34) (.lit 4) (by simp [Atom.WS, A]) trivial
    (x := (cells : ℤ)) (N := N) (by simp [Atom.ev, Op.app, A, hcells]) (by simp only [Int.natAbs_natCast]; omega) ?_
  -- the source table
  have hsrc : PT (.seq (rzT.call 4 36 [.var 35, .var 14, .var 26, .var 16]) (outs [.var 12, .var 13]))
      (A ++
        [(vG.length : ℤ), ((aG + vG.length : ℕ) : ℤ), (aG : ℤ)] ++ [(nG : ℤ)] ++ [((w + b : ℕ) : ℤ)] ++
        [((nG + nG : ℕ) : ℤ)] ++ [((w + b + (nG + nG) : ℕ) : ℤ)] ++ [(W : ℤ)] ++
        [(vP.length : ℤ), ((aPw + vP.length : ℕ) : ℤ), (aPw : ℤ)] ++ [((E + nG : ℕ) : ℤ)] ++
        [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [(cells : ℤ)])
      (fun mm => ((Q0 mm ∧ HeapAt mm aG vG) ∧ HeapAt mm aPw vP) ∧ HeapAt mm aE vE)
      (vS0 ++ [(z0 : ℤ), (z1 : ℤ)]) (Ws + 2 * 2) ((N + 64).size + C) := by
    refine pt_seqB hQ3 (pt_callW (hS _ hQ3 (fun mm hq => hq.1.1.1)) [.var 35, .var 14, .var 26, .var 16] rfl rfl
      (by simp [A]) (by simp [Atom.WS]) (by simp [argVals, Atom.ev, A]) (fun _ h => h)
      (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) ?_
    exact pt_mono (pt_eq (pt_outs [.var 12, .var 13] (by simp [Atom.WS, A])) (by simp [Atom.ev, A])) le_rfl
      (by simp [argsLmax, Atom.lmax])
  refine pt_matB (by simp [A]) hQ3 hsrc (fun aS => ?_)
  have hQ4 := hmono_ext hQ3 aS (vS0 ++ [(z0 : ℤ), (z1 : ℤ)])

  refine pt_bindC .add (.var 22) (.lit 1) (by simp [Atom.WS,A]) trivial (x:=((nG+1:ℕ):ℤ))
    (N:=N) (by simp [Atom.ev,Op.app,A]) (by simp only [Int.natAbs_natCast];omega) ?_
  refine pt_bindC .mul (.var 39) (.var 35) (by simp [Atom.WS,A]) (by simp [Atom.WS,A])
    (x:=(((nG+1)*cells:ℕ):ℤ)) (N:=N) (by simp [Atom.ev,Op.app,A])
    (by simp only [Int.natAbs_natCast];omega) ?_
  refine pt_bindC .add (.var 34) (.var 34) (by simp [Atom.WS,A]) (by simp [Atom.WS,A])
    (x:=((d*d+d*d:ℕ):ℤ)) (N:=N) (by simp [Atom.ev,Op.app,A]) (by simp only [Int.natAbs_natCast];omega) ?_
  refine pt_matB (k:=42) (WT:=Wu) (v:=vU) (by simp [A]) hQ4 ?_ (fun aUs=>?_)
  · apply pt_callW (dd:=42) (hU _ hQ4) [.var 40,.var 41] rfl rfl (by simp [A]) (by simp [Atom.WS])
      _ (fun _ h=>h) (by simp [argsLmax,Atom.lmax]) le_rfl le_rfl
    simp [argVals,Atom.ev,A]
  have hQ5 := hmono_ext hQ4 aUs vU
  refine pt_matB (k:=45) (WT:=Wf) (v:=vF) (by simp [A]) hQ5 ?_ (fun aF=>?_)
  · apply pt_callW (dd:=45) (hF aE aS aUs _ hQ5 (fun mm h=>⟨h.1.1.2,h.1.2,h.2⟩))
      [.var 26,.var 35,.var 11,.var 12,.var 13,.var 33,.var 31,.var 38,.var 44,.var 42] rfl rfl (by simp [A])
      (by simp [Atom.WS]) _ (fun _ h=>h) (by simp [argsLmax,Atom.lmax]) le_rfl le_rfl
    simp [argVals,Atom.ev,A]
  have hQ6:=hmono_ext hQ5 aF vF
  exact pt_callW (hR aF _ hQ6 (fun mm h=>h.2)) [.var 41,.var 26,.var 18,.var 47] rfl rfl (by simp [A])
    (by simp [Atom.WS]) (by simp [argVals,Atom.ev,A]) (fun _ h=>h) (by simp [argsLmax,Atom.lmax]) le_rfl le_rfl
end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin
