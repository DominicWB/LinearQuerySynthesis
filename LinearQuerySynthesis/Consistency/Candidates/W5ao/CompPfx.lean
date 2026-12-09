import LinearQuerySynthesis.Consistency.Candidates.W5ao.CompDefs
set_option autoImplicit false

/-!
`pfx_pt`: given the twins of the eight calls (each at its own arguments, from any heap that holds its
inputs), the prefix builds their outputs on the heap and runs the continuation with the environment
and heap facts the continuation reads (`hcont`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5

theorem pt_matB {T body : LProg} {L : List ℤ} {Q : Mem → Prop} {v ob : List ℤ} {WT Wb B k : ℕ}
    (hk : L.length = k) (hQ : HMono Q) (hT : PT T L Q v WT B)
    (hb : ∀ h0 : ℕ, PT body (L ++ [(v.length : ℤ), ((h0 + v.length : ℕ) : ℤ), (h0 : ℤ)])
      (fun m => Q m ∧ HeapAt m h0 v) ob Wb B) :
    PT (mat k T body) L Q ob (8 * WT + Wb + 10) B := by
  subst hk
  exact pt_mono (pt_mat hQ hT hb) le_rfl (max_le le_rfl le_rfl)

theorem hmono_ext {Q : Mem → Prop} (hQ : HMono Q) (a : ℕ) (v : List ℤ) :
    HMono (fun m => Q m ∧ HeapAt m a v) := hmono_and hQ (hmono_heapAt a v)

/-- The candidate's parameters. -/
def L0 (d m g K s dimL b e E w V base z0 z1 w0 aU aP aR : ℕ) : List ℤ :=
  [(d : ℤ), (m : ℤ), (g : ℤ), (K : ℤ), (s : ℤ), (dimL : ℤ), (b : ℤ), (e : ℤ), (E : ℤ), (w : ℤ), (V : ℤ),
    (base : ℤ), (z0 : ℤ), (z1 : ℤ), (w0 : ℤ), (aU : ℤ), (aP : ℤ), (aR : ℤ)]

section Pfx

variable {decT rzT cLT cOT cont : LProg}
  {d m g K s dimL b e E w V base z0 z1 w0 aU aP aR : ℕ} {Q0 : Mem → Prop}
  {vG vP vE vS0 vZ vU vF vC ob : List ℤ} {nG nZ W cells : ℕ}
  {Wd Wp We Ws Wz Wu Wf Wcc Wc N C : ℕ}

/-- **The prefix.** -/
theorem pfx_pt (hQ0 : HMono Q0) (hW : W = w + b + (nG + nG) + 4) (hcells : cells = d * d * 4)
    (hvG : vG.length = nG * 3) (hvZ : vZ.length = nZ * 3)
    (hN : nG + (w + b + (nG + nG) + 4) + (E + nG) + d * d * 4 + (s * s + s * s) + b + (base + nZ) ≤ N)
    (hD : PT decT [(m : ℤ), (g : ℤ), (K : ℤ), (aU : ℤ)] Q0 vG Wd ((N + 64).size + C))
    (hP : ∀ Q : Mem → Prop, HMono Q → PT powP [(m : ℤ)] Q vP Wp ((N + 64).size + C))
    (hE : ∀ (aG aPw : ℕ) (Q : Mem → Prop), HMono Q → (∀ mm, Q mm → HeapAt mm aG vG ∧ HeapAt mm aPw vP) →
      PT elpP [(d : ℤ), (m : ℤ), (nG : ℤ), (aG : ℤ), (aPw : ℤ), ((E + nG : ℕ) : ℤ)] Q vE We ((N + 64).size + C))
    (hS : ∀ Q : Mem → Prop, HMono Q → (∀ mm, Q mm → Q0 mm) →
      PT rzT [(cells : ℤ), (w0 : ℤ), (W : ℤ), (aP : ℤ)] Q vS0 Ws ((N + 64).size + C))
    (hZ : ∀ (aE aS : ℕ) (Q : Mem → Prop), HMono Q →
      (∀ mm, Q mm → HeapAt mm aE vE ∧ HeapAt mm aS (vS0 ++ [(z0 : ℤ), (z1 : ℤ)])) →
      PT cLT [(W : ℤ), (cells : ℤ), (base : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ), (vE.length : ℤ), (aS : ℤ)] Q vZ Wz
        ((N + 64).size + C))
    (hU : ∀ Q : Mem → Prop, HMono Q → (∀ mm, Q mm → Q0 mm) →
      PT slotP [(s : ℤ), (d : ℤ), (nG : ℤ), (dimL : ℤ), (aR : ℤ)] Q vU Wu ((N + 64).size + C))
    (hF : ∀ (aE aS aUs : ℕ) (Q : Mem → Prop), HMono Q →
      (∀ mm, Q mm → HeapAt mm aE vE ∧ HeapAt mm aS (vS0 ++ [(z0 : ℤ), (z1 : ℤ)]) ∧ HeapAt mm aUs vU) →
      PT cOT [(W : ℤ), (cells : ℤ), (base : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ), (vE.length : ℤ), (aS : ℤ), (aUs : ℤ),
        (vU.length : ℤ)] Q vF Wf ((N + 64).size + C))
    (hC : ∀ (aF : ℕ) (Q : Mem → Prop), HMono Q → (∀ mm, Q mm → HeapAt mm aF vF) →
      PT sarP [((s * s + s * s : ℕ) : ℤ), (W : ℤ), ((b - e : ℕ) : ℤ), (aF : ℤ)] Q vC Wcc ((N + 64).size + C))
    (hcont : ∀ (Lx : List ℤ) (Qx : Mem → Prop) (aZ aC : ℕ), Lx.length = 55 →
      (∀ i < 18, Lx.getD i 0 = (L0 d m g K s dimL b e E w V base z0 z1 w0 aU aP aR).getD i 0) →
      Lx.getD 25 0 = (W : ℤ) → Lx.getD 40 0 = (aZ : ℤ) → Lx.getD 41 0 = (nZ : ℤ) → Lx.getD 53 0 = (aC : ℤ) →
      Lx.getD 54 0 = ((base + nZ : ℕ) : ℤ) → HMono Qx → (∀ mm, Qx mm → HeapAt mm aZ vZ ∧ HeapAt mm aC vC) →
      PT cont Lx Qx ob Wc ((N + 64).size + C)) :
    PT (pfx decT rzT cLT cOT cont) (L0 d m g K s dimL b e E w V base z0 z1 w0 aU aP aR) Q0 ob
      (8 * (Wd + Wp + We + Ws + Wz + Wu + Wf + Wcc) + 200 + Wc) ((N + 64).size + C) := by
  have hlit : ∀ B : ℕ, argsLmax [Atom.var 0] ≤ B := fun _ => by simp [argsLmax, Atom.lmax]
  refine pt_mono (W := 8 * Wd + (1 + (1 + (1 + (1 + (1 + (8 * Wp + (1 + (8 * We + (1 + (1 + (8 * (Ws + 2 * 2) + (8 * Wz + (1 + (8 * Wu + (8 * Wf + (1 + (1 + (1 + (8 * Wcc + (1 + Wc) + 10)))) + 10) + 10)) + 10) + 10))) + 10)) + 10)))))) + 10) ?_ (by omega) le_rfl
  unfold pfx
  -- the gate word
  refine pt_matB (by simp [L0]) hQ0 (pt_callW hD [.var 1, .var 2, .var 3, .var 15] rfl rfl rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev, L0]) (fun _ h => h) (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (fun aG => ?_)
  have hQ1 := hmono_ext hQ0 aG vG
  refine pt_bindC .div (.var 18) (.lit 3) (by simp [Atom.WS, L0]) trivial (x := (nG : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, L0, hvG]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 9) (.var 6) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0]) (x := ((w + b : ℕ) : ℤ))
    (N := N) (by simp [Atom.ev, Op.app, L0]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 21) (.var 21) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0])
    (x := ((nG + nG : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 22) (.var 23) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0])
    (x := ((w + b + (nG + nG) : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 24) (.lit 4) (by simp [Atom.WS, L0]) trivial (x := (W : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, L0, hW]) (by simp only [Int.natAbs_natCast]; omega) ?_
  -- the powers
  refine pt_matB (by simp [L0]) hQ1 (pt_callW (hP _ hQ1) [.var 1] rfl rfl (by simp [L0]) (by simp [Atom.WS])
    (by simp [argVals, Atom.ev, L0]) (fun _ h => h) (hlit _) le_rfl le_rfl) (fun aPw => ?_)
  have hQ2 := hmono_ext hQ1 aPw vP
  refine pt_bindC .add (.var 8) (.var 21) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0])
    (x := ((E + nG : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0]) (by simp only [Int.natAbs_natCast]; omega) ?_
  -- the zeroed let-program
  refine pt_matB (by simp [L0]) hQ2 (pt_callW (hE aG aPw _ hQ2 (fun mm hq => ⟨hq.1.2, hq.2⟩))
    [.var 0, .var 1, .var 21, .var 20, .var 28, .var 29] rfl rfl (by simp [L0]) (by simp [Atom.WS])
    (by simp [argVals, Atom.ev, L0]) (fun _ h => h) (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (fun aE => ?_)
  have hQ3 := hmono_ext hQ2 aE vE
  refine pt_bindC .mul (.var 0) (.var 0) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0])
    (x := ((d * d : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .mul (.var 33) (.lit 4) (by simp [Atom.WS, L0]) trivial
    (x := (cells : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0, hcells]) (by simp only [Int.natAbs_natCast]; omega) ?_
  -- the source table
  have hsrc : PT (.seq (rzT.call 4 35 [.var 34, .var 14, .var 25, .var 16]) (outs [.var 12, .var 13]))
      (L0 d m g K s dimL b e E w V base z0 z1 w0 aU aP aR ++
        [(vG.length : ℤ), ((aG + vG.length : ℕ) : ℤ), (aG : ℤ)] ++ [(nG : ℤ)] ++ [((w + b : ℕ) : ℤ)] ++
        [((nG + nG : ℕ) : ℤ)] ++ [((w + b + (nG + nG) : ℕ) : ℤ)] ++ [(W : ℤ)] ++
        [(vP.length : ℤ), ((aPw + vP.length : ℕ) : ℤ), (aPw : ℤ)] ++ [((E + nG : ℕ) : ℤ)] ++
        [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [(cells : ℤ)])
      (fun mm => ((Q0 mm ∧ HeapAt mm aG vG) ∧ HeapAt mm aPw vP) ∧ HeapAt mm aE vE)
      (vS0 ++ [(z0 : ℤ), (z1 : ℤ)]) (Ws + 2 * 2) ((N + 64).size + C) := by
    refine pt_seqB hQ3 (pt_callW (hS _ hQ3 (fun mm hq => hq.1.1.1)) [.var 34, .var 14, .var 25, .var 16] rfl rfl
      (by simp [L0]) (by simp [Atom.WS]) (by simp [argVals, Atom.ev, L0]) (fun _ h => h)
      (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) ?_
    exact pt_mono (pt_eq (pt_outs [.var 12, .var 13] (by simp [Atom.WS, L0])) (by simp [Atom.ev, L0])) le_rfl
      (by simp [argsLmax, Atom.lmax])
  refine pt_matB (by simp [L0]) hQ3 hsrc (fun aS => ?_)
  have hQ4 := hmono_ext hQ3 aS (vS0 ++ [(z0 : ℤ), (z1 : ℤ)])
  -- the zeroed word circuit
  refine pt_matB (by simp [L0]) hQ4 (pt_callW (hZ aE aS _ hQ4 (fun mm hq => ⟨hq.1.2, hq.2⟩))
    [.var 25, .var 34, .var 11, .var 12, .var 13, .var 32, .var 30, .var 37] rfl rfl (by simp [L0])
    (by simp [Atom.WS]) (by simp [argVals, Atom.ev, L0]) (fun _ h => h) (by simp [argsLmax, Atom.lmax])
    le_rfl le_rfl) (fun aZ => ?_)
  have hQ5 := hmono_ext hQ4 aZ vZ
  refine pt_bindC .div (.var 38) (.lit 3) (by simp [Atom.WS, L0]) trivial (x := (nZ : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, L0, hvZ]) (by simp only [Int.natAbs_natCast]; omega) ?_
  -- the corner variables
  refine pt_matB (by simp [L0]) hQ5 (pt_callW (hU _ hQ5 (fun mm hq => hq.1.1.1.1.1)) [.var 4, .var 0, .var 21, .var 5, .var 17]
    rfl rfl (by simp [L0]) (by simp [Atom.WS]) (by simp [argVals, Atom.ev, L0]) (fun _ h => h)
    (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (fun aUs => ?_)
  have hQ6 := hmono_ext hQ5 aUs vU
  -- their words
  refine pt_matB (by simp [L0]) hQ6 (pt_callW (hF aE aS aUs _ hQ6 (fun mm hq => ⟨hq.1.1.1.2, hq.1.1.2, hq.2⟩))
    [.var 25, .var 34, .var 11, .var 12, .var 13, .var 32, .var 30, .var 37, .var 44, .var 42] rfl rfl
    (by simp [L0]) (by simp [Atom.WS]) (by simp [argVals, Atom.ev, L0]) (fun _ h => h)
    (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (fun aF => ?_)
  have hQ7 := hmono_ext hQ6 aF vF
  refine pt_bindC .monus (.var 6) (.var 7) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0])
    (x := ((b - e : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .mul (.var 4) (.var 4) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0])
    (x := ((s * s : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindC .add (.var 49) (.var 49) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0])
    (x := ((s * s + s * s : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  -- the shifted corner words
  refine pt_matB (by simp [L0]) hQ7 (pt_callW (hC aF _ hQ7 (fun mm hq => hq.2)) [.var 50, .var 25, .var 48, .var 47] rfl rfl
    (by simp [L0]) (by simp [Atom.WS]) (by simp [argVals, Atom.ev, L0]) (fun _ h => h)
    (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (fun aC => ?_)
  have hQ8 := hmono_ext hQ7 aC vC
  refine pt_bindC .add (.var 11) (.var 41) (by simp [Atom.WS, L0]) (by simp [Atom.WS, L0])
    (x := ((base + nZ : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, L0]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine hcont _ _ aZ aC (by simp [L0]) (fun i hi => ?_) (by simp [L0]) (by simp [L0]) (by simp [L0])
    (by simp [L0]) (by simp [L0]) hQ8 (fun mm hq => ⟨hq.1.1.1.2, hq.2⟩)
  simp only [List.append_assoc]
  exact getD_append_lt (by simp [L0]; omega)

end Pfx

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
