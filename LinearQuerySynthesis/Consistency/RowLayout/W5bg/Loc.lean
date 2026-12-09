import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.Facts
set_option autoImplicit false

/-! # One output word of a compiled let-program, cut to its first `K` bits -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bgF

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

/-- The pairs `(v, t)`, `t < K` (levels `v = 4`, `K = 5`, the counter at `6`). -/
def pairsP : LProg := .loop (av 5) (outs [av 4, av 6])

/-- One output word cut to `K` bits. -/
def locP (TL : LProg) : LProg :=
  matP 6 (shiftP pairsP 6 1) (TL.call 6 9 [av 0, av 1, av 2, av 3, av 8, av 5])

theorem encPr_prs (v K : ℕ) :
    encPr (RowL.prs v K) = (List.range K).flatMap (fun t : ℕ => [(v : ℤ), (t : ℤ)]) := by
  unfold encPr RowL.prs
  simp only [List.flatMap_map]


theorem encPr_prs_length (v K : ℕ) : (encPr (RowL.prs v K)).length = 2 * K := by
  rw [GateTwin.encPr_length]; simp [RowL.prs]

theorem pairs_pt (W n aE lE v K : ℕ) (Q : Mem → Prop) (hS : StableM Q) :
    PT pairsP [(W : ℤ), (n : ℤ), (aE : ℤ), (lE : ℤ), (v : ℤ), (K : ℤ)] Q (encPr (RowL.prs v K))
      (2 + 6 * K) 0 := by
  have h := pt_loop (L := [(W : ℤ), (n : ℤ), (aE : ℤ), (lE : ℤ), (v : ℤ), (K : ℤ)]) (Q := Q) (av 5)
    (by simp [Atom.WS]) (by simp [Atom.lmax]) (C := K) (by simp [Atom.ev]) hS
    (body := outs [av 4, av 6]) (by simp [LProg.WS, Atom.WS, outs])
    (fun t : ℕ => [(v : ℤ), (t : ℤ)]) (fun _ => 4) 0 (fun t _ => by
      have hO := pt_outs (L := [(W : ℤ), (n : ℤ), (aE : ℤ), (lE : ℤ), (v : ℤ), (K : ℤ)] ++ [(t : ℤ)])
        (Q := Q) [av 4, av 6] (by simp [Atom.WS])
      refine pt_mono (pt_eq hO ?_) (by simp) (by simp [argsLmax, Atom.lmax])
      simp [Atom.ev])
  refine pt_eq (pt_mono h ?_ le_rfl) (encPr_prs v K).symm
  simp; omega

theorem loc_pt {TL : LProg} {CL : ℕ}
    (hL : ∀ (Wd n : ℕ) (xs : List Refined.LX.LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TL 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((TwinLX.encLEs xs).length : ℤ), (aO : ℤ),
          (o.length : ℤ)] ∧ HeapAt m a (TwinLX.encLEs xs) ∧ HeapAt m aO (encPr o) ∧
          Refined.LX.LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (TwinLX.lpo Wd n xs)))
        (fun _ => CL * (n + (TwinLX.encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CL))
    (W n aE v K : ℕ) (xs : List Refined.LX.LE) (Q : Mem → Prop) (hQ : HMono Q)
    (hE : ∀ m, Q m → HeapAt m aE (TwinLX.encLEs xs)) (hok : Refined.LX.LLetsOK xs n) (hW : 1 ≤ W)
    (hv : v < n + xs.length) (hK : K ≤ W) :
    PT (locP TL) [(W : ℤ), (n : ℤ), (aE : ℤ), ((TwinLX.encLEs xs).length : ℤ), (v : ℤ), (K : ℤ)] Q
      (encL ((RowL.prs v K).map (TwinLX.lpo W n xs)))
      (2 + 6 * K + 7 * (2 * K) + CL * (n + (TwinLX.encLEs xs).length + K + 1) * (W + 1) ^ 2 + 10) CL := by
  have hP := pairs_pt W n aE (TwinLX.encLEs xs).length v K Q hQ.stableM
  have hM := pt_mat hQ hP (fun a => by
    have h := pt_call (L := [(W : ℤ), (n : ℤ), (aE : ℤ), ((TwinLX.encLEs xs).length : ℤ), (v : ℤ), (K : ℤ)] ++
        [((encPr (RowL.prs v K)).length : ℤ), ((a + (encPr (RowL.prs v K)).length : ℕ) : ℤ), (a : ℤ)])
      (Q := fun m => Q m ∧ HeapAt m a (encPr (RowL.prs v K)))
      (hL W n xs (RowL.prs v K) aE a) [av 0, av 1, av 2, av 3, av 8, av 5] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, RowL.prs], hE m hm.1, hm.2, hok, hW, fun q hq => by
        simp only [RowL.prs, List.mem_map, List.mem_range] at hq
        obtain ⟨t, ht, rfl⟩ := hq
        exact ⟨hv, by omega⟩⟩)
      (fun _ _ => rfl)
    have e9 : ([(W : ℤ), (n : ℤ), (aE : ℤ), ((TwinLX.encLEs xs).length : ℤ), (v : ℤ), (K : ℤ)] ++
        [((encPr (RowL.prs v K)).length : ℤ), ((a + (encPr (RowL.prs v K)).length : ℕ) : ℤ),
          (a : ℤ)]).length = 9 := rfl
    rw [e9] at h
    have hl : (RowL.prs v K).length = K := by simp [RowL.prs]
    rw [hl] at h
    exact pt_mono h le_rfl (max_le le_rfl (by simp [argsLmax, Atom.lmax])))
  have e6 : [(W : ℤ), (n : ℤ), (aE : ℤ), ((TwinLX.encLEs xs).length : ℤ), (v : ℤ), (K : ℤ)].length = 6 := rfl
  rw [e6, encPr_prs_length] at hM
  exact pt_mono hM le_rfl (by simp)

end W5bgF

end RandomSubcubic

end LinearQuerySynthesis
