import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.Prefix

set_option autoImplicit false

/-!
# The prefix as a pinned twin

`phPre_PT`: for every body that is a pinned twin at depth 84 on `X84` and `P84` (for all heap addresses
the prefix creates), `phPre TF TL TAg body` is a pinned twin from the 33 plan arguments and `PlanHeap`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords RecordColumn RecordColumn.Arrays

/-- The largest number the prefix binds. -/
def BIGp {P : Shape} {d : ℕ} (G : Plan P d) : ℕ :=
  G.base + G.floorsG.length + (G.D + 1) * nsizeN G + 2 * pwN G + (pcodeN G).length + 1

theorem phPre_PT {TF TL TAg : LProg} {cF jF CL CA : ℕ}
    (hF : ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
      IsTwin TF 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
          PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
        (fun _ _ => encGtL G.floorsG) (fun _ => planWork G wa wz cF jF) (fun _ => planFit G wa wz cF jF))
    (hL : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TL 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CL * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CL))
    (hAg : ∀ W prec b : ℕ, IsTwin TAg 3 (fun xs _ => xs = [(W : ℤ), (prec : ℤ), (b : ℤ)])
      (fun _ _ => TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e))
      (fun _ => CA * (prec + b + 1) ^ 4) (fun _ => CA * (prec + b + 1)))
    {P : Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ)
    (BF : ℕ) (hB1 : planFit G wa wz cF jF ≤ BF) (hB2 : CL ≤ BF) (hB3 : CA * (G.prec + G.bB + 1) ≤ BF)
    (hB4 : 6 ≤ BF) (hB5 : (BIGp G).size ≤ BF)
    {body : LProg} {o : List ℤ} {Wb : ℕ}
    (hb : ∀ hF aF h1 a1 h2 a2 h3 a3 h4 a4 : ℕ,
      PT body 84 (X84 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4)
        (P84 G wa wz aA aZ aR aT aL aRR aDR aCR aF a1 a2 a3 a4) o Wb BF) :
    PT (phPre TF TL TAg body) 33 (planArgs G wa wz aA aZ aR aT aL aRR aDR aCR)
      (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) o
      (200 + planWork G wa wz cF jF + 7 * (encGtL G.floorsG).length + CL * 14 * (pwN G + 1) ^ 2 +
        7 * (encGtL (ncodeN G)).length + CA * (G.prec + G.bB + 1) ^ 4 + 7 * (angN G).length +
        CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 + 7 * (encGtL (pcodeN G)).length + Wb) BF := by
  have hbig : ∀ (v Z : ℕ), v ≤ BIGp G → BF ≤ Z → ((v : ℤ)).natAbs < 2 ^ Z :=
    fun v Z hv hZ => natAbs_lt_of_size (by positivity) (by exact_mod_cast hv) (by omega)
  have hbigl : ∀ (Z : ℕ), BF ≤ Z → BIGp G < 2 ^ Z := fun Z hZ => lt_of_size le_rfl (by omega)
  have hBF2 : 2 ≤ BF := by omega
  have hP0 := planHeap_hmp G wa wz aA aZ aR aT aL aRR aDR aCR
  have hpw : pwN G = 2 * G.w + (G.prec + 3) * (G.bB + 1) + 10 := rfl
  have hw : G.w = mmN G + G.L * (G.n + mmN G + 2) + 3 := rfl
  have hmm : mmN G = 17 * (G.n + G.e + G.va + G.vz + 1 + G.n + G.e + 1) := rfl
  have hns : nsizeN G = pwN G + (ncodeN G).length + 1 := rfl
  have hps : psizeN G = 2 * pwN G + (pcodeN G).length + 1 := rfl
  have hbigd : BIGp G = G.base + G.floorsG.length + (G.D * nsizeN G + nsizeN G) + 2 * pwN G +
      (pcodeN G).length + 1 := by rw [BIGp]; ring
  have hpw1 : 1 ≤ pwN G := by omega
  -- the last chain
  have h8 : ∀ hF aF h1 a1 h2 a2 h3 a3 h4 a4 : ℕ,
      PT (chain ppSS4 body) 80 (X80 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4)
        (P84 G wa wz aA aZ aR aT aL aRR aDR aCR aF a1 a2 a3 a4) o (cCost ppSS4 + Wb) BF := by
    intro hF aF h1 a1 h2 a2 h3 a3 h4 a4
    refine PT.chain (hb hF aF h1 a1 h2 a2 h3 a3 h4 a4) (by simp [ppSS4, cWS, Stp.WS, Atom.WS])
      (fun m _ => env84 G _ _ _ _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _) (fun Z m _ hZ _ _ => ?_)
    refine cOK_of_env _ _ (by simp [ppSS4]) ?_
    rw [env84]
    have e : (X84 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4).drop
        (X80 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4).length =
        encL [(pcodeN G).length, 2 * pwN G, 2 * pwN G + (pcodeN G).length, psizeN G] := by
      rw [X84, List.drop_left]; rfl
    rw [e]
    refine natAbs_encL _ (fun v hv => ?_) (hbigl Z hZ)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  -- the phase block's circuit
  have h7 : ∀ hF aF h1 a1 h2 a2 h3 a3 : ℕ,
      PT (matP 77 (shiftP (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77 1) (chain ppSS4 body)) 77
        (X74 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 ++ [((angN G).length : ℤ), (h3 : ℤ), (a3 : ℤ)])
        (fun m => (((PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) ∧
          HeapAt m a1 (TwinLX.encLEs (negE.map Refined.LX.LE.e))) ∧ HeapAt m a2 (encGtL (ncodeN G))) ∧
          HeapAt m a3 (angN G)) o
        (CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 + 7 * (encGtL (pcodeN G)).length +
          (cCost ppSS4 + Wb) + 10) BF := by
    intro hF aF h1 a1 h2 a2 h3 a3
    have hc : PT (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77
        (X74 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 ++ [((angN G).length : ℤ), (h3 : ℤ), (a3 : ℤ)])
        (fun m => (((PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) ∧
          HeapAt m a1 (TwinLX.encLEs (negE.map Refined.LX.LE.e))) ∧ HeapAt m a2 (encGtL (ncodeN G))) ∧
          HeapAt m a3 (angN G)) (encGtL (pcodeN G)) (CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2) BF :=
      PT.call (hL (pwN G) 2 (AngC.Ang (pwN G) G.prec G.bB 0 1 2) a3) _ rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, X74, X69, X63, X58, planArgs, angN], hm.2,
          AngC.Ang_ok _ _ _ (by decide) (by decide), hpw1⟩) _ (fun _ _ => rfl) _ BF le_rfl
        (by simp [TW5.argsLmax, Atom.lmax]; omega)
    exact PT.letB (hmp_and (hmp_and (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _))
      (hmp_heapAt _ _)) hc (fun h4 a4 => h8 hF aF h1 a1 h2 a2 h3 a3 h4 a4)
  -- the angle block's encoding
  have h6 : ∀ hF aF h1 a1 h2 a2 : ℕ,
      PT (matP 74 (shiftP (TAg.call 3 74 [.var 55, .var 13, .var 14]) 74 1)
          (matP 77 (shiftP (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77 1) (chain ppSS4 body))) 74
        (X74 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2)
        (fun m => ((PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) ∧
          HeapAt m a1 (TwinLX.encLEs (negE.map Refined.LX.LE.e))) ∧ HeapAt m a2 (encGtL (ncodeN G))) o
        (CA * (G.prec + G.bB + 1) ^ 4 + 7 * (angN G).length + (CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 +
          7 * (encGtL (pcodeN G)).length + (cCost ppSS4 + Wb) + 10) + 10) BF := by
    intro hF aF h1 a1 h2 a2
    have hc : PT (TAg.call 3 74 [.var 55, .var 13, .var 14]) 74 (X74 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2)
        (fun m => ((PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) ∧
          HeapAt m a1 (TwinLX.encLEs (negE.map Refined.LX.LE.e))) ∧ HeapAt m a2 (encGtL (ncodeN G)))
        (angN G) (CA * (G.prec + G.bB + 1) ^ 4) BF :=
      PT.call (hAg (pwN G) G.prec G.bB) _ rfl (by simp [Atom.WS])
        (fun m _ => by simp [argVals, Atom.ev, X74, X69, X63, X58, planArgs]) _ (fun _ _ => rfl) _ BF le_rfl
        (by simp [TW5.argsLmax, Atom.lmax]; omega)
    exact PT.letB (hmp_and (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)) hc
      (fun h3 a3 => h7 hF aF h1 a1 h2 a2 h3 a3)
  -- `mid`
  have h5 : ∀ hF aF h1 a1 h2 a2 : ℕ,
      PT (chain ppSS3 (matP 74 (shiftP (TAg.call 3 74 [.var 55, .var 13, .var 14]) 74 1)
          (matP 77 (shiftP (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77 1) (chain ppSS4 body)))) 69
        (X69 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2)
        (fun m => ((PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) ∧
          HeapAt m a1 (TwinLX.encLEs (negE.map Refined.LX.LE.e))) ∧ HeapAt m a2 (encGtL (ncodeN G))) o
        (cCost ppSS3 + (CA * (G.prec + G.bB + 1) ^ 4 + 7 * (angN G).length +
          (CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 + 7 * (encGtL (pcodeN G)).length + (cCost ppSS4 + Wb) +
            10) + 10)) BF := by
    intro hF aF h1 a1 h2 a2
    refine PT.chain (h6 hF aF h1 a1 h2 a2) (by simp [ppSS3, cWS, Stp.WS, Atom.WS])
      (fun m _ => env74 G _ _ _ _ _ _ _ _ _ _ m _ _ _ _ _ _) (fun Z m _ hZ _ _ => ?_)
    refine cOK_of_env _ _ (by simp [ppSS3]) ?_
    rw [env74]
    have e : (X74 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2).drop
        (X69 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2).length =
        encL [(ncodeN G).length, pwN G + (ncodeN G).length, nsizeN G, G.D * nsizeN G,
          ColumnWords.mid G.L P.k G.w G.prec G.bB G.base₁] := by
      rw [X74, List.drop_left]; rfl
    rw [e]
    have hmid : ColumnWords.mid G.L P.k G.w G.prec G.bB G.base₁ = G.base + G.floorsG.length + G.D * nsizeN G := by
      simp only [ColumnWords.mid, negOp_size, Plan.base₁, Plan.D, nsizeN, ncodeN, pwN]
    refine natAbs_encL _ (fun v hv => ?_) (hbigl Z hZ)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
  -- `negE`'s circuit
  have h4 : ∀ hF aF h1 a1 : ℕ, PT (matP 66 (shiftP (TL.call 4 66 [.var 55, .lit 1, .var 65, .var 63]) 66 1)
        (chain ppSS3 (matP 74 (shiftP (TAg.call 3 74 [.var 55, .var 13, .var 14]) 74 1)
          (matP 77 (shiftP (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77 1) (chain ppSS4 body))))) 66
        (X63 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF ++
          [((TwinLX.encLEs (negE.map Refined.LX.LE.e)).length : ℤ), (h1 : ℤ), (a1 : ℤ)])
        (fun m => (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) ∧
          HeapAt m a1 (TwinLX.encLEs (negE.map Refined.LX.LE.e))) o
        (CL * (1 + (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length + 1) * (pwN G + 1) ^ 2 +
          7 * (encGtL (ncodeN G)).length + (cCost ppSS3 + (CA * (G.prec + G.bB + 1) ^ 4 + 7 * (angN G).length +
          (CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 + 7 * (encGtL (pcodeN G)).length + (cCost ppSS4 + Wb) +
            10) + 10)) + 10) BF := by
    intro hF aF h1 a1
    have hc : PT (TL.call 4 66 [.var 55, .lit 1, .var 65, .var 63]) 66
        (X63 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF ++
          [((TwinLX.encLEs (negE.map Refined.LX.LE.e)).length : ℤ), (h1 : ℤ), (a1 : ℤ)])
        (fun m => (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) ∧
          HeapAt m a1 (TwinLX.encLEs (negE.map Refined.LX.LE.e))) (encGtL (ncodeN G))
        (CL * (1 + (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length + 1) * (pwN G + 1) ^ 2) BF :=
      PT.call (hL (pwN G) 1 negE a1) _ rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, X63, X58, planArgs], hm.2, negE_ok, hpw1⟩) _ (fun _ _ => rfl)
        _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
    exact PT.letB (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)) hc
      (fun h2 a2 => h5 hF aF h1 a1 h2 a2)
  -- `negE`'s encoding
  have h3 : ∀ hF aF : ℕ, PT (matP 63 (shiftP (outsP negEncA) 63 1)
        (matP 66 (shiftP (TL.call 4 66 [.var 55, .lit 1, .var 65, .var 63]) 66 1)
          (chain ppSS3 (matP 74 (shiftP (TAg.call 3 74 [.var 55, .var 13, .var 14]) 74 1)
            (matP 77 (shiftP (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77 1) (chain ppSS4 body)))))) 63
        (X63 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF)
        (fun m => PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) o
        (2 * negEncA.length + 7 * (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length +
          (CL * (1 + (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length + 1) * (pwN G + 1) ^ 2 +
          7 * (encGtL (ncodeN G)).length + (cCost ppSS3 + (CA * (G.prec + G.bB + 1) ^ 4 + 7 * (angN G).length +
          (CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 + 7 * (encGtL (pcodeN G)).length + (cCost ppSS4 + Wb) +
            10) + 10)) + 10) + 10) BF := by
    intro hF aF
    exact PT.letB (hmp_and hP0 (hmp_heapAt _ _))
      (PT.outs negEncA (by simp [negEncA, Atom.WS]) BF (by simp [negEncA, Atom.lmax]; omega) _ (negEnc_eq _))
      (fun h1 a1 => h4 hF aF h1 a1)
  -- `base₁`
  have h2 : ∀ hF aF : ℕ, PT (chain ppSS2 (matP 63 (shiftP (outsP negEncA) 63 1)
        (matP 66 (shiftP (TL.call 4 66 [.var 55, .lit 1, .var 65, .var 63]) 66 1)
          (chain ppSS3 (matP 74 (shiftP (TAg.call 3 74 [.var 55, .var 13, .var 14]) 74 1)
            (matP 77 (shiftP (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77 1) (chain ppSS4 body))))))) 61
        (X58 G wa wz aA aZ aR aT aL aRR aDR aCR ++ [((encGtL G.floorsG).length : ℤ), (hF : ℤ), (aF : ℤ)])
        (fun m => PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) o
        (cCost ppSS2 + (2 * negEncA.length + 7 * (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length +
          (CL * (1 + (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length + 1) * (pwN G + 1) ^ 2 +
          7 * (encGtL (ncodeN G)).length + (cCost ppSS3 + (CA * (G.prec + G.bB + 1) ^ 4 + 7 * (angN G).length +
          (CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 + 7 * (encGtL (pcodeN G)).length + (cCost ppSS4 + Wb) +
            10) + 10)) + 10) + 10)) BF := by
    intro hF aF
    refine PT.chain (h3 hF aF) (by simp [ppSS2, cWS, Stp.WS, Atom.WS])
      (fun m _ => env63 G _ _ _ _ _ _ _ _ _ _ m _ _) (fun Z m _ hZ _ _ => ?_)
    refine cOK_of_env _ _ (by simp [ppSS2]) ?_
    rw [env63]
    have e : (X63 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF).drop
        (X58 G wa wz aA aZ aR aT aL aRR aDR aCR ++ [((encGtL G.floorsG).length : ℤ), (hF : ℤ), (aF : ℤ)]).length =
        encL [G.floorsG.length, G.base₁] := by
      rw [X63, List.drop_left]; rfl
    rw [e]
    refine natAbs_encL _ (fun v hv => ?_) (hbigl Z hZ)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> (try simp only [Plan.base₁]) <;> omega
  -- `G.floorsG`
  have h1 : PT (matP 58 (shiftP (TF.call 33 58 (idArgs 33)) 58 1) (chain ppSS2 (matP 63 (shiftP (outsP negEncA) 63 1)
        (matP 66 (shiftP (TL.call 4 66 [.var 55, .lit 1, .var 65, .var 63]) 66 1)
          (chain ppSS3 (matP 74 (shiftP (TAg.call 3 74 [.var 55, .var 13, .var 14]) 74 1)
            (matP 77 (shiftP (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77 1) (chain ppSS4 body)))))))) 58
        (X58 G wa wz aA aZ aR aT aL aRR aDR aCR) (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) o
        (planWork G wa wz cF jF + 7 * (encGtL G.floorsG).length + (cCost ppSS2 + (2 * negEncA.length +
          7 * (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length +
          (CL * (1 + (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length + 1) * (pwN G + 1) ^ 2 +
          7 * (encGtL (ncodeN G)).length + (cCost ppSS3 + (CA * (G.prec + G.bB + 1) ^ 4 + 7 * (angN G).length +
          (CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 + 7 * (encGtL (pcodeN G)).length + (cCost ppSS4 + Wb) +
            10) + 10)) + 10) + 10)) + 10) BF := by
    have hc : PT (TF.call 33 58 (idArgs 33)) 58 (X58 G wa wz aA aZ aR aT aL aRR aDR aCR)
        (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) (encGtL G.floorsG) (planWork G wa wz cF jF) BF :=
      PT.call (hF P d G wa wz aA aZ aR aT aL aRR aDR aCR) (idArgs 33) (idArgs_length 33) (idArgs_ws (e := 25))
        (fun m hm => ⟨argVals_idArgs (planArgs_length G _ _ _ _ _ _ _ _ _ _), hm⟩) _ (fun _ _ => rfl) _ BF le_rfl
        (by rw [argsLmax_idArgs]; simpa using hB1)
    exact PT.letB hP0 hc (fun hF aF => h2 hF aF)
  have h0 := PT.chain (X' := X58 G wa wz aA aZ aR aT aL aRR aDR aCR) h1 (by simp [ppSS1, cWS, Stp.WS, Atom.WS])
    (fun m _ => env58 G _ _ _ _ _ _ _ _ _ _ m) (fun Z m _ hZ _ _ => by
      refine cOK_of_env _ _ (by simp [ppSS1]) ?_
      rw [env58, planArgs_length, X58_drop]
      have hp1 : G.prec + 3 ≤ (G.prec + 3) * (G.bB + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hp2 : G.bB + 1 ≤ (G.prec + 3) * (G.bB + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have hL2 : G.L * 2 ≤ G.L * (G.n + mmN G + 2) := Nat.mul_le_mul_left _ (by omega)
      have he : G.ez ≤ G.e ∧ G.ea ≤ G.e ∧ P.b ≤ G.e := by rw [plan_e]; omega
      have hD : G.D ≤ G.D * nsizeN G := Nat.le_mul_of_pos_right _ (by omega)
      refine natAbs_encL _ (fun v hv => ?_) (hbigl Z hZ)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  refine h0.mono (fun _ h => h) rfl ?_ le_rfl
  simp only [cCost, ppSS1, ppSS2, ppSS3, ppSS4, Stp.cost, negEncA, List.length_cons, List.length_nil,
    negEnc_length, Nat.reduceAdd]
  omega

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
