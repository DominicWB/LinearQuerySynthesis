import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.PrefixPT

set_option autoImplicit false

/-!
# The phase-residue table `encA G`

After the prefix (`phPre`), the program copies the source table `0, …, 2 Wp + 2` (`affine_twin`), the
variable `9 + 3 (bB - 1)` and the angle block's output word (`compLetsOut_twin`) to the heap, then for
each job `t < G.D` writes that word relocated to the job (`WiredProduct.port (mid + t · size) (2 Wp + |code|)`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords RecordColumn RecordColumn.Arrays

def aaSS1 : List Stp := [.bd .add (.var 81) (.lit 1), .bd .add (.var 81) (.lit 2), .bd .monus (.var 14) (.lit 1),
  .bd .mul (.lit 3) (.var 86), .bd .add (.lit 9) (.var 87)]

def aaSS2 : List Stp := [.bd .mul (.var 98) (.var 83), .bd .add (.var 73) (.var 99)]

def aaSS3 : List Stp := [.bd .add (.var 97) (.var 101), .hg (.var 102), .bd .monus (.var 103) (.var 82),
  .bd .sub (.var 103) (.var 104), .bd .add (.var 100) (.var 105)]

/-- One job's relocated output word. -/
def aaJob : LProg := chain aaSS2 (.loop (.var 55) (chain aaSS3 (outsP [.var 106])))

/-- The body after the prefix. -/
def aaBody (TA TO : LProg) : LProg :=
  chain aaSS1 (matP 89 (shiftP (TA.call 3 89 [.lit 0, .lit 1, .var 85]) 89 1)
    (matP 92 (shiftP (outsP [.var 88]) 92 1)
      (matP 95 (shiftP (TO.call 10 95 [.var 55, .lit 2, .var 85, .var 81, .var 84, .var 76, .var 74, .var 91,
          .var 94, .var 92]) 95 1)
        (.loop (.var 57) aaJob))))

theorem aaJob_ws : aaJob.WS 99 :=
  chain_ws 99 aaSS2 _ (by simp [aaSS2, cWS, Stp.WS, Atom.WS])
    ⟨by simp [aaSS2, Atom.WS], chain_ws _ aaSS3 _ (by simp [aaSS2, aaSS3, cWS, Stp.WS, Atom.WS])
      (by simp [aaSS2, aaSS3, outsP, LProg.WS, Atom.WS])⟩

/-- The largest number the body binds. -/
def BIGa {P : Shape} {d : ℕ} (G : Plan P d) : ℕ := BIGp G + (G.D + 1) * psizeN G + 3 * G.bB + 12

set_option maxHeartbeats 1000000 in
theorem aaBody_PT {TA TO : LProg} {CA CO : ℕ}
    (hA : ∀ (a s m : ℕ), IsTwin TA 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => CA * (m + 1)) (fun _ => (a + s * m).size + CA))
    (hO : ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
      IsTwin TO 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (GateTwin.srcTab n R z0 z1)) ∧
          HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
          ∀ u ∈ us, u < n + es.length)
        (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
        (fun _ => CO * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
        (fun _ => (k + CO * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
          (W + 1) ^ 3).size + CO))
    {P : Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) (BF : ℕ)
    (hB1 : (2 * pwN G + 2).size + CA ≤ BF)
    (hB2 : (2 * pwN G + 2 + CO * (2 + (angN G).length + 1 + 1) * (pwN G + 1) ^ 3).size + CO ≤ BF)
    (hB3 : (BIGa G).size ≤ BF) (hB4 : 16 ≤ BF) (hF aF h1 a1 h2 a2 h3 a3 h4 a4 : ℕ) :
    PT (aaBody TA TO) 84 (X84 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4)
      (P84 G wa wz aA aZ aR aT aL aRR aDR aCR aF a1 a2 a3 a4) (encA G)
      (100 + CA * (2 * pwN G + 3) + 14 * pwN G + CO * (2 + (angN G).length + 1 + 1) * (pwN G + 1) ^ 3 +
        7 * pwN G + G.D * (10 + pwN G * 14)) BF := by
  set pw := pwN G with hpw
  set pc := (pcodeN G).length with hpc
  set top := 2 * pw + pc with htop
  set psize := psizeN G with hpsize
  set mid := ColumnWords.mid G.L P.k G.w G.prec G.bB G.base₁ with hmid
  set pref := WiredTerminalPhase.out G.w G.prec G.bB with hpref
  set u := 9 + 3 * (G.bB - 1) with hu
  set src2 := (List.range (2 * pw + 2)).map fun i => 0 + 1 * i with hsrc2
  set X84' := X84 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4 with hX84'
  set P84' := P84 G wa wz aA aZ aR aT aL aRR aDR aCR aF a1 a2 a3 a4 with hP84'
  have hP84 : HMP P84' := P84_hmp G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hprefL : pref.length = pw := wout_length _ _ _ _
  have hpw1 : 1 ≤ pw := by rw [hpw, pwN, plan_Wp]; omega
  have hbig : ∀ (v Z : ℕ), v ≤ BIGa G → BF ≤ Z → ((v : ℤ)).natAbs < 2 ^ Z :=
    fun v Z hv hZ => natAbs_lt_of_size (by positivity) (by exact_mod_cast hv) (by omega)
  have hbigl : ∀ (Z : ℕ), BF ≤ Z → BIGa G < 2 ^ Z := fun Z hZ => lt_of_size le_rfl (by omega)
  have hmidE : mid = G.base + G.floorsG.length + G.D * nsizeN G := by
    simp only [hmid, ColumnWords.mid, negOp_size, Plan.base₁, Plan.D, nsizeN, ncodeN, pwN]
  have hbigE : BIGa G = G.base + G.floorsG.length + (G.D * nsizeN G + nsizeN G) + 2 * pw + pc + 1 +
      (G.D * psize + psize) + 3 * G.bB + 12 := by
    simp only [BIGa, BIGp]; ring
  have hns1 : 1 ≤ nsizeN G := by simp [nsizeN]
  have hps : psize = 2 * pw + pc + 1 := rfl
  set Pf : ℕ → ℕ → ℕ → Mem → Prop := fun a5 a6 a7 m =>
    ((P84' m ∧ HeapAt m a5 (encL src2)) ∧ HeapAt m a6 (encL [u])) ∧ HeapAt m a7 (encL pref) with hPf
  have hPfH : ∀ a5 a6 a7, HMP (Pf a5 a6 a7) := fun a5 a6 a7 =>
    hmp_and (hmp_and (hmp_and hP84 (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)
  set X98 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℤ := fun h5 a5 h6 a6 h7 a7 =>
    X84' ++ [((2 * pw + 1 : ℕ) : ℤ), ((2 * pw + 2 : ℕ) : ℤ), ((G.bB - 1 : ℕ) : ℤ), ((3 * (G.bB - 1) : ℕ) : ℤ),
      (u : ℤ)] ++ [((encL src2).length : ℤ), (h5 : ℤ), (a5 : ℤ)] ++ [((encL [u]).length : ℤ), (h6 : ℤ), (a6 : ℤ)] ++
      [((encL pref).length : ℤ), (h7 : ℤ), (a7 : ℤ)] with hX98
  -- one cell
  have hcell : ∀ h5 a5 h6 a6 h7 a7 t i : ℕ, t < G.D → i < pw →
      PT (chain aaSS3 (outsP [.var 106])) (101 + 1)
        (X98 h5 a5 h6 a6 h7 a7 ++ [(t : ℤ)] ++ [((t * psize : ℕ) : ℤ), ((mid + t * psize : ℕ) : ℤ)] ++ [(i : ℤ)])
        (Pf a5 a6 a7) [((mid + t * psize + min (pref.getD i 0) top : ℕ) : ℤ)] (6 + 2) BF := by
    intro h5 a5 h6 a6 h7 a7 t i ht hi
    set b := mid + t * psize with hb
    set cell := pref.getD i 0 with hcellD
    have hread : ∀ m', Pf a5 a6 a7 m' → m'.heap.getD (a7 + i) 0 = (cell : ℤ) := by
      intro m' hm'
      rw [hm'.2.2 i (by simp [encL, hprefL, hi]), TW5.encL_getD]
    have hout : PT (outsP [.var 106]) (102 + aaSS3.length)
        (X98 h5 a5 h6 a6 h7 a7 ++ [(t : ℤ)] ++ [((t * psize : ℕ) : ℤ), ((b : ℕ) : ℤ)] ++ [(i : ℤ)] ++
          [((a7 + i : ℕ) : ℤ), (cell : ℤ), ((cell - top : ℕ) : ℤ), ((min cell top : ℕ) : ℤ),
            ((b + min cell top : ℕ) : ℤ)]) (Pf a5 a6 a7) [((b + min cell top : ℕ) : ℤ)] (2 * 1) BF :=
      PT.outs _ (by simp [aaSS3, Atom.WS]) BF (by simp [Atom.lmax]) _
        (by simp [Atom.ev, hX98, hX84', X84, X80, X74, X69, X63, X58, planArgs, hpw, hpsize])
    refine (PT.chain hout (by simp [aaSS3, cWS, Stp.WS, Atom.WS]) (fun m' hm' => ?_)
      (fun Z m' hm' hZ hE hM => ?_)).mono (fun _ h => h) rfl (by simp [cCost, aaSS3, Stp.cost]) le_rfl
    · simp only [cEnv, aaSS3, Stp.val, Atom.ev, Op.app, hX98, hX84', X84, X80, X74, X69, X63, X58, planArgs, hpw, hpsize,
        List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append]
      rw [show ((a7 : ℤ) + (i : ℤ)).toNat = a7 + i by omega, hread m' hm', monus_cast, sub_monus_cast]
      push_cast; rfl
    · have hH := hm'.2
      have hlt : a7 + i < m'.heap.length := TW5.heapAt_lt hH (by simp [encL, hprefL, hi])
      have hcz : ((cell : ℕ) : ℤ).natAbs < 2 ^ Z := by
        rw [← hread m' hm']; exact getD_lt_of hM.2.1 _
      simp only [cOK, aaSS3, Stp.OK, Stp.val, Atom.ev, Op.app, hX98, hX84', X84, X80, X74, X69, X63, X58,
        planArgs, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, and_true]
      rw [show ((a7 : ℤ) + (i : ℤ)).toNat = a7 + i by omega, hread m' hm', monus_cast, sub_monus_cast]
      have hbt : b + top ≤ BIGa G := by
        have : t * psize + psize ≤ G.D * psize + psize := by nlinarith
        rw [hb, hmidE, hbigE]; omega
      refine ⟨?_, hlt, ?_, hbig _ Z (by have := min_le_right cell top; omega) hZ, ?_⟩
      · have h' := hM.2.2.2
        have : ((a7 : ℤ) + (i : ℤ)) = ((a7 + i : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_natCast]; omega
      · rw [Int.natAbs_natCast]; rw [Int.natAbs_natCast] at hcz; omega
      · have : ((b : ℤ) + ((min cell top : ℕ) : ℤ)) = ((b + min cell top : ℕ) : ℤ) := by push_cast; ring
        rw [this]; exact hbig _ Z (by have := min_le_right cell top; omega) hZ
  -- one job
  have hjob : ∀ h5 a5 h6 a6 h7 a7 t : ℕ, t < G.D →
      PT aaJob (98 + 1) (X98 h5 a5 h6 a6 h7 a7 ++ [(t : ℤ)]) (Pf a5 a6 a7)
        (encL (pref.map (WiredProduct.port (mid + t * psize) top))) (cCost aaSS2 + (2 + pw * ((6 + 2) + 2))) BF := by
    intro h5 a5 h6 a6 h7 a7 t ht
    have hl : PT (.loop (.var 55) (chain aaSS3 (outsP [.var 106]))) (99 + aaSS2.length)
        (X98 h5 a5 h6 a6 h7 a7 ++ [(t : ℤ)] ++ [((t * psize : ℕ) : ℤ), ((mid + t * psize : ℕ) : ℤ)]) (Pf a5 a6 a7)
        (encL (pref.map (WiredProduct.port (mid + t * psize) top))) (2 + pw * ((6 + 2) + 2)) BF := by
      refine (PT.loop (hPfH a5 a6 a7) pw (.var 55) (by simp [Atom.WS]) rfl
        (by simp [hX98, hX84', X84_length]) (by simp [Atom.ev, hX98, hX84', X84, X80, X74, X69, X63, X58, planArgs, hpw, hpsize, hmid])
        (chain_ws _ aaSS3 _ (by simp [aaSS3, cWS, Stp.WS, Atom.WS]) (by simp [aaSS3, outsP, LProg.WS, Atom.WS]))
        _ _ BF (fun i hi => hcell h5 a5 h6 a6 h7 a7 t i ht hi)).mono (fun _ h => h) ?_ le_rfl le_rfl
      have := flatMap_range_map pref (fun x => mid + t * psize + min x top)
      rw [hprefL] at this
      exact this
    refine PT.chain hl (by simp [aaSS2, cWS, Stp.WS, Atom.WS]) (fun m _ => ?_) (fun Z m _ hZ _ _ => ?_)
    · simp only [cEnv, aaSS2, Stp.val, Atom.ev, Op.app, hX98, hX84', X84, X80, X74, X69, X63, X58, planArgs, hpw, hpsize, hmid,
        List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, Nat.cast_mul, Nat.cast_add]
    · refine cOK_of_env _ _ (by simp [aaSS2]) ?_
      have e : cEnv m aaSS2 (X98 h5 a5 h6 a6 h7 a7 ++ [(t : ℤ)]) =
          X98 h5 a5 h6 a6 h7 a7 ++ [(t : ℤ)] ++ [((t * psize : ℕ) : ℤ), ((mid + t * psize : ℕ) : ℤ)] := by
        simp only [cEnv, aaSS2, Stp.val, Atom.ev, Op.app, hX98, hX84', X84, X80, X74, X69, X63, X58, planArgs, hpw, hpsize, hmid,
          List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, Nat.cast_mul, Nat.cast_add]
      rw [e, List.drop_left]
      have : t * psize + psize ≤ G.D * psize + psize := by nlinarith
      refine natAbs_encL [t * psize, mid + t * psize] (fun v hv => ?_) (hbigl Z hZ)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rw [hbigE] <;> (try rw [hmidE]) <;> omega
  have hall : ∀ h5 a5 h6 a6 h7 a7 : ℕ, PT (.loop (.var 57) aaJob) 98 (X98 h5 a5 h6 a6 h7 a7) (Pf a5 a6 a7)
      (encA G) (2 + G.D * ((cCost aaSS2 + (2 + pw * ((6 + 2) + 2))) + 2)) BF := by
    intro h5 a5 h6 a6 h7 a7
    refine (PT.loop (hPfH a5 a6 a7) G.D (.var 57) (by simp [Atom.WS]) rfl (by simp [hX98, hX84', X84_length])
      (by simp [Atom.ev, hX98, hX84', X84, X80, X74, X69, X63, X58, planArgs, hpw]) aaJob_ws _ _ BF
      (fun t ht => hjob h5 a5 h6 a6 h7 a7 t ht)).mono (fun _ h => h) ?_ le_rfl le_rfl
    rw [encA_eq]
    rfl
  have hout : ∀ h5 a5 h6 a6 : ℕ, PT (TO.call 10 95 [.var 55, .lit 2, .var 85, .var 81, .var 84, .var 76, .var 74,
        .var 91, .var 94, .var 92]) 95
      (X84' ++ [((2 * pw + 1 : ℕ) : ℤ), ((2 * pw + 2 : ℕ) : ℤ), ((G.bB - 1 : ℕ) : ℤ), ((3 * (G.bB - 1) : ℕ) : ℤ),
        (u : ℤ)] ++ [((encL src2).length : ℤ), (h5 : ℤ), (a5 : ℤ)] ++ [((encL [u]).length : ℤ), (h6 : ℤ), (a6 : ℤ)])
      (fun m => (P84' m ∧ HeapAt m a5 (encL src2)) ∧ HeapAt m a6 (encL [u])) (encL pref)
      (CO * (2 + (angN G).length + [u].length + 1) * (pw + 1) ^ 3) BF := by
    intro h5 a5 h6 a6
    refine PT.call (hO pw 2 (2 * pw + 2) (2 * pw) (2 * pw + 1) (inWords pw) (AngC.Ang pw G.prec G.bB 0 1 2) [u]
      a3 a5 a6) _ rfl (by simp [Atom.WS]) (fun m hm => ⟨?_, hm.1.1.1.2, ?_, hm.2, AngC.Ang_ok _ _ _ (by decide)
        (by decide), hpw1, fun i _ => by simp [inWords], ?_⟩) _ (fun _ _ => ?_) _ BF le_rfl ?_
    · simp [argVals, Atom.ev, hX84', X84, X80, X74, X69, X63, X58, planArgs, encL, angN, hpw]
    · rw [srcTab_two]; exact hm.1.2
    · intro v hv
      simp only [List.mem_singleton] at hv
      rw [hv, hu, AngC.Ang_length]; simp only [AngC.nA, AngC.nS]; omega
    · rw [hpref, phaseOut_eq]; rfl
    · apply max_le
      · exact hB2
      · change 2 ≤ BF
        omega
  have hus : ∀ h5 a5 : ℕ, PT (outsP [.var 88]) 92
      (X84' ++ [((2 * pw + 1 : ℕ) : ℤ), ((2 * pw + 2 : ℕ) : ℤ), ((G.bB - 1 : ℕ) : ℤ), ((3 * (G.bB - 1) : ℕ) : ℤ),
        (u : ℤ)] ++ [((encL src2).length : ℤ), (h5 : ℤ), (a5 : ℤ)])
      (fun m => P84' m ∧ HeapAt m a5 (encL src2)) (encL [u]) (2 * 1) BF := fun h5 a5 =>
    PT.outs _ (by simp [Atom.WS]) BF (by simp [Atom.lmax])
      _ (by simp [Atom.ev, hX84', X84, X80, X74, X69, X63, X58, planArgs, encL])
  have hsrc : PT (TA.call 3 89 [.lit 0, .lit 1, .var 85]) 89
      (X84' ++ [((2 * pw + 1 : ℕ) : ℤ), ((2 * pw + 2 : ℕ) : ℤ), ((G.bB - 1 : ℕ) : ℤ), ((3 * (G.bB - 1) : ℕ) : ℤ),
        (u : ℤ)]) P84' (encL src2) (CA * (2 * pw + 2 + 1)) BF :=
    PT.call (hA 0 1 (2 * pw + 2)) _ rfl (by simp [Atom.WS])
      (fun _ _ => by simp [argVals, Atom.ev, hX84', X84, X80, X74, X69, X63, X58, planArgs]) _ (fun _ _ => rfl) _ BF
      le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
  have hlets := PT.letB hP84 hsrc (fun h5 a5 => PT.letB (hmp_and hP84 (hmp_heapAt _ _)) (hus h5 a5)
    (fun h6 a6 => PT.letB (hmp_and (hmp_and hP84 (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hout h5 a5 h6 a6)
      (fun h7 a7 => hall h5 a5 h6 a6 h7 a7)))
  have hbig2 : 2 * pw + 2 ≤ BIGa G := by rw [hbigE]; nlinarith
  refine (PT.chain (X' := X84' ++ [((2 * pw + 1 : ℕ) : ℤ), ((2 * pw + 2 : ℕ) : ℤ), ((G.bB - 1 : ℕ) : ℤ),
      ((3 * (G.bB - 1) : ℕ) : ℤ), (u : ℤ)]) hlets (by simp [aaSS1, cWS, Stp.WS, Atom.WS]) (fun m _ => ?_)
    (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl ?_ le_rfl
  · simp only [cEnv, aaSS1, Stp.val, Atom.ev, Op.app, hX84', X84, X80, X74, X69, X63, X58, planArgs,
      List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one, monus_cast', hu, List.cons.injEq, true_and, and_true]
    ring_nf
    omega
  · refine cOK_of_env _ _ (by simp [aaSS1]) ?_
    have e : cEnv m aaSS1 X84' = X84' ++ encL [2 * pw + 1, 2 * pw + 2, G.bB - 1, 3 * (G.bB - 1), u] := by
      simp only [cEnv, aaSS1, Stp.val, Atom.ev, Op.app, hX84', X84, X80, X74, X69, X63, X58, planArgs, encL,
        List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, monus_cast', hu, List.cons.injEq, true_and, and_true]
      ring_nf
      omega
    rw [e, List.drop_left]
    refine natAbs_encL _ (fun v hv => ?_) (hbigl Z hZ)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> rw [hbigE] <;> omega
  · simp only [cCost, aaSS1, aaSS2, Stp.cost, encL, hsrc2, List.length_map, List.length_range, hprefL,
      List.length_cons, List.length_nil]
    ring_nf
    omega

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
