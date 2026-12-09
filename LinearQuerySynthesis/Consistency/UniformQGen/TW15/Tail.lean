import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Tabs

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Over `[flag, tgt, r, r + 4, 2 r + 4, gAt r, aC, aG, aW, aX, aQ]` with the five tables on the heap:
the exchange, the Bennett circuit (TwinLX's `lwordBen_twin`), the round (TwinRC's `roundW_twin`), the
Bennett circuit, the exchange: `swV ++ benV ++ rndV ++ benV ++ swV` (`atC_val`).
-/

namespace LinearQuerySynthesis.Refined.RS.GenA2

namespace TW15

open IBC IBC.LP Elem Elem.GenQ PrepG CoefG TwinLX LX
open TwinRC hiding V L emit run_emit work_emit fits_emit_iff isTwin_of ev_V ev_L length_encPr ws_emit lmaxL lmax_emit HeapAt.mono HeapAt.run
open IBC.LP.TW15 (emit run_emit work_emit fits_emit_iff isTwin_of V L ev_V ev_L ws_emit lmaxL lmax_emit
  HeapAt.run HeapAt.mono)

noncomputable section

/-- The exchange template on `[flag, tgt, …]`. -/
def swT : List Atom := [L 3, V 0, V 1, L 3, V 1, V 0, L 3, V 0, V 1]

/-- The arguments of the Bennett circuit. -/
def bArgs : List Atom := [V 3, L 0, L 0, V 4, V 5, V 1, L 0, L 0, V 8, V 6, V 9, L 32, V 10]

/-- The arguments of the round. -/
def rArgs : List Atom := [V 2, L 0, V 6, V 7]

/-- **The tail**, from twins `TB` of the Bennett circuit and `TR` of the round. -/
def tailP (TB TR : LProg) : LProg :=
  .seq (emit swT) (.seq (TB.call 13 11 bArgs) (.seq (TR.call 4 11 rArgs) (.seq (TB.call 13 11 bArgs)
    (emit swT))))

variable (n p : ℕ) (A B : ℤ) (aC aG aW aX aQ : ℕ)

/-- The parameters of the tail. -/
def tailEnv : List ℤ :=
  [((2 * Prm.K₁ n p + 1 : ℕ) : ℤ), ((baseN n p + (10 * rCh n p + 13) : ℕ) : ℤ), (rCh n p : ℤ),
    ((rCh n p + 4 : ℕ) : ℤ), ((2 * rCh n p + 4 : ℕ) : ℤ), ((gAt (rCh n p) : ℕ) : ℤ), (aC : ℤ), (aG : ℤ),
    (aW : ℤ), (aX : ℤ), (aQ : ℤ)]

/-- The tables the tail reads. -/
def TailHeap (M : Mem) : Prop :=
  HeapAt M aC (tblC (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p)) (at_hout (rCh n p))
      (at_ht (rCh n p)) (at_hot (rCh n p))) (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p))))) ∧
    HeapAt M aG (tblG (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p))))) ∧
    HeapAt M aW (encL (List.ofFn fun g : Fin (gAt (rCh n p)) => νA n p (atWork (rCh n p) g))) ∧
    HeapAt M aX (encLEs (lcstProg A B)) ∧ HeapAt M aQ (TwinRC.encPr (List.ofFn (cstO (rCh n p))))

theorem tailHeap_run {M : Mem} (h : TailHeap n p A B aC aG aW aX aQ M) (P : LProg) (env : List ℤ) :
    TailHeap n p A B aC aG aW aX aQ (P.run env M) :=
  ⟨IBC.LP.TW15.HeapAt.run h.1 P env, IBC.LP.TW15.HeapAt.run h.2.1 P env, IBC.LP.TW15.HeapAt.run h.2.2.1 P env,
    IBC.LP.TW15.HeapAt.run h.2.2.2.1 P env, IBC.LP.TW15.HeapAt.run h.2.2.2.2 P env⟩

theorem cstO_ok (r : ℕ) (q : Fin (2 * r + 4)) : (cstO r q).1 < 0 + (lcstProg 0 0).length ∧ (cstO r q).2 < r + 4 := by
  have hq := q.2
  simp only [cstO, lcstProg, List.length_cons, List.length_nil]
  split_ifs <;> simp <;> omega

/-- TwinLX's `lwordBen_twin` (target IfaceC, at universe `0`), as a predicate of its program. -/
def BenTw (T : LProg) (C j : ℕ) : Prop :=
  ∀ (W : Type) [DecidableEq W]
    (Wd K n m G : ℕ) (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (dflt : W) (xs : List LE) (o : Fin m → ℕ × ℕ) (ν : W → ℕ)
    (aD aP aW aO aX aQ : ℕ),
    IsTwin T 13 (fun ys M => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (m : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ),
        (aD : ℤ), (aP : ℤ), (aW : ℤ), (aO : ℤ), (aX : ℤ), ((encLEs xs).length : ℤ), (aQ : ℤ)] ∧
        HeapAt M aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))) ∧
        HeapAt M aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) ∧
        HeapAt M aW (encL (List.ofFn fun g : Fin G => ν (work g))) ∧
        HeapAt M aO (encL (List.ofFn fun j : Fin m => ν (outW j))) ∧
        HeapAt M aX (encLEs xs) ∧ HeapAt M aQ (TwinRC.encPr (List.ofFn o)) ∧
        LLetsOK xs n ∧ 1 ≤ Wd ∧ (∀ q, (o q).1 < n + xs.length ∧ (o q).2 < Wd) ∧
        Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o))))
      (fun _ => C * (n * Wd + Wd + m + G + (encLEs xs).length + 1) ^ j) (fun _ => C)

/-- TwinRC's `roundW_twin` (target Iface), as a predicate of its program. -/
def RwTw (T : LProg) (C : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (cw : Fin (2 * r + 5) ↪ X) (k : PK) (ρ : Wg X r → ℕ) (aC aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧
        HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (roundW cw k)))
      (fun _ => C * (r + 1)) (fun _ => C)

theorem benTw_of : ∃ (T : LProg) (C j : ℕ), BenTw T C j := lwordBen_twin.{0}

theorem rwTw_of : ∃ (T : LProg) (C : ℕ), RwTw T C := roundW_twin

/-- The work of the Bennett circuit at the attenuation. -/
def benW (CB jB r : ℕ) : ℕ := CB * (0 * (r + 4) + (r + 4) + (2 * r + 4) + gAt r + 32 + 1) ^ jB

theorem tO_heap {M : Mem} (h : HeapAt M aC (tblC (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p))
      (at_hout (rCh n p)) (at_ht (rCh n p)) (at_hot (rCh n p))) (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))))) :
    HeapAt M aC (encL (List.ofFn fun j : Fin (2 * rCh n p + 4) => νA n p (atOut (rCh n p) j))) := by
  rw [tC_eq, encL, List.map_append] at h
  rw [tO_eq, encL]
  exact TW5.heapAt_take h

theorem heapAt_nil {M : Mem} {l : List ℤ} (hl : l = []) : HeapAt M 0 l := by
  subst hl; exact ⟨by simp, fun j hj => by simp at hj⟩

theorem tail_tw {TB TR : LProg} {CB jB CR : ℕ} (hBen : BenTw TB CB jB) (hRw : RwTw TR CR) :
    IsTwin (tailP TB TR) 11 (fun ys M => ys = tailEnv n p aC aG aW aX aQ ∧ TailHeap n p A B aC aG aW aX aQ M)
      (fun _ _ => swV n p ++ benV n p A B ++ rndV n p ++ benV n p A B ++ swV n p)
      (fun _ => 36 + 2 * benW CB jB (rCh n p) + CR * (rCh n p + 1)) (fun _ => CB + CR + 8) := by
  have hE : IsTwin (emit swT) 11 (fun ys M => ys = tailEnv n p aC aG aW aX aQ ∧ TailHeap n p A B aC aG aW aX aQ M)
      (fun _ _ => swV n p) (fun _ => 18) (fun _ => CB + CR + 8) :=
    (emit_tw swT (by simp [swT, Atom.WS]) (CB + CR + 8) (by simp [swT, lmaxL, Atom.lmax])).mono
      (fun _ _ _ _ => trivial) (fun ys _ _ ⟨hy, _⟩ => by
        subst hy
        simp only [swT, tailEnv, swV, List.map_cons, List.map_nil, ev_V, ev_L, List.getD_cons_succ,
          List.getD_cons_zero]) (fun _ => by simp [swT])
      (fun _ => le_refl _)
  have hB1 := (hBen (AtW (rCh n p)) (rCh n p + 4) 0 0 (2 * rCh n p + 4) (gAt (rCh n p)) (atIn (rCh n p))
    (atOut (rCh n p)) (atPad (rCh n p)) (atWork (rCh n p)) (atTgt (rCh n p)) (lcstProg A B) (cstO (rCh n p))
    (νA n p) 0 0 aW aC aX aQ).callT (d := 11) (args := bArgs) rfl (by simp [bArgs, Atom.WS])
    (fun ys M => ys = tailEnv n p aC aG aW aX aQ ∧ TailHeap n p A B aC aG aW aX aQ M) ?_
    (fun _ => benW CB jB (rCh n p)) (fun _ => CB + CR + 8) ?_ ?_
  rotate_left
  · rintro ys M - ⟨rfl, hT⟩
    refine ⟨?_, heapAt_nil (by simp [encL]), heapAt_nil (by simp [encL]), hT.2.2.1,
      tO_heap n p aC hT.1, hT.2.2.2.1, hT.2.2.2.2, lcstProg_ok A B, by omega, fun q => cstO_ok _ q,
      νA_injective n p⟩
    simp only [argVals, bArgs, tailEnv, List.map_cons, List.map_nil, ev_V, ev_L, List.getD_cons_succ,
      List.getD_cons_zero, length_encLEs_lcst, νA_tgt, Nat.cast_zero, Nat.cast_ofNat]
  · rintro ys M - -
    simp only [benW, length_encLEs_lcst, le_refl]
  · rintro Z ys M - - hB
    have h8 : 256 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ Z by omega))
    exact ⟨by omega, by simp [bArgs, Atom.Lit]; omega⟩
  have hR1 := (hRw (Comp (atGw (rCh n p))) (rCh n p) (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p))
    (at_hout (rCh n p)) (at_ht (rCh n p)) (at_hot (rCh n p))) .y (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))) aC aG).callT
    (d := 11) (args := rArgs) rfl (by simp [rArgs, Atom.WS])
    (fun ys M => ys = tailEnv n p aC aG aW aX aQ ∧ TailHeap n p A B aC aG aW aX aQ M) ?_
    (fun _ => CR * (rCh n p + 1)) (fun _ => CB + CR + 8) (fun _ _ _ _ => le_refl _) ?_
  rotate_left
  · rintro ys M - ⟨rfl, hT⟩
    exact ⟨rfl, hT.1, hT.2.1, (νA_injective n p).comp (PrepG.gψ (atGw (rCh n p))).injective⟩
  · rintro Z ys M - - hB
    exact ⟨by omega, by simp [rArgs, Atom.Lit]⟩
  have kp : ∀ (P : LProg) xs (M : Mem), xs.length = 11 →
      (xs = tailEnv n p aC aG aW aX aQ ∧ TailHeap n p A B aC aG aW aX aQ M) →
      (xs = tailEnv n p aC aG aW aX aQ ∧ TailHeap n p A B aC aG aW aX aQ (P.run xs M)) :=
    fun P xs M _ ⟨h1, h2⟩ => ⟨h1, tailHeap_run n p A B aC aG aW aX aQ h2 P xs⟩
  refine (hE.seq (hB1.seq (hR1.seq (hB1.seq hE (fun xs M hl h => kp _ xs M hl h))
    (fun xs M hl h => kp _ xs M hl h)) (fun xs M hl h => kp _ xs M hl h))
    (fun xs M hl h => kp _ xs M hl h)).mono (fun _ _ _ h => h) (fun _ _ _ _ => by simp only [benV, rndV, List.append_assoc])
    (fun _ => by omega) (fun _ => le_refl _)

end

end TW15

end LinearQuerySynthesis.Refined.RS.GenA2
