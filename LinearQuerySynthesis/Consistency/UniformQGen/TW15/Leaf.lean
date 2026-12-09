import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Tail

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`atP T₀ TB TR` over `[n, p, A, B]`: copy the scalars `[flag, base, r]` (`atS`) to the heap and read them;
copy the five tables (round records `tC`, round workspace `tG`, Bennett work wires `tW`, the constant
program `encLEs (lcstProg A B)`, its output map) to the heap; compute the parameters and the table
addresses; run the tail (`tail_tw`). **`atLeaf_gen`**: for EVERY pair of coefficients `A, B`; **`atLeaf_pf`**: `AtLeaf`.
-/

namespace LinearQuerySynthesis.Refined.RS.GenA2

namespace TW15

open IBC IBC.LP Elem Elem.GenQ PrepG CoefG TwinLX LX
open TwinRC hiding V L emit run_emit work_emit fits_emit_iff isTwin_of ev_V ev_L length_encPr ws_emit lmaxL lmax_emit HeapAt.mono HeapAt.run
open IBC.LP.TW15 (emit run_emit work_emit fits_emit_iff isTwin_of V L ev_V ev_L ws_emit lmaxL lmax_emit
  chainP chainEnv chainOK chainCost ChainWS chain_tw stepV Stq IsTwin.exP heapAt_new heapAt_old HeapAt.run
  HeapAt.mono rangeP range_tw)

noncomputable section

/-! ### The tables, one after the other -/

/-- The five tables. -/
def tabsV (n p : ℕ) (A B : ℤ) : List ℤ :=
  tblC (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p)) (at_hout (rCh n p)) (at_ht (rCh n p))
      (at_hot (rCh n p))) (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))) ++
    tblG (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))) ++
    encL (List.ofFn fun g : Fin (gAt (rCh n p)) => νA n p (atWork (rCh n p) g)) ++
    encLEs (lcstProg A B) ++ TwinRC.encPr (List.ofFn (cstO (rCh n p)))

theorem length_tC (n p : ℕ) : (tblC (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p))
    (at_hout (rCh n p)) (at_ht (rCh n p)) (at_hot (rCh n p))) (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p))))).length =
    2 * rCh n p + 5 := by
  rw [tC_eq]; simp only [encL, List.length_map, List.length_append, List.length_range', List.length_cons,
    List.length_nil]

theorem length_tG (n p : ℕ) : (tblG (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p))))).length = 10 * rCh n p + 13 := by
  rw [tG_eq]; simp only [encL, List.length_map, List.length_range']

theorem length_tW (n p : ℕ) :
    (encL (List.ofFn fun g : Fin (gAt (rCh n p)) => νA n p (atWork (rCh n p) g))).length = 4 * rCh n p + 18 := by
  simp only [encL, List.length_map, List.length_ofFn, gAt]; ring

theorem length_tabsV (n p : ℕ) (A B : ℤ) : (tabsV n p A B).length = 20 * rCh n p + 76 := by
  simp only [tabsV, List.length_append, length_tC, length_tG, length_tW, length_encLEs_lcst, length_cstO]
  ring

/-- The tables program over the twelve levels `[n, p, A, B, 3, aS + 3, aS, flag, aS + 1, base, aS + 2, r]`. -/
def tabsP (TC TG TW : LProg) : LProg :=
  .seq (TC.call 2 12 [V 0, V 1]) (.seq (TG.call 2 12 [V 0, V 1]) (.seq (TW.call 2 12 [V 0, V 1])
    (.seq (lcstP.call 2 12 [V 2, V 3]) (cstOP.call 1 12 [V 11]))))

/-- The first seven levels. -/
def E7 (n p : ℕ) (A B : ℤ) (aS : ℕ) : List ℤ :=
  [(n : ℤ), (p : ℤ), A, B, 3, ((aS + 3 : ℕ) : ℤ), (aS : ℤ)]

/-- The first twelve levels. -/
def E12 (n p : ℕ) (A B : ℤ) (aS : ℕ) : List ℤ :=
  E7 n p A B aS ++ [((2 * Prm.K₁ n p + 1 : ℕ) : ℤ), (aS : ℤ) + 1, (baseN n p : ℤ), (aS : ℤ) + 2, (rCh n p : ℤ)]

/-- The three table programs from a twin `T₀` of `prmV`. -/
def tCPg (T₀ : LProg) : LProg := matP 2 (shiftP (atSP T₀) 2 1) tCB
def tGPg (T₀ : LProg) : LProg := matP 2 (shiftP (atSP T₀) 2 1) tGB
def tWPg (T₀ : LProg) : LProg := matP 2 (shiftP (atSP T₀) 2 1) tWB

theorem E12_np (n p : ℕ) (A B : ℤ) (aS : ℕ) : argVals (E12 n p A B aS) [V 0, V 1] = [(n : ℤ), (p : ℤ)] := rfl

theorem E12_AB (n p : ℕ) (A B : ℤ) (aS : ℕ) : argVals (E12 n p A B aS) [V 2, V 3] = [A, B] := rfl

theorem E12_r (n p : ℕ) (A B : ℤ) (aS : ℕ) : argVals (E12 n p A B aS) [V 11] = [(rCh n p : ℤ)] := rfl

theorem tabs_tw {T₀ : LProg} {C₀ j₀ : ℕ} (h₀ : PrmTw T₀ C₀ j₀) (n p : ℕ) (A B : ℤ) :
    IsTwin (tabsP (tCPg T₀) (tGPg T₀) (tWPg T₀)) 12 (fun ys _ => ∃ aS : ℕ, ys = E12 n p A B aS)
      (fun _ _ => tabsV n p A B)
      (fun _ => (C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1) + ((C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1) +
        ((C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1) + (72 + (12 * rCh n p + 30)))))
      (fun _ => (C₀ + 2097152) * (n + p + 1)) := by
  have hBig : 8 ≤ (C₀ + 2097152) * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hT : ∀ {P : LProg} {v : List ℤ}, IsTwin P 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => v)
      (fun _ => (C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1)) (fun _ => (C₀ + 2097152) * (n + p + 1)) →
      IsTwin (P.call 2 12 [V 0, V 1]) 12 (fun ys _ => ∃ aS : ℕ, ys = E12 n p A B aS) (fun _ _ => v)
        (fun _ => (C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1)) (fun _ => (C₀ + 2097152) * (n + p + 1)) :=
    fun h => h.callT rfl (by simp [Atom.WS]) _ (fun ys _ _ ⟨aS, hy⟩ => by rw [hy, E12_np])
      _ _ (fun _ _ _ _ => le_refl _) (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have hC := hT (tab_mat h₀ n p _ (fun a => tCB_tw n p a))
  have hG := hT (tab_mat h₀ n p _ (fun a => tGB_tw n p a))
  have hW := hT (tab_mat h₀ n p _ (fun a => tWB_tw n p a))
  have hL := (lcst_tw A B).callT (d := 12) (args := [V 2, V 3]) rfl (by simp [Atom.WS])
    (fun ys _ => ∃ aS : ℕ, ys = E12 n p A B aS) (fun ys _ _ ⟨aS, hy⟩ => by rw [hy, E12_AB])
    (fun _ => 72) (fun _ => (C₀ + 2097152) * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨by omega, by simp [Atom.Lit]⟩)
  have hO := (cstO_tw (rCh n p)).callT (d := 12) (args := [V 11]) rfl (by simp [Atom.WS])
    (fun ys _ => ∃ aS : ℕ, ys = E12 n p A B aS) (fun ys _ _ ⟨aS, hy⟩ => by rw [hy, E12_r])
    (fun _ => 12 * rCh n p + 30) (fun _ => (C₀ + 2097152) * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨by omega, by simp [Atom.Lit]⟩)
  refine (hC.seq (hG.seq (hW.seq (hL.seq hO (fun _ _ _ h => h)) (fun _ _ _ h => h)) (fun _ _ _ h => h))
    (fun _ _ _ h => h)).mono (fun _ _ _ h => h) (fun _ _ _ _ => by simp only [tabsV, List.append_assoc])
    (fun _ => le_refl _) (fun _ => le_refl _)

/-! ### After the tables: the parameters, the addresses, the tail -/

/-- Over the fifteen levels `E15`: `10 r`, `base + 10 r`, `tgt`, `r + 4`, `2 r`, `2 r + 4`, `4 r`,
`4 r + 18`, then the addresses `aG`, `aW`, `aX`, `aQ` of the tables after `aC = aT`. -/
def bL : List Stq :=
  [(some .mul, L 10, V 11), (some .add, V 9, V 15), (some .add, V 16, L 13), (some .add, V 11, L 4),
    (some .mul, L 2, V 11), (some .add, V 19, L 4), (some .mul, L 4, V 11), (some .add, V 21, L 18),
    (some .add, V 14, V 20), (some .add, V 23, L 1), (some .add, V 24, V 15), (some .add, V 25, L 13),
    (some .add, V 26, V 22), (some .add, V 27, L 32)]

/-- The arguments of the tail. -/
def tArgs : List Atom := [V 7, V 17, V 11, V 18, V 20, V 22, V 14, V 24, V 26, V 27, V 28]

/-- The first fifteen levels. -/
def E15 (n p : ℕ) (A B : ℤ) (aS aT : ℕ) : List ℤ :=
  E12 n p A B aS ++ [((tabsV n p A B).length : ℤ), ((aT + (tabsV n p A B).length : ℕ) : ℤ), (aT : ℤ)]

theorem heapAt_addr {M : Mem} {a b : ℕ} {l : List ℤ} (h : HeapAt M a l) (e : a = b) : HeapAt M b l := e ▸ h

section Inner

variable (n p : ℕ) (A B : ℤ)

/-- The addresses of the tables after `aT`. -/
abbrev aGf (aT : ℕ) : ℕ := aT + (2 * rCh n p + 5)
abbrev aWf (aT : ℕ) : ℕ := aT + (2 * rCh n p + 5) + (10 * rCh n p + 13)
abbrev aXf (aT : ℕ) : ℕ := aT + (2 * rCh n p + 5) + (10 * rCh n p + 13) + (4 * rCh n p + 18)
abbrev aQf (aT : ℕ) : ℕ := aT + (2 * rCh n p + 5) + (10 * rCh n p + 13) + (4 * rCh n p + 18) + 32

theorem tailHeap_of {M : Mem} {aT : ℕ} (h : HeapAt M aT (tabsV n p A B)) :
    TailHeap n p A B aT (aGf n p aT) (aWf n p aT) (aXf n p aT) (aQf n p aT) M := by
  unfold tabsV at h
  have h1 := TW5.heapAt_take h
  have hQ := TW5.heapAt_drop h
  have h2 := TW5.heapAt_take h1
  have hX := TW5.heapAt_drop h1
  have h3 := TW5.heapAt_take h2
  have hW := TW5.heapAt_drop h2
  have hC := TW5.heapAt_take h3
  have hG := TW5.heapAt_drop h3
  simp only [List.length_append, length_tC, length_tG, length_tW, length_encLEs_lcst] at hQ hX hW hG
  simp only [aGf, aWf, aXf, aQf]
  exact ⟨hC, heapAt_addr hG (by omega), heapAt_addr hW (by omega), heapAt_addr hX (by omega),
    heapAt_addr hQ (by omega)⟩

theorem bL_env (M : Mem) (aS aT : ℕ) :
    argVals (chainEnv M bL (E15 n p A B aS aT)) tArgs =
      tailEnv n p aT (aGf n p aT) (aWf n p aT) (aXf n p aT) (aQf n p aT) := by
  simp only [bL, chainEnv, stepV, ev_V, ev_L, Op.app, E15, E12, E7, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, argVals, tArgs, List.map_cons, List.map_nil, tailEnv,
    List.cons.injEq, and_true]
  simp only [gAt, aGf, aWf, aXf, aQf]
  refine ⟨trivial, by omega, trivial, by omega, by omega, by omega, trivial, by omega, by omega, by omega,
    by omega⟩

end Inner

/-! ### The inner part, the tables, the read, the scalars -/

theorem mul_le_add {a c : ℕ} (b k : ℕ) (h : a ≤ c) : a * k ≤ (b + c) * k :=
  Nat.mul_le_mul_right k (le_trans h (Nat.le_add_left c b))

section Steps

variable {T₀ TB TR : LProg} {C₀ j₀ CB jB CR : ℕ} (h₀ : PrmTw T₀ C₀ j₀) (hBen : BenTw TB CB jB)
  (hRw : RwTw TR CR) (n p : ℕ) (A B : ℤ)

/-- The bit bound of the inner part. -/
abbrev Bi (CB CR n p : ℕ) : ℕ := (CB + CR + 1048584) * (n + p + 1)

include hBen hRw in
theorem inner_tw (aS aT : ℕ) :
    IsTwin (chainP bL ((tailP TB TR).call 11 29 tArgs)) 15
      (fun ys M => ys = E15 n p A B aS aT ∧ HeapAt M aT (tabsV n p A B))
      (fun _ _ => swV n p ++ benV n p A B ++ rndV n p ++ benV n p A B ++ swV n p)
      (fun _ => 14 + (36 + 2 * benW CB jB (rCh n p) + CR * (rCh n p + 1))) (fun _ => Bi CB CR n p) := by
  have hBi : CB + CR + 8 ≤ Bi CB CR n p := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hT := (tail_tw n p A B aT (aGf n p aT) (aWf n p aT) (aXf n p aT) (aQf n p aT) hBen hRw).callT
    (d := 29) (args := tArgs) rfl (by simp [tArgs, Atom.WS])
    (fun ys M => argVals ys tArgs = tailEnv n p aT (aGf n p aT) (aWf n p aT) (aXf n p aT) (aQf n p aT) ∧
      TailHeap n p A B aT (aGf n p aT) (aWf n p aT) (aXf n p aT) (aQf n p aT) M) (fun _ _ _ h => h)
    (fun _ => 36 + 2 * benW CB jB (rCh n p) + CR * (rCh n p + 1)) (fun _ => Bi CB CR n p)
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ _ hB => ⟨le_trans hBi hB, by simp [tArgs, Atom.Lit]⟩)
  refine chain_tw bL hT (by simp [ChainWS, bL, Atom.WS]) ?_ _ _ ?_ ?_
  · rintro xs M - ⟨rfl, h⟩
    exact ⟨bL_env n p A B M aS aT, tailHeap_of n p A B h⟩
  · rintro xs M - -
    simp [bL, chainCost]
  · rintro Z xs M - ⟨rfl, h⟩ hB - hM - -
    have hr := (prm_le n p).2.2.2.2.2
    have hb := cWT_le n p
    have hba := base_add n p
    have hH := h.1
    rw [length_tabsV] at hH
    have hM4 := hM.2.2.2
    have h1 : 1048576 * (n + p + 1) ≤ (CB + CR + 1048584) * (n + p + 1) :=
      mul_le_add (CB + CR) (n + p + 1) (by norm_num)
    have hBZ : 1048576 * (n + p + 1) ≤ Z := le_trans h1 hB
    have hz : Z < 2 ^ Z := Nat.lt_two_pow_self
    refine ⟨?_, ?_, hB⟩
    · simp only [bL, chainOK, ev_V, ev_L, Op.app, E15, E12, E7, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega⟩
    · intro v hv
      simp only [bL, chainEnv, stepV, ev_V, ev_L, Op.app, E15, E12, E7, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The bit bound of the middle part and above. -/
abbrev Bm (C₀ CB CR n p : ℕ) : ℕ := (C₀ + 2097152 + CB + CR + 1048584) * (n + p + 1)

/-- The work of the inner part. -/
abbrev Wi (CB jB CR n p : ℕ) : ℕ := 14 + (36 + 2 * benW CB jB (rCh n p) + CR * (rCh n p + 1))

/-- The work of the tables. -/
abbrev Wt (C₀ j₀ n p : ℕ) : ℕ := (C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1) +
  ((C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1) + ((C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1) + (72 + (12 * rCh n p + 30))))

include h₀ hBen hRw in
theorem mid_tw :
    IsTwin (matP 12 (shiftP (tabsP (tCPg T₀) (tGPg T₀) (tWPg T₀)) 12 1) (chainP bL ((tailP TB TR).call 11 29 tArgs)))
      12 (fun ys _ => ∃ aS : ℕ, ys = E12 n p A B aS)
      (fun _ _ => swV n p ++ benV n p A B ++ rndV n p ++ benV n p A B ++ swV n p)
      (fun _ => Wt C₀ j₀ n p + 7 * (20 * rCh n p + 76) + Wi CB jB CR n p + 10) (fun _ => Bm C₀ CB CR n p) := by
  have hb := IsTwin.exP (pre := fun (q : ℕ × ℕ) ys M => ys = E15 n p A B q.1 q.2 ∧ HeapAt M q.2 (tabsV n p A B))
    (inner_tw hBen hRw n p A B 0 0).ws (fun q => inner_tw hBen hRw n p A B q.1 q.2)
  refine (IsTwin.mat (tabs_tw h₀ n p A B) hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - ⟨aS, rfl⟩
    generalize (tabsP (tCPg T₀) (tGPg T₀) (tWPg T₀)).run (E12 n p A B aS) m = m₁
    exact ⟨(aS, m₁.heap.length), rfl, heapAt_new _ _ _⟩
  · rintro xs m - -
    rw [length_tabsV]
  · rintro xs m - -
    exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

theorem rd7_env (M : Mem) (aS : ℕ) (h : HeapAt M aS (atSv n p)) :
    chainEnv M (rdL 6 7) (E7 n p A B aS) = E12 n p A B aS := by
  obtain ⟨r0, r1, r2, -⟩ := rd_facts n p M aS h
  simp only [rdL, chainEnv, stepV, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, r0, r1, r2, E7, E12]

include h₀ hBen hRw in
theorem rd_tw (aS : ℕ) :
    IsTwin (chainP (rdL 6 7) (matP 12 (shiftP (tabsP (tCPg T₀) (tGPg T₀) (tWPg T₀)) 12 1)
        (chainP bL ((tailP TB TR).call 11 29 tArgs))))
      7 (fun ys M => ys = E7 n p A B aS ∧ HeapAt M aS (atSv n p))
      (fun _ _ => swV n p ++ benV n p A B ++ rndV n p ++ benV n p A B ++ swV n p)
      (fun _ => 8 + (Wt C₀ j₀ n p + 7 * (20 * rCh n p + 76) + Wi CB jB CR n p + 10))
      (fun _ => Bm C₀ CB CR n p) := by
  refine chain_tw (rdL 6 7) (mid_tw h₀ hBen hRw n p A B) (by simp [ChainWS, rdL, Atom.WS]) ?_ _ _ ?_ ?_
  · rintro xs M - ⟨rfl, h⟩
    exact ⟨aS, rd7_env n p A B M aS h⟩
  · rintro xs M - -
    simp [rdL, chainCost]
  · rintro Z xs M - ⟨rfl, h⟩ hB - hM - -
    obtain ⟨r0, r1, r2, hh⟩ := rd_facts n p M aS h
    have hb := cWT_le n p
    have hba := base_add n p
    have hM4 := hM.2.2.2
    have h1 : 1048576 * (n + p + 1) ≤ (C₀ + 2097152 + CB + CR + 1048584) * (n + p + 1) :=
      mul_le_add (C₀ + 2097152 + CB + CR) (n + p + 1) (by norm_num)
    have hBZ : 1048576 * (n + p + 1) ≤ Z := le_trans h1 hB
    have hz : Z < 2 ^ Z := Nat.lt_two_pow_self
    have hf := flag_lt n p
    refine ⟨?_, ?_, hB⟩
    · simp only [rdL, chainOK, ev_V, ev_L, Op.app, E7, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, r0, r1, and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rw [rd7_env n p A B M aS h]
      intro v hv
      simp only [E12, E7, List.cons_append, List.nil_append, List.drop, List.mem_cons, List.mem_nil_iff,
        or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega

end Steps

/-- **The attenuation twin**, from twins of `prmV`, the Bennett circuit and the round. -/
def atP (T₀ TB TR : LProg) : LProg :=
  matP 4 (shiftP ((atSP T₀).call 2 4 [V 0, V 1]) 4 1)
    (chainP (rdL 6 7) (matP 12 (shiftP (tabsP (tCPg T₀) (tGPg T₀) (tWPg T₀)) 12 1)
      (chainP bL ((tailP TB TR).call 11 29 tArgs))))

theorem at_tw {T₀ TB TR : LProg} {C₀ j₀ CB jB CR : ℕ} (h₀ : PrmTw T₀ C₀ j₀) (hBen : BenTw TB CB jB)
    (hRw : RwTw TR CR) (n p : ℕ) (A B : ℤ) :
    IsTwin (atP T₀ TB TR) 4 (fun xs _ => xs = [(n : ℤ), (p : ℤ), A, B])
      (fun _ _ => encC (ECirc.map (νA n p) (RS.atC (rCh n p) A B)))
      (fun _ => (C₀ + 1048576) * (n + p + 1) ^ (j₀ + 1) + 7 * 3 +
        (8 + (Wt C₀ j₀ n p + 7 * (20 * rCh n p + 76) + Wi CB jB CR n p + 10)) + 10)
      (fun _ => Bm C₀ CB CR n p) := by
  have hS := (atS_tw h₀ n p).callT (d := 4) (args := [V 0, V 1]) rfl (by simp [Atom.WS])
    (fun xs _ => xs = [(n : ℤ), (p : ℤ), A, B]) (fun xs _ _ hx => by rw [hx]; rfl)
    (fun _ => (C₀ + 1048576) * (n + p + 1) ^ (j₀ + 1)) (fun _ => Bm C₀ CB CR n p) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨le_trans (show (C₀ + 1048576) * (n + p + 1) ≤
      (C₀ + 2097152 + CB + CR + 1048584) * (n + p + 1) by
        rw [show C₀ + 2097152 + CB + CR + 1048584 = (2097152 + CB + CR + 8) + (C₀ + 1048576) by ring]
        exact mul_le_add _ _ le_rfl) hB, by simp [Atom.Lit]⟩)
  have hb := IsTwin.exP (pre := fun (aS : ℕ) ys M => ys = E7 n p A B aS ∧ HeapAt M aS (atSv n p))
    (rd_tw h₀ hBen hRw n p A B 0).ws (fun aS => rd_tw h₀ hBen hRw n p A B aS)
  refine (IsTwin.mat hS hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_refl _)
    (fun _ => le_refl _)
  · rintro xs m - rfl
    generalize ((atSP T₀).call 2 4 [V 0, V 1]).run [(n : ℤ), (p : ℤ), A, B] m = m₁
    exact ⟨m₁.heap.length, rfl, heapAt_new _ _ _⟩
  · rintro xs m - -
    rfl
  · rintro xs m - -
    exact ⟨le_refl _, le_refl _⟩
  · rw [atC_val]

/-! ### The target leaf -/

theorem w_bound (C₀ j₀ CB jB CR n p : ℕ) :
    (C₀ + 1048576) * (n + p + 1) ^ (j₀ + 1) + 7 * 3 +
        (8 + (Wt C₀ j₀ n p + 7 * (20 * rCh n p + 76) + Wi CB jB CR n p + 10)) + 10 ≤
      (4 * (C₀ + 2097152) + 2 * (CB * 1000 ^ jB) + 131 * CR + 2097152) * (n + p + 1) ^ (j₀ + jB + 2) := by
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hr : rCh n p ≤ 130 * m := by have := (prm_le n p).2.2.2.2.2; omega
  have hJ1 : m ^ (j₀ + 1) ≤ m ^ (j₀ + jB + 2) := Nat.pow_le_pow_right hm1 (by omega)
  have hJB : m ^ jB ≤ m ^ (j₀ + jB + 2) := Nat.pow_le_pow_right hm1 (by omega)
  have hJm : m ≤ m ^ (j₀ + jB + 2) := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ (j₀ + jB + 2) := Nat.pow_le_pow_right hm1 (by omega)
  obtain ⟨M1, hM1⟩ : ∃ M1, m ^ (j₀ + 1) = M1 := ⟨_, rfl⟩
  obtain ⟨MJ, hMJ⟩ : ∃ MJ, m ^ (j₀ + jB + 2) = MJ := ⟨_, rfl⟩
  have hben : benW CB jB (rCh n p) ≤ CB * 1000 ^ jB * MJ := by
    unfold benW
    have e : 0 * (rCh n p + 4) + (rCh n p + 4) + (2 * rCh n p + 4) + gAt (rCh n p) + 32 + 1 ≤ 1000 * m := by
      simp only [gAt]; omega
    calc CB * (0 * (rCh n p + 4) + (rCh n p + 4) + (2 * rCh n p + 4) + gAt (rCh n p) + 32 + 1) ^ jB
        ≤ CB * (1000 * m) ^ jB := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
      _ = CB * 1000 ^ jB * m ^ jB := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ CB * 1000 ^ jB * MJ := Nat.mul_le_mul_left _ (hMJ ▸ hJB)
  have f1 : (C₀ + 1048576) * M1 ≤ (C₀ + 2097152) * MJ :=
    Nat.mul_le_mul (by omega) (hM1 ▸ hMJ ▸ hJ1)
  have f2 : (C₀ + 2097152) * M1 ≤ (C₀ + 2097152) * MJ := Nat.mul_le_mul_left _ (hM1 ▸ hMJ ▸ hJ1)
  have f4 : CR * (rCh n p + 1) ≤ 131 * CR * MJ := by
    calc CR * (rCh n p + 1) ≤ CR * (131 * MJ) := Nat.mul_le_mul_left _ (by have := hMJ ▸ hJm; omega)
      _ = 131 * CR * MJ := by ring
  have f5 : 152 * rCh n p + 733 ≤ 2097152 * MJ := by have := hMJ ▸ hJm; omega
  have e : (4 * (C₀ + 2097152) + 2 * (CB * 1000 ^ jB) + 131 * CR + 2097152) * MJ =
      4 * ((C₀ + 2097152) * MJ) + 2 * (CB * 1000 ^ jB * MJ) + 131 * CR * MJ + 2097152 * MJ := by ring
  rw [hm, hM1, hMJ, e]
  simp only [Wt, Wi]
  rw [hm, hM1]
  omega

/-- **The attenuation leaf for every pair of coefficients** (stronger than the target `AtLeaf`, which
fixes `A = attAE r d₀`, `B = attBE r d₀`): one program, over `[n, p, A, B]`, writes the numbered
attenuation `encC (ECirc.map (νT n p ∘ ιAt …) (RS.atC r A B))`. -/
theorem atLeaf_gen_of (hP : NPTwin prmV) (hB : ∃ (T : LProg) (C j : ℕ), BenTw T C j)
    (hR : ∃ (T : LProg) (C : ℕ), RwTw T C) : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (A B : ℤ),
    IsTwin T 4 (fun xs _ => xs = [(n : ℤ), (p : ℤ), A, B])
      (fun _ _ => encC (ECirc.map (νT n p ∘ ιAt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
          (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        (RS.atC (rCh n p) A B)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨T₀, C₀, j₀, h₀⟩ := hP
  obtain ⟨TB, CB, jB, hBen⟩ := hB
  obtain ⟨TR, CR, hRw⟩ := hR
  refine ⟨atP T₀ TB TR, 4 * (C₀ + 2097152) + 2 * (CB * 1000 ^ jB) + 131 * CR + 2097152, j₀ + jB + 2,
    fun n p A B => (at_tw h₀ hBen hRw n p A B).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => w_bound C₀ j₀ CB jB CR n p) (fun _ => Nat.mul_le_mul_right _ ?_)⟩
  have h1 : 1 ≤ 1000 ^ jB := Nat.one_le_pow _ _ (by norm_num)
  have h2 : CB ≤ CB * 1000 ^ jB := Nat.le_mul_of_pos_right _ h1
  omega

/-- The general leaf from the public interfaces TwinNum `prmV_twin`, TwinLX `lwordBen_twin` and TwinRC
`roundW_twin`. -/
theorem atLeaf_gen : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (A B : ℤ),
    IsTwin T 4 (fun xs _ => xs = [(n : ℤ), (p : ℤ), A, B])
      (fun _ _ => encC (ECirc.map (νT n p ∘ ιAt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
          (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        (RS.atC (rCh n p) A B)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) :=
  atLeaf_gen_of prmV_twin benTw_of rwTw_of

/-- `AtLeaf` from the three interfaces. -/
theorem atLeaf_of (hP : NPTwin prmV) (hB : ∃ (T : LProg) (C j : ℕ), BenTw T C j)
    (hR : ∃ (T : LProg) (C : ℕ), RwTw T C) : AtLeaf := by
  obtain ⟨T, C, j, h⟩ := atLeaf_gen_of hP hB hR
  exact ⟨T, C, j, fun n p => h n p _ _⟩

/-- Auxiliary specification `atLeaf_pf`. -/
theorem atLeaf_pf : AtLeaf := atLeaf_of prmV_twin benTw_of rwTw_of

end

end TW15

end LinearQuerySynthesis.Refined.RS.GenA2

