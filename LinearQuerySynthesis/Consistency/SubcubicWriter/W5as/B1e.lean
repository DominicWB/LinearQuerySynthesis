import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1LeafLib
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.Kit

set_option autoImplicit false

/-!
# B1e: `massIn_twin` — the floors' input table `srcTab (2 * dim L k) (resize (ports ...) w') z o`
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput W5at

namespace B1e

theorem atLabel_fst (L k : ℕ) (t : Fin (RecordColumnMass.dim L k)) :
    (RecordColumnMass.atLabel L k t).1.val = t.val / k := by
  simp [RecordColumnMass.atLabel, Enum.equiv, finProdFinEquiv]
  rfl

theorem atLabel_snd (L k : ℕ) (t : Fin (RecordColumnMass.dim L k)) :
    (RecordColumnMass.atLabel L k t).2.val = t.val % k := by
  simp [RecordColumnMass.atLabel, Enum.equiv, finProdFinEquiv]
  rfl

theorem resize_replicate_eq (w w' z : ℕ) :
    WiredScreen.resize (List.replicate w z) w' =
      if w = 0 then List.replicate w' 0 else List.replicate w' z := by
  rw [Kit.resize_eq]
  apply List.ext_getElem
  · split_ifs <;> simp
  · intro i h1 h2
    split_ifs with hw
    · subst hw; simp [List.getD]
    · simp only [List.getElem_map, List.getElem_range, List.length_replicate, List.getElem_replicate]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp

theorem ports_lt (L k w z : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) {u : ℕ} (hu : u < 2 * k) :
    RecordColumnMass.ports L k w z r u = List.replicate w z := by
  have hk : 0 < k := by omega
  have hdim : u / 2 < RecordColumnMass.dim L k := by
    unfold RecordColumnMass.dim
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left k (by omega))
  have hfst : (RecordColumnMass.atLabel L k ⟨u / 2, hdim⟩).1.val = 0 := by
    rw [atLabel_fst]; dsimp; exact Nat.div_eq_of_lt (by omega)
  unfold RecordColumnMass.ports RecordColumnMass.select
  rw [dite_eq_left hdim, ite_eq_left hfst]

theorem ports_ge (L k w z : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) {idx : ℕ} (hi : idx < 2 * L * k) :
    RecordColumnMass.ports L k w z r (2 * k + idx) =
      r ((idx / 2) / k) ⟨(idx / 2) % k, Nat.mod_lt _ (by nlinarith)⟩ (idx % 2) := by
  have hk : 0 < k := by nlinarith
  have hi' : idx < 2 * (L * k) := by rw [← mul_assoc]; exact hi
  have hdim : (2 * k + idx) / 2 < RecordColumnMass.dim L k := by
    unfold RecordColumnMass.dim
    have : (2 * k + idx) / 2 = k + idx / 2 := by omega
    rw [this]
    have : idx / 2 < L * k := by omega
    nlinarith
  have heq : (2 * k + idx) / 2 = k + idx / 2 := by omega
  have hfst : (RecordColumnMass.atLabel L k ⟨(2 * k + idx) / 2, hdim⟩).1.val = (idx / 2) / k + 1 := by
    rw [atLabel_fst]; dsimp; rw [heq, add_comm, Nat.add_div_right _ hk]
  have hsnd : (RecordColumnMass.atLabel L k ⟨(2 * k + idx) / 2, hdim⟩).2 =
      ⟨(idx / 2) % k, Nat.mod_lt _ hk⟩ := by
    apply Fin.ext
    rw [atLabel_snd]; dsimp; rw [heq, add_comm, Nat.add_mod_right]
  unfold RecordColumnMass.ports RecordColumnMass.select
  rw [dite_eq_left hdim]
  dsimp only
  rw [ite_eq_right (by rw [hfst]; exact Nat.succ_ne_zero _), hfst, hsnd]
  simp only [Nat.add_sub_cancel, show (2 * k + idx) % 2 = idx % 2 by omega]

theorem encRt_length (L k w : ℕ) (r : ℕ → Fin k → ℕ → List ℕ)
    (hr : ∀ j < L, ∀ c q, q < 2 → (r j c q).length = w) :
    (encRt L k r).length = 2 * L * k * w := by
  unfold encRt
  simp only [encL_flatMap]
  have l2 : ∀ j < L, ∀ c : Fin k, ((List.range 2).flatMap fun q => encL (r j c q)).length = 2 * w := by
    intro j hj c
    rw [length_flatMap_const (n := w) _ _ (fun q hq => by simp [encL, hr j hj c q (List.mem_range.1 hq)])]
    simp
  have l1 : ∀ j < L, ((List.finRange k).flatMap fun c =>
      (List.range 2).flatMap fun q => encL (r j c q)).length = k * (2 * w) := by
    intro j hj
    rw [length_flatMap_const (n := 2 * w) _ _ (fun c _ => l2 j hj c)]
    simp
  rw [length_flatMap_const (n := k * (2 * w)) _ _ (fun j hj => l1 j (List.mem_range.1 hj))]
  simp; ring

theorem heapAt_encRt {L k w aR : ℕ} {r : ℕ → Fin k → ℕ → List ℕ} {m : Mem}
    (hr : ∀ j < L, ∀ c q, q < 2 → (r j c q).length = w)
    (h : HeapAt m aR (encRt L k r)) {idx : ℕ} (hi : idx < 2 * L * k) :
    HeapAt m (aR + idx * w) (encL (r ((idx / 2) / k) ⟨(idx / 2) % k, Nat.mod_lt _ (by nlinarith)⟩ (idx % 2))) := by
  have hk : 0 < k := by nlinarith
  have hi' : idx < 2 * (L * k) := by rw [← mul_assoc]; exact hi
  have hdiv : (idx / 2) / k < L := by
    have : idx / 2 < L * k := by omega
    exact (Nat.div_lt_iff_lt_mul hk).2 this
  set j := (idx / 2) / k
  set c : Fin k := ⟨(idx / 2) % k, Nat.mod_lt _ hk⟩
  set q := idx % 2
  have hq : q < 2 := by omega
  unfold encRt at h
  simp only [encL_flatMap] at h
  have l2 : ∀ j' < L, ∀ c' : Fin k, ((List.range 2).flatMap fun q' => encL (r j' c' q')).length = 2 * w := by
    intro j' hj' c'
    rw [length_flatMap_const (n := w) _ _ (fun q' hq' => by simp [encL, hr j' hj' c' q' (List.mem_range.1 hq')])]
    simp
  have l1 : ∀ j' < L, ((List.finRange k).flatMap fun c' =>
      (List.range 2).flatMap fun q' => encL (r j' c' q')).length = k * (2 * w) := by
    intro j' hj'
    rw [length_flatMap_const (n := 2 * w) _ _ (fun c' _ => l2 j' hj' c')]
    simp
  have h1 := heapAt_flatMap _ (List.range L) aR (fun j' hj' => l1 j' (List.mem_range.1 hj')) h j (by simpa using hdiv)
  simp only [List.getElem_range] at h1
  have h2 := heapAt_flatMap _ (List.finRange k) _ (fun c' _ => l2 j hdiv c') h1 c.val (by simp)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h2
  have h3 := heapAt_flatMap (n := w) _ (List.range 2) _
    (fun q' hq' => by simp [encL, hr j hdiv c q' (List.mem_range.1 hq')]) h2 q (by simpa using hq)
  simp only [List.getElem_range] at h3
  have hidx : (j * k + c.val) * 2 + q = idx := by
    have e1 : j * k + c.val = idx / 2 := by
      simpa [j, c, mul_comm] using Nat.div_add_mod (idx / 2) k
    omega
  have e : aR + j * (k * (2 * w)) + c.val * (2 * w) + q * w = aR + idx * w := by
    rw [← hidx]; ring
  rw [e] at h3
  exact h3

theorem flatMap_range_single {α : Type} (n : ℕ) (x : α) :
    (List.range n).flatMap (fun _ => [x]) = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.replicate_succ']

theorem massIn_eq (L k w w' z o : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) :
    encL (srcTab (2 * RecordColumnMass.dim L k)
        (fun u => WiredScreen.resize (RecordColumnMass.ports L k w z r u) w') z o) =
      ((List.range (2 * k)).flatMap fun _ =>
        (List.range w').flatMap fun _ => [if w = 0 then (0 : ℤ) else (z : ℤ)]) ++
      ((List.range (2 * L * k)).flatMap fun idx =>
        encL (WiredScreen.resize (RecordColumnMass.ports L k w z r (2 * k + idx)) w')) ++
      [(z : ℤ), (o : ℤ)] := by
  rw [encL_srcTab]
  have hdim : 2 * RecordColumnMass.dim L k = 2 * k + 2 * L * k := by unfold RecordColumnMass.dim; ring
  rw [hdim, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1; congr 1
  refine List.flatMap_congr fun u hu => ?_
  rw [ports_lt L k w z r (List.mem_range.1 hu), resize_replicate_eq]
  split_ifs <;> simp [encL, flatMap_range_single]

/-! ## The program -/

/-- Params (7): `0=L, 1=k, 2=w, 3=w', 4=z, 5=o, 6=aR`.
    `miSS1` (2 steps → depth 9): `7=2*k`, `8=2*L*k`. -/
def miSS1 : List Stp :=
  [.bd .mul (.lit 2) (.var 1), .bd .mul (.var 0) (.var 7)]

/-- Loop 1 body (`u < 2*k`, counter `9=u`, depth 10): emit `w'` copies of `(if w ≠ 0 then z else 0)`. -/
def miBody1 : LProg :=
  .ite (.var 2) (.loop (.var 3) (outsP [.var 4])) (.loop (.var 3) (outsP [.lit 0]))

/-- Loop 2 body (`idx < 2*L*k`, counter `9=idx`, depth 10):
    `10=idx*w`, `11=aR+idx*w`, call `TR [11, 2, 3]`. -/
def miSS2 : List Stp :=
  [.bd .mul (.var 9) (.var 2), .bd .add (.var 6) (.var 10)]

def miBody2 (TR : LProg) : LProg :=
  chain miSS2 (TR.call 3 12 [.var 11, .var 2, .var 3])

def massInP (TR : LProg) : LProg :=
  chain miSS1 (.seq (.loop (.var 7) miBody1) (.seq (.loop (.var 8) (miBody2 TR)) (outsP [.var 4, .var 5])))

theorem miBody1_ws : miBody1.WS 10 :=
  ⟨by simp [Atom.WS],
   ⟨by simp [Atom.WS], by simp [outsP, LProg.WS, Atom.WS]⟩,
   ⟨by simp [Atom.WS], by simp [outsP, LProg.WS, Atom.WS]⟩⟩

theorem miBody2_ws {TR : LProg} (hR : TR.WS 3) : (miBody2 TR).WS 10 :=
  chain_ws 10 miSS2 _ (by simp [miSS2, cWS, Stp.WS, Atom.WS])
    (callWS hR rfl (by simp [miSS2, Atom.WS]))

theorem massInP_ws {TR : LProg} (hR : TR.WS 3) : (massInP TR).WS 7 :=
  chain_ws 7 miSS1 _ (by simp [miSS1, cWS, Stp.WS, Atom.WS])
    ⟨⟨by simp [miSS1, Atom.WS], miBody1_ws⟩,
     ⟨⟨by simp [miSS1, Atom.WS], miBody2_ws hR⟩, by simp [miSS1, outsP, LProg.WS, Atom.WS]⟩⟩

theorem massIn_PT {TR : LProg} {cR : ℕ}
    (hR : ∀ (ws : List ℕ) (V a : ℕ), IsTwin TR 3
      (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => cR * (V + 1)) (fun _ => cR))
    (L k w w' z o aR : ℕ) (r : ℕ → Fin k → ℕ → List ℕ)
    (hr : ∀ j < L, ∀ c q, q < 2 → (r j c q).length = w) :
    PT (massInP TR) 7 [(L : ℤ), (k : ℤ), (w : ℤ), (w' : ℤ), (z : ℤ), (o : ℤ), (aR : ℤ)]
      (fun m => HeapAt m aR (encRt L k r))
      (encL (srcTab (2 * RecordColumnMass.dim L k)
        (fun u => WiredScreen.resize (RecordColumnMass.ports L k w z r u) w') z o))
      (2 + ((2 + 2 * k * ((1 + (2 + w' * (2 + 2))) + 2)) +
        ((2 + 2 * L * k * ((2 + cR * (w' + 1)) + 2)) + 4)))
      (((L + 1) * (k + 1) * (w + 1) + w').size + (cR + 4)) := by
  set M := (L + 1) * (k + 1) * (w + 1) + w' with hM
  set BF := M.size + (cR + 4) with hBF
  have hP0 : HMP (fun m => HeapAt m aR (encRt L k r)) := hmp_heapAt _ _
  have hfit : ∀ (v Z : ℕ), v ≤ 4 * M + 8 → BF ≤ Z → ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro v Z hv hZ
    have hpow : 4 * M + 8 < 2 ^ (M.size + 4) := by
      have hm : M < 2 ^ M.size := Nat.lt_size_self M
      have h16 : 2 ^ (M.size + 4) = 2 ^ M.size * 16 := by rw [pow_add]; norm_num
      omega
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt hv (lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by norm_num) (by omega)))
  set X9 : List ℤ := [(L : ℤ), (k : ℤ), (w : ℤ), (w' : ℤ), (z : ℤ), (o : ℤ), (aR : ℤ),
    ((2 * k : ℕ) : ℤ), ((2 * L * k : ℕ) : ℤ)] with hX9
  have hloop1 : PT (.loop (.var 7) miBody1) 9 X9 (fun m => HeapAt m aR (encRt L k r))
      ((List.range (2 * k)).flatMap fun _ =>
        (List.range w').flatMap fun _ => [if w = 0 then (0 : ℤ) else (z : ℤ)])
      (2 + 2 * k * ((1 + (2 + w' * (2 + 2))) + 2)) BF := by
    refine PT.loop hP0 (2 * k) (.var 7) (by simp [Atom.WS]) rfl (by simp [hX9]) (by simp [hX9, Atom.ev]; omega)
      miBody1_ws _ (1 + (2 + w' * (2 + 2))) BF fun u hu => ?_
    have hz_loop : PT (.loop (.var 3) (outsP [.var 4])) 10 (X9 ++ [(u : ℤ)])
        (fun m => HeapAt m aR (encRt L k r))
        ((List.range w').flatMap fun _ => [(z : ℤ)]) (2 + w' * (2 + 2)) BF :=
      PT.loop hP0 w' (.var 3) (by simp [Atom.WS]) rfl (by simp [hX9]) (by simp [hX9, Atom.ev])
        (by simp [outsP, LProg.WS, Atom.WS]) _ 2 BF fun _ _ =>
        PT.outs [.var 4] (by simp [Atom.WS]) BF (by simp [Atom.lmax]) _ (by simp [Atom.ev, hX9])
    have h0_loop : PT (.loop (.var 3) (outsP [.lit 0])) 10 (X9 ++ [(u : ℤ)])
        (fun m => HeapAt m aR (encRt L k r))
        ((List.range w').flatMap fun _ => [(0 : ℤ)]) (2 + w' * (2 + 2)) BF :=
      PT.loop hP0 w' (.var 3) (by simp [Atom.WS]) rfl (by simp [hX9]) (by simp [hX9, Atom.ev])
        (by simp [outsP, LProg.WS, Atom.WS]) _ 2 BF fun _ _ =>
        PT.outs [.lit 0] (by simp [Atom.WS]) BF (by simp [Atom.lmax]) _ (by simp [Atom.ev])
    refine PT.ite (.var 2) (by simp [Atom.WS]) hz_loop h0_loop ?_ ?_
    · intro hne
      have hw : w ≠ 0 := by simp [Atom.ev, hX9] at hne; exact hne
      exact ⟨by simp [hw], le_rfl, le_rfl⟩
    · intro heq
      have hw : w = 0 := by simp [Atom.ev, hX9] at heq; exact heq
      exact ⟨by simp [hw], le_rfl, le_rfl⟩
  have hloop2 : PT (.loop (.var 8) (miBody2 TR)) 9 X9 (fun m => HeapAt m aR (encRt L k r))
      ((List.range (2 * L * k)).flatMap fun idx =>
        encL (WiredScreen.resize (RecordColumnMass.ports L k w z r (2 * k + idx)) w'))
      (2 + 2 * L * k * ((2 + cR * (w' + 1)) + 2)) BF := by
    refine PT.loop hP0 (2 * L * k) (.var 8) (by simp [Atom.WS]) rfl (by simp [hX9])
      (by simp only [hX9, Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast])
      (miBody2_ws (hR [] 0 0).ws) _ (2 + cR * (w' + 1)) BF fun idx hi => ?_
    have hk : 0 < k := by nlinarith
    have hi' : idx < 2 * (L * k) := by rw [← mul_assoc]; exact hi
    have hdiv : (idx / 2) / k < L := (Nat.div_lt_iff_lt_mul hk).2 (by omega)
    set word := RecordColumnMass.ports L k w z r (2 * k + idx) with hword
    have hword_eq : word = r ((idx / 2) / k) ⟨(idx / 2) % k, Nat.mod_lt _ hk⟩ (idx % 2) :=
      ports_ge L k w z r hi
    have hword_len : word.length = w := by rw [hword_eq]; exact hr _ hdiv _ _ (by omega)
    set X12 := X9 ++ [(idx : ℤ)] ++ [((idx * w : ℕ) : ℤ), ((aR + idx * w : ℕ) : ℤ)]
    have hcall : PT (TR.call 3 12 [.var 11, .var 2, .var 3]) (10 + miSS2.length) X12
        (fun m => HeapAt m aR (encRt L k r)) (encL (WiredScreen.resize word w')) (cR * (w' + 1)) BF :=
      PT.call (hR word w' (aR + idx * w)) [.var 11, .var 2, .var 3] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, X12, hX9, hword_len],
          by rw [hword_eq]; exact heapAt_encRt hr hm hi⟩)
        _ (fun _ _ => rfl) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
    refine (PT.chain hcall (by simp [miSS2, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m hm hZ hE hM' => ?_)).mono (fun _ h => h) rfl (by simp [cCost, miSS2, Stp.cost]) le_rfl
    · simp [cEnv, miSS2, Stp.val, Atom.ev, Op.app, X12, hX9]
    · refine cOK_of_env miSS2 _ (by simp [miSS2]) ?_
      have he : cEnv m miSS2 (X9 ++ [(idx : ℤ)]) = X12 := by
        simp [cEnv, miSS2, Stp.val, Atom.ev, Op.app, X12, hX9]
      rw [he, List.drop_left]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have hle : idx * w ≤ 2 * L * k * w := Nat.mul_le_mul_right w hi.le
        exact hfit _ Z (by rw [hM]; nlinarith) hZ
      · by_cases hw0 : w = 0
        · subst hw0
          have haR : ((aR : ℕ) : ℤ).natAbs < 2 ^ Z := hE (aR : ℤ) (by simp [hX9])
          simpa using haR
        · have hrt := encRt_length L k w r hr
          have hmem : aR + idx * w < m.heap.length := by
            have h1 := hm.1
            rw [hrt] at h1
            have : idx * w + w ≤ 2 * L * k * w := by
              have := Nat.mul_le_mul_right w (show idx + 1 ≤ 2 * L * k by omega)
              rw [Nat.succ_mul] at this; exact this
            omega
          rw [Int.natAbs_natCast]
          have := hM'.2.2.2
          omega
  have hend : PT (outsP [.var 4, .var 5]) 9 X9 (fun m => HeapAt m aR (encRt L k r))
      [(z : ℤ), (o : ℤ)] (2 * 2) BF :=
    PT.outs [.var 4, .var 5] (by simp [Atom.WS]) BF (by simp [Atom.lmax]) _ (by simp [Atom.ev, hX9])
  have hbody := PT.seq hP0 hloop1 (PT.seq hP0 hloop2 hend)
  rw [max_self, max_self] at hbody
  refine (PT.chain hbody (by simp [miSS1, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
    (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) ?_ (by simp [cCost, miSS1, Stp.cost]) le_rfl
  · simp [cEnv, miSS1, Stp.val, Atom.ev, Op.app, hX9]; ring
  · refine cOK_of_env miSS1 _ (by simp [miSS1]) ?_
    have he : cEnv m miSS1 [(L : ℤ), (k : ℤ), (w : ℤ), (w' : ℤ), (z : ℤ), (o : ℤ), (aR : ℤ)] = X9 := by
      simp [cEnv, miSS1, Stp.val, Atom.ev, Op.app, hX9]; ring
    rw [he]
    have hd : X9.drop 7 = [((2 * k : ℕ) : ℤ), ((2 * L * k : ℕ) : ℤ)] := rfl
    rw [show ([(L : ℤ), (k : ℤ), (w : ℤ), (w' : ℤ), (z : ℤ), (o : ℤ), (aR : ℤ)] : List ℤ).length = 7 from rfl, hd]
    have hLkM : (L + 1) * (k + 1) ≤ M := by
      rw [hM]; exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _)
    have hk_le : k ≤ (L + 1) * (k + 1) := by nlinarith
    have hLk_le : L * k ≤ (L + 1) * (k + 1) := by nlinarith
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hfit _ Z (by omega) hZ
    · exact hfit _ Z (by rw [show 2 * L * k = 2 * (L * k) by ring]; omega) hZ
  · rw [massIn_eq, List.append_assoc]

end B1e

/-- **The floors' input table** `srcTab (2 · dim L k) (RecordColumnMass.inputs …) z o` at width `w'`. -/
theorem massIn_twin : ∃ (T : LProg) (c : ℕ), ∀ (L k w w' z o : ℕ) (r : ℕ → Fin k → ℕ → List ℕ)
    (aR : ℕ), (∀ j < L, ∀ c q, q < 2 → (r j c q).length = w) →
    IsTwin T 7 (fun xs m => xs = [(L : ℤ), (k : ℤ), (w : ℤ), (w' : ℤ), (z : ℤ), (o : ℤ), (aR : ℤ)] ∧
        HeapAt m aR (encRt L k r))
      (fun _ _ => encL (srcTab (2 * RecordColumnMass.dim L k)
        (fun u => WiredScreen.resize (RecordColumnMass.ports L k w z r u) w') z o))
      (fun _ => c * (L + 1) * (k + 1) * (w + w' + 1))
      (fun _ => ((L + 1) * (k + 1) * (w + 1) + w').size + c) := by
  obtain ⟨TR, cR, hR⟩ := Kit.resize_twin
  refine ⟨B1e.massInP TR, 20 + 2 * cR, fun L k w w' z o r aR hr => ?_⟩
  refine TW5.weaken (B1e.massIn_PT hR L k w w' z o aR r hr)
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
  · have hLk1 : 1 ≤ (L + 1) * (k + 1) := by nlinarith
    have hww1 : 1 ≤ w + w' + 1 := by omega
    have h1 : 2 + ((2 + 2 * k * ((1 + (2 + w' * (2 + 2))) + 2)) +
        ((2 + 2 * L * k * ((2 + cR * (w' + 1)) + 2)) + 4)) =
        10 + 10 * k + 8 * k * w' + 8 * L * k + 2 * cR * (L * k * (w' + 1)) := by ring
    rw [h1]
    have hLk : L * k ≤ (L + 1) * (k + 1) := by nlinarith
    have h2 : L * k * (w' + 1) ≤ (L + 1) * (k + 1) * (w + w' + 1) :=
      Nat.mul_le_mul hLk (by omega)
    have h3 : 2 * cR * (L * k * (w' + 1)) ≤ 2 * cR * ((L + 1) * (k + 1) * (w + w' + 1)) :=
      Nat.mul_le_mul_left _ h2
    have h4 : 10 + 10 * k + 8 * k * w' + 8 * L * k ≤ 20 * ((L + 1) * (k + 1) * (w + w' + 1)) := by
      have : 10 + 10 * k + 8 * k * w' + 8 * L * k ≤ 20 * ((L + 1) * (k + 1) * (w' + 1)) := by
        have e : 20 * ((L + 1) * (k + 1) * (w' + 1)) =
            20 * (L * k * w') + 20 * (L * k) + 20 * (L * w') + 20 * L + 20 * (k * w') + 20 * k + 20 * w' + 20 := by
          ring
        have e2 : 8 * k * w' = 8 * (k * w') := by ring
        have e3 : 8 * L * k = 8 * (L * k) := by ring
        rw [e, e2, e3]; omega
      exact le_trans this (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    have h5 : (20 + 2 * cR) * (L + 1) * (k + 1) * (w + w' + 1) =
        20 * ((L + 1) * (k + 1) * (w + w' + 1)) + 2 * cR * ((L + 1) * (k + 1) * (w + w' + 1)) := by ring
    rw [h5]; omega
  · omega

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
