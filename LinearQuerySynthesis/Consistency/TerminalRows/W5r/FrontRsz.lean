import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontPCode
set_option autoImplicit false

/-!
* `rsz_twin`: from `[n, V, w, a, i0]` and the words `ps` (width `w`) on the heap at `a`, the resized
  words `resize (ps (i0 + i)) V`, `i < n`, concatenated;
* `pairs_twin`: from `[n0, c, w]`, the pairs `(n0 + j, t)`, `j < c`, `t < w` (`encPr`);
* `port_twin`: from `[aR, len, base, N]` and a wire list `l` on the heap at `aR`, the wires
  `base + min x N` (`WiredProduct.port base N`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC TwinRC

theorem encWords_read {m : Mem} {a N w : ℕ} {ps : ℕ → List ℕ} (hH : HeapAt m a (encWords N ps))
    (hps : ∀ i < N, (ps i).length = w) {i j : ℕ} (hi : i < N) (hj : j < w) :
    m.heap.getD (a + (i * w + j)) 0 = ((ps i).getD j 0 : ℤ) ∧ a + (i * w + j) < m.heap.length := by
  have hflat : (List.range N).flatMap ps = RecordTerminalBatch.flat w N ps := (flat_eq w N ps hps).symm
  have hlt : i * w + j < N * w := by
    calc i * w + j < i * w + w := by omega
      _ = (i + 1) * w := by ring
      _ ≤ N * w := Nat.mul_le_mul_right _ hi
  have hlen : (encWords N ps).length = N * w := by
    simp [encWords, encL, hflat, RecordTerminalBatch.flat]
  refine ⟨?_, by have := hH.1; omega⟩
  rw [hH.2 _ (by omega), encWords, TW5.encL_getD, hflat,
    List.getD_eq_getElem _ _ (by simpa [RecordTerminalBatch.flat] using hlt)]
  simp only [RecordTerminalBatch.flat, List.getElem_ofFn]
  have hw : 0 < w := by omega
  have hdiv : (i * w + j) / w = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * w + j) % w = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]


/-! ## Resized words -/

def rszA : LProg := chain [.bd .add (.var 9) (.var 6), .hg (.var 12)] (outsP [.var 13])
def rszB : LProg := chain [.bd .add (.var 9) (.var 11), .hg (.var 12)] (outsP [.var 13])

def rszSS : List Stp :=
  [.bd .add (.var 4) (.var 5), .bd .mul (.var 7) (.var 2), .bd .add (.var 3) (.var 8), .bd .lt (.var 6) (.var 2),
    .bd .sub (.var 2) (.lit 1)]

def rszBody : LProg := .ite (.var 2) (chain rszSS (.ite (.var 10) rszA rszB)) (outsP [.lit 0])

/-- Parameters `[n, V, w, a, i0]`. -/
def rszP : LProg := .loop (.var 0) (.loop (.var 1) rszBody)

/-- The cells of the resized words. -/
def rszOut (n V w i0 : ℕ) (ps : ℕ → List ℕ) : List ℤ :=
  (List.range n).flatMap fun i => (List.range V).map fun t => (((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)

theorem rszOut_eq (n V w i0 N : ℕ) (ps : ℕ → List ℕ) (hps : ∀ i < N, (ps i).length = w) (hn : i0 + n ≤ N) :
    rszOut n V w i0 ps = encL ((List.range n).flatMap fun i => WiredScreen.resize (ps (i0 + i)) V) := by
  simp only [rszOut, encL, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  rw [resize_eq, hps (i0 + i) (by simp at hi; omega), List.map_map]
  rfl

theorem rszBody_PT (n V w a i0 N : ℕ) (ps : ℕ → List ℕ) (hps : ∀ i < N, (ps i).length = w)
    (hn : i0 + n ≤ N) (i t : ℕ) (hi : i < n) :
    PT rszBody 7 ([(n : ℤ), (V : ℤ), (w : ℤ), (a : ℤ), (i0 : ℤ)] ++ [(i : ℤ)] ++ [(t : ℤ)])
      (fun m => HeapAt m a (encWords N ps)) [(((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)] 12 2 := by
  set X7 : List ℤ := [(n : ℤ), (V : ℤ), (w : ℤ), (a : ℤ), (i0 : ℤ)] ++ [(i : ℤ)] ++ [(t : ℤ)] with hX7
  have hwsA : rszA.WS 12 := by simp [rszA, chain, outsP, LProg.WS, Atom.WS]
  have hwsB : rszB.WS 12 := by simp [rszB, chain, outsP, LProg.WS, Atom.WS]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have h := PT.outs (k := 7) (X := X7) (P := fun m => HeapAt m a (encWords N ps)) [.lit 0]
      (by simp [Atom.WS]) 2 (by simp [Atom.lmax]) [(((ps (i0 + i)).getD (min t (0 - 1)) 0 : ℕ) : ℤ)]
      (by
        have : ps (i0 + i) = [] := List.length_eq_zero_iff.mp (hps _ (by omega))
        simp [Atom.ev, this])
    exact (PT.ite_neg (by simp [Atom.WS]) (chain_ws 7 rszSS _ (by simp [rszSS, cWS, Stp.WS, Atom.WS])
      (by simp [LProg.WS, Atom.WS, hwsA, hwsB, rszSS])) (by simp [hX7, Atom.ev]) h).mono (fun _ h => h) rfl
      (by simp) le_rfl
  · set X12 : List ℤ := X7 ++ [(i0 : ℤ) + (i : ℤ), ((i0 : ℤ) + (i : ℤ)) * (w : ℤ),
        (a : ℤ) + ((i0 : ℤ) + (i : ℤ)) * (w : ℤ), if (t : ℤ) < (w : ℤ) then 1 else 0, (w : ℤ) - 1] with hX12
    have hread : ∀ j < w, ∀ m, HeapAt m a (encWords N ps) →
        m.heap.getD (((a : ℤ) + ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) + (j : ℤ)).toNat) 0 =
          (((ps (i0 + i)).getD j 0 : ℕ) : ℤ) ∧
        ((a : ℤ) + ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) + (j : ℤ)).toNat < m.heap.length := by
      intro j hj m hm
      have e : ((a : ℤ) + ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) + (j : ℤ)).toNat = a + ((i0 + i) * w + j) := by
        rw [show (a : ℤ) + ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) + (j : ℤ) = ((a + ((i0 + i) * w + j) : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast]
      rw [e]; exact encWords_read hm hps (by omega) hj
    have hAt : t < w → PT rszA 12 X12 (fun m => HeapAt m a (encWords N ps))
        [(((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)] 5 2 := by
      intro ht
      have h := PT.outs (k := 12 + 2) (P := fun m => HeapAt m a (encWords N ps))
        (X := X12 ++ [(a : ℤ) + ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) + (t : ℤ), (((ps (i0 + i)).getD t 0 : ℕ) : ℤ)])
        [.var 13] (by simp [Atom.WS]) 2 (by simp [Atom.lmax]) [(((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)]
        (by simp [Atom.ev, hX12, hX7, show min t (w - 1) = t by omega])
      refine (PT.chain (ss := [.bd .add (.var 9) (.var 6), .hg (.var 12)]) h (by simp [cWS, Stp.WS, Atom.WS])
        (fun m hm => ?_) (fun Z m hm _ _ hM => ?_)).mono (fun _ h => h) rfl (by simp [cCost, Stp.cost]) le_rfl
      · simp only [cEnv, Stp.val, Atom.ev, Op.app, hX12, hX7, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, (hread t ht m hm).1]
      · simp only [cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX12, hX7, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero]
        refine ⟨?_, (hread t ht m hm).2, trivial⟩
        have hiw : 0 ≤ ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) := by positivity
        have := (hread t ht m hm).2; have := hM.2.2.2; omega
    have hBt : ¬ t < w → PT rszB 12 X12 (fun m => HeapAt m a (encWords N ps))
        [(((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)] 5 2 := by
      intro ht
      have h := PT.outs (k := 12 + 2) (P := fun m => HeapAt m a (encWords N ps))
        (X := X12 ++ [(a : ℤ) + ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) + ((w : ℤ) - 1),
          (((ps (i0 + i)).getD (w - 1) 0 : ℕ) : ℤ)])
        [.var 13] (by simp [Atom.WS]) 2 (by simp [Atom.lmax]) [(((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)]
        (by simp [Atom.ev, hX12, hX7, show min t (w - 1) = w - 1 by omega])
      have hr := hread (w - 1) (by omega)
      have e : ((w : ℤ) - 1) = ((w - 1 : ℕ) : ℤ) := by omega
      refine (PT.chain (ss := [.bd .add (.var 9) (.var 11), .hg (.var 12)]) h (by simp [cWS, Stp.WS, Atom.WS])
        (fun m hm => ?_) (fun Z m hm _ _ hM => ?_)).mono (fun _ h => h) rfl (by simp [cCost, Stp.cost]) le_rfl
      · simp only [cEnv, Stp.val, Atom.ev, Op.app, hX12, hX7, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, e, (hr m hm).1]
      · simp only [cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX12, hX7, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, e]
        refine ⟨?_, (hr m hm).2, trivial⟩
        have hiw : 0 ≤ ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) := by positivity
        have := (hr m hm).2; have := hM.2.2.2; omega
    have hite : PT (.ite (.var 10) rszA rszB) (7 + rszSS.length) X12 (fun m => HeapAt m a (encWords N ps))
        [(((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)] 6 2 := by
      by_cases ht : t < w
      · exact PT.ite_pos (by simp [Atom.WS]) hwsB (by simp [hX12, hX7, Atom.ev, ht]) (hAt ht)
      · exact PT.ite_neg (by simp [Atom.WS]) hwsA (by simp [hX12, hX7, Atom.ev, ht]) (hBt ht)
    have hch := PT.chain (ss := rszSS) (X := X7) hite (by simp [rszSS, cWS, Stp.WS, Atom.WS]) (fun m _ => by
        simp [cEnv, Stp.val, Atom.ev, Op.app, rszSS, hX12, hX7]) (fun Z m hm hB hE hM => by
        obtain ⟨hr, hl⟩ := hread 0 hw m hm
        have := hM.2.2.2
        have hiw : ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) ≥ 0 := by positivity
        have hiw' : ((i0 : ℤ) + (i : ℤ)) * 1 ≤ ((i0 : ℤ) + (i : ℤ)) * (w : ℤ) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        have hwE : ((w : ℤ)).natAbs < 2 ^ Z := hE _ (by simp [hX7])
        simp only [rszSS, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX7, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero]
        push_cast at hl
        refine ⟨by omega, by omega, by omega, by split <;> simp; omega, by omega, trivial⟩)
    exact (PT.ite_pos (c := .var 2) (q := outsP [.lit 0]) (by simp [Atom.WS]) (by simp [outsP, LProg.WS, Atom.WS]) (by simp [hX7, Atom.ev]; omega)
      hch).mono (fun _ h => h) rfl (by simp [cCost, rszSS, Stp.cost]) le_rfl

/-- **The resized input words.** -/
theorem rsz_twin (n V w a i0 N : ℕ) (ps : ℕ → List ℕ) (hps : ∀ i < N, (ps i).length = w)
    (hn : i0 + n ≤ N) :
    IsTwin rszP 5 (fun xs m => xs = [(n : ℤ), (V : ℤ), (w : ℤ), (a : ℤ), (i0 : ℤ)] ∧ HeapAt m a (encWords N ps))
      (fun _ _ => encL ((List.range n).flatMap fun i => WiredScreen.resize (ps (i0 + i)) V))
      (fun _ => 2 + n * (2 + V * 14 + 2)) (fun _ => 2) := by
  have hP := hmp_heapAt a (encWords N ps)
  have hws : rszBody.WS 7 := by
    simp [rszBody, rszA, rszB, rszSS, chain, outsP, LProg.WS, Atom.WS]
  have h := PT.loop (k := 5) hP n (.var 0) (X := [(n : ℤ), (V : ℤ), (w : ℤ), (a : ℤ), (i0 : ℤ)])
    (by simp [Atom.WS]) rfl
    (by simp) (by simp [Atom.ev]) (by simp [LProg.WS, Atom.WS, hws])
    (fun i => (List.range V).map fun t => (((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)) (2 + V * 14) 2
    (fun i hi => (PT.loop (k := 6) hP V (.var 1) (by simp [Atom.WS]) rfl (by simp) (by simp [Atom.ev]) hws
      (fun t => [(((ps (i0 + i)).getD (min t (w - 1)) 0 : ℕ) : ℤ)]) 12 2
      (fun t _ => rszBody_PT n V w a i0 N ps hps hn i t hi)).mono (fun _ h => h)
      (by rw [List.map_eq_flatMap]) le_rfl le_rfl)
  refine TW5.weaken h (fun _ _ _ hx => hx) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  rw [← rszOut_eq n V w i0 N ps hps hn]; rfl

/-! ## Pair lists -/

/-- Parameters `[n0, c, w]`: the pairs `(n0 + j, t)`. -/
def pairsP : LProg := .loop (.var 1) (.loop (.var 2) (chain [.bd .add (.var 0) (.var 3)] (outsP [.var 5, .var 4])))

def pairsL (n0 c w : ℕ) : List (ℕ × ℕ) := (List.range c).flatMap fun j => (List.range w).map fun t => (n0 + j, t)

theorem pairs_twin (n0 c w : ℕ) :
    IsTwin pairsP 3 (fun xs _ => xs = [(n0 : ℤ), (c : ℤ), (w : ℤ)]) (fun _ _ => encPr (pairsL n0 c w))
      (fun _ => 2 + c * (2 + w * 7 + 2)) (fun _ => (n0 + c).size + 1) := by
  have hP := hmp_true
  have h := PT.loop (k := 3) hP c (.var 1) (X := [(n0 : ℤ), (c : ℤ), (w : ℤ)])
    (body := .loop (.var 2) (chain [.bd .add (.var 0) (.var 3)] (outsP [.var 5, .var 4]))) (by simp [Atom.WS]) rfl (by simp)
    (by simp [Atom.ev]) (by simp [chain, outsP, LProg.WS, Atom.WS])
    (fun j => (List.range w).flatMap fun t : ℕ => [((n0 + j : ℕ) : ℤ), (t : ℤ)]) (2 + w * 7) ((n0 + c).size + 1)
    (fun j hj => (PT.loop (k := 4) hP w (.var 2) (body := chain [.bd .add (.var 0) (.var 3)] (outsP [.var 5, .var 4])) (by simp [Atom.WS]) rfl (by simp) (by simp [Atom.ev])
      (by simp [chain, outsP, LProg.WS, Atom.WS]) (fun t : ℕ => [((n0 + j : ℕ) : ℤ), (t : ℤ)]) 5 ((n0 + c).size + 1)
      (fun t _ => by
        have h := PT.outs (k := 5 + 1) (P := fun _ => True)
          (X := [(n0 : ℤ), (c : ℤ), (w : ℤ)] ++ [(j : ℤ)] ++ [(t : ℤ)] ++ [(n0 : ℤ) + (j : ℤ)])
          [.var 5, .var 4] (by simp [Atom.WS]) ((n0 + c).size + 1) (by simp [Atom.lmax])
          [((n0 + j : ℕ) : ℤ), (t : ℤ)] (by simp [Atom.ev])
        refine (PT.chain (ss := [.bd .add (.var 0) (.var 3)]) h (by simp [cWS, Stp.WS, Atom.WS])
          (fun m _ => by simp [cEnv, Stp.val, Atom.ev, Op.app]) (fun Z m _ hB _ _ => ?_)).mono (fun _ h => h) rfl
          (by simp [cCost, Stp.cost]) le_rfl
        simp only [cOK, Stp.OK, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero, and_true]
        have h1 := Nat.lt_size_self (n0 + c)
        have h2 : 2 ^ (n0 + c).size ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)).mono (fun _ h => h) rfl le_rfl le_rfl)
  refine TW5.weaken h (fun _ _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  simp only [pairsL, encPr, List.flatMap_assoc, List.flatMap_map]

/-! ## Port maps -/

def portBody : LProg :=
  chain [.bd .add (.var 0) (.var 4), .hg (.var 5), .bd .lt (.var 6) (.var 3)]
    (.ite (.var 7) (chain [.bd .add (.var 2) (.var 6)] (outsP [.var 8]))
      (chain [.bd .add (.var 2) (.var 3)] (outsP [.var 8])))

/-- Parameters `[aR, len, base, N]`. -/
def portP : LProg := .loop (.var 1) portBody

theorem port_twin (aR base N : ℕ) (l : List ℕ) :
    IsTwin portP 4 (fun xs m => xs = [(aR : ℤ), (l.length : ℤ), (base : ℤ), (N : ℤ)] ∧ HeapAt m aR (encL l))
      (fun _ _ => encL (l.map (WiredProduct.port base N))) (fun _ => 2 + l.length * 12)
      (fun _ => (base + N).size + 1) := by
  have hP := hmp_heapAt aR (encL l)
  set X : List ℤ := [(aR : ℤ), (l.length : ℤ), (base : ℤ), (N : ℤ)] with hX
  have hbody : ∀ i < l.length, PT portBody 5 (X ++ [(i : ℤ)]) (fun m => HeapAt m aR (encL l))
      [((WiredProduct.port base N (l.getD i 0) : ℕ) : ℤ)] 10 ((base + N).size + 1) := by
    intro i hi
    set x := l.getD i 0 with hxdef
    set X8 : List ℤ := X ++ [(i : ℤ)] ++ [(aR : ℤ) + (i : ℤ), (x : ℤ), if (x : ℤ) < (N : ℤ) then 1 else 0]
      with hX8
    have hlit : ∀ v Z, v ≤ base + N → (base + N).size + 1 ≤ Z → (v : ℤ).natAbs < 2 ^ Z := by
      intro v Z hv hZ
      have h1 := Nat.lt_size_self (base + N)
      have h2 : 2 ^ (base + N).size ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [Int.natAbs_natCast]; omega
    have hA : x < N → PT (chain [.bd .add (.var 2) (.var 6)] (outsP [.var 8])) 8 X8
        (fun m => HeapAt m aR (encL l)) [((WiredProduct.port base N x : ℕ) : ℤ)] 3 ((base + N).size + 1) := by
      intro hxN
      have h := PT.outs (k := 8 + 1) (P := fun m => HeapAt m aR (encL l)) (X := X8 ++ [(base : ℤ) + (x : ℤ)])
        [.var 8] (by simp [Atom.WS]) ((base + N).size + 1) (by simp [Atom.lmax])
        [((WiredProduct.port base N x : ℕ) : ℤ)]
        (by simp [Atom.ev, hX8, hX, WiredProduct.port, show min x N = x by omega])
      refine (PT.chain (ss := [.bd .add (.var 2) (.var 6)]) h (by simp [cWS, Stp.WS, Atom.WS])
        (fun m _ => by simp [cEnv, Stp.val, Atom.ev, Op.app, hX8, hX]) (fun Z m _ hB _ _ => ?_)).mono
        (fun _ h => h) rfl (by simp [cCost, Stp.cost]) le_rfl
      simp only [cOK, Stp.OK, Atom.ev, Op.app, hX8, hX, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, and_true]
      have := hlit (base + x) Z (by omega) hB
      push_cast at this; exact this
    have hB' : ¬ x < N → PT (chain [.bd .add (.var 2) (.var 3)] (outsP [.var 8])) 8 X8
        (fun m => HeapAt m aR (encL l)) [((WiredProduct.port base N x : ℕ) : ℤ)] 3 ((base + N).size + 1) := by
      intro hxN
      have h := PT.outs (k := 8 + 1) (P := fun m => HeapAt m aR (encL l)) (X := X8 ++ [(base : ℤ) + (N : ℤ)])
        [.var 8] (by simp [Atom.WS]) ((base + N).size + 1) (by simp [Atom.lmax])
        [((WiredProduct.port base N x : ℕ) : ℤ)]
        (by simp [Atom.ev, hX8, hX, WiredProduct.port, show min x N = N by omega])
      refine (PT.chain (ss := [.bd .add (.var 2) (.var 3)]) h (by simp [cWS, Stp.WS, Atom.WS])
        (fun m _ => by simp [cEnv, Stp.val, Atom.ev, Op.app, hX8, hX]) (fun Z m _ hB _ _ => ?_)).mono
        (fun _ h => h) rfl (by simp [cCost, Stp.cost]) le_rfl
      simp only [cOK, Stp.OK, Atom.ev, Op.app, hX8, hX, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, and_true]
      have := hlit (base + N) Z (by omega) hB
      push_cast at this; exact this
    have hite : PT (.ite (.var 7) (chain [.bd .add (.var 2) (.var 6)] (outsP [.var 8]))
        (chain [.bd .add (.var 2) (.var 3)] (outsP [.var 8]))) (5 + 3) X8 (fun m => HeapAt m aR (encL l))
        [((WiredProduct.port base N x : ℕ) : ℤ)] 4 ((base + N).size + 1) := by
      by_cases hxN : x < N
      · exact PT.ite_pos (by simp [Atom.WS]) (by simp [chain, outsP, LProg.WS, Atom.WS])
          (by simp [hX8, hX, Atom.ev, hxN]) (hA hxN)
      · exact PT.ite_neg (by simp [Atom.WS]) (by simp [chain, outsP, LProg.WS, Atom.WS])
          (by simp [hX8, hX, Atom.ev, hxN]) (hB' hxN)
    refine (PT.chain (ss := [.bd .add (.var 0) (.var 4), .hg (.var 5), .bd .lt (.var 6) (.var 3)]) hite
      (by simp [cWS, Stp.WS, Atom.WS]) (fun m hm => ?_) (fun Z m hm hB _ hM => ?_)).mono (fun _ h => h) rfl
      (by simp [cCost, Stp.cost]) le_rfl
    · have e : ((aR : ℤ) + (i : ℤ)).toNat = aR + i := by omega
      have r := TW5.heapAt_encL hm hi
      simp only [cEnv, Stp.val, Atom.ev, Op.app, hX8, hX, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, e, r, hxdef]
    · have e : ((aR : ℤ) + (i : ℤ)).toNat = aR + i := by omega
      have r := TW5.heapAt_encL hm hi
      have hl := TW5.heapAt_encL_lt hm hi
      have := hM.2.2.2
      simp only [cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, e, r]
      refine ⟨by omega, hl, by split <;> simp; omega, trivial⟩
  have h := PT.loop (k := 4) hP l.length (.var 1) (X := X) (by simp [Atom.WS]) rfl (by simp [hX])
    (by simp [Atom.ev, hX])
    (by simp [portBody, chain, outsP, LProg.WS, Atom.WS]) _ 10 ((base + N).size + 1) hbody
  refine TW5.weaken h (fun _ _ _ hx => hx) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  rw [← List.map_eq_flatMap]
  simp only [encL, List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by simpa using h1)]

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
