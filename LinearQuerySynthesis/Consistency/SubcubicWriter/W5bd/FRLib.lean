import LinearQuerySynthesis.Consistency.SubcubicCounts.FieldRead
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Iface
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Iface
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue2
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalStack
import LinearQuerySynthesis.RandomSubcubic.WiredArrayCap
import LinearQuerySynthesis.RandomSubcubic.RecordWordMask
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchProgram
import LinearQuerySynthesis.RandomSubcubic.JointOutputFile
import LinearQuerySynthesis.RandomSubcubic.SameFormula
import LinearQuerySynthesis.RandomSubcubic.RecursiveTape
import LinearQuerySynthesis.RandomSubcubic.PhysicalBank
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA

-- Library of heap-monotonicity combinators (`HMono`, `pt_call`, `pt_mat`, `pt_seq2`, `pt_out`)
-- and word-compiler invariants over `SubcubicCounts.FieldRead` in namespace `RowTwin.FRR`.
--

set_option autoImplicit false

/-!
* `HMono`: a memory fact that reads the heap only and survives heap growth; `pt_call`, `pt_mat`,
  `pt_seq2`, `pt_out`, `loop_inv`: the PT combinators (`Point`) for calls, copies to the heap
  (with the copy's address universally quantified), sequencing with a changing memory fact, and loops.
* `comp_WF'`, `wcirc_reads`, `wout_length`: structural well-formedness and output-width invariants
  of the word compiler over `SubcubicCounts.FieldRead`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

namespace FRR

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-! ## Memory facts -/

/-- A memory fact reading the heap only, kept when the heap grows (the output may change). -/
def HMono (Q : Mem → Prop) : Prop := ∀ (m : Mem) (t b : List ℤ), Q m → Q ⟨b, m.heap ++ t⟩

theorem HMono.stable {Q : Mem → Prop} (h : HMono Q) : StableM Q := fun m P env hq => by
  obtain ⟨t, ht⟩ := run_hprefix P env m
  have e : P.run env m = ⟨(P.run env m).buf, m.heap ++ t⟩ := by rw [← ht]
  rw [e]; exact h m t _ hq

theorem hmono_heapAt (a : ℕ) (l : List ℤ) : HMono (fun m => HeapAt m a l) := fun m t _ h =>
  ⟨by simp only [List.length_append]; have := h.1; omega,
    fun j hj => by
      show (m.heap ++ t).getD (a + j) 0 = _
      rw [getD_append_lt (by have := h.1; omega)]; exact h.2 j hj⟩

theorem hmono_and {Q R : Mem → Prop} (h1 : HMono Q) (h2 : HMono R) : HMono (fun m => Q m ∧ R m) :=
  fun m t b h => ⟨h1 m t b h.1, h2 m t b h.2⟩

theorem hmono_true : HMono (fun _ => True) := fun _ _ _ _ => trivial

theorem heapAt_matMem_new' (m m1 : Mem) (v : List ℤ) : HeapAt (matMem m m1 v) m1.heap.length v := by
  refine ⟨by simp [matMem], fun j hj => ?_⟩
  simp only [matMem, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-! ## PT combinators -/

section PTC

variable {L : List ℤ} {Q : Mem → Prop}

/-- **A call of a twin given at its own argument list.** -/
theorem pt_call {T : LProg} {k : ℕ} {L' : List ℤ} {Q' : Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs m => xs = L' ∧ Q' m) (fun _ _ => o) (fun _ => W) (fun _ => B))
    (args : List Atom) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS L.length)
    (hv : argVals L args = L') (hq : ∀ m, Q m → Q' m) {B' : ℕ} (hB : B ≤ B') (hl : argsLmax args ≤ B') :
    PT (T.call k L.length args) L Q o W B' := by
  have := call h args hk hargs (fun xs m => xs = L ∧ Q m) (fun xs m _ hp => ⟨by rw [hp.1, hv], hq m hp.2⟩)
  exact weaken this (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => max_le hB hl)

/-- **Copy to the heap, then continue**, the address of the copy universally quantified. -/
theorem pt_mat {T body : LProg} {v o : List ℤ} {WT WB B : ℕ} (hQ : HMono Q) (hT : PT T L Q v WT B)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB B) :
    PT (matP L.length (shiftP T L.length 1) body) L Q o (WT + 7 * v.length + WB + 10) B := by
  have hb' : IsTwin body (L.length + 3)
      (fun ys m => ∃ a : ℕ, ys = L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)] ∧
        (Q m ∧ HeapAt m a v)) (fun _ _ => o) (fun _ => WB) (fun _ => B) :=
    { ws := by simpa using (hb 0).ws
      run := fun ys m _ ⟨a, hy, hq⟩ => (hb a).run ys m (by subst hy; simp) ⟨hy, hq⟩
      work := fun ys m _ ⟨a, hy, hq⟩ => (hb a).work ys m (by subst hy; simp) ⟨hy, hq⟩
      fits := fun Z ys m _ ⟨a, hy, hq⟩ => (hb a).fits Z ys m (by subst hy; simp) ⟨hy, hq⟩ }
  refine IsTwin.mat hT hb' (fun xs m _ hp => ?_) _ _ (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨hx, hq⟩ := hp
  subst hx
  refine ⟨(T.run xs m).heap.length, rfl, ?_, heapAt_matMem_new' _ _ _⟩
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  have e : matMem m (T.run xs m) v = ⟨m.buf, m.heap ++ (t ++ v)⟩ := by
    simp [matMem, ht]
  rw [e]; exact hQ m _ _ hq

/-- **Sequencing** with the memory fact of the second part established by the first. -/
theorem pt_seq2 {P P' : LProg} {Q2 : Mem → Prop} {o1 o2 : List ℤ} {W1 W2 B : ℕ}
    (h1 : PT P L Q o1 W1 B) (h2 : PT P' L Q2 o2 W2 B) (hpost : ∀ m, Q m → Q2 (P.run L m)) :
    PT (.seq P P') L Q (o1 ++ o2) (W1 + W2) B := by
  have := seq h1 h2 (fun xs m _ hp => ⟨hp, by rw [hp.1]; exact ⟨rfl, hpost m hp.2⟩⟩) (fun _ _ _ _ => rfl)
  exact weaken this (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => (max_self B).le)

/-- Sequencing under a stable fact, one fit width. -/
theorem pt_seqB {P P' : LProg} {o1 o2 : List ℤ} {W1 W2 B : ℕ} (hS : StableM Q)
    (h1 : PT P L Q o1 W1 B) (h2 : PT P' L Q o2 W2 B) : PT (.seq P P') L Q (o1 ++ o2) (W1 + W2) B :=
  pt_seq2 h1 h2 (fun m hq => hS m P L hq)

theorem pt_out (a : Atom) (ha : a.WS L.length) {x : ℤ} (hx : a.ev L = x) :
    PT (.out a) L Q [x] 2 a.lmax :=
  weaken (out a ha _) (fun _ _ _ hp => hp) (fun xs _ _ hp => by rw [hp.1, hx]) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

theorem pt_push (a : Atom) (ha : a.WS L.length) : PT (.push a) L Q [] 2 a.lmax := push a ha _

/-- The run of a loop keeps an invariant. -/
theorem loop_inv (cA : Atom) (body : LProg) {C : ℕ} (hC : (cA.ev L).toNat = C) (Inv : ℕ → Mem → Prop)
    (hpost : ∀ i < C, ∀ m, Inv i m → Inv (i + 1) (body.run (L ++ [(i : ℤ)]) m)) (m : Mem) (h0 : Inv 0 m) :
    Inv C ((LProg.loop cA body).run L m) := by
  have key : ∀ k i m', i + k = C → Inv i m' →
      Inv C (iterM (fun i m' => body.run (L ++ [(i : ℤ)]) m') i k m') := by
    intro k
    induction k with
    | zero => intro i m' hi h; simp only [Nat.add_zero] at hi; subst hi; exact h
    | succ k ih =>
      intro i m' hi h
      exact ih (i + 1) _ (by omega) (hpost i (by omega) m' h)
  show Inv C (iterM _ 0 (cA.ev L).toNat m)
  rw [hC]; exact key C 0 m (by omega) h0

end PTC

/-! ## Arithmetic helpers -/

theorem natAbs_lt_of_le {x Z : ℕ} {y : ℕ} (h : x ≤ y) (hy : y < 2 ^ Z) : ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  simp only [Int.natAbs_natCast]; omega

theorem lt_pow_of_size_le {x Z C : ℕ} (h : x.size + C ≤ Z) : x < 2 ^ Z :=
  lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lt_pow_of_lt {x Z : ℕ} (h : x < Z) : x < 2 ^ Z := lt_trans h Nat.lt_two_pow_self

theorem envB_get {Z : ℕ} {L : List ℤ} (h : EnvB Z L) {x : ℕ} (hx : (x : ℤ) ∈ L) : x < 2 ^ Z := by
  have := h _ hx; simpa using this

@[simp] theorem monus_nat (a b : ℕ) : max ((a : ℤ) - (b : ℤ)) 0 = ((a - b : ℕ) : ℤ) := by omega

@[simp] theorem monus_one (a : ℕ) : max ((a : ℤ) - 1) 0 = ((a - 1 : ℕ) : ℤ) := by omega

/-! ## The word compiler: structural lemmas -/

theorem wwf_cons' {n : ℕ} {ins : WIns} {is : List WIns} (h : WWF n (ins :: is)) :
    ins.Reads n ∧ WWF (n + 1) is := by
  refine ⟨h 0 (by simp), fun j hj => ?_⟩
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem addSum_lt'' : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), ∀ i ∈ addSum k as bs c, i < k + (addW k as bs c).length
  | k, a :: as, b :: bs, c, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    simp only [addW, List.length_append, fullAdd, List.length_cons, List.length_nil]
    rcases hi with hi | hi
    · omega
    · have := addSum_lt'' (k + 5) as bs (k + 4) i hi; omega
  | _, [], _, _, i, hi => by simp [addSum] at hi
  | _, _ :: _, [], _, i, hi => by simp [addSum] at hi

theorem below_append' {k : ℕ} {a b : List ℕ} (ha : Below k a) (hb : Below k b) : Below k (a ++ b) := by
  intro i hi; rcases List.mem_append.1 hi with h | h; exacts [ha i h, hb i h]

theorem below_replicate' {k z j : ℕ} (hz : z < k) : Below k (List.replicate j z) := by
  intro i hi; rw [List.eq_of_mem_replicate hi]; exact hz

theorem mulStep_wf' {W z0 k : ℕ} {as acc : List ℕ} {j b : ℕ} (has : as.length = W) (hacc : acc.length = W)
    (hj : j ≤ W) (hak : Below k as) (hacck : Below k acc) (hb : b < k) (hz : z0 < k) :
    WF k (mulStep W z0 as k acc j b).1 ∧
      Below (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2 ∧
      (mulStep W z0 as k acc j b).2.length = W := by
  have hl : (List.replicate j z0 ++ List.range' k (W - j)).length = acc.length := by simp [hacc]; omega
  have hand : (andG b (as.take (W - j))).length = W - j := by simp [andG_length, has]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mulStep]
    refine WF_append (andG_WF (fun i hi => hak i (List.mem_of_mem_take hi)) hb) ?_
    rw [hand]
    exact addW_WF _ _ _ _ (hacck.mono (by omega))
      (below_append' (below_replicate' (by omega)) (below_range' k (W - j))) (by omega)
  · intro i hi
    simp only [mulStep] at hi ⊢
    have := addSum_lt'' (k + (W - j)) acc (List.replicate j z0 ++ List.range' k (W - j)) z0 i hi
    rw [List.length_append, hand]; omega
  · simp only [mulStep]; rw [addSum_length _ _ _ _ hl.symm, hacc]

theorem mulAux_wf' {W z0 : ℕ} {as : List ℕ} (has : as.length = W) : ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ),
    acc.length = W → j + bs.length ≤ W → Below k as → Below k bs → Below k acc → z0 < k →
    WF k (mulAux W z0 as k acc j bs).1 ∧
      Below (k + (mulAux W z0 as k acc j bs).1.length) (mulAux W z0 as k acc j bs).2 ∧
      (mulAux W z0 as k acc j bs).2.length = W
  | [], k, acc, j, hacc, _, _, _, hacck, _ => by
    simp only [mulAux, List.length_nil, Nat.add_zero]
    exact ⟨fun j hj => absurd hj (by simp), hacck, hacc⟩
  | b :: bs, k, acc, j, hacc, hj, hak, hbk, hacck, hz => by
    obtain ⟨w1, b1, l1⟩ := mulStep_wf' (j := j) (b := b) has hacc (by simp at hj; omega) hak hacck
      (hbk b (by simp)) hz
    obtain ⟨w2, b2, l2⟩ := mulAux_wf' has bs (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) l1
      (by simp at hj; omega) (hak.mono (Nat.le_add_right _ _))
      (fun i hi => lt_of_lt_of_le (hbk i (by simp [hi])) (Nat.le_add_right _ _)) b1
      (lt_of_lt_of_le hz (Nat.le_add_right _ _))
    simp only [mulAux]
    refine ⟨WF_append w1 w2, ?_, l2⟩
    rw [List.length_append, ← Nat.add_assoc]; exact b2

theorem compIns_wf' {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} (hW : 1 ≤ W) (hz0 : z0 < k) (hz1 : z1 < k)
    (hR : ∀ i < n, Below k (R i)) (hRl : ∀ i, (R i).length = W) {ins : WIns} (hins : ins.Reads n) :
    WF k (compIns W z0 z1 k R ins).1 ∧
      Below (k + (compIns W z0 z1 k R ins).1.length) (compIns W z0 z1 k R ins).2 := by
  cases ins with
  | cst c =>
    refine ⟨natG_WF k W _, ?_⟩
    simp only [compIns, natG_length]; exact below_range' k W
  | add i j =>
    obtain ⟨hi, hj⟩ := hins
    exact ⟨addW_WF _ _ _ _ (hR i hi) (hR j hj) hz0, fun t ht => addSum_lt'' _ _ _ _ t ht⟩
  | sub i j =>
    obtain ⟨hi, hj⟩ := hins
    exact ⟨subG_WF (hR i hi) (hR j hj) hz1, subOut_below (by rw [hRl, hRl])⟩
  | mul i j =>
    obtain ⟨hi, hj⟩ := hins
    obtain ⟨w, b, -⟩ := mulAux_wf' (z0 := z0) (hRl i) (R j) k (List.replicate W z0) 0 (by simp)
      (by rw [hRl]; omega) (hR i hi) (hR j hj) (below_replicate' hz0) hz0
    exact ⟨w, b⟩
  | sar i c =>
    have hi : i < n := hins
    refine ⟨fun j hj => absurd hj (by simp [compIns]), ?_⟩
    simp only [compIns, List.length_nil, Nat.add_zero]
    exact sarW_below (by intro h; have := hRl i; rw [h] at this; simp at this; omega) (hR i hi) c

theorem compIns_len' {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hRl : ∀ i, (R i).length = W) (ins : WIns) :
    (compIns W z0 z1 k R ins).2.length = W :=
  (Refined.LX.lcompIns_len (z0 := z0) (z1 := z1) (k := k) hRl (.w ins)).2

/-- **The word compiler reads only earlier wires**, and its register words lie among the wires. -/
theorem comp_WF' {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    WWF n prog → z0 < k → z1 < k → (∀ i < n, Below k (R i)) → (∀ i, (R i).length = W) →
    WF k (SLC.comp W z0 z1 k R n prog).1 ∧
      ∀ j < n + prog.length, Below (k + (SLC.comp W z0 z1 k R n prog).1.length) ((SLC.comp W z0 z1 k R n prog).2 j)
  | [], k, R, n, _, _, _, hR, _ => ⟨fun j hj => absurd hj (by simp [SLC.comp]),
      fun j hj => by simpa [SLC.comp] using hR j (by simpa using hj)⟩
  | ins :: is, k, R, n, hw, hz0, hz1, hR, hRl => by
    obtain ⟨hr, hw'⟩ := wwf_cons' hw
    obtain ⟨w1, b1⟩ := compIns_wf' hW hz0 hz1 hR hRl hr
    set c := compIns W z0 z1 k R ins
    have hR' : ∀ i < n + 1, Below (k + c.1.length) (Function.update R n c.2 i) := by
      intro i hi
      by_cases h : i = n
      · subst h; simpa using b1
      · rw [Function.update_of_ne h]; exact (hR i (by omega)).mono (by omega)
    have hRl' : ∀ i, (Function.update R n c.2 i).length = W := by
      intro i
      by_cases h : i = n
      · subst h; simpa using compIns_len' hRl ins
      · rw [Function.update_of_ne h]; exact hRl i
    obtain ⟨w2, b2⟩ := comp_WF' hW is (k + c.1.length) _ (n + 1) hw' (lt_of_lt_of_le hz0 (Nat.le_add_right _ _))
      (lt_of_lt_of_le hz1 (Nat.le_add_right _ _)) hR' hRl'
    simp only [SLC.comp]
    refine ⟨WF_append w1 w2, fun j hj => ?_⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact b2 j (by simp at hj; omega)

/-- **The register words of the compiler have width `W`.** -/
theorem comp_out_len {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ j, ((SLC.comp W z0 z1 k R n prog).2 j).length = W
  | [], _, R, _, hRl, j => by simpa [SLC.comp] using hRl j
  | ins :: is, k, R, n, hRl, j => by
    simp only [SLC.comp]
    refine comp_out_len is _ _ _ (fun i => ?_) j
    by_cases h : i = n
    · subst h; simpa using compIns_len' hRl ins
    · rw [Function.update_of_ne h]; exact hRl i

theorem wout_length (W n : ℕ) (prog : List WIns) (j : ℕ) : (wout W n prog j).length = W :=
  comp_out_len prog _ _ _ (fun i => by simp [inWords]) j

/-- **Every gate of the canonical circuit reads only wires below `n W + |wcirc|`.** -/
theorem wcirc_reads {W n : ℕ} (hW : 1 ≤ W) {prog : List WIns} (hwf : WWF n prog) :
    ∀ g ∈ wcirc W n prog, g.Reads (n * W + (wcirc W n prog).length) := by
  have hin : ∀ i < n, Below (n * W + 2) (inWords W i) := by
    intro i hi t ht
    rw [inWords, List.mem_range'_1] at ht
    have : (i + 1) * W ≤ n * W := Nat.mul_le_mul_right _ hi
    nlinarith
  obtain ⟨w, -⟩ := comp_WF' (z0 := n * W) (z1 := n * W + 1) hW prog (n * W + 2) (inWords W) n hwf (by omega)
    (by omega) hin (fun i => by simp [inWords])
  intro g hg
  simp only [wcirc, List.mem_cons] at hg
  rcases hg with rfl | rfl | hg
  · trivial
  · trivial
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have := w i hi
  have hl : (wcirc W n prog).length =
      (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n prog).1.length + 2 := by simp [wcirc]
  rw [hl]
  cases h : (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n prog).1[i] with
  | const _ => trivial
  | not a => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega
  | and a b => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega
  | xor a b => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega

theorem wwf_lets {es : List WExp} {n : ℕ} (hok : LetsOK es n) : WWF n (letsProg n es) :=
  (letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun _ hu => ⟨hu, rfl⟩)).1

theorem letsOK_div (d X : ℕ) : LetsOK [SignedDivision.divExpr d X 0] 1 := by
  intro j hj
  have : j = 0 := by simp at hj; omega
  subst this
  exact WExp.varsLt_divE (e := .var 0) (by decide : 0 < 1) _ _ _

theorem letsOK_ak (d M : ℕ) : LetsOK (AddressKernel.program d M M 1) 1 := by
  intro j hj
  have lim : j < 4 := hj
  interval_cases j
  · exact WExp.varsLt_divE (e := .var 0) (by decide : 0 < 1) _ _ _
  · exact WExp.varsLt_divE (e := .var 0) (by decide : 0 < 2) _ _ _
  · exact ⟨show 0 < 3 by decide, show 2 < 3 by decide, trivial⟩
  · exact WExp.varsLt_geZ ⟨trivial, show 1 < 4 by decide⟩

theorem length_wcircQ (W d X : ℕ) :
    (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d X 0])).length ≤ 2 + 42 * W ^ 2 := by
  have h := length_wcirc_le W 1 (letsProg 1 [SignedDivision.divExpr d X 0])
  have h2 : (letsProg 1 [SignedDivision.divExpr d X 0]).length = 7 := by
    rw [letsProg, length_letsComp]
    simp [letsSize, SignedDivision.divExpr, WExp.size_divE, WExp.size]
  rw [h2] at h; linarith

theorem length_wcircR (W d M : ℕ) :
    (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length ≤ 2 + 132 * W ^ 2 := by
  have h := length_wcirc_le W 1 (letsProg 1 (AddressKernel.program d M M 1))
  have h2 : (letsProg 1 (AddressKernel.program d M M 1)).length = 22 := by
    rw [letsProg, length_letsComp]; exact AddressKernel.source_size d M M 1
  rw [h2] at h; linarith

end FRR

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis
