import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Iface
import LinearQuerySynthesis.RandomSubcubic.WiredScreenResize

set_option autoImplicit false

/-! # A kit for twins at one argument list -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5ak

open Exec Gen TW5

/-- **A memory fact kept when the heap grows** (it cannot depend on the output). -/
def HMono (Q : Mem → Prop) : Prop := ∀ m m' : Mem, Q m → m.heap <+: m'.heap → Q m'

theorem hmono_heapAt (a : ℕ) (l : List ℤ) : HMono (fun m => HeapAt m a l) := by
  intro m m' h ⟨t, ht⟩
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← ht, List.length_append]; have := h.1; omega
  · rw [← ht, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem hmono_and {Q R : Mem → Prop} (h1 : HMono Q) (h2 : HMono R) : HMono (fun m => Q m ∧ R m) :=
  fun m m' h hp => ⟨h1 m m' h.1 hp, h2 m m' h.2 hp⟩

theorem hmono_true : HMono (fun _ => True) := fun _ _ _ _ => trivial

theorem HMono.stableM {Q : Mem → Prop} (h : HMono Q) : StableM Q := by
  intro m P env hq
  obtain ⟨t, ht⟩ := run_hprefix P env m
  exact h m _ hq ⟨t, ht.symm⟩

section PT3

variable {L : List ℤ} {Q : Mem → Prop}

/-- **Copy to heap, then continue**, at one argument list. -/
theorem pt_mat {T body : LProg} {v o : List ℤ} {WT BT WB BB : ℕ} (hQ : HMono Q)
    (hT : PT T L Q v WT BT)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB BB) :
    PT (matP L.length (shiftP T L.length 1) body) L Q o (WT + 7 * v.length + WB + 10) (max BT BB) := by
  have hb' : IsTwin body (L.length + 3)
      (fun xs m => ∃ a : ℕ, xs = L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)] ∧ Q m ∧
        HeapAt m a v)
      (fun _ _ => o) (fun _ => WB) (fun _ => BB) :=
    { ws := by have := (hb 0).ws; simpa using this
      run := fun xs m _ ⟨a, hx, hq, hh⟩ => (hb a).run xs m (by rw [hx]) ⟨hx, hq, hh⟩
      work := fun xs m _ ⟨a, hx, hq, hh⟩ => (hb a).work xs m (by rw [hx]) ⟨hx, hq, hh⟩
      fits := fun Z xs m _ ⟨a, hx, hq, hh⟩ => (hb a).fits Z xs m (by rw [hx]) ⟨hx, hq, hh⟩ }
  refine IsTwin.mat (pre := fun xs m => xs = L ∧ Q m) hT hb' (fun xs m _ hp => ?_) _ _
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  refine ⟨(T.run xs m).heap.length, ?_, hQ m _ hp.2 ⟨t ++ v, ?_⟩, ?_⟩
  · rw [hp.1]; simp [matEnv]
  · show m.heap ++ (t ++ v) = (T.run xs m).heap ++ v
    rw [ht, List.append_assoc]
  · refine ⟨by simp [matMem], fun j hj => ?_⟩
    show ((T.run xs m).heap ++ v).getD ((T.run xs m).heap.length + j) 0 = v.getD j 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]

/-- **A call** of a twin at the values of atoms of the argument list. -/
theorem pt_call {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} {o : List ℤ} (h : IsTwin T k' preT outT WT BT) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS L.length)
    (hpre : ∀ m, Q m → preT (argVals L args) m) (hout : ∀ m, Q m → outT (argVals L args) m = o) :
    PT (T.call k' L.length args) L Q o (WT (argVals L args)) (max (BT (argVals L args)) (argsLmax args)) := by
  have := call (k := L.length) h args hk hargs (fun xs m => xs = L ∧ Q m)
    (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2)
  exact weaken this (fun _ _ _ hp => hp) (fun xs m _ hp => by rw [hp.1]; exact hout m hp.2)
    (fun xs m _ hp => by rw [hp.1]) (fun xs m _ hp => by rw [hp.1])

/-- A twin at `L` run below one more bound variable (any value). -/
theorem shift1 {T : LProg} {v : List ℤ} {WT BT : ℕ} (hT : PT T L Q v WT BT) :
    IsTwin (shiftP T L.length 1) (L.length + 1) (fun ys m => ∃ y : ℤ, ys = L ++ [y] ∧ Q m)
      (fun _ _ => v) (fun _ => WT) (fun _ => BT) where
  ws := ws_shiftP hT.ws
  run ys m _ := by
    rintro ⟨y, rfl, hq⟩
    rw [run_shiftP T rfl (by simp) m]; exact hT.run L m rfl ⟨rfl, hq⟩
  work ys m _ := by
    rintro ⟨y, rfl, hq⟩
    rw [work_shiftP T rfl (by simp) m]; exact hT.work L m rfl ⟨rfl, hq⟩
  fits Z ys m _ := by
    rintro ⟨y, rfl, hq⟩ hB hE hM h1 h2
    rw [fits_shiftP T rfl (by simp) Z m, run_shiftP T rfl (by simp) m]
    exact hT.fits Z L m rfl ⟨rfl, hq⟩ hB (fun x hx => hE x (List.mem_append_left _ hx)) hM h1 h2

/-- **Count an output**: run `T`, discard its output (keep its heap), continue with its length. -/
theorem pt_count {T body : LProg} {v o : List ℤ} {WT BT WB BB : ℕ} (hQ : HMono Q)
    (hT : PT T L Q v WT BT) (hb : PT body (L ++ [(v.length : ℤ)]) Q o WB BB) :
    PT (.count (shiftP T L.length 1) body) L Q o (4 + WT + WB) (max BT BB) := by
  have hb' : IsTwin body (L.length + 1) (fun ys m => ys = L ++ [(v.length : ℤ)] ∧ Q m)
      (fun _ _ => o) (fun _ => WB) (fun _ => BB) := by
    have := hb; unfold PT at this; simpa using this
  have := IsTwin.count (pre := fun xs m => xs = L ∧ Q m) (shift1 hT) hb'
    (fun xs m _ hp => ⟨(m.buf.length : ℤ), by rw [hp.1], hp.2⟩)
    (fun xs m _ hp => by
      refine ⟨by rw [hp.1], hQ m _ hp.2 ?_⟩
      obtain ⟨t, ht⟩ := run_hprefix (shiftP T L.length 1) (xs ++ [(m.buf.length : ℤ)]) m
      exact ⟨t, ht.symm⟩)
    (fun _ => 4 + WT + WB) (fun _ => max BT BB) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  exact this

/-- The output of a twin at `L` is no longer than its work. -/
theorem pt_len {T : LProg} {o : List ℤ} {W B : ℕ} (h : PT T L Q o W B) {m : Mem} (hq : Q m) :
    o.length ≤ W := by
  have h1 := run_len_work T L m
  have h2 := h.work L m rfl ⟨rfl, hq⟩
  rw [h.run L m rfl ⟨rfl, hq⟩, List.length_append] at h1
  omega

/-- A `PT` twin with `Q = True` in the target form (precondition `xs = L`). -/
theorem of_pt_true {P : LProg} {o : List ℤ} {W B W' B' : ℕ} (h : PT P L (fun _ => True) o W B)
    (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin P L.length (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W') (fun _ => B') :=
  weaken h (fun _ _ _ hp => ⟨hp, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => hW)
    (fun _ _ _ _ => hB)

/-- A memory-free twin at `L` as a `PT` twin under any memory fact. -/
theorem pt_of_free {P : LProg} {o : List ℤ} {W B : ℕ}
    (h : IsTwin P L.length (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B)) :
    PT P L Q o W B :=
  weaken h (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)

end PT3

/-! ### Sizes -/

theorem lt_pow_of_size_le {x Z : ℕ} (h : x.size ≤ Z) : x < 2 ^ Z :=
  lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_le_of_lt_pow {x t : ℕ} (h : x < 2 ^ t) : x.size ≤ t := Nat.size_le.mpr h

/-- `x ≤ A * 2^s` gives `x.size ≤ A.size + s`. -/
theorem size_le_mul_pow {x A s : ℕ} (h : x ≤ A * 2 ^ s) : x.size ≤ A.size + s := by
  apply Nat.size_le.mpr
  calc x ≤ A * 2 ^ s := h
    _ < 2 ^ A.size * 2 ^ s := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (Nat.two_pow_pos s)
    _ = 2 ^ (A.size + s) := (pow_add 2 _ _).symm

/-- **The size of a sum** is at most the sum of the sizes. -/
theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  apply Nat.size_le.mpr
  have h1 := Nat.lt_size_self x
  have h2 := Nat.lt_size_self y
  have s1 : 1 ≤ x.size := Nat.one_le_iff_ne_zero.2 (by rw [Ne, Nat.size_eq_zero]; omega)
  have s2 : 1 ≤ y.size := Nat.one_le_iff_ne_zero.2 (by rw [Ne, Nat.size_eq_zero]; omega)
  have e : 2 ^ (x.size + y.size) = 2 ^ x.size * 2 ^ y.size := pow_add 2 _ _
  have a1 : 2 ≤ 2 ^ x.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ x.size := Nat.pow_le_pow_right (by norm_num) s1
  have a2 : 2 ≤ 2 ^ y.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ y.size := Nat.pow_le_pow_right (by norm_num) s2
  nlinarith

theorem size_mono {x y : ℕ} (h : x ≤ y) : x.size ≤ y.size := Nat.size_le_size h

/-- `4 x` has size at most `x.size + 2`. -/
theorem size_four_mul (x : ℕ) : (4 * x).size ≤ x.size + 2 := by
  apply Nat.size_le.mpr
  have := Nat.lt_size_self x
  rw [pow_add]; omega

/-! ### Gate lists, heap facts -/

theorem encGtL_length (gs : List SLC.Gt) : (TwinRC.encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have : (TwinRC.encGt g).length = 3 := by cases g <;> rfl
    simp only [TwinRC.encGtL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, this]; ring

theorem encGtL_append (a b : List SLC.Gt) :
    TwinRC.encGtL (a ++ b) = TwinRC.encGtL a ++ TwinRC.encGtL b := by
  simp [TwinRC.encGtL, List.flatMap_append]

theorem heapAt_append_self (b h v : List ℤ) : HeapAt ⟨b, h ++ v⟩ h.length v := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- Some memory holds `v` at address `a`. -/
theorem heapAt_some (a : ℕ) (v : List ℤ) : HeapAt ⟨[], List.replicate a 0 ++ v⟩ a v := by
  have := heapAt_append_self [] (List.replicate a 0) v
  simpa using this

theorem div3 (n : ℕ) : ((3 * n : ℕ) : ℤ) / 3 = (n : ℤ) := by
  push_cast; omega

theorem heapAt_encL_take {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) (r : ℕ) :
    HeapAt m a (encL (l.take r)) := by
  have e : encL l = encL (l.take r) ++ encL (l.drop r) := by
    simp only [encL, ← List.map_append, List.take_append_drop]
  rw [e] at h
  exact TW5.heapAt_take h

/-!  ### Resize -/

theorem flatMap_single {α β : Type} (f : α → β) (l : List α) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- Values of the argument list below `2^Z`. -/
theorem envB_get {Z : ℕ} {L : List ℤ} (hE : EnvB Z L) {x : ℕ} (hx : (x : ℤ) ∈ L) : x < 2 ^ Z := by
  have := hE _ hx; simpa using this

/-- `resize` as a table read (`Facts.lean`). -/
theorem resize_eq (l : List ℕ) (hl : l ≠ []) (V : ℕ) :
    RandomSubcubic.WiredScreen.resize l V = (List.range V).map fun t => l.getD (min t (l.length - 1)) 0 := by
  have hn : 0 < l.length := List.length_pos_of_ne_nil hl
  apply List.ext_getElem
  · simp [RandomSubcubic.WiredScreen.resize_length]
  · intro t h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_map, List.getElem_range]
    unfold RandomSubcubic.WiredScreen.resize
    split_ifs with hV
    · rw [List.getElem_take, min_eq_left (by omega), List.getD_eq_getElem _ _ (by omega)]
    · by_cases ht : t < l.length
      · rw [List.getElem_append_left ht, min_eq_left (by omega), List.getD_eq_getElem _ _ ht]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate, min_eq_right (by omega)]
        rfl

/-- The resize twin: `out l[min t (n-1)]` for `t < V`. -/
def resP : LProg :=
  .loop (av 2)
    (.bind .sub (av 1) (al 1)
      (.bind .monus (av 3) (av 4)
        (.bind .sub (av 3) (av 5)
          (.bind .add (av 0) (av 6)
            (.hget (av 7) (outs [av 8]))))))

theorem resP_pt (a V : ℕ) (l : List ℕ) (hl : l ≠ []) :
    PT resP [(a : ℤ), (l.length : ℤ), (V : ℤ)] (fun m => HeapAt m a (encL l))
      (encL (RandomSubcubic.WiredScreen.resize l V)) (2 + 10 * V) 0 := by
  have hn : 0 < l.length := List.length_pos_of_ne_nil hl
  have hS : StableM (fun m => HeapAt m a (encL l)) := (hmono_heapAt a (encL l)).stableM
  set L : List ℤ := [(a : ℤ), (l.length : ℤ), (V : ℤ)] with hL
  have hbody : ∀ t < V, PT (.bind .sub (av 1) (al 1)
      (.bind .monus (av 3) (av 4)
        (.bind .sub (av 3) (av 5)
          (.bind .add (av 0) (av 6)
            (.hget (av 7) (outs [av 8]))))))
      (L ++ [(t : ℤ)]) (fun m => HeapAt m a (encL l))
      [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)] 8 0 := by
    intro t ht
    have e1 : Op.app .sub ((av 1).ev (L ++ [(t : ℤ)])) ((al 1).ev (L ++ [(t : ℤ)])) =
        ((l.length - 1 : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]; omega
    have e2 : Op.app .monus ((av 3).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)]))
        ((av 4).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)])) = ((t - (l.length - 1) : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]; omega
    have e3 : Op.app .sub ((av 3).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++
          [((t - (l.length - 1) : ℕ) : ℤ)]))
        ((av 5).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)])) =
        ((min t (l.length - 1) : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]; omega
    have e4 : Op.app .add ((av 0).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++
          [((t - (l.length - 1) : ℕ) : ℤ)] ++ [((min t (l.length - 1) : ℕ) : ℤ)]))
        ((av 6).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)] ++
          [((min t (l.length - 1) : ℕ) : ℤ)])) = ((a + min t (l.length - 1) : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]
    set L5 := L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)] ++
      [((min t (l.length - 1) : ℕ) : ℤ)] ++ [((a + min t (l.length - 1) : ℕ) : ℤ)] with hL5
    have hmin : min t (l.length - 1) < l.length := by omega
    have hO : PT (outs [av 8]) (L5 ++ [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)])
        (fun m => HeapAt m a (encL l)) [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)] 2 0 := by
      have := pt_outs (L := L5 ++ [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)])
        (Q := fun m => HeapAt m a (encL l)) [av 8] (by simp [hL5, hL, Atom.WS])
      refine pt_eq (pt_mono this (by simp) (by simp [argsLmax, Atom.lmax])) ?_
      simp [hL5, hL, Atom.ev]
    have ha7 : ((av 7).ev L5).toNat = a + min t (l.length - 1) := by
      have : (av 7).ev L5 = ((a + min t (l.length - 1) : ℕ) : ℤ) := rfl
      rw [this, Int.toNat_natCast]
    have hG : PT (.hget (av 7) (outs [av 8])) L5 (fun m => HeapAt m a (encL l))
        [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)] 4 0 := by
      have := pt_hget (L := L5) (Q := fun m => HeapAt m a (encL l)) (av 7) (by simp [hL5, hL, Atom.WS])
        (x := ((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ))
        (fun m hm => by rw [ha7]; exact heapAt_encL hm hmin)
        (fun m hm => by rw [ha7]; exact heapAt_encL_lt hm hmin) hO
      simpa using this
    have b4 := pt_bind (L := L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)] ++
        [((min t (l.length - 1) : ℕ) : ℤ)]) (Q := fun m => HeapAt m a (encL l)) .add (av 0) (av 6)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e4 hG
      (fun Z m _ _ hM hm _ => by
        have h1 := heapAt_encL_lt hm hmin
        have h2 := hM.2.2.2
        simp only [Int.natAbs_natCast]; omega)
    have b3 := pt_bind (L := L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .sub (av 3) (av 5)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e3 b4
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := t) (by simp)
        simp only [Int.natAbs_natCast]; omega)
    have b2 := pt_bind (L := L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .monus (av 3) (av 4)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e2 b3
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := t) (by simp)
        simp only [Int.natAbs_natCast]; omega)
    have b1 := pt_bind (L := L ++ [(t : ℤ)]) (Q := fun m => HeapAt m a (encL l)) .sub (av 1) (al 1)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS]) e1 b2
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := l.length) (by simp [hL])
        simp only [Int.natAbs_natCast]; omega)
    exact pt_mono b1 (by omega) le_rfl
  have := pt_loop (L := L) (Q := fun m => HeapAt m a (encL l)) (av 2) (by simp [Atom.WS, hL])
    (by simp [Atom.lmax]) (C := V) (by simp [Atom.ev, hL]) hS
    (by simp [LProg.WS, Atom.WS, outs, hL]) (fun t => [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)])
    (fun _ => 8) 0 hbody
  refine pt_eq (pt_mono this (by simp; omega) le_rfl) ?_
  rw [resize_eq l hl V, flatMap_single]
  simp [encL]

/-! ### `port b N` over a heap-held wire list -/

/-- `out (b + min l[t] N)` for `t < n` (parameters `a, n, b, N`: address, length, base, bound). -/
def portP : LProg :=
  .loop (av 1)
    (.bind .add (av 0) (av 4)
      (.hget (av 5)
        (.bind .monus (av 6) (av 3)
          (.bind .sub (av 6) (av 7)
            (.bind .add (av 2) (av 8) (outs [av 9]))))))

theorem portP_pt (a b N : ℕ) (l : List ℕ) :
    PT portP [(a : ℤ), (l.length : ℤ), (b : ℤ), (N : ℤ)] (fun m => HeapAt m a (encL l))
      (encL (l.map fun j => b + min j N)) (2 + 12 * l.length) (b + N).size := by
  have hS : StableM (fun m => HeapAt m a (encL l)) := (hmono_heapAt a (encL l)).stableM
  set L : List ℤ := [(a : ℤ), (l.length : ℤ), (b : ℤ), (N : ℤ)] with hL
  have hbody : ∀ t < l.length, PT (.bind .add (av 0) (av 4)
      (.hget (av 5)
        (.bind .monus (av 6) (av 3)
          (.bind .sub (av 6) (av 7)
            (.bind .add (av 2) (av 8) (outs [av 9]))))))
      (L ++ [(t : ℤ)]) (fun m => HeapAt m a (encL l)) [((b + min (l.getD t 0) N : ℕ) : ℤ)] 10
      (b + N).size := by
    intro t ht
    set x : ℕ := l.getD t 0 with hx
    have e1 : Op.app .add ((av 0).ev (L ++ [(t : ℤ)])) ((av 4).ev (L ++ [(t : ℤ)])) = ((a + t : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]
    set L1 := L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] with hL1
    have e2 : Op.app .monus ((av 6).ev (L1 ++ [(x : ℤ)])) ((av 3).ev (L1 ++ [(x : ℤ)])) = ((x - N : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL1, hL]; omega
    have e3 : Op.app .sub ((av 6).ev (L1 ++ [(x : ℤ)] ++ [((x - N : ℕ) : ℤ)]))
        ((av 7).ev (L1 ++ [(x : ℤ)] ++ [((x - N : ℕ) : ℤ)])) = ((min x N : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL1, hL]; omega
    have e4 : Op.app .add ((av 2).ev (L1 ++ [(x : ℤ)] ++ [((x - N : ℕ) : ℤ)] ++ [((min x N : ℕ) : ℤ)]))
        ((av 8).ev (L1 ++ [(x : ℤ)] ++ [((x - N : ℕ) : ℤ)] ++ [((min x N : ℕ) : ℤ)])) =
        ((b + min x N : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL1, hL]
    set L5 := L1 ++ [(x : ℤ)] ++ [((x - N : ℕ) : ℤ)] ++ [((min x N : ℕ) : ℤ)] with hL5
    have hO : PT (outs [av 9]) (L5 ++ [((b + min x N : ℕ) : ℤ)]) (fun m => HeapAt m a (encL l))
        [((b + min x N : ℕ) : ℤ)] 2 (b + N).size := by
      have := pt_outs (L := L5 ++ [((b + min x N : ℕ) : ℤ)]) (Q := fun m => HeapAt m a (encL l)) [av 9]
        (by simp [hL5, hL1, hL, Atom.WS])
      refine pt_eq (pt_mono this (by simp) (by simp [argsLmax, Atom.lmax])) ?_
      simp [hL5, hL1, hL, Atom.ev]
    have b4 := pt_bind (L := L1 ++ [(x : ℤ)] ++ [((x - N : ℕ) : ℤ)] ++ [((min x N : ℕ) : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .add (av 2) (av 8)
      (by simp [Atom.WS, hL1, hL]) (by simp [Atom.WS, hL1, hL]) e4 hO
      (fun Z m hZ _ _ _ _ => by
        have h1 := lt_pow_of_size_le hZ
        simp only [Int.natAbs_natCast]; omega)
    have b3 := pt_bind (L := L1 ++ [(x : ℤ)] ++ [((x - N : ℕ) : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .sub (av 6) (av 7)
      (by simp [Atom.WS, hL1, hL]) (by simp [Atom.WS, hL1, hL]) e3 b4
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := x) (by simp)
        simp only [Int.natAbs_natCast]; omega)
    have b2 := pt_bind (L := L1 ++ [(x : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .monus (av 6) (av 3)
      (by simp [Atom.WS, hL1, hL]) (by simp [Atom.WS, hL1, hL]) e2 b3
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := x) (by simp)
        simp only [Int.natAbs_natCast]; omega)
    have ha5 : ((av 5).ev L1).toNat = a + t := by
      have : (av 5).ev L1 = ((a + t : ℕ) : ℤ) := rfl
      rw [this, Int.toNat_natCast]
    have hG := pt_hget (L := L1) (Q := fun m => HeapAt m a (encL l)) (av 5) (by simp [hL1, hL, Atom.WS])
      (x := (x : ℤ)) (fun m hm => by rw [ha5]; exact heapAt_encL hm ht)
      (fun m hm => by rw [ha5]; exact heapAt_encL_lt hm ht) b2
    have b1 := pt_bind (L := L ++ [(t : ℤ)]) (Q := fun m => HeapAt m a (encL l)) .add (av 0) (av 4)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e1 hG
      (fun Z m _ _ hM hm _ => by
        have h1 := heapAt_encL_lt hm ht
        have h2 := hM.2.2.2
        simp only [Int.natAbs_natCast]; omega)
    exact pt_mono b1 (by omega) le_rfl
  have := pt_loop (L := L) (Q := fun m => HeapAt m a (encL l)) (av 1) (by simp [Atom.WS, hL])
    (by simp [Atom.lmax]) (C := l.length) (by simp [Atom.ev, hL]) hS
    (by simp [LProg.WS, Atom.WS, outs, hL]) (fun t => [((b + min (l.getD t 0) N : ℕ) : ℤ)])
    (fun _ => 10) (b + N).size hbody
  refine pt_eq (pt_mono this (by simp; omega) le_rfl) ?_
  rw [flatMap_single]
  simp only [encL, List.map_map]
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem h1]

end W5ak

end LP

end IBC

end LinearQuerySynthesis
