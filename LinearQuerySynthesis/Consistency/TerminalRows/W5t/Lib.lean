import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RLoop
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Basic
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRLib
import LinearQuerySynthesis.Gen.Tmpl
import LinearQuerySynthesis.Refined.SelPerm
import LinearQuerySynthesis.SelCirc.Size
import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
set_option autoImplicit false

/-! Supporting definitions and lemmas (`HS`, `HS.stable`, `heapAt_ext`, `hs_heapAt`, `hs_and`, `hs_true`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GuardTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-! ## Heap facts -/

/-- **A memory fact that reads the heap only and survives heap growth.** -/
def HS (Q : Mem → Prop) : Prop := ∀ (m : Mem) (b t : List ℤ), Q m → Q ⟨b, m.heap ++ t⟩

theorem HS.stable {Q : Mem → Prop} (h : HS Q) : StableM Q := by
  intro m P env hq
  obtain ⟨t, ht⟩ := run_hprefix P env m
  have := h m (P.run env m).buf t hq
  rw [← ht] at this
  exact this

theorem heapAt_ext {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (b t : List ℤ) :
    HeapAt ⟨b, m.heap ++ t⟩ a l := by
  refine ⟨?_, fun j hj => ?_⟩
  · show a + l.length ≤ (m.heap ++ t).length
    rw [List.length_append]; have := h.1; omega
  · show (m.heap ++ t).getD (a + j) 0 = _
    rw [getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem hs_heapAt (a : ℕ) (l : List ℤ) : HS (fun m => HeapAt m a l) :=
  fun _ b t h => heapAt_ext h b t

theorem hs_and {Q R : Mem → Prop} (h1 : HS Q) (h2 : HS R) : HS (fun m => Q m ∧ R m) :=
  fun m b t h => ⟨h1 m b t h.1, h2 m b t h.2⟩

theorem hs_true : HS (fun _ => True) := fun _ _ _ _ => trivial

theorem heapAt_tail (b H l : List ℤ) : HeapAt ⟨b, H ++ l⟩ H.length l := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5aeK.heapAt_append_self, *]

/-! ## Point twins: sequences, argument families, copies, calls -/

section PT

variable {L : List ℤ} {Q : Mem → Prop}

theorem pt_seq' {P P' : LProg} {Q₁ Q₂ : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ}
    (h₁ : PT P L Q₁ o₁ W₁ B₁) (h₂ : PT P' L Q₂ o₂ W₂ B₂) (hq : ∀ m, Q m → Q₁ m ∧ Q₂ (P.run L m)) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) :=
  seq h₁ h₂ (fun xs m _ hp => by
    obtain ⟨rfl, hq'⟩ := hp
    exact ⟨⟨rfl, (hq m hq').1⟩, rfl, (hq m hq').2⟩) (fun _ _ _ _ => rfl)

/-- **One twin from twins at the argument lists `L ++ f j`.** -/
theorem twin_of_pts {P : LProg} {e : ℕ} (f : ℕ → List ℤ) (hf : ∀ j, (f j).length = e)
    (R : ℕ → Mem → Prop) {o : List ℤ} {W B : ℕ} (h : ∀ j, PT P (L ++ f j) (R j) o W B) :
    IsTwin P (L.length + e) (fun ys m => ∃ j, ys = L ++ f j ∧ R j m) (fun _ _ => o) (fun _ => W)
      (fun _ => B) where
  ws := by have := (h 0).ws; simpa [hf] using this
  run ys m _ := by rintro ⟨j, rfl, hj⟩; exact (h j).run _ m rfl ⟨rfl, hj⟩
  work ys m _ := by rintro ⟨j, rfl, hj⟩; exact (h j).work _ m rfl ⟨rfl, hj⟩
  fits Z ys m _ := by
    rintro ⟨j, rfl, hj⟩ hB hE hM h1 h2
    exact (h j).fits Z _ m rfl ⟨rfl, hj⟩ hB hE hM h1 h2

/--  **Copy an output to the heap, then continue** (`IsTwin.mat` at one argument list). -/
theorem pt_mat {T body : LProg} {oT ob : List ℤ} {WT BT Wb Bb : ℕ} (hQ : HS Q)
    (hT : PT T L Q oT WT BT)
    (hb : ∀ h : ℕ, PT body (L ++ [(oT.length : ℤ), ((h + oT.length : ℕ) : ℤ), (h : ℤ)])
      (fun m => Q m ∧ HeapAt m h oT) ob Wb Bb) :
    PT (matP L.length (shiftP T L.length 1) body) L Q ob (WT + 7 * oT.length + Wb + 10) (max BT Bb) := by
  have hb' := twin_of_pts (L := L) (e := 3)
    (fun h => [(oT.length : ℤ), ((h + oT.length : ℕ) : ℤ), (h : ℤ)]) (fun _ => rfl)
    (fun h m => Q m ∧ HeapAt m h oT) hb
  refine IsTwin.mat hT hb' (fun xs m _ hp => ?_) _ _ (fun xs m _ hp => le_refl _)
    (fun xs m _ hp => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨rfl, hq⟩ := hp
  refine ⟨(T.run xs m).heap.length, ?_, ?_, ?_⟩
  · simp [matEnv]
  · exact hQ _ m.buf oT (hQ.stable m T xs hq)
  · exact heapAt_tail _ _ _

/-- **A call of a twin** at one argument list. -/
theorem pt_call {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : IsTwin T k pre (fun _ _ => o) (fun _ => W) (fun _ => B)) (args : List Atom) (hk : args.length = k)
    (hargs : ∀ a ∈ args, a.WS L.length) (hpre : ∀ m, Q m → pre (argVals L args) m) :
    PT (T.call k L.length args) L Q o W (max B (argsLmax args)) :=
  TW5.call h args hk hargs (fun xs m => xs = L ∧ Q m) (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2)

export _root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR (pt_push)

theorem pt_true {P : LProg} {o : List ℤ} {W B : ℕ} (h : PT P L (fun _ => True) o W B) :
    IsTwin P L.length (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B) :=
  weaken h (fun _ _ _ hp => ⟨hp, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)

end PT

/-! ## A loop's final state -/

theorem loop_post {c : Atom} {body : LProg} {L : List ℤ} {C : ℕ} (hC : (c.ev L).toNat = C)
    (Inv : ℕ → Mem → Prop) (hpost : ∀ i < C, ∀ m, Inv i m → Inv (i + 1) (body.run (L ++ [(i : ℤ)]) m)) :
    ∀ m, Inv 0 m → Inv C ((LProg.loop c body).run L m) := by
  intro m hm
  show Inv C (iterM (fun i m' => body.run (L ++ [(i : ℤ)]) m') 0 (c.ev L).toNat m)
  rw [hC]
  have key : ∀ r i m', i + r = C → Inv i m' →
      Inv C (iterM (fun i m' => body.run (L ++ [(i : ℤ)]) m') i r m') := by
    intro r
    induction r with
    | zero => intro i m' h hi; rw [Nat.add_zero] at h; subst h; exact hi
    | succ r ih => intro i m' h hi; rw [iterM]; exact ih (i + 1) _ (by omega) (hpost i (by omega) m' hi)
  exact key C 0 m (by omega) hm

/-! ## Tables `s 0, …, s K` on the heap -/

/-- The step of a table at depth `k + 2` (level `k` the address `h0`, level `k + 1` the index `i`):
read cell `h0 + i`, push `o (cell) v`. -/
def tabStep (o : Op) (v : ℤ) (k : ℕ) : LProg :=
  .bind .add (.var k) (.var (k + 1)) (.hget (.var (k + 2)) (.bind o (.var (k + 3)) (.lit v) (.push (.var (k + 4)))))

/-- **A table on the heap, then a body** with its address at level `k`. -/
def tabP (o : Op) (v : ℤ) (x0 c : Atom) (k : ℕ) (body : LProg) : LProg :=
  .hlen (.seq (.push x0) (.seq (.loop c (tabStep o v k)) body))

/-- The memory during the table: the facts `Q`, then `s 0, …, s i` at the end of the heap. -/
def tabInv (Q : Mem → Prop) (h : ℕ) (s : ℕ → ℤ) (i : ℕ) (m : Mem) : Prop :=
  Q m ∧ m.heap.length = h + i + 1 ∧ HeapAt m h ((List.range (i + 1)).map s)

theorem tabStep_run {o : Op} {v : ℤ} {k : ℕ} {L : List ℤ} (hL : L.length = k) (h i : ℕ) (m : Mem)
    {s : ℕ → ℤ} {Q : Mem → Prop} (hm : tabInv Q h s i m) :
    (tabStep o v k).run (L ++ [(h : ℤ)] ++ [(i : ℤ)]) m = ⟨m.buf, m.heap ++ [o.app (s i) v]⟩ := by
  have hr : m.heap.getD (h + i) 0 = s i := by
    rw [hm.2.2.2 i (by simp)]; simp [List.getD_eq_getElem?_getD]
  simp only [List.getD_eq_getElem?_getD] at hr
  have ha : (Op.add.app (h : ℤ) (i : ℤ)).toNat = h + i := by simp [Op.app]
  subst hL
  simp [tabStep, LProg.run, Atom.ev, ha, hr]

theorem tabStep_post {o : Op} {v : ℤ} {k : ℕ} {L : List ℤ} (hL : L.length = k) (h i : ℕ) (m : Mem)
    {s : ℕ → ℤ} {Q : Mem → Prop} (hQ : HS Q) (hs : o.app (s i) v = s (i + 1)) (hm : tabInv Q h s i m) :
    tabInv Q h s (i + 1) ((tabStep o v k).run (L ++ [(h : ℤ)] ++ [(i : ℤ)]) m) := by
  rw [tabStep_run hL h i m hm]
  refine ⟨hQ _ _ _ hm.1, by simp [hm.2.1]; omega, ?_⟩
  have hA := heapAt_ext hm.2.2 m.buf [o.app (s i) v]
  refine ⟨by simp [hm.2.1]; omega, fun j hj => ?_⟩
  simp only [List.length_map, List.length_range] at hj
  show (m.heap ++ [o.app (s i) v]).getD (h + j) 0 = _
  rcases Nat.lt_or_ge j (i + 1) with hj' | hj'
  · rw [hA.2 j (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, hj', hj]
  · have hji : j = i + 1 := by omega
    subst hji
    rw [List.getD_append_right _ _ _ _ (by have := hm.2.1; omega), hm.2.1, hs,
      show h + (i + 1) - (h + i + 1) = 0 by omega]
    simp [List.getD_eq_getElem?_getD]

theorem tabStep_pt {o : Op} {v : ℤ} {k : ℕ} {L : List ℤ} (hL : L.length = k) (h i : ℕ)
    {s : ℕ → ℤ} {Q : Mem → Prop} (hs : o.app (s i) v = s (i + 1)) {Bt : ℕ}
    (hv : ∀ Z, Bt ≤ Z → EnvB Z L → (s (i + 1)).natAbs < 2 ^ Z) :
    PT (tabStep o v k) (L ++ [(h : ℤ)] ++ [(i : ℤ)]) (tabInv Q h s i) [] 6 Bt := by
  subst hL
  refine pt_mono (W := 1 + (2 + (1 + 2))) ?_ (by norm_num) le_rfl
  refine pt_bind .add (.var L.length) (.var (L.length + 1)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h + i : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z m _ _ hM hq _ => ?_)
  rotate_left
  · have := hM.2.2.2; have := hq.2.1; simp only [Int.natAbs_natCast]; omega
  refine pt_hget (.var (L.length + 2)) (by simp [Atom.WS]) (x := s i) (fun m hq => ?_) (fun m hq => ?_) ?_
  · have e : (Atom.var (L.length + 2)).ev (L ++ [(h : ℤ)] ++ [(i : ℤ)] ++ [((h + i : ℕ) : ℤ)]) =
        ((h + i : ℕ) : ℤ) := by simp [Atom.ev]
    rw [e, Int.toNat_natCast, hq.2.2.2 i (by simp)]; simp [List.getD_eq_getElem?_getD]
  · have e : (Atom.var (L.length + 2)).ev (L ++ [(h : ℤ)] ++ [(i : ℤ)] ++ [((h + i : ℕ) : ℤ)]) =
        ((h + i : ℕ) : ℤ) := by simp [Atom.ev]
    rw [e, Int.toNat_natCast]; have := hq.2.1; omega
  refine pt_bind o (.var (L.length + 3)) (.lit v) (by simp [Atom.WS]) trivial (x := s (i + 1)) ?_ ?_
    (fun Z m hB hE _ _ _ => hv Z hB (fun x hx => hE x (by simp [hx])))
  · have e : (Atom.var (L.length + 3)).ev (L ++ [(h : ℤ)] ++ [(i : ℤ)] ++ [((h + i : ℕ) : ℤ)] ++ [s i]) =
        s i := by simp [Atom.ev]
    rw [e]; exact hs
  · exact pt_mono (pt_push (.var (L.length + 4)) (by simp [Atom.WS])) le_rfl (by simp [Atom.lmax])

theorem pt_tab {o : Op} {v : ℤ} {x0 c : Atom} {k : ℕ} {body : LProg} {L : List ℤ} {Q : Mem → Prop}
    (hL : L.length = k) (hQ : HS Q) (hx0 : x0.WS k) (hc : c.WS k) (hc0 : c.lmax = 0)
    (s : ℕ → ℤ) {K : ℕ} (hK : (c.ev L).toNat = K) (hs0 : x0.ev L = s 0)
    (hs : ∀ i, o.app (s i) v = s (i + 1)) {Bt : ℕ}
    (hv : ∀ Z, Bt ≤ Z → EnvB Z L → ∀ i < K, (s (i + 1)).natAbs < 2 ^ Z)
    {ob : List ℤ} {Wb Bb : ℕ}
    (hb : ∀ h : ℕ, PT body (L ++ [(h : ℤ)]) (fun m => Q m ∧ HeapAt m h ((List.range (K + 1)).map s)) ob Wb Bb) :
    PT (tabP o v x0 c k body) L Q ob (Wb + 8 * K + 5) (max (max x0.lmax Bt) Bb) := by
  refine pt_exists (ι := ℕ) (R := fun h m => m.heap.length = h) 0 (fun h => ?_) (fun m _ => ⟨_, rfl⟩)
  have hl1 : (L ++ [(h : ℤ)]).length = k + 1 := by simp [hL]
  have hx0' : x0.ev (L ++ [(h : ℤ)]) = s 0 := by rw [atom_ev_append hL hx0]; exact hs0
  have hc' : (c.ev (L ++ [(h : ℤ)])).toNat = K := by rw [atom_ev_append hL hc]; exact hK
  have hloop0 := pt_loopS c (by rw [hl1]; exact atom_ws_mono (by omega) hc) hc0 hc'
    (body := tabStep o v k) (by simp [tabStep, LProg.WS, Atom.WS, hl1]) (tabInv Q h s) (fun _ => [])
    (fun _ => 6) Bt (fun i hi => tabStep_pt hL h i (hs i) (fun Z hB hE => hv Z hB hE i hi))
    (fun i _ m hm => tabStep_post hL h i m hQ (hs i) hm)
  have hloop : PT (.loop c (tabStep o v k)) (L ++ [(h : ℤ)]) (tabInv Q h s 0) [] (2 + K * 8) Bt := by
    refine pt_eq (pt_mono hloop0 ?_ le_rfl) (by simp)
    simp [Finset.sum_const, Finset.card_range]
  have hpost := loop_post (body := tabStep o v k) hc' (tabInv Q h s)
    (fun i _ m hm => tabStep_post hL h i m hQ (hs i) hm)
  unfold tabP
  refine pt_mono (pt_hlen (Q := fun m => Q m ∧ m.heap.length = h) (x := (h : ℤ))
    (fun m (hm : Q m ∧ m.heap.length = h) => by rw [hm.2])
    (pt_eq (pt_seq' (pt_push x0 (by rw [hl1]; exact atom_ws_mono (by omega) hx0))
      (pt_seq' hloop (hb h) (fun m hm => ⟨hm, ?_⟩)) (fun m hm => ⟨trivial, ?_⟩)) (by simp))) ?_ ?_
  · have := hpost m hm
    exact ⟨this.1, this.2.2⟩
  · show tabInv Q h s 0 ⟨m.buf, m.heap ++ [x0.ev (L ++ [(h : ℤ)])]⟩
    rw [hx0']
    refine ⟨hQ _ _ _ hm.1, by simp [hm.2], ?_⟩
    have := heapAt_tail m.buf m.heap [s 0]
    rw [hm.2] at this
    simpa using this
  · omega
  · exact le_of_eq (max_assoc _ _ _).symm

/-! ## Lists -/

theorem reads_mono {g : Gt} {x y : ℕ} (h : g.Reads x) (hxy : x ≤ y) : g.Reads y := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.SelC.reads_mono, *]

theorem one_lt_pow {Z : ℕ} (h : 1 ≤ Z) : 1 < 2 ^ Z := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.one_lt_two_pow, *]

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (lt_of_size_le)

theorem flatMap_range_length {α : Type} (g : ℕ → List α) (w : ℕ) :
    ∀ n : ℕ, (∀ j < n, (g j).length = w) → ((List.range n).flatMap g).length = n * w
  | 0, _ => by simp
  | n + 1, hg => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_range_length g w n
      (fun i hi => hg i (by omega)), List.flatMap_cons, List.flatMap_nil, List.append_nil, hg n (by omega)]
    ring

theorem flatMap_range_getD {α : Type} (g : ℕ → List α) (w : ℕ) (d : α) :
    ∀ (n : ℕ), (∀ j < n, (g j).length = w) → ∀ j u, j < n → u < w →
      ((List.range n).flatMap g).getD (j * w + u) d = (g j).getD u d
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, hg, j, u, hj, hu => by
    have hlen := flatMap_range_length g w n (fun i hi => hg i (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_or_ge j n with h | h
    · have hjw : j * w + u < n * w := by
        have : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at this; omega
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hjw),
        flatMap_range_getD g w d n (fun i hi => hg i (by omega)) j u h hu]
    · have hjn : j = n := by omega
      subst hjn
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (flatMap_single)

theorem encL_flatMap {α : Type} (l : List α) (g : α → List ℕ) :
    encL (l.flatMap g) = l.flatMap fun x => encL (g x) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR.encL_flatMap, *]

theorem flatMap_range_mul {α : Type} (g : ℕ → List α) (b : ℕ) :
    ∀ a : ℕ, (List.range (a * b)).flatMap g =
      (List.range a).flatMap fun i => (List.range b).flatMap fun j => g (i * b + j)
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, flatMap_range_mul g b a, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]

theorem map_val_finRange : type_of% @_root_.LinearQuerySynthesis.Refined.SelC.finRange_map_val :=
  @_root_.LinearQuerySynthesis.Refined.SelC.finRange_map_val

theorem finRange_flatMap {α : Type} (n : ℕ) (g : Fin n → List α) (g' : ℕ → List α)
    (h : ∀ j (hj : j < n), g ⟨j, hj⟩ = g' j) : (List.finRange n).flatMap g = (List.range n).flatMap g' := by
  rw [← map_val_finRange, List.flatMap_map]
  exact List.flatMap_congr (fun x _ => h x.1 x.2)

theorem ofFn_divmod {α : Type} (n W : ℕ) (f : ℕ → ℕ → α) :
    List.ofFn (fun j : Fin (n * W) => f (j.val / W) (j.val % W)) =
      (List.range n).flatMap fun t => (List.range W).map fun r => f t r := by
  have e1 : List.ofFn (fun j : Fin (n * W) => f (j.val / W) (j.val % W)) =
      (List.range (n * W)).map fun j => f (j / W) (j % W) := by
    rw [List.ofFn_eq_map, ← map_val_finRange, List.map_map]; rfl
  rw [e1]
  conv_lhs => rw [← flatMap_single]
  rw [flatMap_range_mul]
  refine List.flatMap_congr (fun t _ => ?_)
  rw [flatMap_single]
  refine List.map_congr_left (fun r hr => ?_)
  have hr' : r < W := List.mem_range.mp hr
  have hW : 0 < W := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hr', Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']

end GuardTwin

end RandomSubcubic

end LinearQuerySynthesis
