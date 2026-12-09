import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BuildIntegrated
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HPure

set_option autoImplicit false

/-!
`bases_twin`: one fold writes the bases `bseq make b ds j`, `j ≤ |ds|`, of the candidates of
`WiredScreenBank.batch H.F.layout.make b H.ds` (the last one is `b + |batch gates|`). Each step reads
the last base from the heap, counts the gates `make_twin_explicit` writes for the next candidate
(`count`, three numbers a gate) and appends the next base. The work is linear in `|ds| · candW`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen

/-! ## Small facts -/

theorem encGtL_length (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => simp [encGtL]
  | cons g gs ih =>
    have h3 : (encGt g).length = 3 := by cases g <;> rfl
    simp only [encGtL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [h3, ih]; ring

/-- The output of a twin is at most its work. -/
theorem out_len_le {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {o : List ℤ} {W B : List ℤ → ℕ}
    (h : IsTwin T k pre (fun _ _ => o) W B) {xs : List ℤ} {m : Mem} (hl : xs.length = k) (hp : pre xs m) :
    o.length ≤ W xs := by
  have h1 := run_len_work T xs m
  have h2 := h.work xs m hl hp
  rw [h.run xs m hl hp, List.length_append] at h1
  omega

theorem fa_getD {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (l : List ℤ) (j : ℕ)
    (hj : 38 ≤ j) : (frontArgs H aK aU ++ l).getD j 0 = l.getD (j - 38) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [frontArgs_length]; omega),
    frontArgs_length, ← List.getD_eq_getElem?_getD]

theorem fa_getD36 {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (l : List ℤ) :
    (frontArgs H aK aU ++ l).getD 36 0 = (aK : ℤ) := by
  have hl : (encL (frontPub H)).length = 36 := by
    have := frontArgs_length H aK aU
    simp only [frontArgs, List.length_append, List.length_cons, List.length_nil] at this
    omega
  rw [frontArgs, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
  simp

theorem fa_getD37 {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (l : List ℤ) :
    (frontArgs H aK aU ++ l).getD 37 0 = (aU : ℤ) := by
  have hl : (encL (frontPub H)).length = 36 := by
    have := frontArgs_length H aK aU
    simp only [frontArgs, List.length_append, List.length_cons, List.length_nil] at this
    omega
  rw [frontArgs, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
  simp

/-- Parameter lookups, the operations and list shapes only (`frontArgs` is never unfolded). -/
macro "fsimp0_hb" : tactic => `(tactic| (simp (disch := omega) only [Atom.ev, Op.app, argVals, List.map_cons, List.map_nil,
  List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, horArgs, fa_getD,
  frontArgs_getD, fa_getD36, fa_getD37, frontPub, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true,
  true_and, Nat.reduceSub, Nat.cast_ofNat, List.append_cancel_left_eq] <;> (try push_cast)))

/-- `fsimp0_hb`, then close by reducible `rfl`, `ring1` or `omega`. -/
macro "fsimp_hb" : tactic => `(tactic| (fsimp0_hb <;> first | done | (with_reducible rfl) | ring1 | omega))

theorem fa_getD_lt {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (l : List ℤ) (j : ℕ)
    (hj : j < 36) : (frontArgs H aK aU ++ l).getD j 0 = (((frontPub H).getD j 0 : ℕ) : ℤ) :=
  frontArgs_getD H aK aU l j hj

theorem argVals_fa39 {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (x : ℤ)
    (l : List ℤ) : argVals (frontArgs H aK aU ++ x :: l) (idArgs 39) = frontArgs H aK aU ++ [x] := by
  have e : frontArgs H aK aU ++ x :: l = (frontArgs H aK aU ++ [x]) ++ l := by simp
  rw [e, argVals_idArgs (by simp [frontArgs_length])]

theorem ws_args39 (d : ℕ) (extra : List Atom) (h39 : 39 ≤ d) (he : ∀ a ∈ extra, a.WS d) :
    ∀ a ∈ idArgs 39 ++ extra, a.WS d := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · have := idArgs_ws (k := 39) (e := d - 39) a h
    rwa [show 39 + (d - 39) = d by omega] at this
  · exact he a h

theorem argsLmax_vars (l : List ℕ) : TW5.argsLmax (l.map Atom.var) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [TW5.argsLmax, Atom.lmax] using ih

theorem lmax_args39 (extra : List Atom) (he : ∀ a ∈ extra, a.lmax = 0) :
    ∀ a ∈ idArgs 39 ++ extra, a.lmax = 0 := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · simp only [idArgs, List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  · exact he a h

/-! ## The candidate builder on exact parameters -/

section Make

variable {C₀ n p i : ℕ}

/-- The candidate-gate twin contract (`make_twin_explicit`) at one front. -/
abbrev MakeTwin (Tm : LProg) (Cm : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS : ℕ) : Prop :=
  IsTwin Tm 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ), xs = ys ++ [(b : ℤ), (j : ℤ)] ∧
      BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
    (fun xs _ => encGtL (H.F.layout.make (TW5.px xs 39) (H.ds.getD (TW5.px xs 40) 0)).gs)
    (fun _ => Cm * candW H)
    (fun xs => (frontNum H + TW5.px xs 39 + Cm * candW H).size + frontLit H + Cm)

/-- The heap condition of the front with the source words. -/
abbrev BQ (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS : ℕ) : Mem → Prop :=
  BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)])

theorem px_fa {H : ChildFrame C₀ n p i (final C₀ n p)} {aK aU : ℕ} (l : List ℤ) (j : ℕ) (x : ℕ)
    (hj : 38 ≤ j) (hx : l.getD (j - 38) 0 = (x : ℤ)) : TW5.px (frontArgs H aK aU ++ l) j = x := by
  rw [TW5.px, fa_getD H aK aU l j hj, hx, Int.toNat_natCast]

theorem makeE {H : ChildFrame C₀ n p i (final C₀ n p)} {aK aU aS : ℕ} {Tm : LProg} {Cm : ℕ}
    (h : MakeTwin Tm Cm H aK aU aS) (b j : ℕ) (hj : j < H.ds.length) :
    IsTwin Tm 41 (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (j : ℤ)] ∧ BQ H aK aU aS m)
      (fun _ _ => encGtL (H.F.layout.make b (H.ds.getD j 0)).gs) (fun _ => Cm * candW H)
      (fun _ => (frontNum H + b + Cm * candW H).size + frontLit H + Cm) := by
  have e39 : TW5.px (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (j : ℤ)]) 39 = b :=
    px_fa _ 39 b (by norm_num) rfl
  have e40 : TW5.px (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (j : ℤ)]) 40 = j :=
    px_fa _ 40 j (by norm_num) rfl
  refine TW5.weaken h ?_ ?_ ?_ ?_
  · rintro xs m - ⟨rfl, hq⟩
    exact ⟨frontArgs H aK aU ++ [(aS : ℤ)], b, j, by simp, hq, hj⟩
  · rintro xs m - ⟨rfl, -⟩
    rw [e39, e40]
  · intros; exact le_rfl
  · rintro xs m - ⟨rfl, -⟩
    rw [e39]

/-- The gate count of a candidate, from any memory of the front. -/
theorem gs_le {H : ChildFrame C₀ n p i (final C₀ n p)} {aK aU aS : ℕ} {Tm : LProg} {Cm : ℕ}
    (h : MakeTwin Tm Cm H aK aU aS) {m : Mem} (hq : BQ H aK aU aS m) (b j : ℕ) (hj : j < H.ds.length) :
    3 * (H.F.layout.make b (H.ds.getD j 0)).gs.length ≤ Cm * candW H := by
  have := out_len_le (makeE h b j hj) (xs := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (j : ℤ)]) (m := m)
    (by simp [frontArgs_length]) ⟨rfl, hq⟩
  rwa [encGtL_length] at this

theorem bseq_le_of {H : ChildFrame C₀ n p i (final C₀ n p)} {aK aU aS : ℕ} {Tm : LProg} {Cm : ℕ}
    (h : MakeTwin Tm Cm H aK aU aS) {m : Mem} (hq : BQ H aK aU aS m) (b : ℕ) :
    ∀ j ≤ H.ds.length, bseq H.F.layout.make b H.ds j ≤ b + j * (Cm * candW H) :=
  bseq_le _ b H.ds _ fun j hj => by
    have := gs_le h hq (bseq H.F.layout.make b H.ds j) j hj
    omega

/-- Every base, and the base after the last candidate plus one more candidate, is below
`b + Cm · frontWork`. -/
theorem bseq_le_work {H : ChildFrame C₀ n p i (final C₀ n p)} {aK aU aS : ℕ} {Tm : LProg} {Cm : ℕ}
    (h : MakeTwin Tm Cm H aK aU aS) {m : Mem} (hq : BQ H aK aU aS m) (b j : ℕ) (hj : j ≤ H.ds.length) :
    bseq H.F.layout.make b H.ds j + Cm * candW H ≤ b + Cm * frontWork H := by
  have h1 := bseq_le_of h hq b j hj
  have h2 : (j + 1) * (Cm * candW H) ≤ Cm * frontWork H := by
    calc (j + 1) * (Cm * candW H) ≤ (H.ds.length + 1) * (Cm * candW H) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = Cm * ((H.ds.length + 1) * candW H) := by ring
      _ ≤ Cm * frontWork H := Nat.mul_le_mul_left _ (ds_candW_le H)
  rw [Nat.succ_mul] at h2
  omega

end Make

/-! ## The fold -/

section Fold

variable {C : Config}

/-- The state after `i` steps: the bases of candidates `0, …, i`. -/
def bst (f : WiredScreenBank.Builder C) (b : ℕ) (us : List (Code C)) (i : ℕ) : List ℤ :=
  encL ((List.range (i + 1)).map (bseq f b us))

theorem bst_length (f : WiredScreenBank.Builder C) (b : ℕ) (us : List (Code C)) (i : ℕ) : (bst f b us i).length = i + 1 := by
  simp [bst, encL]

theorem bst_succ (f : WiredScreenBank.Builder C) (b : ℕ) (us : List (Code C)) (i : ℕ) :
    bst f b us (i + 1) = bst f b us i ++ [((bseq f b us (i + 1) : ℕ) : ℤ)] := by
  simp only [bst, encL]
  rw [List.range_succ (n := i + 1), List.map_append, List.map_append]
  rfl

theorem bst_getD (f : WiredScreenBank.Builder C) (b : ℕ) (us : List (Code C)) (i j : ℕ) (hj : j ≤ i) :
    (bst f b us i).getD j 0 = ((bseq f b us j : ℕ) : ℤ) := by
  simp only [bst, TW5.encL_getD]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

end Fold

/-- **One step of the fold** (level `43`: the 40 parameters, `i`, the address `a` and the length
`i + 1` of the state): copy the state to the output, read its last base, count the next candidate's
gates and write the next base. -/
def basesStep (Tm : LProg) : LProg :=
  .seq (outHP.call 2 43 [.var 41, .var 42])
    (.bind .add (.var 41) (.var 42)
      (.bind .sub (.var 43) (.lit 1)
        (.hget (.var 44)
          (.count (Tm.call 41 47 (idArgs 39 ++ [.var 45, .var 40]))
            (.bind .div (.var 46) (.lit 3)
              (.bind .add (.var 45) (.var 47) (outsP [.var 48])))))))

/-- **The bases fold** over the 40 parameters `frontArgs ++ [aS, b]`. -/
def basesP (Tm : LProg) : LProg := foldSP 40 (.var 26) (outsP [.var 39]) (basesStep Tm)

theorem basesStep_ws {Tm : LProg} (h : Tm.WS 41) : (basesStep Tm).WS 43 := by
  have c1 : (outHP.call 2 43 [.var 41, .var 42]).WS 43 := by
    simpa using ws_call (P := outHP) (k := 2) (d := 43) (args := [.var 41, .var 42]) rfl
      (by simp [Atom.WS]) 0 (by simpa using (outH_twin [] 0).ws)
  have c2 : (Tm.call 41 47 (idArgs 39 ++ [.var 45, .var 40])).WS 47 := by
    simpa using ws_call (k := 41) (d := 47) (args := idArgs 39 ++ [.var 45, .var 40])
      (by simp [idArgs_length]) (ws_args39 47 _ (by norm_num) (by simp [Atom.WS])) Tm 0 (by simpa using h)
  simp only [basesStep, LProg.WS, Atom.WS, outsP]
  exact ⟨c1, by norm_num, by norm_num, ⟨by norm_num, trivial, by norm_num, c2, by norm_num, trivial,
    by norm_num, by norm_num, by norm_num, trivial⟩⟩

/-- The work of one step. -/
def stepW (Cm L c : ℕ) : ℕ := 7 * (L + 1) + 2 + (1 + (1 + (2 + (4 + Cm * c + (1 + (1 + 2 * 1))))))

/-- The bit bound of the twins of the Horner assembly: `(frontNum + b + C · frontWork).size + lit + C`. -/
noncomputable def horB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b C : ℕ) : ℕ :=
  (frontNum H + b + C * frontWork H).size + frontLit H + C

theorem horB_ge {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b C : ℕ) : C ≤ horB H b C := by
  unfold horB; omega

theorem natB_hor {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) {P : Mem → Prop} (b C x : ℕ)
    (hx : ∀ m, P m → x ≤ b + C * frontWork H) :
    ∀ Z m, P m → horB H b C ≤ Z → MemB Z m → ((x : ℤ)).natAbs < 2 ^ Z := by
  intro Z m hp hZ hM
  refine natB (N := frontNum H + b + C * frontWork H) (B := horB H b C) (by have := hx m hp; omega)
    (by unfold horB; omega) Z m hp hZ hM

theorem step_twin {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b : ℕ) {Tm : LProg}
    {Cm : ℕ} (hm : MakeTwin Tm Cm H aK aU aS) (Cb : ℕ) (hCb : Cm + 4 ≤ Cb) (k a : ℕ)
    (hk : k < H.ds.length) :
    IsTwin (basesStep Tm) 43
      (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)] ∧ (BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds k)))
      (fun _ _ => bst H.F.layout.make b H.ds (k + 1))
      (fun _ => stepW Cm H.ds.length (candW H)) (fun _ => horB H b Cb) := by
  have hQ : HP (BQ H aK aU aS) := hp_buildQ H aK aU aS _
  have hP : HP (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds k)) := hQ.and (hp_heapAt _ _)
  have hsl : (bst H.F.layout.make b H.ds k).length = k + 1 := bst_length _ _ _ _
  have hB4 : 4 ≤ horB H b Cb := (by omega : 4 ≤ Cb).trans (horB_ge H b Cb)
  have hnext : bseq H.F.layout.make b H.ds (k + 1) = bseq H.F.layout.make b H.ds k + (H.F.layout.make (bseq H.F.layout.make b H.ds k) (H.ds.getD k 0)).gs.length := rfl
  have bnd : ∀ m, (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds k)) m → bseq H.F.layout.make b H.ds (k + 1) ≤ b + Cb * frontWork H := by
    intro m hp
    have h1 := bseq_le_work hm hp.1 b (k + 1) (by omega)
    have h2 : Cm * frontWork H ≤ Cb * frontWork H := Nat.mul_le_mul_right _ (by omega)
    omega
  have h7 := outsE (k := 49) (P := (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds k))) (B := horB H b Cb)
    (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)] ++ [((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ))] ++ [((a + k : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds k : ℕ) : ℤ)] ++ [((encGtL (H.F.layout.make (bseq H.F.layout.make b H.ds k) (H.ds.getD k 0)).gs).length : ℤ)] ++ [(((H.F.layout.make (bseq H.F.layout.make b H.ds k) (H.ds.getD k 0)).gs.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds (k + 1) : ℕ) : ℤ)])
    (as := [.var 48]) (vals := [((bseq H.F.layout.make b H.ds (k + 1) : ℕ) : ℤ)]) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by fsimp_hb)
  have h6 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)] ++ [((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ))] ++ [((a + k : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds k : ℕ) : ℤ)] ++ [((encGtL (H.F.layout.make (bseq H.F.layout.make b H.ds k) (H.ds.getD k 0)).gs).length : ℤ)] ++ [(((H.F.layout.make (bseq H.F.layout.make b H.ds k) (H.ds.getD k 0)).gs.length : ℕ) : ℤ)]) (o := .add) (a := .var 45) (b := .var 47)
    (x := ((bseq H.F.layout.make b H.ds (k + 1) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rw [hnext]; fsimp_hb)
    (natB_hor H b Cb _ bnd) h7
  have h5 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)] ++ [((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ))] ++ [((a + k : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds k : ℕ) : ℤ)] ++ [((encGtL (H.F.layout.make (bseq H.F.layout.make b H.ds k) (H.ds.getD k 0)).gs).length : ℤ)]) (o := .div) (a := .var 46) (b := .lit 3)
    (x := (((H.F.layout.make (bseq H.F.layout.make b H.ds k) (H.ds.getD k 0)).gs.length : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by fsimp0_hb; rw [encGtL_length]; push_cast; omega)
    (natB_hor H b Cb _ (fun m hp => by
      have := gs_le hm hp.1 (bseq H.F.layout.make b H.ds k) k hk
      have : Cm * candW H ≤ Cb * frontWork H := Nat.mul_le_mul (by omega) (candW_le H)
      omega)) h6
  have hp' : ∀ q : ℤ, IsTwin (Tm.call 41 47 (idArgs 39 ++ [.var 45, .var 40])) 47
      (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)] ++ [((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ))] ++ [((a + k : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds k : ℕ) : ℤ)] ++ [q] ∧ (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds k)) m) (fun _ _ => encGtL (H.F.layout.make (bseq H.F.layout.make b H.ds k) (H.ds.getD k 0)).gs)
      (fun _ => Cm * candW H) (fun _ => horB H b Cb) := by
    intro q
    refine callE (makeE hm (bseq H.F.layout.make b H.ds k) k hk) (by simp [idArgs_length])
      (ws_args39 47 _ (by norm_num) (by simp [Atom.WS]))
      (fun a ha => by rw [lmax_args39 _ (by simp [Atom.lmax]) a ha]; omega) ?_ ?_ (fun _ hp => hp.1)
    · intro m hp
      have h1 := bseq_le_work hm hp.1 b k hk.le
      have h2 : Cm * frontWork H ≤ Cb * frontWork H := Nat.mul_le_mul_right _ (by omega)
      unfold horB
      have := Nat.size_le_size (show frontNum H + bseq H.F.layout.make b H.ds k + Cm * candW H ≤
        frontNum H + b + Cb * frontWork H by omega)
      omega
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [argVals, List.map_append, ← argVals, argVals_fa39]
      fsimp_hb
  have h4 := countE hP hp' h5
  have h3 := hgetE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)] ++ [((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ))] ++ [((a + k : ℕ) : ℤ)]) (a := .var 44) (x := ((bseq H.F.layout.make b H.ds k : ℕ) : ℤ)) (by simp [Atom.WS])
    (fun m hp => by
      have e : (Atom.var 44).ev (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)] ++ [((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ))] ++ [((a + k : ℕ) : ℤ)]) = ((a + k : ℕ) : ℤ) := by fsimp_hb
      rw [e, Int.toNat_natCast]
      have hc := heapAt_cell hp.2 (j := k) (by rw [hsl]; omega)
      exact ⟨hc.1, hc.2.trans (bst_getD _ b H.ds k k le_rfl)⟩) h4
  have h2 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)] ++ [((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ))]) (o := .sub) (a := .var 43) (b := .lit 1) (x := ((a + k : ℕ) : ℤ))
    (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
    (fun Z m hp _ hM => by
      have h := hp.2.1; have hz := hM.2.2.2; rw [hsl] at h
      rw [Int.natAbs_natCast]; omega) h3
  have h1 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)]) (o := .add) (a := .var 41) (b := .var 42) (x := ((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ)))
    (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
    (fun Z m hp _ hM => by
      have h := hp.2.1; have hz := hM.2.2.2
      rw [show ((a : ℤ) + ((bst H.F.layout.make b H.ds k).length : ℤ)) = ((a + (bst H.F.layout.make b H.ds k).length : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      omega) h2
  have h0 := callE (k := 43) (P := (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds k))) (B := horB H b Cb) (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (k : ℤ), (a : ℤ), ((bst H.F.layout.make b H.ds k).length : ℤ)])
    (outH_twin (bst H.F.layout.make b H.ds k) a) (args := [.var 41, .var 42]) rfl
    (by simp [Atom.WS]) (by simp [Atom.lmax]) (fun _ _ => Nat.zero_le _) (by fsimp_hb) (fun _ hm => hm.2)
  have hs := seqE hP h0 h1
  refine wmono (omono hs ?_) ?_ le_rfl
  · rw [bst_succ]
  · simp only [stepW, hsl, List.length_cons, List.length_nil]
    have : k + 1 ≤ H.ds.length + 1 := by omega
    omega

/-- The work of the fold. -/
def basesW (Cm D c : ℕ) : ℕ := 2 * 1 + D * (stepW Cm D c + 7 * (D + 1) + 32) + 14 * (D + 1) + 32

/-- **The bases fold** at one front, from the builder's twin. -/
theorem bases_core {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b : ℕ) {Tm : LProg}
    {Cm : ℕ} (hm : MakeTwin Tm Cm H aK aU aS) (Cb : ℕ) (hCb : Cm + 4 ≤ Cb) :
    IsTwin (basesP Tm) 40 (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧ BQ H aK aU aS m)
      (fun _ _ => bst H.F.layout.make b H.ds H.ds.length)
      (fun _ => basesW Cm H.ds.length (candW H)) (fun _ => horB H b Cb) := by
  have hQ : HP (BQ H aK aU aS) := hp_buildQ H aK aU aS _
  have hE : (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)]).length = 40 := by simp [frontArgs_length]
  have hB4 : 4 ≤ horB H b Cb := (by omega : 4 ≤ Cb).trans (horB_ge H b Cb)
  have h26 : ((frontPub H).getD 26 0 : ℕ) = H.ds.length := rfl
  refine foldE (K := H.ds.length) (H.ds.length + 1) hQ hE (c := .var 26) (by simp [Atom.WS]) ?_ (by omega)
    (by simp [Atom.lmax]) (fun j hj => by rw [bst_length]; omega) (basesStep_ws hm.ws) ?_ ?_
  · simp only [Atom.ev]
    rw [frontArgs_getD H aK aU _ 26 (by norm_num), h26, Int.toNat_natCast]
  · exact outsE (by simp [Atom.WS]) (by simp [Atom.lmax])
      (by fsimp0_hb; rfl)
  · intro k a hk
    refine TW5.weaken (step_twin H aK aU aS b hm Cb hCb k a hk) ?_ (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    rintro ys m - ⟨rfl, hp⟩
    exact ⟨by simp, hp⟩

theorem cnt_sq_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    frontCnt H * frontCnt H ≤ frontWork H := by
  rw [frontWork_eq]
  calc frontCnt H * frontCnt H = frontCnt H ^ 2 := by ring
    _ ≤ frontCnt H ^ 4 := cnt_pow_le H (by omega)
    _ ≤ frontCnt H ^ 4 * frontX H := Nat.le_mul_of_pos_right _ (frontX_pos H)

theorem ds_sq_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    (H.ds.length + 1) * (H.ds.length + 1) ≤ frontWork H := by
  have hD : H.ds.length + 1 ≤ frontCnt H := by have := cnt_ds H; omega
  exact (Nat.mul_le_mul hD hD).trans (cnt_sq_le H)

theorem ds_cm_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (Cm : ℕ) :
    H.ds.length * (Cm * candW H) ≤ Cm * frontWork H := by
  have h := ds_candW_le H
  calc H.ds.length * (Cm * candW H) = Cm * (H.ds.length * candW H) := by ring
    _ ≤ Cm * frontWork H := Nat.mul_le_mul_left _ (by nlinarith)

theorem basesW_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (Cm : ℕ) :
    basesW Cm H.ds.length (candW H) ≤ (Cm + 100) * frontWork H := by
  have h1 := ds_sq_le H
  have h2 := ds_cm_le H Cm
  simp only [basesW, stepW]
  nlinarith

/-- **The bases fold** (`bseq`), as a twin of its own. -/
theorem bases_twin : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b : ℕ), FrontOK H →
    IsTwin T 40 (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧ BQ H aK aU aS m)
      (fun _ _ => encL ((List.range (H.ds.length + 1)).map (bseq H.F.layout.make b H.ds)))
      (fun _ => C * frontWork H) (fun _ => horB H b C) := by
  obtain ⟨Tm, Cm, hm⟩ := BuildB.make_from_components
  exact ⟨basesP Tm, Cm + 100, fun C₀ n p i H aK aU aS b hOK =>
    wmono (bases_core H aK aU aS b (hm C₀ n p i H aK aU aS hOK) (Cm + 100) (by omega)) (basesW_le H Cm)
      le_rfl⟩

end HorW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

