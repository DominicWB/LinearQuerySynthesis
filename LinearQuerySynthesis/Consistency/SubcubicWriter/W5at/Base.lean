import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.Lib

set_option autoImplicit false

/-! # Column phase-stage twins: imported interface statements and common facts -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords

/-! ## The statements used -/

/-- the kit statement `resize_twin`. -/
def RowResize : Prop := ∃ (T : LProg) (c : ℕ), ∀ (ws : List ℕ) (V a : ℕ),
    IsTwin T 3 (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => c * (V + 1)) (fun _ => c)

/-- `angEnc_twin`. -/
def RowAngEnc : Prop := ∃ (T : LProg) (C : ℕ), ∀ W prec b : ℕ,
    IsTwin T 3 (fun xs _ => xs = [(W : ℤ), (prec : ℤ), (b : ℤ)])
      (fun _ _ => TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e))
      (fun _ => C * (prec + b + 1) ^ 4) (fun _ => C * (prec + b + 1))

/--  The common form of a plan-stage statement with value `V G` (`floorsG_twin`, `seedR_twin`). -/
def RowStage (V : ∀ {P : RecordColumn.Shape} {d : ℕ}, Plan P d → List ℤ) : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => V G)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/--  `r_length`. -/
def RowRLen : Prop := ∀ {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) {j : ℕ} (_ : j < G.L) (c : Fin P.k)
    {q : ℕ} (_ : q < 2), (G.r j c q).length = G.w

/-! ## Lists -/

theorem encGtL_append (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := by
  simp [encGtL, List.flatMap_append]

theorem encGtL_flatMap {α : Type} (g : α → List Gt) : ∀ l : List α,
    encGtL (l.flatMap g) = l.flatMap fun a => encGtL (g a)
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, encGtL_append, encGtL_flatMap g l, List.flatMap_cons]

theorem encL_append (a b : List ℕ) : encL (a ++ b) = encL a ++ encL b := by simp [encL]

theorem encL_flatMap {α : Type} (g : α → List ℕ) (l : List α) :
    encL (l.flatMap g) = l.flatMap fun a => encL (g a) := by
  simp [encL, List.map_flatMap]

theorem length_flatMap_const {α β : Type} {n : ℕ} (f : α → List β) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = n) → (l.flatMap f).length = l.length * n
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, h x (by simp),
      length_flatMap_const f l (fun y hy => h y (by simp [hy])), List.length_cons]; ring

theorem finRange_flatMap {β : Type} (n : ℕ) (f : Fin n → List β) :
    (List.finRange n).flatMap f = (List.range n).flatMap fun i => if h : i < n then f ⟨i, h⟩ else [] := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1; funext i; simp [i.isLt]

/-- A word of a table of words of one length. -/
theorem heapAt_flatMap {α : Type} {m : Mem} {n : ℕ} (f : α → List ℤ) :
    ∀ (l : List α) (a : ℕ), (∀ x ∈ l, (f x).length = n) → HeapAt m a (l.flatMap f) →
      ∀ i (hi : i < l.length), HeapAt m (a + i * n) (f l[i])
  | [], _, _, _, i, hi => absurd hi (by simp)
  | x :: l, a, hf, h, i, hi => by
    rw [List.flatMap_cons] at h
    cases i with
    | zero => simpa using TW5.heapAt_take h
    | succ i =>
      have h2 := TW5.heapAt_drop h
      rw [hf x (by simp)] at h2
      have := heapAt_flatMap f l (a + n) (fun y hy => hf y (by simp [hy])) h2 i (by simpa using hi)
      simpa [Nat.add_mul, Nat.add_assoc, Nat.add_comm n] using this

/-- **A word of an array of pin words** on the heap. -/
theorem heapAt_encAP {d W : ℕ} {m : Mem} {a : ℕ} (P : ComplexFeedbackInput.ArrayPins d)
    (hP : ∀ i j k, (P i j k).length = W) (h : HeapAt m a (encAP P)) (i j : Fin d) (k : Fin 2) :
    HeapAt m (a + ((i.val * d + j.val) * 2 + k.val) * W) (encL (P i j k)) := by
  have l2 : ∀ (i j : Fin d), ((List.finRange 2).flatMap fun k => encL (P i j k)).length = 2 * W := by
    intro i j
    rw [length_flatMap_const (n := W) _ _ (fun k _ => by simp [encL, hP])]; simp
  have l1 : ∀ i : Fin d, ((List.finRange d).flatMap fun j => (List.finRange 2).flatMap fun k =>
      encL (P i j k)).length = d * (2 * W) := by
    intro i
    rw [length_flatMap_const (n := 2 * W) _ _ (fun j _ => l2 i j)]; simp
  have h1 := heapAt_flatMap _ (List.finRange d) a (fun i _ => l1 i) h i.val
    (by rw [List.length_finRange]; exact i.isLt)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h1
  have h2 := heapAt_flatMap _ (List.finRange d) _ (fun j _ => l2 _ j) h1 j.val
    (by rw [List.length_finRange]; exact j.isLt)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h2
  have h3 := heapAt_flatMap (n := W) _ (List.finRange 2) _ (fun k _ => by simp [encL, hP]) h2
    k.val (by rw [List.length_finRange]; exact k.isLt)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h3
  have e : a + i.val * (d * (2 * W)) + j.val * (2 * W) + k.val * W = a + ((i.val * d + j.val) * 2 + k.val) * W := by
    ring
  rw [e] at h3; exact h3

/-! ## The negation module -/

/-- The TwinLX encoding of `negE` as literal atoms. -/
def negEncA : List Atom :=
  [.lit 1, .lit 0, .lit 0, .lit 0, .lit 3, .lit (-1), .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

theorem negEnc_eq (X : List ℤ) :
    negEncA.map (Atom.ev X) = TwinLX.encLEs (negE.map Refined.LX.LE.e) := by
  simp [negEncA, Atom.ev, TwinLX.encLEs, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, negE, WExp.size]

theorem negEnc_length : (TwinLX.encLEs (negE.map Refined.LX.LE.e)).length = 12 := by
  rw [← negEnc_eq []]; rfl

theorem negE_ok : LetsOK negE 1 := by
  intro j hj
  have : j = 0 := by simp [negE] at hj; omega
  subst this
  simp [negE, WExp.VarsLt]

theorem negOp_code (W : ℕ) : (negOp W).code = wcirc W 1 (letsProg 1 negE) := rfl

theorem negOp_size (W : ℕ) : (negOp W).size = W + (wcirc W 1 (letsProg 1 negE)).length + 1 := by
  simp [RecordTerminalJobs.Op.size, negOp]

theorem negOp_out (W b : ℕ) : (negOp W).out b 0 =
    (wout W 1 (letsProg 1 negE) (letsReg 1 negE 1)).map
      (WiredProduct.port b (W + (wcirc W 1 (letsProg 1 negE)).length)) := by
  simp [RecordTerminalJobs.Op.out, negOp]

theorem negOp_reads (W : ℕ) : ∀ g ∈ (negOp W).code, g.Reads (W + (wcirc W 1 (letsProg 1 negE)).length) := by
  have := wcirc_reads W 1 _ (letsProg_wwf 1 negE negE_ok)
  rw [negOp_code]; simpa using this

theorem negOp_one (W b : ℕ) (p : List ℕ) (hp : p.length = W) :
    (negOp W).one b (fun _ => p) = WiredProduct.link b p (wcirc W 1 (letsProg 1 negE)) := by
  simp only [RecordTerminalJobs.Op.one, negOp]
  rw [flat_eq W 1 _ (fun _ _ => hp)]; simp

/-- The source table of a canonical circuit: its input wires and two constants. -/
theorem srcTab_inWords (W n : ℕ) :
    GateTwin.srcTab n (inWords W) (n * W) (n * W + 1) = (List.range (n * W + 2)).map fun i => 0 + 1 * i := by
  simp only [GateTwin.srcTab, Nat.zero_add, Nat.one_mul, List.map_id']
  have : ∀ n, (List.range n).flatMap (inWords W) = List.range (n * W) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, inWords, Nat.succ_mul,
        List.range_add, List.range'_eq_map_range]
  rw [this, show n * W + 2 = n * W + 1 + 1 from rfl, List.range_succ, List.range_succ, List.append_assoc]
  rfl

theorem inWords_length (W i : ℕ) : (inWords W i).length = W := by simp [inWords]

theorem monus_cast (x y : ℕ) : max ((x : ℤ) - (y : ℤ)) 0 = ((x - y : ℕ) : ℤ) := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (by omega)]; rfl
  · rw [max_eq_left (by omega)]; push_cast [h]; ring

theorem sub_monus_cast (x y : ℕ) : (x : ℤ) - ((x - y : ℕ) : ℤ) = ((min x y : ℕ) : ℤ) := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, min_eq_left h]; simp
  · rw [min_eq_right h]; push_cast [h]; ring

theorem monus_cast' (x y : ℕ) : ((x - y : ℕ) : ℤ) = max ((x : ℤ) - (y : ℤ)) 0 := (monus_cast x y).symm

/-- A word read cell by cell and mapped. -/
theorem flatMap_range_map (l : List ℕ) (g : ℕ → ℕ) :
    (List.range l.length).flatMap (fun t => [((g (l.getD t 0) : ℕ) : ℤ)]) = encL (l.map g) := by
  have h := map_range_getD_nat l
  conv_rhs => rw [← h]
  simp only [encL, List.map_map]
  rw [← List.flatMap_pure_eq_map]
  rfl

/-! ## Pinned twins at one fit width -/

theorem PT.letB {k : ℕ} {X : List ℤ} {P : Mem → Prop} (hP : HMP P) {T body : LProg} {V o : List ℤ}
    {WT WB B : ℕ} (hT : PT T k X P V WT B)
    (hb : ∀ h a : ℕ, PT body (k + 3) (X ++ [(V.length : ℤ), (h : ℤ), (a : ℤ)])
      (fun m => P m ∧ HeapAt m a V) o WB B) :
    PT (matP k (shiftP T k 1) body) k X P o (WT + 7 * V.length + WB + 10) B :=
  (PT.let hP hT hb).mono (fun _ h => h) rfl le_rfl (by simp)

theorem PT.seqB {T₁ T₂ : LProg} {k : ℕ} {X : List ℤ} {P : Mem → Prop} (hP : HMP P) {o₁ o₂ : List ℤ}
    {W₁ W₂ B : ℕ} (h₁ : PT T₁ k X P o₁ W₁ B) (h₂ : PT T₂ k X P o₂ W₂ B) :
    PT (.seq T₁ T₂) k X P (o₁ ++ o₂) (W₁ + W₂) B :=
  (PT.seq hP h₁ h₂).mono (fun _ h => h) rfl le_rfl (by simp)

theorem callWS {P : LProg} {k d : ℕ} {args : List Atom} (hP : P.WS k) (hk : args.length = k)
    (hargs : ∀ a ∈ args, a.WS d) : (P.call k d args).WS d := by
  simpa using ws_call hk hargs P 0 (by simpa using hP)

theorem matP_ws {d : ℕ} {T body : LProg} (hT : T.WS d) (hb : body.WS (d + 3)) :
    (matP d (shiftP T d 1) body).WS d := by
  have h1 : (shiftP T d 1).WS (d + 1) := ws_shiftP hT
  simp only [matP, copyBody, LProg.WS, Atom.WS]
  refine ⟨⟨h1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, hb⟩

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
