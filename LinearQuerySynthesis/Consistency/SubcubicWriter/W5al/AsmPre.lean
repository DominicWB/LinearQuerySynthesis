import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.AsmBase

set_option autoImplicit false

/-!
# The common prefix twins

At level 29 (`colArgs`, heap `ColHeap`): the position `pos₅ b` (by `count` over A1's phase block and
A2's reads), the heap copies of A1's phase array and of A2's three pin words, the bit sizes
`size (drop (i+1))`, `size (L + 2)`, the phase width `wz`, `Q.size = 2 Bbits + 1` and the common scale
`P.E = 2 max (mixBits, zBits, rowBits)`; then a continuation at level 67 (`prefix_twin`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-- Copy a twin's output (called at level `d`) to the heap, then `body`. -/
def mt (T : LProg) (d : ℕ) (body : LProg) : LProg := matP d (shiftP T d 1) body

/-- **The prefix** (level 29); the continuation `body` runs at level 67. -/
def prefixP (ph rd rf ix po pl sz body : LProg) : LProg :=
  .count (ph.call 27 30 (idArgs 27)) (
  .count (rd.call 27 31 (idArgs 27)) (
  .bind .add (.var 29) (.var 30) (
  .bind .div (.var 31) (.lit 3) (
  .bind .add (.var 26) (.var 32) (
  mt (rf.call 27 34 (idArgs 27)) 34 (
  mt (ix.call 27 37 (idArgs 27)) 37 (
  mt (po.call 27 40 (idArgs 27)) 40 (
  mt (pl.call 27 43 (idArgs 27)) 43 (
  mt (sz.call 2 46 [.var 13, .var 13]) 46 (
  .hget (.var 48) (
  .bind .add (.var 3) (.lit 2) (
  mt (sz.call 2 51 [.var 50, .var 50]) 51 (
  .hget (.var 53) (
  .bind .mul (.var 4) (.lit 2) (
  .bind .mul (.var 12) (.lit 3) (
  .bind .add (.var 54) (.var 55) (
  .bind .add (.var 57) (.var 56) (
  .bind .add (.var 58) (.lit 10) (
  .bind .mul (.var 8) (.lit 2) (
  .bind .add (.var 60) (.lit 1) (
  .bind .monus (.var 11) (.var 12) (
  .bind .add (.var 12) (.var 62) (
  .bind .monus (.var 63) (.var 14) (
  .bind .add (.var 14) (.var 64) (
  .bind .add (.var 65) (.var 65) body)))))))))))))))))))))))))

section Env

variable (C₀ n p i b aC aπ : ℕ)

theorem colArgs_eq : colArgs C₀ n p i b aC aπ =
    [(i : ℤ), ((final C₀ n p).J : ℤ), ((final C₀ n p).d₀ : ℤ),
      ((final C₀ n p).L : ℤ), ((final C₀ n p).K : ℤ), ((final C₀ n p).K₁ : ℤ), ((final C₀ n p).K₂ : ℤ),
      ((final C₀ n p).Q : ℤ), ((final C₀ n p).Bbits : ℤ), ((final C₀ n p).prime : ℤ),
      ((final C₀ n p).prec : ℤ), ((final C₀ n p).rowBits : ℤ), ((final C₀ n p).zBits : ℤ),
      ((final C₀ n p).drop (i+1) : ℤ), ((final C₀ n p).mixBits i : ℤ), (dim (final C₀ n p) i : ℤ),
      (dim (final C₀ n p) (i+1) : ℤ), (exponent C₀ n p i : ℤ), (exponent C₀ n p (i+1) : ℤ),
      (AssembledBit.W (final C₀ n p) : ℤ), (AssembledBit.D (final C₀ n p) : ℤ),
      (AssembledBit.K (final C₀ n p) : ℤ), (card (final C₀ n p) i : ℤ), (card (final C₀ n p) (i+1) : ℤ),
      ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (SubcubicFile.rowQ n p : ℤ), (b : ℤ),
      (aC : ℤ), (aπ : ℤ)] := rfl

theorem args27' (r : List ℤ) :
    argVals (colArgs C₀ n p i b aC aπ ++ r) (idArgs 27) = partArgs C₀ n p i b := by
  have e : colArgs C₀ n p i b aC aπ ++ r = partArgs C₀ n p i b ++ ([(aC : ℤ), (aπ : ℤ)] ++ r) := by
    simp [colArgs]
  rw [e]
  exact argVals_idArgs rfl

theorem args29' (r : List ℤ) :
    argVals (colArgs C₀ n p i b aC aπ ++ r) (idArgs 29) = colArgs C₀ n p i b aC aπ :=
  argVals_idArgs rfl

/-- The phase width of the level as a function of the public numbers. -/
noncomputable def wzN : ℕ := ((final C₀ n p).L + 2).size + (final C₀ n p).K * 2 + (final C₀ n p).zBits * 3 + 10

/-- The common grid exponent `Route.E mixBits zBits rowBits`. -/
noncomputable def eN : ℕ := (final C₀ n p).mixBits i +
  ((final C₀ n p).zBits + ((final C₀ n p).rowBits - (final C₀ n p).zBits) - (final C₀ n p).mixBits i)

theorem eN_eq : eN C₀ n p i = RecordColumn.Arrays.Route.E ((final C₀ n p).mixBits i) (final C₀ n p).zBits
    (final C₀ n p).rowBits := by
  unfold eN RecordColumn.Arrays.Route.E; omega

theorem wzN_eq : wzN C₀ n p = (phS (final C₀ n p) (exponent C₀ n p) i b).phase.W := by
  rw [phase_W]; unfold wzN; ring

variable (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The environment at level 67. -/
noncomputable def env67 (hZ hR hT hL hN hW : ℕ) : List ℤ :=
  let C := final C₀ n p
  let es := exponent C₀ n p
  colArgs C₀ n p i b aC aπ ++
    [((encGtL (phS C es i b).full).length : ℤ), ((encGtL (readsG C es i b)).length : ℤ),
      (((encGtL (phS C es i b).full).length + (encGtL (readsG C es i b)).length : ℕ) : ℤ),
      (((phS C es i b).full.length + (readsG C es i b).length : ℕ) : ℤ), (pos₅ C es i b : ℤ),
      ((encAP (phS C es i b).phase.refs).length : ℤ), ((hZ + (encAP (phS C es i b).phase.refs).length : ℕ) : ℤ),
      (hZ : ℤ),
      ((encL (idxP C es i b)).length : ℤ), ((hR + (encL (idxP C es i b)).length : ℕ) : ℤ), (hR : ℤ),
      ((encL (pinO C es i b)).length : ℤ), ((hT + (encL (pinO C es i b)).length : ℕ) : ℤ), (hT : ℤ),
      ((encL (pinL C es i b)).length : ℤ), ((hL + (encL (pinL C es i b)).length : ℕ) : ℤ), (hL : ℤ),
      (([((C.drop (i+1)).size : ℤ)]).length : ℤ), ((hN + ([((C.drop (i+1)).size : ℤ)]).length : ℕ) : ℤ),
      (hN : ℤ), ((C.drop (i+1)).size : ℤ), ((C.L + 2 : ℕ) : ℤ),
      (([((C.L + 2).size : ℤ)]).length : ℤ), ((hW + ([((C.L + 2).size : ℤ)]).length : ℕ) : ℤ), (hW : ℤ),
      ((C.L + 2).size : ℤ), ((C.K * 2 : ℕ) : ℤ), ((C.zBits * 3 : ℕ) : ℤ),
      (((C.L + 2).size + C.K * 2 : ℕ) : ℤ), (((C.L + 2).size + C.K * 2 + C.zBits * 3 : ℕ) : ℤ),
      (wzN C₀ n p : ℤ), ((C.Bbits * 2 : ℕ) : ℤ), ((C.Bbits * 2 + 1 : ℕ) : ℤ),
      ((C.rowBits - C.zBits : ℕ) : ℤ), ((C.zBits + (C.rowBits - C.zBits) : ℕ) : ℤ),
      ((C.zBits + (C.rowBits - C.zBits) - C.mixBits i : ℕ) : ℤ), (eN C₀ n p i : ℤ),
      ((eN C₀ n p i + eN C₀ n p i : ℕ) : ℤ)]

/-- The heap at level 67. -/
def Q67 (hZ hR hT hL hN hW : ℕ) (m : Mem) : Prop :=
  let C := final C₀ n p
  let es := exponent C₀ n p
  (((((ColHeap H aC aπ m ∧ HeapAt m hZ (encAP (phS C es i b).phase.refs)) ∧
    HeapAt m hR (encL (idxP C es i b))) ∧ HeapAt m hT (encL (pinO C es i b))) ∧
    HeapAt m hL (encL (pinL C es i b))) ∧ HeapAt m hN [((C.drop (i+1)).size : ℤ)]) ∧
    HeapAt m hW [((C.L + 2).size : ℤ)]

theorem stable_colHeap' {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) :
    StableH (ColHeap H aC aπ) :=
  stableH_and (stableH_heapAt _ _) (stableH_heapAt _ _)

theorem stable_Q67 (hZ hR hT hL hN hW : ℕ) : StableH (Q67 C₀ n p i b aC aπ H hZ hR hT hL hN hW) := by
  unfold Q67
  refine stableH_and (stableH_and (stableH_and (stableH_and (stableH_and (stableH_and ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact stableH_and (stableH_heapAt _ _) (stableH_heapAt _ _)
  all_goals exact stableH_heapAt _ _

end Env

/-! ## Small facts -/

theorem ws_id' {k d : ℕ} (h : k ≤ d) : ∀ a ∈ idArgs k, a.WS d := by
  have := @idArgs_ws k (d - k)
  rwa [Nat.add_sub_cancel' h] at this

theorem lit_id' {Z k : ℕ} : ∀ a ∈ idArgs k, a.Lit Z := by
  intro a ha
  simp only [idArgs, List.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  trivial

theorem lit_vars' {Z : ℕ} (l : List ℕ) : ∀ a ∈ l.map Atom.var, a.Lit Z := by
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  trivial

theorem pos₅_eq (C : Config) (es : ℕ → ℕ) (i b : ℕ) :
    pos₅ C es i b = b + ((phS C es i b).full.length + (readsG C es i b).length) := by
  unfold pos₅ pos₄ pos₃ pos₂ pos₁ readsG
  simp only [List.length_append]
  omega

theorem argsA {C₀ n p i b aC aπ : ℕ} {xs : List ℤ} (r : List ℤ) (h : xs = colArgs C₀ n p i b aC aπ ++ r) :
    argVals xs (idArgs 27) = partArgs C₀ n p i b := by
  subst h; exact args27' C₀ n p i b aC aπ r

theorem lit2 (Z j k : ℕ) : ∀ a ∈ [Atom.var j, Atom.var k], a.Lit Z := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> trivial

theorem colArgs_len (C₀ n p i b aC aπ : ℕ) : (colArgs C₀ n p i b aC aπ).length = 29 := rfl

theorem heap1 {m : Mem} {h : ℕ} {x : ℤ} (hH : HeapAt m h [x]) : h < m.heap.length ∧ m.heap.getD h 0 = x := by
  refine ⟨by have := hH.1; simp at this; omega, ?_⟩
  have := hH.2 0 (by simp)
  simpa using this

theorem wsv' (j d : ℕ) (h : j < d) : (Atom.var j).WS d := h

theorem wsl' (k : ℤ) (d : ℕ) : (Atom.lit k).WS d := trivial

/-- Stability of nested heap facts. -/
macro "stab'" : tactic => `(tactic| repeat (first | exact stable_colHeap' _ _ _ | exact stableH_heapAt _ _ |
  apply stableH_and))

/-- `mat_K` with the heap predicate bound before the length fact (so `apply` can infer it). -/
theorem matK {TR body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {v u : List ℤ} {WR Wb B : ℕ}
    (xs₁ : ℕ → List ℤ) (hk : xs₀.length = k) (hQ : StableH Q)
    (hR : IsTwin TR k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => WR) (fun _ => B))
    (hnext : ∀ h : ℕ, xs₀ ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)] = xs₁ h)
    (hb : ∀ h : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = xs₁ h ∧ Q m ∧ HeapAt m h v) (fun _ _ => u) (fun _ => Wb) (fun _ => B)) :
    IsTwin (matP k (shiftP TR k 1) body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u)
      (fun _ => 8 * WR + Wb + 10) (fun _ => B) :=
  mat_K hk hQ xs₁ hR hnext hb

/-- `bind_K` with a value bounded through the memory. -/
theorem bindKM {body : LProg} {k : ℕ} {xs₀ xs₁ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) {x : ℤ}
    (hx : o.app (a.ev xs₀) (b.ev xs₀) = x)
    (hxB : ∀ Z (m : Mem), Q m → MemB Z m → x.natAbs < 2 ^ Z) (hnext : xs₀ ++ [x] = xs₁)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₁ ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) := by
  refine (hbody.bind o ha hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hx, hnext], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, hq⟩ hBZ _ hM _ _
    rw [hx]
    exact ⟨hxB Z m hq hM, hBZ⟩

/-- Unfold an environment lookup on `colArgs ++ …`. -/
macro "ev_simp_al" : tactic => `(tactic| simp only [colArgs_eq, List.append_assoc, List.cons_append,
  List.nil_append, List.singleton_append, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
  argVals, List.map_cons, List.map_nil])

/-! ## The prefix -/

set_option maxHeartbeats 1000000 in
theorem prefix_twin {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aC aπ : ℕ)
    {ph rd rf ix po pl sz body : LProg} {t Bt Wb : ℕ} {u : List ℤ}
    (hph : IsTwin ph 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full) (fun _ => t) (fun _ => Bt))
    (hrd : IsTwin rd 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
      (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t) (fun _ => Bt))
    (hrf : IsTwin rf 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
      (fun _ _ => encAP (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs) (fun _ => t) (fun _ => Bt))
    (hix : IsTwin ix 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
      (fun _ _ => encL (idxP (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t) (fun _ => Bt))
    (hpo : IsTwin po 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
      (fun _ _ => encL (pinO (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t) (fun _ => Bt))
    (hpl : IsTwin pl 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
      (fun _ _ => encL (pinL (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t) (fun _ => Bt))
    (hs1 : IsTwin sz 2 (fun xs (_ : Mem) =>
        xs = [((final C₀ n p).drop (i+1) : ℤ), ((final C₀ n p).drop (i+1) : ℤ)] ∧ True)
      (fun _ _ => [(((final C₀ n p).drop (i+1)).size : ℤ)]) (fun _ => t) (fun _ => Bt))
    (hs2 : IsTwin sz 2 (fun xs (_ : Mem) =>
        xs = [(((final C₀ n p).L + 2 : ℕ) : ℤ), (((final C₀ n p).L + 2 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => [(((final C₀ n p).L + 2).size : ℤ)]) (fun _ => t) (fun _ => Bt))
    (hv : ∀ x : ℕ, x ≤ b + 2 * t + 4 * tailSmall C₀ n p i + 20 → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z)
    (hbody : ∀ hZ hR hT hL hN hW : ℕ, IsTwin body 67
      (fun ys m => ys = env67 C₀ n p i b aC aπ hZ hR hT hL hN hW ∧ Q67 C₀ n p i b aC aπ H hZ hR hT hL hN hW m)
      (fun _ _ => u) (fun _ => Wb) (fun _ => Bt)) :
    IsTwin (prefixP ph rd rf ix po pl sz body) 29
      (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m) (fun _ _ => u)
      (fun _ => 60 * t + 200 + Wb) (fun _ => Bt) := by
  have l1 : (encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full).length ≤ t :=
    outLen hph (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
  have l2 : (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b)).length ≤ t :=
    outLen hrd (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
  rw [encGtL_length] at l1 l2
  have tsL : (final C₀ n p).L + (final C₀ n p).K + (final C₀ n p).zBits + (final C₀ n p).Bbits +
      (final C₀ n p).rowBits + (final C₀ n p).mixBits i ≤ tailSmall C₀ n p i := by
    dsimp only [tailSmall]; omega
  have sL : ((final C₀ n p).L + 2).size ≤ (final C₀ n p).L + 2 := (Nat.size_le.2 Nat.lt_two_pow_self).trans le_rfl
  have hS := stable_colHeap' H aC aπ
  apply mono_K (hB := le_refl _)
  case h =>
    apply count_K hS
    · exact callP hph (idArgs_length 27) (ws_id' (by norm_num : 27 ≤ 30))
        (fun xs hx => by obtain ⟨t', rfl⟩ := hx; exact args27' C₀ n p i b aC aπ _) (fun _ _ => trivial) Bt le_rfl
        (fun _ _ => lit_id')
    · rfl
    apply count_K hS
    · exact callP hrd (idArgs_length 27) (ws_id' (by norm_num : 27 ≤ 31))
        (fun xs hx => by obtain ⟨t', rfl⟩ := hx; rw [List.append_assoc]; exact args27' C₀ n p i b aC aπ _)
        (fun _ _ => trivial) Bt le_rfl (fun _ _ => lit_id')
    · rfl
    apply bind_K .add (wsv' 29 31 (by norm_num)) (wsv' 30 31 (by norm_num))
      (x := (((encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full).length +
        (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b)).length : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by rw [encGtL_length, encGtL_length]; omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply bind_K .div (wsv' 31 32 (by norm_num)) (wsl' 3 32)
      (x := (((phS (final C₀ n p) (exponent C₀ n p) i b).full.length +
        (readsG (final C₀ n p) (exponent C₀ n p) i b).length : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; rw [encGtL_length, encGtL_length]; push_cast; omega
    apply bind_K .add (wsv' 26 33 (by norm_num)) (wsv' 32 33 (by norm_num))
      (x := (pos₅ (final C₀ n p) (exponent C₀ n p) i b : ℤ))
      (hxB := fun Z hZ => hv _ (by rw [pos₅_eq]; omega) Z hZ) (hnext := rfl)
    · ev_simp_al; rw [pos₅_eq]; push_cast; ring
    unfold mt
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact hS
    case hR =>
      exact callP hrf (idArgs_length 27) (ws_id' (by norm_num : 27 ≤ 34))
        (fun xs hx => by subst hx; simp only [List.append_assoc]; exact args27' C₀ n p i b aC aπ _)
        (fun _ _ => trivial) Bt le_rfl (fun _ _ => lit_id')
    intro hZ
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => stab'
    case hR =>
      exact callP hix (idArgs_length 27) (ws_id' (by norm_num : 27 ≤ 37))
        (fun xs hx => by subst hx; simp only [List.append_assoc]; exact args27' C₀ n p i b aC aπ _)
        (fun _ _ => trivial) Bt le_rfl (fun _ _ => lit_id')
    intro hR
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => stab'
    case hR =>
      exact callP hpo (idArgs_length 27) (ws_id' (by norm_num : 27 ≤ 40))
        (fun xs hx => by subst hx; simp only [List.append_assoc]; exact args27' C₀ n p i b aC aπ _)
        (fun _ _ => trivial) Bt le_rfl (fun _ _ => lit_id')
    intro hT
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => stab'
    case hR =>
      exact callP hpl (idArgs_length 27) (ws_id' (by norm_num : 27 ≤ 43))
        (fun xs hx => by subst hx; simp only [List.append_assoc]; exact args27' C₀ n p i b aC aπ _)
        (fun _ _ => trivial) Bt le_rfl (fun _ _ => lit_id')
    intro hL
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => stab'
    case hR =>
      exact callP hs1 rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_al) (fun _ _ => trivial) Bt le_rfl
        (fun Z _ => lit2 Z 13 13)
    intro hN
    apply hget_K (wsv' 48 49 (by norm_num)) (A := hN) (x := (((final C₀ n p).drop (i+1)).size : ℤ))
      (hnext := rfl)
    · ev_simp_al; simp
    · intro m hm; exact heap1 hm.2
    apply bind_K .add (wsv' 3 50 (by norm_num)) (wsl' 2 50) (x := (((final C₀ n p).L + 2 : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => stab'
    case hR =>
      exact callP hs2 rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_al) (fun _ _ => trivial) Bt le_rfl
        (fun Z _ => lit2 Z 50 50)
    intro hW
    apply hget_K (wsv' 53 54 (by norm_num)) (A := hW) (x := (((final C₀ n p).L + 2).size : ℤ))
      (hnext := rfl)
    · ev_simp_al; simp
    · intro m hm; exact heap1 hm.2
    apply bind_K .mul (wsv' 4 55 (by norm_num)) (wsl' 2 55) (x := (((final C₀ n p).K * 2 : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply bind_K .mul (wsv' 12 56 (by norm_num)) (wsl' 3 56) (x := (((final C₀ n p).zBits * 3 : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply bind_K .add (wsv' 54 57 (by norm_num)) (wsv' 55 57 (by norm_num))
      (x := ((((final C₀ n p).L + 2).size + (final C₀ n p).K * 2 : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply bind_K .add (wsv' 57 58 (by norm_num)) (wsv' 56 58 (by norm_num))
      (x := ((((final C₀ n p).L + 2).size + (final C₀ n p).K * 2 + (final C₀ n p).zBits * 3 : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply bind_K .add (wsv' 58 59 (by norm_num)) (wsl' 10 59) (x := (wzN C₀ n p : ℤ))
      (hxB := fun Z hZ => hv _ (by unfold wzN; omega) Z hZ) (hnext := rfl)
    · ev_simp_al; unfold wzN; push_cast; ring
    apply bind_K .mul (wsv' 8 60 (by norm_num)) (wsl' 2 60) (x := (((final C₀ n p).Bbits * 2 : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply bind_K .add (wsv' 60 61 (by norm_num)) (wsl' 1 61) (x := (((final C₀ n p).Bbits * 2 + 1 : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply bind_K .monus (wsv' 11 62 (by norm_num)) (wsv' 12 62 (by norm_num))
      (x := (((final C₀ n p).rowBits - (final C₀ n p).zBits : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; omega
    apply bind_K .add (wsv' 12 63 (by norm_num)) (wsv' 62 63 (by norm_num))
      (x := (((final C₀ n p).zBits + ((final C₀ n p).rowBits - (final C₀ n p).zBits) : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    apply bind_K .monus (wsv' 63 64 (by norm_num)) (wsv' 14 64 (by norm_num))
      (x := (((final C₀ n p).zBits + ((final C₀ n p).rowBits - (final C₀ n p).zBits) -
        (final C₀ n p).mixBits i : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_al; omega
    apply bind_K .add (wsv' 14 65 (by norm_num)) (wsv' 64 65 (by norm_num)) (x := (eN C₀ n p i : ℤ))
      (hxB := fun Z hZ => hv _ (by unfold eN; omega) Z hZ) (hnext := rfl)
    · ev_simp_al; unfold eN; push_cast; ring
    apply bind_K .add (wsv' 65 66 (by norm_num)) (wsv' 65 66 (by norm_num))
      (x := ((eN C₀ n p i + eN C₀ n p i : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by unfold eN; omega) Z hZ) (hnext := rfl)
    · ev_simp_al; push_cast; ring
    refine (hbody hZ hR hT hL hN hW).mono (fun ys m _ h => ⟨?_, h.2⟩) (fun _ _ _ _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
    rw [h.1]
    simp only [env67, List.append_assoc, List.cons_append, List.nil_append]
  case hW => omega


end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
