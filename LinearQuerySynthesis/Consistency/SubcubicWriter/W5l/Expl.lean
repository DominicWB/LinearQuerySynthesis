import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.PowersPure

set_option autoImplicit false

/-!
For preconditions `xs = L ∧ Q m` (an explicit list `L` and a memory condition `Q`), with constant
output, work and width: `bindE`, `loopE`, `iteE`, `callE`, `seqE`, `matE`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- The explicit precondition. -/
abbrev PE (L : List ℤ) (Q : Mem → Prop) : List ℤ → Mem → Prop := fun xs m => xs = L ∧ Q m

/-- A memory condition kept by every run. -/
def MS (Q : Mem → Prop) : Prop := ∀ m (P : LProg) (env : List ℤ), Q m → Q (P.run env m)

theorem PE_stable {L : List ℤ} {Q : Mem → Prop} (hQ : MS Q) : TW5.Stable (PE L Q) :=
  fun _ m P env h => ⟨h.1, hQ m P env h.2⟩

theorem MS_heapAt {a : ℕ} {l : List ℤ} : MS (fun m => HeapAt m a l) := fun _ P env h => TW5.heapAt_run h P env

theorem MS_and {Q R : Mem → Prop} (hQ : MS Q) (hR : MS R) : MS (fun m => Q m ∧ R m) :=
  fun m P env h => ⟨hQ m P env h.1, hR m P env h.2⟩

theorem MS_const (p : Prop) : MS (fun _ => p) := fun _ _ _ h => h

theorem bindE {o : Op} {a b : Atom} {body : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} {v : ℕ}
    {out : List ℤ} {WB BB : ℕ} (hk : L.length = k) (ha : a.WS k) (hb : b.WS k)
    (hv : o.app (a.ev L) (b.ev L) = v)
    (hT : IsTwin body (k + 1) (PE (L ++ [(v : ℤ)]) Q) (fun _ _ => out) (fun _ => WB) (fun _ => BB))
    (hlt : v < 2 ^ BB ∨ v ≤ WB) :
    IsTwin (.bind o a b body) k (PE L Q) (fun _ _ => out) (fun _ => 1 + WB) (fun _ => BB) := by
  refine TW5.bind o a b ha hb hT ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
  · rintro xs m - ⟨rfl, hQ⟩; exact ⟨by rw [hv], hQ⟩
  · rintro Z xs m - ⟨rfl, -⟩ hB - - h1 -
    rw [hv, Int.natAbs_natCast]
    rcases hlt with h | h
    · exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hB)
    · omega

theorem loopE {T : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} (hQ : MS Q) (c : Atom) (hc : c.WS k)
    (hk : L.length = k) (K : ℕ) (hK : (c.ev L).toNat = K) {f : ℕ → List ℤ} {Wu Bu : ℕ} (hws : T.WS (k + 1))
    (hT : ∀ i < K, IsTwin T (k + 1) (PE (L ++ [(i : ℤ)]) Q) (fun _ _ => f i) (fun _ => Wu) (fun _ => Bu)) :
    IsTwin (.loop c T) k (PE L Q) (fun _ _ => (List.range K).flatMap f) (fun _ => 2 + K * (Wu + 2))
      (fun _ => Bu) := by
  have hT0 : ∀ i, IsTwin T (k + 1) (fun ys m => i < K ∧ PE (L ++ [(i : ℤ)]) Q ys m)
      (fun ys _ => f (TW5.px ys k)) (fun _ => Wu) (fun _ => Bu) := by
    intro i
    by_cases hi : i < K
    · refine (hT i hi).mono (fun _ _ _ h => h.2) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
      rintro ys m - ⟨-, rfl, -⟩
      rw [px_snoc hk]
    · exact { ws := hws, run := fun _ _ _ h => absurd h.1 hi,
              work := fun _ _ _ h => absurd h.1 hi, fits := fun _ _ _ _ h => absurd h.1 hi }
  have hB := twin_exists hT0 0
  have h := IsTwin.loop (pre := PE L Q) hB c hc (fun _ => K) (fun _ => Wu) (by rintro xs m - ⟨rfl, -⟩; exact hK)
    (by rintro xs m i - ⟨rfl, hq⟩ hi; exact ⟨i, hi, rfl, hq⟩)
    (by rintro xs m i - ⟨rfl, hq⟩ -; exact ⟨rfl, hQ m T _ hq⟩) (fun _ _ _ _ _ _ => le_rfl) (fun _ => Bu)
    (fun _ _ _ _ _ _ => le_rfl)
  refine h.mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
  rintro xs m hl ⟨rfl, -⟩
  refine List.flatMap_congr fun i _ => ?_
  rw [px_snoc hk]

theorem iteE {p q : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} (c : Atom) (hc : c.WS k)
    {o1 o2 : List ℤ} {W1 W2 B1 B2 : ℕ}
    (hp : IsTwin p k (fun xs m => PE L Q xs m ∧ c.ev L ≠ 0) (fun _ _ => o1) (fun _ => W1) (fun _ => B1))
    (hq : IsTwin q k (fun xs m => PE L Q xs m ∧ c.ev L = 0) (fun _ _ => o2) (fun _ => W2) (fun _ => B2)) :
    IsTwin (.ite c p q) k (PE L Q) (fun _ _ => if c.ev L ≠ 0 then o1 else o2) (fun _ => 1 + max W1 W2)
      (fun _ => max B1 B2) := by
  refine TW5.ite c hc hp hq ?_ ?_
  · rintro xs m - ⟨rfl, hQ⟩ h
    exact ⟨⟨⟨rfl, hQ⟩, h⟩, by simp [h], by omega, le_max_left _ _⟩
  · rintro xs m - ⟨rfl, hQ⟩ h
    exact ⟨⟨⟨rfl, hQ⟩, h⟩, by simp [h], by omega, le_max_right _ _⟩

theorem callE {T : LProg} {k k' : ℕ} {L L' : List ℤ} {Q' : Mem → Prop} {pre : List ℤ → Mem → Prop}
    {out : List ℤ} {WT BT : ℕ} (h : IsTwin T k' (PE L' Q') (fun _ _ => out) (fun _ => WT) (fun _ => BT))
    (args : List Atom) (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS k) (hL : argVals L args = L')
    (hQ : ∀ m, pre L m → Q' m) (hpre : ∀ xs m, pre xs m → xs = L) (hlit : TW5.argsLmax args = 0) :
    IsTwin (T.call k' k args) k pre (fun _ _ => out) (fun _ => WT) (fun _ => BT) := by
  have := TW5.call h args hk hargs pre (fun xs m _ hp => by
    have e := hpre xs m hp; subst e; exact ⟨hL, hQ m hp⟩)
  exact this.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => by simp [hlit])

/-- Copy a constant output to the heap and continue. -/
theorem matE {T body : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} (hQ : MS Q) (hk : L.length = k)
    {v out : List ℤ} {WT BT WB BB : ℕ} (hT : IsTwin T k (PE L Q) (fun _ _ => v) (fun _ => WT) (fun _ => BT))
    (hb : ∀ a, IsTwin body (k + 3) (PE (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v)) (fun _ _ => out) (fun _ => WB) (fun _ => BB)) :
    IsTwin (matP k (shiftP T k 1) body) k (PE L Q) (fun _ _ => out) (fun _ => 8 * WT + WB + 10)
      (fun _ => max BT BB) := by
  have hb' : IsTwin body (k + 3) (matPre k (PE L Q) (fun _ => v)) (fun ys _ => (fun _ => out) (ys.take k))
      (fun ys => (fun _ => WB) (ys.take k)) (fun ys => (fun _ => BB) (ys.take k)) := by
    have hx := twin_exists hb 0
    refine hx.mono ?_ (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    rintro ys m - ⟨xs, a, -, rfl, ⟨rfl, hq⟩, hh⟩
    exact ⟨a, rfl, hq, hh⟩
  exact (matS (PE_stable hQ) hT hb').mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
    (fun _ => le_rfl)

theorem seqE {P R : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} (hQ : MS Q) {o1 o2 : List ℤ}
    {W1 W2 B1 B2 : ℕ} (hP : IsTwin P k (PE L Q) (fun _ _ => o1) (fun _ => W1) (fun _ => B1))
    (hR : IsTwin R k (PE L Q) (fun _ _ => o2) (fun _ => W2) (fun _ => B2)) :
    IsTwin (.seq P R) k (PE L Q) (fun _ _ => o1 ++ o2) (fun _ => W1 + W2) (fun _ => max B1 B2) :=
  TW5.seqS (PE_stable hQ) hP hR

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
