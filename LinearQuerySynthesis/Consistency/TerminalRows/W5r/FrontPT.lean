import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontLib
set_option autoImplicit false

/-!
`PT T k X P out W B`: the twin `T` over `k` parameters, started on the parameters `X` exactly and a
memory satisfying `P` (kept when the heap grows, `HMP`), writes `out`, works at most `W` and fits at
`B`. Every front twin is uniform in its program and pinned per instance, so these combinators follow
the program: `PT.seq`, `PT.chain`, `PT.loop`, `PT.let`, `PT.call`, `PT.outs`, `PT.ite`, `PT.mono`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC

/-- A memory predicate kept when the heap grows, whatever the output. -/
def HMP (P : Mem → Prop) : Prop := ∀ (m : Mem) (b t : List ℤ), P m → P ⟨b, m.heap ++ t⟩

/-- **A twin on pinned parameters.** -/
def PT (T : LProg) (k : ℕ) (X : List ℤ) (P : Mem → Prop) (out : List ℤ) (W B : ℕ) : Prop :=
  IsTwin T k (fun xs m => xs = X ∧ P m) (fun _ _ => out) (fun _ => W) (fun _ => B)

theorem HMP.hm {P : Mem → Prop} (h : HMP P) (X : List ℤ) : HM (fun xs m => xs = X ∧ P m) :=
  fun _ m b t hp => ⟨hp.1, h m b t hp.2⟩


theorem hmp_true : HMP (fun _ => True) := fun _ _ _ _ => trivial

theorem hmp_and {P Q : Mem → Prop} (hP : HMP P) (hQ : HMP Q) : HMP (fun m => P m ∧ Q m) :=
  fun m b t h => ⟨hP m b t h.1, hQ m b t h.2⟩

theorem hmp_heapAt (a : ℕ) (l : List ℤ) : HMP (fun m => HeapAt m a l) :=
  fun _ b t h => heapAt_grow h b t


theorem PT.mono {T : LProg} {k : ℕ} {X : List ℤ} {P P' : Mem → Prop} {o o' : List ℤ} {W W' B B' : ℕ}
    (h : PT T k X P o W B) (hP : ∀ m, P' m → P m) (ho : o = o') (hW : W ≤ W') (hB : B ≤ B') :
    PT T k X P' o' W' B' :=
  TW5.weaken h (fun _ _ _ h' => ⟨h'.1, hP _ h'.2⟩) (fun _ _ _ _ => ho) (fun _ _ _ _ => hW)
    (fun _ _ _ _ => hB)

theorem PT.seq {T₁ T₂ : LProg} {k : ℕ} {X : List ℤ} {P : Mem → Prop} (hP : HMP P) {o₁ o₂ : List ℤ}
    {W₁ W₂ B₁ B₂ : ℕ} (h₁ : PT T₁ k X P o₁ W₁ B₁) (h₂ : PT T₂ k X P o₂ W₂ B₂) :
    PT (.seq T₁ T₂) k X P (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) :=
  TW5.seqS (hP.hm X).stable h₁ h₂

theorem PT.outs {k : ℕ} {X : List ℤ} {P : Mem → Prop} (as : List Atom) (hws : ∀ a ∈ as, a.WS k) (B : ℕ)
    (hlit : ∀ a ∈ as, a.lmax ≤ B) (o : List ℤ) (ho : as.map (Atom.ev X) = o) :
    PT (outsP as) k X P o (2 * as.length) B :=
  TW5.weaken (outsT (pre := fun xs m => xs = X ∧ P m) as hws B hlit) (fun _ _ _ h => h)
    (fun _ _ _ h => by rw [h.1]; exact ho) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)

theorem PT.chain {k : ℕ} {X X' : List ℤ} {P : Mem → Prop} {ss : List Stp} {body : LProg} {o : List ℤ}
    {W B : ℕ} (h : PT body (k + ss.length) X' P o W B) (hws : cWS k ss)
    (hX' : ∀ m, P m → cEnv m ss X = X')
    (hok : ∀ Z m, P m → B ≤ Z → EnvB Z X → MemB Z m → cOK Z m ss X) :
    PT (FrontW5r.chain ss body) k X P o (cCost ss + W) B := by
  have := chainT (pre := fun xs m => xs = X ∧ P m) h hws
    (fun xs m _ hp => by rw [hp.1]; exact ⟨hX' m hp.2, hp.2⟩) (fun _ => cCost ss + W) (fun _ => B)
    (fun _ _ _ _ => le_refl _) (fun Z xs m _ hp hB hE hM => by
      rw [hp.1] at hE ⊢; exact ⟨hok Z m hp.2 hB hE hM, hB⟩)
  exact TW5.weaken this (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)

theorem PT.call {k k' : ℕ} {X : List ℤ} {P : Mem → Prop} {T : LProg} {pre : List ℤ → Mem → Prop}
    {o : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : IsTwin T k' pre o W B) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS k)
    (hpre : ∀ m, P m → pre (argVals X args) m) (o' : List ℤ) (ho : ∀ m, P m → o (argVals X args) m = o')
    (W' B' : ℕ) (hW : W (argVals X args) ≤ W') (hB : max (B (argVals X args)) (TW5.argsLmax args) ≤ B') :
    PT (T.call k' k args) k X P o' W' B' := by
  have := TW5.call h args hk hargs (fun xs m => xs = X ∧ P m) (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2)
  exact TW5.weaken this (fun _ _ _ h => h) (fun xs m _ hp => by rw [hp.1]; exact ho m hp.2)
    (fun xs m _ hp => by rw [hp.1]; exact hW) (fun xs m _ hp => by rw [hp.1]; exact hB)

theorem PT.loop {k : ℕ} {X : List ℤ} {P : Mem → Prop} (hP : HMP P) {body : LProg} (n : ℕ) (c : Atom)
    (hc : c.WS k) (hc0 : c.lmax = 0) (hX : X.length = k) (hn : (c.ev X).toNat = n) (hws : body.WS (k + 1))
    (f : ℕ → List ℤ) (wb bB : ℕ) (hb : ∀ i < n, PT body (k + 1) (X ++ [(i : ℤ)]) P (f i) wb bB) :
    PT (.loop c body) k X P ((List.range n).flatMap f) (2 + n * (wb + 2)) bB := by
  have hB' : IsTwin body (k + 1) (fun ys m => ∃ i, i < n ∧ ys = X ++ [(i : ℤ)] ∧ P m)
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => wb) (fun _ => bB) := by
    refine ⟨hws, fun ys m hl hp => ?_, fun ys m hl hp => ?_, fun Z ys m hl hp hB hE hM h1 h2 => ?_⟩
    · obtain ⟨i, hi, rfl, hm⟩ := hp
      rw [getD_snoc_k hX, Int.toNat_natCast]; exact (hb i hi).run _ m hl ⟨rfl, hm⟩
    · obtain ⟨i, hi, rfl, hm⟩ := hp
      exact (hb i hi).work _ m hl ⟨rfl, hm⟩
    · obtain ⟨i, hi, rfl, hm⟩ := hp
      exact (hb i hi).fits Z _ m hl ⟨rfl, hm⟩ hB hE hM h1 h2
  have h := loopF (pre := fun xs m => xs = X ∧ P m) (hP.hm X).stable n c hc hc0
    (fun xs m _ hp => by rw [hp.1]; exact hn) f wb bB
    (TW5.weaken hB' (fun ys m _ hp => by
        obtain ⟨xs, i, rfl, -, hi, hx, hm⟩ := hp
        exact ⟨i, hi, by rw [hx], hm⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
      (fun _ _ _ _ => le_refl _))
  exact h


/-- **Copy an output to the heap and continue** with its length, the heap length and its address. -/
theorem PT.let {k : ℕ} {X : List ℤ} {P : Mem → Prop} (hP : HMP P) {T body : LProg} {V o : List ℤ}
    {WT BT WB BB : ℕ} (hT : PT T k X P V WT BT)
    (hb : ∀ h a : ℕ, PT body (k + 3) (X ++ [(V.length : ℤ), (h : ℤ), (a : ℤ)]) (fun m => P m ∧ HeapAt m a V)
      o WB BB) :
    PT (matP k (shiftP T k 1) body) k X P o (WT + 7 * V.length + WB + 10) (max BT BB) := by
  have hb' : IsTwin body (k + 3) (fun ys m => ∃ (xs : List ℤ) (h a : ℕ),
        ys = xs ++ [(((fun _ => V) xs).length : ℤ), (h : ℤ), (a : ℤ)] ∧ xs.length = k ∧
          (xs = X ∧ P m) ∧ HeapAt m a ((fun _ => V) xs))
      (fun _ _ => o) (fun _ => WB) (fun _ => BB) := by
    refine ⟨(hb 0 0).ws, fun ys m hl hp => ?_, fun ys m hl hp => ?_, fun Z ys m hl hp hB hE hM h1 h2 => ?_⟩
    · obtain ⟨xs, h, a, rfl, -, ⟨rfl, hm⟩, hH⟩ := hp
      exact (hb h a).run _ m hl ⟨rfl, hm, hH⟩
    · obtain ⟨xs, h, a, rfl, -, ⟨rfl, hm⟩, hH⟩ := hp
      exact (hb h a).work _ m hl ⟨rfl, hm, hH⟩
    · obtain ⟨xs, h, a, rfl, -, ⟨rfl, hm⟩, hH⟩ := hp
      exact (hb h a).fits Z _ m hl ⟨rfl, hm, hH⟩ hB hE hM h1 h2
  exact letS (pre := fun xs m => xs = X ∧ P m) (v := fun _ => V) (f := fun _ => o) (g := fun _ => o)
    (hP.hm X) hT hb' (fun _ _ _ _ => rfl) (fun _ => WT + 7 * V.length + WB + 10) (fun _ => max BT BB)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ _ _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)

/-- **A pinned twin as a family** (for loops whose bodies vary). -/
theorem PT.skip {k : ℕ} {X : List ℤ} {P : Mem → Prop} : PT .skip k X P [] 0 0 :=
  TW5.skip _

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
