import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.BSubDefs
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-! # Column phase-stage twins: generic heap and list-program helpers -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC

/-! ## Heap-monotone preconditions -/

/-- A precondition kept when the heap grows, whatever the output. -/
def HM (pre : List ℤ → Mem → Prop) : Prop :=
  ∀ xs (m : Mem) (b t : List ℤ), pre xs m → pre xs ⟨b, m.heap ++ t⟩

theorem HM.stable {pre : List ℤ → Mem → Prop} (h : HM pre) : TW5.Stable pre := by
  intro xs m P env hp
  obtain ⟨t, ht⟩ := run_hprefix P env m
  have e : P.run env m = ⟨(P.run env m).buf, m.heap ++ t⟩ := by rw [← ht]
  rw [e]; exact h xs m _ t hp

theorem heapAt_grow {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (b t : List ℤ) :
    HeapAt ⟨b, m.heap ++ t⟩ a l := by
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [List.length_append]; have := h.1; omega
  · show (m.heap ++ t).getD (a + j) 0 = l.getD j 0
    rw [getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

/-! ## Copy to the heap -/

theorem letS {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : HM pre) {T body : LProg}
    {v f g : List ℤ → List ℤ} {WT BT WB BB : List ℤ → ℕ}
    (hT : IsTwin T k pre (fun xs _ => v xs) WT BT)
    (hb : IsTwin body (k + 3) (fun ys m => ∃ (xs : List ℤ) (h a : ℕ),
        ys = xs ++ [((v xs).length : ℤ), (h : ℤ), (a : ℤ)] ∧ xs.length = k ∧ pre xs m ∧ HeapAt m a (v xs))
      (fun ys _ => g ys) WB BB)
    (hg : ∀ xs (h a : ℕ), xs.length = k → g (xs ++ [((v xs).length : ℤ), (h : ℤ), (a : ℤ)]) = f xs)
    (W B : List ℤ → ℕ)
    (hW : ∀ xs m (h a : ℕ), xs.length = k → pre xs m →
      WT xs + 7 * (v xs).length + WB (xs ++ [((v xs).length : ℤ), (h : ℤ), (a : ℤ)]) + 10 ≤ W xs)
    (hB : ∀ xs m (h a : ℕ), xs.length = k → pre xs m →
      BT xs ≤ B xs ∧ BB (xs ++ [((v xs).length : ℤ), (h : ℤ), (a : ℤ)]) ≤ B xs) :
    IsTwin (matP k (shiftP T k 1) body) k pre (fun xs _ => f xs) W B := by
  have hmE : ∀ (m₁ : Mem) (v' : List ℤ), matEnv m₁ v' =
      [((v'.length : ℕ) : ℤ), ((m₁.heap.length + v'.length : ℕ) : ℤ), ((m₁.heap.length : ℕ) : ℤ)] :=
    fun _ _ => rfl
  have h := IsTwin.mat (pre := pre) hT hb (fun xs m hl hp => by
      obtain ⟨t, ht⟩ := run_hprefix T xs m
      refine ⟨xs, (T.run xs m).heap.length + (v xs).length, (T.run xs m).heap.length, by rw [hmE], hl, ?_, ?_⟩
      · show pre xs ⟨m.buf, (T.run xs m).heap ++ v xs⟩
        rw [ht, List.append_assoc]; exact hS xs m _ _ hp
      · refine ⟨le_of_eq (by simp [matMem]), fun j hj => ?_⟩
        show ((T.run xs m).heap ++ v xs).getD ((T.run xs m).heap.length + j) 0 = (v xs).getD j 0
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        congr 2; omega)
    W B (fun xs m hl hp => by rw [hmE]; exact hW xs m _ _ hl hp)
    (fun xs m hl hp => by rw [hmE]; exact hB xs m _ _ hl hp)
  refine TW5.weaken h (fun _ _ _ hp => hp) (fun xs m hl _ => ?_) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)
  show g _ = f xs
  rw [hmE]; exact hg xs _ _ hl

/-! ## Straight-line steps -/

/-- A step: one machine operation, or one heap read. -/
inductive Stp where
  | bd (o : Op) (a b : Atom)
  | hg (a : Atom)

/-- The steps, then the body. -/
def chain : List Stp → LProg → LProg
  | [], P => P
  | .bd o a b :: ss, P => .bind o a b (chain ss P)
  | .hg a :: ss, P => .hget a (chain ss P)

def Stp.val (m : Mem) (env : List ℤ) : Stp → ℤ
  | .bd o a b => o.app (a.ev env) (b.ev env)
  | .hg a => m.heap.getD (a.ev env).toNat 0

def Stp.cost : Stp → ℕ
  | .bd .. => 1
  | .hg _ => 2

def Stp.OK (Z : ℕ) (m : Mem) (env : List ℤ) : Stp → Prop
  | .bd o a b => (o.app (a.ev env) (b.ev env)).natAbs < 2 ^ Z
  | .hg a => (a.ev env).toNat < m.heap.length

def Stp.WS (d : ℕ) : Stp → Prop
  | .bd _ a b => a.WS d ∧ b.WS d
  | .hg a => a.WS d

def Stp.lmax : Stp → ℕ
  | .bd _ a b => max a.lmax b.lmax
  | .hg a => a.lmax

/-- The environment after the steps. -/
def cEnv (m : Mem) : List Stp → List ℤ → List ℤ
  | [], env => env
  | s :: ss, env => cEnv m ss (env ++ [s.val m env])

def cCost : List Stp → ℕ
  | [] => 0
  | s :: ss => s.cost + cCost ss

def cOK (Z : ℕ) (m : Mem) : List Stp → List ℤ → Prop
  | [], _ => True
  | s :: ss, env => s.OK Z m env ∧ cOK Z m ss (env ++ [s.val m env])

def cWS : ℕ → List Stp → Prop
  | _, [] => True
  | d, s :: ss => s.WS d ∧ cWS (d + 1) ss

def cLmax : List Stp → ℕ
  | [] => 0
  | s :: ss => max s.lmax (cLmax ss)

theorem chain_run (m : Mem) : ∀ (ss : List Stp) (env : List ℤ) (P : LProg),
    (chain ss P).run env m = P.run (cEnv m ss env) m
  | [], _, _ => rfl
  | .bd _ _ _ :: ss, _, P => chain_run m ss _ P
  | .hg _ :: ss, _, P => chain_run m ss _ P

theorem chain_work (m : Mem) : ∀ (ss : List Stp) (env : List ℤ) (P : LProg),
    (chain ss P).work env m = cCost ss + P.work (cEnv m ss env) m
  | [], _, _ => by simp [chain, cCost, cEnv]
  | .bd _ _ _ :: ss, _, P => by
    simp only [chain, LProg.work, chain_work m ss, cCost, cEnv, Stp.cost, Stp.val]; omega
  | .hg _ :: ss, _, P => by
    simp only [chain, LProg.work, chain_work m ss, cCost, cEnv, Stp.cost, Stp.val]; omega

theorem chain_fits (Z : ℕ) (m : Mem) : ∀ (ss : List Stp) (env : List ℤ) (P : LProg),
    cOK Z m ss env → P.Fits Z (cEnv m ss env) m → (chain ss P).Fits Z env m
  | [], _, _, _, h => h
  | .bd _ _ _ :: ss, _, P, ⟨h1, h2⟩, h => ⟨h1, chain_fits Z m ss _ P h2 h⟩
  | .hg _ :: ss, _, P, ⟨h1, h2⟩, h => ⟨h1, chain_fits Z m ss _ P h2 h⟩

theorem chain_ws : ∀ (d : ℕ) (ss : List Stp) (P : LProg), cWS d ss → P.WS (d + ss.length) →
    (chain ss P).WS d
  | d, [], P, _, h => by simpa [chain] using h
  | d, .bd o a b :: ss, P, ⟨⟨ha, hb⟩, h2⟩, h =>
    ⟨ha, hb, chain_ws (d + 1) ss P h2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)⟩
  | d, .hg a :: ss, P, ⟨ha, h2⟩, h =>
    ⟨ha, chain_ws (d + 1) ss P h2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)⟩

theorem chain_lmax : ∀ (ss : List Stp) (P : LProg), (chain ss P).lmax ≤ max (cLmax ss) P.lmax
  | [], P => by simp [chain, cLmax]
  | .bd o a b :: ss, P => by
    have := chain_lmax ss P
    simp only [chain, LProg.lmax, cLmax, Stp.lmax] at this ⊢; omega
  | .hg a :: ss, P => by
    have := chain_lmax ss P
    simp only [chain, LProg.lmax, cLmax, Stp.lmax] at this ⊢; omega

theorem cEnv_length (m : Mem) : ∀ (ss : List Stp) (env : List ℤ),
    (cEnv m ss env).length = env.length + ss.length
  | [], _ => by simp [cEnv]
  | s :: ss, env => by simp [cEnv, cEnv_length m ss]; omega

theorem cEnv_envB {Z : ℕ} {m : Mem} (hM : MemB Z m) : ∀ (ss : List Stp) (env : List ℤ),
    EnvB Z env → cOK Z m ss env → EnvB Z (cEnv m ss env)
  | [], _, h, _ => h
  | .bd _ _ _ :: ss, _, h, ⟨h1, h2⟩ => cEnv_envB hM ss _ (envB_snoc h h1) h2
  | .hg _ :: ss, _, h, ⟨_, h2⟩ => cEnv_envB hM ss _ (envB_snoc h (getD_lt_of hM.2.1 _)) h2

/-- **Straight-line steps before a twin.** -/
theorem chainT {k : ℕ} {pre preB : List ℤ → Mem → Prop} {outB : List ℤ → Mem → List ℤ}
    {WB BB : List ℤ → ℕ} {ss : List Stp} {P : LProg}
    (hb : IsTwin P (k + ss.length) preB outB WB BB) (hws : cWS k ss)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (cEnv m ss xs) m)
    (W B : List ℤ → ℕ)
    (hW : ∀ xs m, xs.length = k → pre xs m → cCost ss + WB (cEnv m ss xs) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      cOK Z m ss xs ∧ BB (cEnv m ss xs) ≤ Z) :
    IsTwin (chain ss P) k pre (fun xs m => outB (cEnv m ss xs) m) W B where
  ws := chain_ws k ss P hws hb.ws
  run xs m hl hp := by
    rw [chain_run]; exact hb.run _ m (by rw [cEnv_length]; omega) (hpre xs m hl hp)
  work xs m hl hp := by
    rw [chain_work]
    have := hb.work _ m (by rw [cEnv_length]; omega) (hpre xs m hl hp)
    have := hW xs m hl hp
    omega
  fits Z xs m hl hp hBZ hE hM h1 h2 := by
    obtain ⟨hok, hbb⟩ := hB Z xs m hl hp hBZ hE hM
    have hw := hW xs m hl hp
    obtain ⟨F, M⟩ := hb.fits Z _ m (by rw [cEnv_length]; omega) (hpre xs m hl hp) hbb
      (cEnv_envB hM ss xs hE hok) hM (by omega) (by omega)
    exact ⟨chain_fits Z m ss xs P hok F, by rw [chain_run]; exact M⟩

/-!  ## A loop of fixed count (`loopF`) -/

theorem getD_snoc_k {xs : List ℤ} {k : ℕ} (hk : xs.length = k) (x : ℤ) : (xs ++ [x]).getD k 0 = x := by
  subst hk; exact getD_snoc_eq xs x

theorem loopF {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) {body : LProg} (n : ℕ) (c : Atom)
    (hc : c.WS k) (hc0 : c.lmax = 0) (hn : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = n)
    (f : ℕ → List ℤ) (wb bB : ℕ)
    (hb : IsTwin body (k + 1) (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = k ∧
        i < n ∧ pre xs m)
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => wb) (fun _ => bB)) :
    IsTwin (.loop c body) k pre (fun _ _ => (List.range n).flatMap f) (fun _ => 2 + n * (wb + 2))
      (fun _ => bB) := by
  have h := TW5.loopS (B := fun _ => bB) c hc hc0 hS hb
    (fun xs m i hk hp hi => ⟨xs, i, rfl, hk, by rw [hn xs m hk hp] at hi; exact hi, hp⟩)
    (fun _ _ _ _ _ _ => le_refl _)
  refine TW5.weaken h (fun _ _ _ hp => hp) (fun xs m hk hp => ?_) (fun xs m hk hp => ?_)
    (fun _ _ _ _ => le_refl _)
  · simp only [hn xs m hk hp, getD_snoc_k hk, Int.toNat_natCast]
  · simp [hn xs m hk hp]

/-! ## Constant templates of atoms -/

/-- **A list of atoms written out**, with a memory-free output. -/
theorem outsT {k : ℕ} {pre : List ℤ → Mem → Prop} (as : List Atom) (hws : ∀ a ∈ as, a.WS k) (B : ℕ)
    (hlit : ∀ a ∈ as, a.lmax ≤ B) :
    IsTwin (outsP as) k pre (fun xs _ => as.map (Atom.ev xs)) (fun _ => 2 * as.length) (fun _ => B) :=
  isTwin_outs as hws (fun _ _ hB a ha => TW5.lit_lt_of_le ((hlit a ha).trans hB))

/-! ## Sums -/

theorem sum_range_le (n c : ℕ) (f : ℕ → ℕ) (h : ∀ j < n, f j ≤ c) :
    ∑ j ∈ Finset.range n, f j ≤ n * c := by
  have := Finset.sum_le_card_nsmul (Finset.range n) f c (fun j hj => h j (Finset.mem_range.1 hj))
  simpa using this


open IBC IBC.LP SLC

/-- A memory predicate kept when the heap grows, whatever the output. -/
def HMP (P : Mem → Prop) : Prop := ∀ (m : Mem) (b t : List ℤ), P m → P ⟨b, m.heap ++ t⟩

/-- **A twin on pinned parameters.** -/
def PT (T : LProg) (k : ℕ) (X : List ℤ) (P : Mem → Prop) (out : List ℤ) (W B : ℕ) : Prop :=
  IsTwin T k (fun xs m => xs = X ∧ P m) (fun _ _ => out) (fun _ => W) (fun _ => B)

theorem HMP.hm {P : Mem → Prop} (h : HMP P) (X : List ℤ) : HM (fun xs m => xs = X ∧ P m) :=
  fun _ m b t hp => ⟨hp.1, h m b t hp.2⟩

theorem HMP.run {P : Mem → Prop} (h : HMP P) {m : Mem} (hm : P m) (T : LProg) (env : List ℤ) :
    P (T.run env m) := by
  have := (h.hm []).stable [] m T env ⟨rfl, hm⟩
  exact this.2

theorem hmp_true : HMP (fun _ => True) := fun _ _ _ _ => trivial

theorem hmp_and {P Q : Mem → Prop} (hP : HMP P) (hQ : HMP Q) : HMP (fun m => P m ∧ Q m) :=
  fun m b t h => ⟨hP m b t h.1, hQ m b t h.2⟩

theorem hmp_heapAt (a : ℕ) (l : List ℤ) : HMP (fun m => HeapAt m a l) :=
  fun _ b t h => heapAt_grow h b t

/-- `PT` from a twin whose precondition holds on `X` and `P`. -/
theorem PT.of {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) (X : List ℤ) (P : Mem → Prop)
    (hp : ∀ m, P m → pre X m) (o : List ℤ) (ho : ∀ m, P m → out X m = o) (W' B' : ℕ) (hW : W X ≤ W')
    (hB : B X ≤ B') : PT T k X P o W' B' :=
  TW5.weaken h (fun xs m _ h' => by rw [h'.1]; exact hp m h'.2)
    (fun xs m _ h' => by rw [h'.1]; exact ho m h'.2) (fun xs m _ h' => by rw [h'.1]; exact hW)
    (fun xs m _ h' => by rw [h'.1]; exact hB)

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
    PT (W5at.chain ss body) k X P o (cCost ss + W) B := by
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

theorem PT.ite {k : ℕ} {X : List ℤ} {P : Mem → Prop} {p q : LProg} (c : Atom) (hc : c.WS k) {o : List ℤ}
    {W B : ℕ} {op oq : List ℤ} {Wp Wq Bp Bq : ℕ} (hp : PT p k X P op Wp Bp) (hq : PT q k X P oq Wq Bq)
    (h1 : c.ev X ≠ 0 → o = op ∧ 1 + Wp ≤ W ∧ Bp ≤ B) (h2 : c.ev X = 0 → o = oq ∧ 1 + Wq ≤ W ∧ Bq ≤ B) :
    PT (.ite c p q) k X P o W B :=
  TW5.ite c hc hp hq (fun xs m _ h' hc' => by
      obtain ⟨rfl, hm⟩ := h'; obtain ⟨a, b, c⟩ := h1 hc'; exact ⟨⟨rfl, hm⟩, a, b, c⟩)
    (fun xs m _ h' hc' => by
      obtain ⟨rfl, hm⟩ := h'; obtain ⟨a, b, c⟩ := h2 hc'; exact ⟨⟨rfl, hm⟩, a, b, c⟩)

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


open SLC

theorem wwf_cons {n : ℕ} {ins : WIns} {is : List WIns} (h : WWF n (ins :: is)) :
    ins.Reads n ∧ WWF (n + 1) is := by
  refine ⟨h 0 (by simp), fun j hj => ?_⟩
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem addSum_lt' : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), ∀ i ∈ addSum k as bs c, i < k + (addW k as bs c).length
  | k, a :: as, b :: bs, c, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    simp only [addW, List.length_append, fullAdd, List.length_cons, List.length_nil]
    rcases hi with hi | hi
    · omega
    · have := addSum_lt' (k + 5) as bs (k + 4) i hi; omega
  | _, [], _, _, i, hi => by simp [addSum] at hi
  | _, _ :: _, [], _, i, hi => by simp [addSum] at hi

theorem below_append {k : ℕ} {a b : List ℕ} (ha : Below k a) (hb : Below k b) : Below k (a ++ b) := by
  intro i hi; rcases List.mem_append.1 hi with h | h; exacts [ha i h, hb i h]

theorem below_replicate {k z j : ℕ} (hz : z < k) : Below k (List.replicate j z) := by
  intro i hi; rw [List.eq_of_mem_replicate hi]; exact hz

theorem mulStep_wf {W z0 k : ℕ} {as acc : List ℕ} {j b : ℕ} (has : as.length = W) (hacc : acc.length = W)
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
      (below_append (below_replicate (by omega)) (below_range' k (W - j))) (by omega)
  · intro i hi
    simp only [mulStep] at hi ⊢
    have := addSum_lt' (k + (W - j)) acc (List.replicate j z0 ++ List.range' k (W - j)) z0 i hi
    rw [List.length_append, hand]; omega
  · simp only [mulStep]; rw [addSum_length _ _ _ _ hl.symm, hacc]

theorem mulAux_wf {W z0 : ℕ} {as : List ℕ} (has : as.length = W) : ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ),
    acc.length = W → j + bs.length ≤ W → Below k as → Below k bs → Below k acc → z0 < k →
    WF k (mulAux W z0 as k acc j bs).1 ∧
      Below (k + (mulAux W z0 as k acc j bs).1.length) (mulAux W z0 as k acc j bs).2 ∧
      (mulAux W z0 as k acc j bs).2.length = W
  | [], k, acc, j, hacc, _, _, _, hacck, _ => by
    simp only [mulAux, List.length_nil, Nat.add_zero]
    exact ⟨fun j hj => absurd hj (by simp), hacck, hacc⟩
  | b :: bs, k, acc, j, hacc, hj, hak, hbk, hacck, hz => by
    obtain ⟨w1, b1, l1⟩ := mulStep_wf (j := j) (b := b) has hacc (by simp at hj; omega) hak hacck
      (hbk b (by simp)) hz
    obtain ⟨w2, b2, l2⟩ := mulAux_wf has bs (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) l1
      (by simp at hj; omega) (hak.mono (Nat.le_add_right _ _))
      (fun i hi => lt_of_lt_of_le (hbk i (by simp [hi])) (Nat.le_add_right _ _)) b1
      (lt_of_lt_of_le hz (Nat.le_add_right _ _))
    simp only [mulAux]
    refine ⟨WF_append w1 w2, ?_, l2⟩
    rw [List.length_append, ← Nat.add_assoc]; exact b2

theorem compIns_wf {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} (hW : 1 ≤ W) (hz0 : z0 < k) (hz1 : z1 < k)
    (hR : ∀ i < n, Below k (R i)) (hRl : ∀ i, (R i).length = W) {ins : WIns} (hins : ins.Reads n) :
    WF k (compIns W z0 z1 k R ins).1 ∧
      Below (k + (compIns W z0 z1 k R ins).1.length) (compIns W z0 z1 k R ins).2 := by
  cases ins with
  | cst c =>
    refine ⟨natG_WF k W _, ?_⟩
    simp only [compIns, natG_length]; exact below_range' k W
  | add i j =>
    obtain ⟨hi, hj⟩ := hins
    exact ⟨addW_WF _ _ _ _ (hR i hi) (hR j hj) hz0, fun t ht => addSum_lt' _ _ _ _ t ht⟩
  | sub i j =>
    obtain ⟨hi, hj⟩ := hins
    exact ⟨subG_WF (hR i hi) (hR j hj) hz1, subOut_below (by rw [hRl, hRl])⟩
  | mul i j =>
    obtain ⟨hi, hj⟩ := hins
    obtain ⟨w, b, -⟩ := mulAux_wf (z0 := z0) (hRl i) (R j) k (List.replicate W z0) 0 (by simp)
      (by rw [hRl]; omega) (hR i hi) (hR j hj) (below_replicate hz0) hz0
    exact ⟨w, b⟩
  | sar i c =>
    have hi : i < n := hins
    refine ⟨fun j hj => absurd hj (by simp [compIns]), ?_⟩
    simp only [compIns, List.length_nil, Nat.add_zero]
    exact sarW_below (by intro h; have := hRl i; rw [h] at this; simp at this; omega) (hR i hi) c

theorem compIns_len {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hRl : ∀ i, (R i).length = W) (ins : WIns) :
    (compIns W z0 z1 k R ins).2.length = W :=
  (Refined.LX.lcompIns_len (z0 := z0) (z1 := z1) (k := k) hRl (.w ins)).2

/-- **The word compiler reads only earlier wires**, and its register words lie among the wires. -/
theorem comp_WF {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    WWF n prog → z0 < k → z1 < k → (∀ i < n, Below k (R i)) → (∀ i, (R i).length = W) →
    WF k (SLC.comp W z0 z1 k R n prog).1 ∧
      ∀ j < n + prog.length, Below (k + (SLC.comp W z0 z1 k R n prog).1.length) ((SLC.comp W z0 z1 k R n prog).2 j)
  | [], k, R, n, _, _, _, hR, _ => ⟨fun j hj => absurd hj (by simp [SLC.comp]),
      fun j hj => by simpa [SLC.comp] using hR j (by simpa using hj)⟩
  | ins :: is, k, R, n, hw, hz0, hz1, hR, hRl => by
    obtain ⟨hr, hw'⟩ := wwf_cons hw
    obtain ⟨w1, b1⟩ := compIns_wf hW hz0 hz1 hR hRl hr
    set c := compIns W z0 z1 k R ins
    have hR' : ∀ i < n + 1, Below (k + c.1.length) (Function.update R n c.2 i) := by
      intro i hi
      by_cases h : i = n
      · subst h; simpa using b1
      · rw [Function.update_of_ne h]; exact (hR i (by omega)).mono (by omega)
    have hRl' : ∀ i, (Function.update R n c.2 i).length = W := by
      intro i
      by_cases h : i = n
      · subst h; simpa using compIns_len hRl ins
      · rw [Function.update_of_ne h]; exact hRl i
    obtain ⟨w2, b2⟩ := comp_WF hW is (k + c.1.length) _ (n + 1) hw' (lt_of_lt_of_le hz0 (Nat.le_add_right _ _))
      (lt_of_lt_of_le hz1 (Nat.le_add_right _ _)) hR' hRl'
    simp only [SLC.comp]
    refine ⟨WF_append w1 w2, fun j hj => ?_⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact b2 j (by simp at hj; omega)

/-- The gates of the canonical circuit after its two constants, and its register words. -/
theorem wcirc_drop_WF {W n : ℕ} (hW : 1 ≤ W) {prog : List WIns} (hwf : WWF n prog) :
    (∀ g ∈ (wcirc W n prog).drop 2, g.Reads (n * W + 2 + ((wcirc W n prog).drop 2).length)) ∧
      ∀ j < n + prog.length, ∀ t ∈ wout W n prog j, t < n * W + 2 + ((wcirc W n prog).drop 2).length := by
  have hin : ∀ i < n, Below (n * W + 2) (inWords W i) := by
    intro i hi t ht
    rw [inWords, List.mem_range'_1] at ht
    have : (i + 1) * W ≤ n * W := Nat.mul_le_mul_right _ hi
    nlinarith
  obtain ⟨w, b⟩ := comp_WF (z0 := n * W) (z1 := n * W + 1) hW prog (n * W + 2) (inWords W) n hwf (by omega)
    (by omega) hin (fun i => by simp [inWords])
  have hd : (wcirc W n prog).drop 2 = (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n prog).1 := by
    simp [wcirc]
  rw [hd]
  refine ⟨fun g hg => ?_, fun j hj t ht => b j hj t ht⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have := w i hi
  cases h : (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n prog).1[i] with
  | const _ => trivial
  | not a => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega
  | and a b => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega
  | xor a b => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega

theorem comp_out_len {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ j, ((SLC.comp W z0 z1 k R n prog).2 j).length = W
  | [], _, R, _, hR, j => by simpa [SLC.comp] using hR j
  | ins :: is, k, R, n, hR, j => by
    have h2 := (SLC.compIns_len (z0 := z0) (z1 := z1) (k := k) hR ins).2
    have hR' : ∀ i, (Function.update R n (compIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases hi : i = n
      · subst hi; rw [Function.update_self, h2]
      · rw [Function.update_of_ne hi, hR i]
    simp only [SLC.comp]
    exact comp_out_len is _ _ (n + 1) hR' j

/-- **Every register word of a compiled word program has `W` wires.** -/
theorem wout_length (W n : ℕ) (prog : List WIns) (m : ℕ) : (wout W n prog m).length = W :=
  comp_out_len prog _ _ n (fun i => by simp [inWords]) m

/-- **At width `0` the canonical circuit is its two constants.** -/
theorem wcirc_zero (n : ℕ) (prog : List WIns) : wcirc 0 n prog = [.const 0, .const 1] := by
  have h := SLC.comp_len (W := 0) (z0 := n * 0) (z1 := n * 0 + 1) prog (n * 0 + 2) (inWords 0) n
    (fun i => by simp [inWords])
  have h' : (SLC.comp 0 (n * 0) (n * 0 + 1) (n * 0 + 2) (inWords 0) n prog).1 = [] :=
    List.length_eq_zero_iff.mp (by simpa using h)
  simp only [wcirc, h']

theorem letsProg_wwf (n : ℕ) (es : List WExp) (hok : LetsOK es n) : WWF n (letsProg n es) :=
  (letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun _ hu => ⟨hu, rfl⟩)).1

/-- **The gates of a canonical circuit read only its own wires.** -/
theorem wcirc_reads (W n : ℕ) (prog : List WIns) (hwf : WWF n prog) :
    ∀ g ∈ wcirc W n prog, g.Reads (n * W + (wcirc W n prog).length) := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · rw [wcirc_zero]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> trivial
  · obtain ⟨h1, -⟩ := wcirc_drop_WF hW hwf
    have hlen : (wcirc W n prog).length = ((wcirc W n prog).drop 2).length + 2 := by simp [wcirc]
    intro g hg
    have hg' : g = .const 0 ∨ g = .const 1 ∨ g ∈ (wcirc W n prog).drop 2 := by
      simpa [wcirc] using hg
    rcases hg' with rfl | rfl | hg'
    · trivial
    · trivial
    · have := h1 g hg'
      rw [hlen]
      have e : n * W + (((wcirc W n prog).drop 2).length + 2) = n * W + 2 + ((wcirc W n prog).drop 2).length :=
        by ring
      rw [e]; exact this

theorem phase_reads (M prec b : ℕ) :
    ∀ g ∈ WiredTerminalPhase.code M prec b,
      g.Reads (2 * WiredTerminalPhase.width M prec b + (WiredTerminalPhase.code M prec b).length) :=
  wcirc_reads _ 2 _ (letsProg_wwf _ _ (AngC.Ang_ok _ prec b (by decide) (by decide)))

theorem flat_eq (V n : ℕ) (P : ℕ → List ℕ) (hP : ∀ i < n, (P i).length = V) :
    RecordTerminalBatch.flat V n P = (List.range n).flatMap P := by
  obtain ⟨hl, hg⟩ := flat_getD_aux V P n hP
  apply List.ext_getElem
  · simp [RecordTerminalBatch.flat, hl]
  · intro j h1 h2
    simp only [RecordTerminalBatch.flat, List.getElem_ofFn]
    have hV : 0 < V := by
      rcases Nat.eq_zero_or_pos V with h | h
      · simp [RecordTerminalBatch.flat, h] at h1
      · exact h
    have hj : j / V < n := by
      simp only [RecordTerminalBatch.flat, List.length_ofFn] at h1
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h1)
    have e := hg (j / V) hj (j % V) (Nat.mod_lt _ hV)
    rw [show j / V * V + j % V = j by rw [Nat.mul_comm]; exact Nat.div_add_mod j V] at e
    rw [← e, List.getD_eq_getElem _ _ h2]
where
  flat_getD_aux (W : ℕ) (R : ℕ → List ℕ) : ∀ n : ℕ, (∀ i < n, (R i).length = W) →
      ((List.range n).flatMap R).length = n * W ∧
        ∀ i < n, ∀ b < W, ((List.range n).flatMap R).getD (i * W + b) 0 = (R i).getD b 0
    | 0, _ => by simp
    | n + 1, hR => by
      obtain ⟨hl, hg⟩ := flat_getD_aux W R n (fun i hi => hR i (by omega))
      have hn := hR n (by omega)
      rw [List.range_succ, List.flatMap_append]
      refine ⟨by simp [hl, hn, Nat.succ_mul], fun i hi b hb => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have hlt : i * W + b < ((List.range n).flatMap R).length := by
          rw [hl]; calc i * W + b < i * W + W := by omega
            _ = (i + 1) * W := by ring
            _ ≤ n * W := Nat.mul_le_mul_right _ hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
          hg i hi b hb]
      · subst hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
        simp [List.getD_eq_getElem?_getD]

/-- **A resized word, cell by cell.** -/
theorem resize_eq (p : List ℕ) (V : ℕ) :
    WiredScreen.resize p V = (List.range V).map fun t => p.getD (min t (p.length - 1)) 0 := by
  apply List.ext_getElem
  · simp [WiredScreen.resize_length]
  · intro t h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ 0 h1]
    rw [WiredScreen.resize_length] at h1
    unfold WiredScreen.resize
    split
    · rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left h1, ← List.getD_eq_getElem?_getD]
      congr 1; omega
    · rename_i hV
      rw [List.getD_eq_getElem?_getD]
      by_cases ht : t < p.length
      · rw [List.getElem?_append_left ht, ← List.getD_eq_getElem?_getD]; congr 1; omega
      · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
        rw [ite_eq_left (by omega)]
        simp only [Option.getD_some, topW]
        congr 1; omega

theorem encGtL_length (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [encGtL, encGt] at ih ⊢ <;> omega

theorem map_range_getD_nat (l : List ℕ) : (List.range l.length).map (fun t => l.getD t 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by simpa using h1)]

theorem jobs_eq (A : RecordTerminalJobs.Op) (base : ℕ) (p : ℕ → ℕ → List ℕ) :
    ∀ n : ℕ, A.jobs base p n = (List.range n).flatMap fun k => A.one (base + k * A.size) (p k)
  | 0 => rfl
  | n + 1 => by rw [RecordTerminalJobs.Op.jobs, jobs_eq A base p n, List.range_succ, List.flatMap_append]; simp

theorem lt_of_size {v B Z : ℕ} (hv : v ≤ B) (hZ : B.size ≤ Z) : v < 2 ^ Z :=
  lt_of_le_of_lt hv (lt_of_lt_of_le (Nat.lt_size_self B) (Nat.pow_le_pow_right (by norm_num) hZ))

theorem natAbs_lt_of_size {v : ℤ} {B Z : ℕ} (h0 : 0 ≤ v) (hv : v ≤ (B : ℤ)) (hZ : B.size ≤ Z) :
    v.natAbs < 2 ^ Z := by
  have := lt_of_size (v := v.natAbs) (B := B) (by omega) hZ
  exact this

theorem size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

/-- The output of a twin is at most its work. -/
theorem IsTwin.out_len_le {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) (xs : List ℤ) (m : Mem) (hl : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  have e := h.run xs m hl hp
  have l := run_len_work T xs m
  have w := h.work xs m hl hp
  rw [e, List.length_append] at l
  omega

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem sq_le_of_le {x S : ℕ} (h : x ≤ S) : x ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left h 2

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
