import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfGate
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E1
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E8
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen
import LinearQuerySynthesis.Refined.ParamX
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Val
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Gadgets
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
# Composition of terminal-preparation programs

The shared heap-stability lemmas support sequencing and running the fourteen preparation components.
`npTwin_append` composes their work and width bounds.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

-- StableH stableH_run stableH_and stableH_const stableH_heapAt heapAt_append_self getD_app_len IsTwin.exI seqK encC_len
export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (StableH)

export _root_.LinearQuerySynthesis.IBC.LP.TW12K (stableH_run)

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (stableH_and)

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (stableH_const)

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (stableH_heapAt)

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (heapAt_append_self)

theorem getD_app_len (xs ys : List ℤ) (j : ℕ) : (xs ++ ys).getD (xs.length + j) 0 = ys.getD j 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5q.getD_append_len, *]

/-- A family of twins with the same program, work and widths is a twin under the union of the
preconditions. -/
theorem IsTwin.exI {T : LProg} {k : ℕ} {α : Type} [Inhabited α] {pre : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ a, IsTwin T k (pre a) out W B) :
    IsTwin T k (fun xs m => ∃ a, pre a xs m) out W B := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5aeK.exI, *]

export _root_.LinearQuerySynthesis.IBC.LP.TW12K (seqK)

theorem encC_len : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encC :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encC

-- heapAt_get memB_heap_lt mat_K bind_K hget_K mono_K
theorem heapAt_get {m : Mem} {h : ℕ} {v : List ℤ} (hH : HeapAt m h v) {j : ℕ} (hj : j < v.length) :
    h + j < m.heap.length ∧ m.heap.getD (h + j) 0 = v.getD j 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.HeapAt.read, *]


export _root_.LinearQuerySynthesis.IBC.LP.TW12K (mat_K)

export _root_.LinearQuerySynthesis.IBC.LP.TW12K (bind_K)

export _root_.LinearQuerySynthesis.IBC.LP.TW12K (hget_K)

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (mono_K)

-- leaf_callM np_and IsTwin.of_imp mat_A bind_A hget_A call_A Atom.wsb Atom.litb atoms_ws atoms_lit pairLoop_twin
/-- **A twin called** on arguments evaluating to its parameters (memory precondition). -/
theorem leaf_callM {T : LProg} {k d : ℕ} {xs₀ ys₀ : List ℤ} {A : Mem → Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs m => xs = ys₀ ∧ A m) (fun _ _ => v) (fun _ => W) (fun _ => B))
    {args : List Atom} (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) (hv : argVals xs₀ args = ys₀)
    {R : Mem → Prop} (hA : ∀ m, R m → A m) (B' : ℕ) (hB : B ≤ B') (hlit : ∀ Z, B' ≤ Z → ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k d args) d (fun xs m => xs = xs₀ ∧ R m) (fun _ _ => v) (fun _ => W) (fun _ => B') :=
  h.callT hk hargs (fun xs m => xs = xs₀ ∧ R m)
    (fun ys m _ hp => by obtain ⟨rfl, hr⟩ := hp; exact ⟨hv, hA m hr⟩) (fun _ => W) (fun _ => B')
    (fun _ _ _ _ => le_refl _) (fun Z _ _ _ _ hZ => ⟨le_trans hB hZ, hlit Z hZ⟩)

theorem np_and {T : LProg} {k : ℕ} {ys₀ : List ℤ} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ}
    (h : IsTwin T k (fun xs _ => xs = ys₀) out W B) :
    IsTwin T k (fun xs _ => xs = ys₀ ∧ True) out W B :=
  h.mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)


/-- `mat_K`, the length check last. -/
theorem mat_A {TR body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop}
    (hQ : StableH Q) {v u : List ℤ} {WR Wb B : ℕ}
    (hR : IsTwin TR k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => WR) (fun _ => B))
    (hb : ∀ h : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = xs₀ ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)] ∧ Q m ∧ HeapAt m h v)
      (fun _ _ => u) (fun _ => Wb) (fun _ => B)) (hk : xs₀.length = k := by rfl) :
    IsTwin (matP k (shiftP TR k 1) body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u)
      (fun _ => 8 * WR + Wb + 10) (fun _ => B) := mat_K hk hQ hR hb

/-- `bind_K`, the length check last. -/
theorem bind_A {body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) {x : ℤ}
    (hx : o.app (a.ev xs₀) (b.ev xs₀) = x)
    (hxB : ∀ Z m, B ≤ Z → Q m → MemB Z m → x.natAbs < 2 ^ Z)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [x] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) (hk : xs₀.length = k := by rfl) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) := bind_K hk o ha hb hx hxB hbody

/-- `hget_K`, the length check last. -/
theorem hget_A {body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} {a : Atom} (ha : a.WS k) {A : ℕ} (hA : (a.ev xs₀).toNat = A) {x : ℤ}
    (hQx : ∀ m, Q m → A < m.heap.length ∧ m.heap.getD A 0 = x)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [x] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) (hk : xs₀.length = k := by rfl) :
    IsTwin (.hget a body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 2 + Wb)
      (fun _ => B) := hget_K hk ha hA hQx hbody

/-- `leaf_callM`, the two checks last. -/
theorem call_A {T : LProg} {k d : ℕ} {xs₀ ys₀ : List ℤ} {A : Mem → Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs m => xs = ys₀ ∧ A m) (fun _ _ => v) (fun _ => W) (fun _ => B))
    {args : List Atom} (hargs : ∀ a ∈ args, a.WS d)
    {R : Mem → Prop} (hA : ∀ m, R m → A m) (B' : ℕ) (hB : B ≤ B') (hlit : ∀ Z, B' ≤ Z → ∀ a ∈ args, a.Lit Z)
    (hk : args.length = k := by rfl) (hv : argVals xs₀ args = ys₀ := by rfl) :
    IsTwin (T.call k d args) d (fun xs m => xs = xs₀ ∧ R m) (fun _ _ => v) (fun _ => W) (fun _ => B') :=
  leaf_callM h hk hargs hv hA B' hB hlit

def Atom.wsb (d : ℕ) : Atom → Bool
  | .lit _ => true
  | .var i => decide (i < d)

def Atom.litb (c : ℕ) : Atom → Bool
  | .lit k => decide (k.natAbs < c)
  | .var _ => true

theorem atoms_ws {d : ℕ} {as : List Atom} (h : as.all (Atom.wsb d) = true) : ∀ a ∈ as, a.WS d := by
  intro a ha
  have := List.all_eq_true.1 h a ha
  cases a with
  | lit _ => trivial
  | var i => simpa [Atom.wsb, Atom.WS] using this

theorem atoms_lit {as : List Atom} (h : as.all (Atom.litb 32) = true) :
    ∀ Z, 5 ≤ Z → ∀ a ∈ as, a.Lit Z := by
  intro Z hZ a ha
  have := List.all_eq_true.1 h a ha
  cases a with
  | var _ => trivial
  | lit k =>
    have h1 : k.natAbs < 32 := by simpa [Atom.litb] using this
    have h2 : (32 : ℕ) ≤ 2 ^ Z := by
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    show k.natAbs < 2 ^ Z
    omega


-- LPT ws_var heapAt_read heapAt_addr val_lt stab
/-- The body of `lpermCan_twin` (TwinLX IfaceB). -/
def LPT (T : LProg) (C j : ℕ) : Prop :=
  ∀ (Wd K n G : ℕ) (dflt : LocW Wd K n G)
    (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ) (ν : LocW Wd K n G → ℕ)
    (z aν aF aI aoF aoI : ℕ),
    IsTwin T 13 (fun ys m => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ),
        (((Enum.equiv dflt : Fin (Enum.card (LocW Wd K n G))) : ℕ) : ℤ), (z : ℤ), (aν : ℤ), (aF : ℤ),
        ((encLEs xsF).length : ℤ), (aI : ℤ), ((encLEs xsI).length : ℤ), (aoF : ℤ), (aoI : ℤ)] ∧
        HeapAt m aν (encL ((Enum.labels (LocW Wd K n G)).map ν)) ∧
        HeapAt m aF (encLEs xsF) ∧ HeapAt m aI (encLEs xsI) ∧
        HeapAt m aoF (TwinRC.encPr (List.ofFn oF)) ∧ HeapAt m aoI (TwinRC.encPr (List.ofFn oI)) ∧
        LLetsOK xsF n ∧ LLetsOK xsI n ∧ 1 ≤ Wd ∧
        (∀ q, (oF q).1 < n + xsF.length ∧ (oF q).2 < Wd) ∧
        (∀ q, (oI q).1 < n + xsI.length ∧ (oI q).2 < Wd))
      (fun _ _ => encCz z (ECirc.map ν (lpermCan Wd K n G dflt xsF xsI oF oI)))
      (fun _ => C * (n * (Wd + K) + Wd + G + (encLEs xsF).length + (encLEs xsI).length + z + 1) ^ j)
      (fun _ => C)

theorem ws_var : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.aw :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.aw

theorem heapAt_read {m : Mem} {h : ℕ} {v : List ℤ} (hH : HeapAt m h v) {j : ℕ} (hj : j < v.length) {x : ℤ}
    (hx : v.getD j 0 = x) : h + j < m.heap.length ∧ m.heap.getD (h + j) 0 = x := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.readT, *]

theorem heapAt_addr {Z : ℕ} {m : Mem} {h : ℕ} {v : List ℤ} (hH : HeapAt m h v) {j : ℕ} (hj : j < v.length)
    (hM : MemB Z m) : ((h + j : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  have := hH.1
  have := hM.2.2.2
  omega

theorem val_lt {v B Z : ℕ} (hv : v ≤ B) (hZ : B ≤ Z) : ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact lt_of_le_of_lt (hv.trans hZ) Nat.lt_two_pow_self

macro "stab13" : tactic =>
  `(tactic| repeat' first | exact stableH_heapAt _ _ | exact stableH_const _ | apply stableH_and)

-- ofFn_eq_range encPr_append encCz_zero

theorem encPr_append (l₁ l₂ : List (ℕ × ℕ)) : TwinRC.encPr (l₁ ++ l₂) = TwinRC.encPr l₁ ++ TwinRC.encPr l₂ := by
  simp [TwinRC.encPr, List.flatMap_append]

theorem encCz_zero (c : ECirc ℕ) : encCz 0 c = encC c := by
  simp [encCz, encC]


/-! ### Mine: concatenation of `NPTwin`s, powers of two, envelopes -/

theorem pow_le_pow_add_left (m a b : ℕ) (hm : 1 ≤ m) : m ^ a ≤ m ^ (a + b) :=
  Nat.pow_le_pow_right hm (by omega)

theorem pow_le_pow_add_right (m a b : ℕ) (hm : 1 ≤ m) : m ^ b ≤ m ^ (a + b) :=
  Nat.pow_le_pow_right hm (by omega)

/-- **`NPTwin` is closed under concatenation.** -/
theorem npTwin_append {f g : ℕ → ℕ → List ℤ} (hf : NPTwin f) (hg : NPTwin g) :
    NPTwin fun n p => f n p ++ g n p := by
  obtain ⟨T₁, C₁, j₁, h₁⟩ := hf
  obtain ⟨T₂, C₂, j₂, h₂⟩ := hg
  refine ⟨.seq T₁ T₂, C₁ + C₂, j₁ + j₂, fun n p => ?_⟩
  have hm : 1 ≤ n + p + 1 := by omega
  have e1 := pow_le_pow_add_left (n + p + 1) j₁ j₂ hm
  have e2 := pow_le_pow_add_right (n + p + 1) j₁ j₂ hm
  have a := (h₁ n p).mono (pre' := fun xs _ => xs = [(n : ℤ), (p : ℤ)])
    (B' := fun _ => (C₁ + C₂) * (n + p + 1)) (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
    (fun _ => Nat.mul_le_mul_right _ (by omega))
  have b := (h₂ n p).mono (pre' := fun xs _ => xs = [(n : ℤ), (p : ℤ)])
    (B' := fun _ => (C₁ + C₂) * (n + p + 1)) (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
    (fun _ => Nat.mul_le_mul_right _ (by omega))
  refine (a.seq b (fun _ _ _ h => h)).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => ?_)
    (fun _ => le_rfl)
  have h1 := Nat.mul_le_mul_left C₁ e1
  have h2 := Nat.mul_le_mul_left C₂ e2
  rw [Nat.add_mul]
  omega


/-- `2^e` over `[e]` (TwinNum's doubling gadget `powG`). -/
def pw2P : LProg := TN.powG 1 (.var 0) (.out (.var 1))

/-- **The twin of `2^e`.** -/
theorem pw2_twin (e B : ℕ) (hB : e < B) (hB2 : 2 ≤ B) :
    IsTwin pw2P 1 (fun xs _ => xs = [(e : ℤ)] ∧ True) (fun _ _ => [((2 ^ e : ℕ) : ℤ)])
      (fun _ => 15 + 14 * e) (fun _ => B) := by
  have h := TN.powG_twin (c := .var 0) (T := .out (.var 1)) [(e : ℤ)] rfl e (by simp [Atom.ev])
    (show 0 < 1 by omega) rfl (TN.outG_twin _ (show 1 < 3 by omega)) (15 + 14 * e) B (by omega)
    (Nat.zero_le _) hB hB2
  exact np_and (h.mono (fun _ _ _ h => h) (fun _ _ _ _ => by simp) (fun _ => le_rfl) (fun _ => le_rfl))

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
