import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.Assemble
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure

set_option autoImplicit false

/-!
# The step compiler for templates with Boolean blocks

* **the compile state `CSY` carries the sharing cache** `YC.Cache` of `YC.ycomp`; `ycompC` is `YC.ycomp`
 returning the final cache (`ycomp_eq`), `CSY.next` the let-compile `YC.yletsComp` followed by `ycompC`, and
 `CSY.next_append` the composition (the cache is threaded);
* **the cache is held in memory**, in the six arrays `Y.a - 6, …, Y.a - 1` just below the layout's array base
 (`cArr`), by a representation `CR` (a predicate on these six arrays, `RelY`) chosen by the block nodes: the word nodes keep every array below `Y.a + d` other than `1`, `2` (`Fr`), so the cache survives
 a word entry that emits no instruction; the node frame `FrY` is `Fr` without the six cache arrays; `GoodY`
 adds the pure cache invariant `CacheOK` (a cached block's gates lie below the next wire);
* **the node specifications `YTSpecY`, `YPSpecY` have no counted part**: `F1bVYwH` simulates `pure`, so a node's
 whole cost is bounded by the traffic `Kx (sz (ob + 1) + gates + instrs (W + 1)) (v + cB Zs)` and the wide
 constants `Kx · sz · bg · cB Zb` (the model `ycm`: `szYP`, `YP.ob`, `ypLtV`, `ypBg`); the blocks of the
 entries have at most `W` outputs (`BcW`, the added hypothesis of `F1bVYwH`).

The leaves of the compiler are the programs of a `LeafC`; their obligations are
`LeafOK` and `ClrOK`; a layout leaves room for the cache above the environment arrays (`CacheRoom`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

/-! ## The gate compile with the final cache -/

/-- **`YC.ycomp` returning the final cache as well.** -/
def ycompC (W z0 z1 : ℕ) : ℕ → (ℕ → List ℕ) → ℕ → YC.Cache → List YC.YIns →
    List Gt × (ℕ → List ℕ) × YC.Cache
  | _, R, _, c, [] => ([], R, c)
  | k, R, n, c, ins :: is =>
    let p := YC.ycompIns W z0 z1 k R c ins
    let q := ycompC W z0 z1 (k + p.1.length) (Function.update R n p.2.1) (n + 1) p.2.2 is
    (p.1 ++ q.1, q.2.1, q.2.2)

theorem ycomp_eq (W z0 z1 : ℕ) : ∀ (is : List YC.YIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (c : YC.Cache),
    YC.ycomp W z0 z1 k R n c is = ((ycompC W z0 z1 k R n c is).1, (ycompC W z0 z1 k R n c is).2.1)
  | [], _, _, _, _ => rfl
  | ins :: is, k, R, n, c => by
    simp only [YC.ycomp, ycompC]
    rw [ycomp_eq W z0 z1 is]

theorem ycompC_append (W z0 z1 : ℕ) : ∀ (is js : List YC.YIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ)
    (c : YC.Cache),
    ycompC W z0 z1 k R n c (is ++ js) =
      ((ycompC W z0 z1 k R n c is).1 ++
          (ycompC W z0 z1 (k + (ycompC W z0 z1 k R n c is).1.length) (ycompC W z0 z1 k R n c is).2.1
            (n + is.length) (ycompC W z0 z1 k R n c is).2.2 js).1,
        (ycompC W z0 z1 (k + (ycompC W z0 z1 k R n c is).1.length) (ycompC W z0 z1 k R n c is).2.1
            (n + is.length) (ycompC W z0 z1 k R n c is).2.2 js).2.1,
        (ycompC W z0 z1 (k + (ycompC W z0 z1 k R n c is).1.length) (ycompC W z0 z1 k R n c is).2.1
            (n + is.length) (ycompC W z0 z1 k R n c is).2.2 js).2.2)
  | [], js, k, R, n, c => by simp [ycompC]
  | i :: is, js, k, R, n, c => by
    simp only [List.cons_append, ycompC]
    rw [ycompC_append W z0 z1 is js]
    have e1 : ∀ a b : ℕ, k + a + b = k + (a + b) := fun a b => by omega
    have e2 : n + 1 + is.length = n + (is.length + 1) := by omega
    simp only [List.length_append, List.length_cons, List.append_assoc, e1, e2]

/-- **The let-compile over appended entries.** -/
theorem yletsComp_append : ∀ (xs ys : List YC.YE) (env : ℕ → ℕ) (t n : ℕ),
    YC.yletsComp (xs ++ ys) env t n =
      ((YC.yletsComp xs env t n).1 ++
          (YC.yletsComp ys (YC.yletsComp xs env t n).2 (t + xs.length)
            (n + (YC.yletsComp xs env t n).1.length)).1,
        (YC.yletsComp ys (YC.yletsComp xs env t n).2 (t + xs.length)
            (n + (YC.yletsComp xs env t n).1.length)).2)
  | [], ys, env, t, n => by simp [YC.yletsComp]
  | y :: xs, ys, env, t, n => by
    simp only [List.cons_append, YC.yletsComp]
    rw [yletsComp_append xs ys]
    have e1 : t + 1 + xs.length = t + (xs.length + 1) := by omega
    have e2 : ∀ a b : ℕ, n + a + b = n + (a + b) := fun a b => by omega
    simp only [List.length_append, List.length_cons, List.append_assoc, e1, e2]

/-! ## The compile state with the cache -/

/--  **The compile state**: `CS` and the sharing cache. -/
structure CSY where
  k : ℕ
  R : ℕ → List ℕ
  vm : ℕ → ℕ
  t : ℕ
  nv : ℕ
  c : YC.Cache

namespace CSY

/--  the compile state (without the cache). -/
def cs (y : CSY) : CS := ⟨y.k, y.R, y.vm, y.t, y.nv⟩

/-- The let-compile of entries from the compile state. -/
def lc (y : CSY) (xs : List YC.YE) : List YC.YIns × (ℕ → ℕ) := YC.yletsComp xs y.vm y.t y.nv

/-- The gate compile (with the cache) of the let-compiled entries. -/
def gc (F : Fx) (y : CSY) (xs : List YC.YE) : List Gt × (ℕ → List ℕ) × YC.Cache :=
  ycompC F.W F.z0 F.z1 y.k y.R y.nv y.c (y.lc xs).1

/-- The gates of the entries. -/
def gs (F : Fx) (y : CSY) (xs : List YC.YE) : List Gt := (y.gc F xs).1

/-- The instructions of the entries. -/
def ins (y : CSY) (xs : List YC.YE) : List YC.YIns := (y.lc xs).1

/-- **The compile state after the entries.** -/
def next (F : Fx) (y : CSY) (xs : List YC.YE) : CSY :=
  ⟨y.k + (y.gs F xs).length, (y.gc F xs).2.1, (y.lc xs).2, y.t + xs.length, y.nv + (y.ins xs).length,
    (y.gc F xs).2.2⟩

theorem lc_append (F : Fx) (y : CSY) (xs ys : List YC.YE) :
    y.lc (xs ++ ys) = ((y.lc xs).1 ++ ((y.next F xs).lc ys).1, ((y.next F xs).lc ys).2) := by
  rw [lc, yletsComp_append]; rfl

theorem gc_append (F : Fx) (y : CSY) (xs ys : List YC.YE) :
    y.gc F (xs ++ ys) = ((y.gc F xs).1 ++ ((y.next F xs).gc F ys).1, ((y.next F xs).gc F ys).2.1,
      ((y.next F xs).gc F ys).2.2) := by
  rw [gc, lc_append F y, ycompC_append]; rfl

theorem gs_append (F : Fx) (y : CSY) (xs ys : List YC.YE) :
    y.gs F (xs ++ ys) = y.gs F xs ++ (y.next F xs).gs F ys := by
  rw [gs, gc_append]; rfl

theorem ins_append (F : Fx) (y : CSY) (xs ys : List YC.YE) :
    y.ins (xs ++ ys) = y.ins xs ++ (y.next F xs).ins ys := by
  rw [ins, lc_append F]; rfl

/-- **The compile state after appended entries.** -/
theorem next_append (F : Fx) (y : CSY) (xs ys : List YC.YE) :
    y.next F (xs ++ ys) = (y.next F xs).next F ys := by
  have h1 := gc_append F y xs ys
  have h2 := lc_append F y xs ys
  simp only [next, gs, ins, h1, h2, List.length_append, CSY.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try trivial) <;> omega

@[simp] theorem gs_nil (F : Fx) (y : CSY) : y.gs F [] = [] := rfl


@[simp] theorem next_nil (F : Fx) (y : CSY) : y.next F [] = y := by
  cases y
  simp [next, gs, gc, lc, ins, YC.yletsComp, ycompC]

@[simp] theorem next_t (F : Fx) (y : CSY) (xs : List YC.YE) : (y.next F xs).t = y.t + xs.length := rfl

theorem next_mono (F : Fx) (y : CSY) (xs : List YC.YE) :
    y.k ≤ (y.next F xs).k ∧ y.nv ≤ (y.next F xs).nv ∧ y.t ≤ (y.next F xs).t := by
  simp only [next]; omega

end CSY

/-! ## Relations -/

/-- **The pure cache invariant**: the gates of a cached block lie below the next wire. -/
def CacheOK (y : CSY) : Prop := ∀ (aw : List ℕ) (gs : List Gt) (b : ℕ), y.c = some (aw, gs, b) → b + gs.length ≤ y.k

/--  **The pure invariant** (`Good`) with the cache invariant. -/
structure GoodY (F : Fx) (y : CSY) : Prop where
  good : F1bW1l.Good F y.cs
  cache : CacheOK y

/--  **Room** (`Fit`). -/
def FitY (F : Fx) (y : CSY) : Prop := Fit F y.cs

/-- A representation of the cache in memory: a predicate on the six cache arrays. -/
abbrev CRep : Type := YC.Cache → (Fin 6 → ℕ → ℤ) → Prop

/-- **The six cache arrays** `Y.a - 6 + i`, `i < 6`, of a state. -/
def cArr (Y : Lay) (s : St) : Fin 6 → ℕ → ℤ := fun i => s.arr (Y.a - 6 + i)

theorem cArr_eq {Y : Lay} {s s' : St} (h : s'.arr = s.arr) : cArr Y s' = cArr Y s := by
  unfold cArr; rw [h]

/--
 **The machine holds the compile state** (`RelV`) and the cache (in the representation `CR`, on the
six cache arrays).
-/
structure RelY (Y : Lay) (F : Fx) (CR : CRep) (y : CSY) (s : St) : Prop where
  rel : RelV Y F y.cs s
  cache : CR y.c (cArr Y s)

/-- **Room for the cache**: the six cache arrays lie above the environment arrays (`g ≥ 3`, so they are neither
the word store `1` nor the variable map `2`). -/
def CacheRoom (Y : Lay) : Prop := Y.g + 2 + 2 * Y.T + 6 ≤ Y.a

/--  **The frame of a node** (`Fr` without the six cache arrays `Y.a - 6, …, Y.a - 1`). -/
def FrY (Y : Lay) (L d : ℕ) (s s' : St) : Prop :=
  (∀ j < Y.b, s'.reg j = s.reg j) ∧ (∀ j < L, s'.reg (Y.CB + j) = s.reg (Y.CB + j)) ∧
    (∀ j < 4 * d, s'.reg (Y.SB + j) = s.reg (Y.SB + j)) ∧
    ∀ A < Y.a + d, A ≠ 1 → A ≠ 2 → (A + 6 < Y.a ∨ Y.a ≤ A) → s'.arr A = s.arr A

theorem Fr.toY {Y : Lay} {L d : ℕ} {s s' : St} (h : Fr Y L d s s') : FrY Y L d s s' :=
  ⟨h.1, h.2.1, h.2.2.1, fun A hA h1 h2 _ => h.2.2.2 A hA h1 h2⟩

theorem FrY.refl (Y : Lay) (L d : ℕ) (s : St) : FrY Y L d s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem FrY.trans {Y : Lay} {L d : ℕ} {s s₁ s₂ : St} (h₁ : FrY Y L d s s₁) (h₂ : FrY Y L d s₁ s₂) :
    FrY Y L d s s₂ :=
  ⟨fun j hj => by rw [h₂.1 j hj, h₁.1 j hj], fun j hj => by rw [h₂.2.1 j hj, h₁.2.1 j hj],
    fun j hj => by rw [h₂.2.2.1 j hj, h₁.2.2.1 j hj],
    fun A hA h1 h2 h3 => by rw [h₂.2.2.2 A hA h1 h2 h3, h₁.2.2.2 A hA h1 h2 h3]⟩

theorem FrY.mono {Y : Lay} {L L' d d' : ℕ} {s s' : St} (h : FrY Y L d s s') (hL : L' ≤ L) (hd : d' ≤ d) :
    FrY Y L' d' s s' :=
  ⟨h.1, fun j hj => h.2.1 j (by omega), fun j hj => h.2.2.1 j (by omega), fun A hA => h.2.2.2 A (by omega)⟩

theorem CtxAt.of_frY {Y : Lay} {L d : ℕ} {s s' : St} {ctx : List ℕ} (h : CtxAt s Y.CB ctx) (hl : ctx.length = L)
    (hf : FrY Y L d s s') : CtxAt s' Y.CB ctx :=
  fun i hi => by rw [hf.2.1 i (by omega)]; exact h i hi

/--
 **`RelV` under a step keeping the registers below `BB` and the arrays below the environment's end**
(the cache arrays above it may change).
-/
theorem relV_of_low {Y : Lay} {F : Fx} {cs : CS} {s s' : St} (h : RelV Y F cs s)
    (hr : ∀ j < Y.BB, s'.reg j = s.reg j) (ha : ∀ A < Y.g + 2 + 2 * Y.T, s'.arr A = s.arr A) (hg : 3 ≤ Y.g)
    (hb : 8 ≤ Y.b) : RelV Y F cs s' := by
  have hBB : Y.b + 8 ≤ Y.BB := by simp only [Lay.BB]; omega
  have kr : ∀ j < Y.b + 8, s'.reg j = s.reg j := fun j hj => hr j (by omega)
  obtain ⟨ectx, env, rk, rW, rz0, rz1, rpW, rt, rnv, rsh, rows, vm⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := env
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ectx
    refine ⟨?_, ?_, ?_, ?_, fun u hu => ?_, h5, h6, h7⟩
    · rw [kr 0 (by omega)]; exact h0
    · rw [kr 1 (by omega)]; exact h1
    · rw [kr 2 (by omega)]; exact h2
    · rw [kr 3 (by omega)]; exact h3
    · rw [ha 0 (by omega)]; exact h4 u hu
  · refine ⟨fun i => by rw [ha Y.g (by omega)]; exact e1 i, fun i => by rw [ha (Y.g + 1) (by omega)]; exact e2 i,
      fun t ht i => ?_, e4⟩
    rw [ha (Y.g + 2 + 2 * t) (by omega), ha (Y.g + 3 + 2 * t) (by omega)]
    exact e3 t ht i
  · rw [kr _ (by omega)]; exact rk
  · rw [kr _ (by omega)]; exact rW
  · rw [kr _ (by omega)]; exact rz0
  · rw [kr _ (by omega)]; exact rz1
  · rw [kr _ (by omega)]; exact rpW
  · rw [kr _ (by omega)]; exact rt
  · rw [kr _ (by omega)]; exact rnv
  · rw [kr _ (by omega)]; exact rsh
  · intro i hi; refine ⟨(rows i hi).1, fun j hj => ?_⟩; rw [ha 1 (by omega)]; exact (rows i hi).2 j hj
  · intro i; rw [ha 2 (by omega)]; exact vm i

theorem FitY.mono {F : Fx} {y y' : CSY} (h : FitY F y') (hk : y.k ≤ y'.k) (hn : y.nv ≤ y'.nv) (ht : y.t ≤ y'.t) :
    FitY F y :=
  Fit.mono F h hk hn ht

/-! ## Let-programs and block widths over appended entries -/

theorem yletsOK_append {xs ys : List YC.YE} {t : ℕ} (h : YC.YLetsOK (xs ++ ys) t) :
    YC.YLetsOK xs t ∧ YC.YLetsOK ys (t + xs.length) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h j (by simp; omega)
    rwa [List.getElem_append_left hj] at this
  · have := h (xs.length + j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    rwa [show t + xs.length + j = t + (xs.length + j) by omega]

theorem bcW_append {W : ℕ} {xs ys : List YC.YE} (h : BcW W (xs ++ ys)) : BcW W xs ∧ BcW W ys :=
  ⟨fun args gs os hm => h args gs os (List.mem_append_left _ hm),
    fun args gs os hm => h args gs os (List.mem_append_right _ hm)⟩

/-! ## The node specifications -/

/-- **The specification of an entry node**: from a state holding `y`, the code compiles the entry
`x.eval E ctx`, appends the tape of its gates, keeps the frame and the word store outside the new rows, within
the wide charge `Kx · szYT x · ytBg · cB Zb` and the traffic at the index width `F.Z`. -/
def YTSpecY (Y : Lay) (F : Fx) (Zb Kx : ℕ) (CR : CRep) (x : YT) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szYT x ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (y : CSY) (s : St), ctx.length = L → Bnd ctx bctx → ytLtV F.E F.Z Zb ctx x →
    BcW F.W [x.eval F.E ctx] → YC.YLetsOK [x.eval F.E ctx] y.t → GoodY F y →
    FitY F (y.next F [x.eval F.E ctx]) → RelY Y F CR y s → CtxAt s Y.CB ctx →
    RelY Y F CR (y.next F [x.eval F.E ctx]) (P.run s).val ∧ GoodY F (y.next F [x.eval F.E ctx]) ∧
    (P.run s).val.out = s.out ++ tp F (y.gs F [x.eval F.E ctx]) ∧ FrY Y L d s (P.run s).val ∧
    Win F.W y.nv (y.next F [x.eval F.E ctx]).nv s (P.run s).val ∧
    (P.run s).cost ≤ Kx * szYT x * ytBg F.E F.Z ctx x * cB Zb +
      Kx * (szYT x * (YT.ob F.E bctx x + 1) + (y.gs F [x.eval F.E ctx]).length +
        (y.ins [x.eval F.E ctx]).length * (F.W + 1)) * (F.v + cB F.Z)


/-! ## The compiler and the obligations of its leaves -/

/-- **The leaf programs**: a word entry (`YT.wd`), a Boolean block (`bc1`, `bcE`, `bcH`, `raw`) and the clearing
of the cache (the empty cache written in memory), each in a layout. -/
structure LeafC where
  wd : Lay → RT.XT → ℕ → ℕ → Prog
  bc : Lay → YT → ℕ → ℕ → Prog
  clr : Lay → Prog

/--  **The code of an entry template**: the leaves, and the branch (`iteP`). -/
def codeYT (lc : LeafC) (Y : Lay) : YT → ℕ → ℕ → Prog
  | .wd t, L, d => lc.wd Y t L d
  | .bc1 a g, L, d => lc.bc Y (.bc1 a g) L d
  | .bcE a g, L, d => lc.bc Y (.bcE a g) L d
  | .bcH a g h, L, d => lc.bc Y (.bcH a g h) L d
  | .raw a k, L, d => lc.bc Y (.raw a k) L d
  | .ite c x y a b, L, d => Y.iteP L d c x y (codeYT lc Y a L d) (codeYT lc Y b L d)

/--  **The code of a program template** (`codeXP` with the entry code `codeYT`). -/
def codeYP (lc : LeafC) (Y : Lay) : YP → ℕ → ℕ → Prog
  | .nil, _, _ => .skip
  | .one t, L, d => codeYT lc Y t L d
  | .app p q, L, d => .seq (codeYP lc Y p L d) (codeYP lc Y q L d)
  | .ofFn m t, L, d => Y.loopP L d m (codeYT lc Y t (L + 1) (d + 1))
  | .loop m q, L, d => Y.loopP L d m (codeYP lc Y q (L + 1) (d + 1))
  | .letN a q, L, d => .seq (Y.callN L a (Y.CB + L)) (codeYP lc Y q (L + 1) d)


/--
 **The clearing of the cache at `Y`, `F`**: from any state, `clr` writes the empty cache in the
representation `CR`, keeps the registers below `BB`, every array other than the six cache arrays, and the tape,
at cost `≤ Ki · cB Z`.
-/
def ClrAt (clr : Prog) (CR : CRep) (Y : Lay) (F : Fx) (Ki : ℕ) : Prop :=
  ∀ s : St, CR none (cArr Y (clr.run s).val) ∧
    (∀ j < Y.BB, (clr.run s).val.reg j = s.reg j) ∧
    (∀ A, (A + 6 < Y.a ∨ Y.a ≤ A) → (clr.run s).val.arr A = s.arr A) ∧ (clr.run s).val.out = s.out ∧
    (clr.run s).cost ≤ Ki * cB F.Z


end GY

end D11G

end IBC

end LinearQuerySynthesis
