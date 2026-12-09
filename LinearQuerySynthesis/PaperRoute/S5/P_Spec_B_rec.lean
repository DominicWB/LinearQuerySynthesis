/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1, block B: the recurrence

`Spec_B_rec` (`S5/Build.lean`): after the phases, `recT` iterates `v ← C_j + X(Yᴴ Z v)` from zero
for `t` steps and then forms `w = Z v⁽ᵗ⁾`; on every clean
basis state it writes exactly the words `ldWords`. The proof follows the circuit.

* **Pieces** (`Acts`: a circuit maps every clean basis state `mkState λ j a f wd pw` to the one
  with data words `A wd`): the multiply–accumulate circuit on three distinct registers adds
  `g(x, y)` into the third (`acts_mulT`, from `MulSem` and `Circ.eval_relabel`); the load `loadM`
  XORs the stored word into the coefficient register (`acts_loadM`); `copyW` XORs one register into
  another (`acts_copyW`).
* **The invariant** `Wk τ`: the registers `Z v⁽τ'⁾`, `Yᴴ Z v⁽τ'⁾` (`τ' < τ`) and `v⁽τ'⁾` (`τ' ≤ τ`)
  hold the words of `zvOf`, `uOf`, `iterV`, the others are zero, and so is the coefficient
  register (each coefficient is loaded, used once and cleared). One step (`stepA_Wk`) writes
  `Z v⁽τ⁾` (`s` products), `Yᴴ Z v⁽τ⁾` (`hs` products, in the order of `uOf`) and
  `v⁽τ+1⁾ = C_j + X (Yᴴ Z v⁽τ⁾)` (the copy of `C_j`, then `sh` products, in the order of `vOf`).
* The final `s` products write `w = Z v⁽ᵗ⁾`, giving `ldWords` (`final_Wk`).

No hypothesis is added: the only semantic input is `MulSem`, on clean multiply scratch.
-/

namespace LinearQuerySynthesis.Sec6.Col

open LinearQuerySynthesis.Gates

namespace BRec

/-! ### Updates along lists -/

variable {α κ β : Type*}

/-- A fold of updates at the distinct keys `(τ₀, i)`. -/
theorem foldl_upd_row [DecidableEq α] [DecidableEq κ] (τ₀ : κ) (L : List α) (hL : L.Nodup)
    (G : α → β → β) (f₀ : κ × α → β) :
    L.foldl (fun f i => Function.update f (τ₀, i) (G i (f (τ₀, i)))) f₀ =
      fun p => if p.1 = τ₀ ∧ p.2 ∈ L then G p.2 (f₀ p) else f₀ p := by
  induction L generalizing f₀ with
  | nil => simp
  | cons y L ih =>
    rw [List.foldl_cons, ih (List.nodup_cons.1 hL).2]
    funext p
    have hy : y ∉ L := (List.nodup_cons.1 hL).1
    obtain ⟨τ, i⟩ := p
    by_cases hτ : τ = τ₀
    · subst hτ
      by_cases hi : i = y
      · subst hi; simp [hy]
      · have hne : ((τ, i) : κ × α) ≠ (τ, y) := fun e => hi (Prod.ext_iff.1 e).2
        simp [hi, hne]
    · have hne : ((τ, i) : κ × α) ≠ (τ₀, y) := fun e => hτ (Prod.ext_iff.1 e).1
      simp [hτ, hne]

/-- A fold of updates at one key. -/
theorem foldl_upd_same [DecidableEq κ] (L : List α) (k : κ) (G : α → β → β) (f₀ : κ → β) :
    L.foldl (fun f x => Function.update f k (G x (f k))) f₀ =
      Function.update f₀ k (L.foldl (fun acc x => G x acc) (f₀ k)) := by
  induction L generalizing f₀ with
  | nil => simp
  | cons y L ih =>
    rw [List.foldl_cons, ih, List.foldl_cons, Function.update_idem, Function.update_self]

/-! ### The word enumeration -/

theorem mem_wordBits (n : ℕ) (c : CWord n) : c ∈ wordBits n := by
  obtain ⟨_ | _, i⟩ := c <;> simp [wordBits]

theorem nodup_wordBits (n : ℕ) : (wordBits n).Nodup :=
  List.nodup_append.2 ⟨(List.nodup_finRange n).map fun _ _ e => (Prod.ext_iff.1 e).2,
    (List.nodup_finRange n).map fun _ _ e => (Prod.ext_iff.1 e).2, by simp⟩

/-! ### Basis columns -/

section Ket

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A matrix maps basis columns to basis columns when it maps each basis state to one. -/
theorem mul_basisCols_of_ket {ι : Type*} (M : Matrix (W → Bool) (W → Bool) ℂ)
    (F G : ι → W → Bool) (h : ∀ p, M * ket (F p) = ket (G p)) : M * basisCols F = basisCols G := by
  ext x p
  have hx := congrFun (congrFun (h p) x) ()
  simpa only [Matrix.mul_apply, ket, basisCols, Matrix.of_apply] using hx

/-- A classical circuit on a basis state. -/
theorem eval_mul_ket_cl {c : Circ W} (hc : ∀ g ∈ c, IsCl g) (σ : W → Bool) :
    c.eval * ket σ = ket (clRun c σ) :=
  eval_mul_basisCols hc (fun _ : Unit => σ)

/-- **A circuit relabelled along an injection on a basis state**: if `M` maps the restriction
`σ ∘ f` to `|z⟩`, then `liftMat f M` maps `|σ⟩` to the state agreeing with `z` on the range of `f`
and with `σ` off it. -/
theorem liftMat_mul_ket {W₀ : Type*} [Fintype W₀] [DecidableEq W₀] (f : W₀ → W)
    (M : Matrix (W₀ → Bool) (W₀ → Bool) ℂ) (σ σ' : W → Bool) (z : W₀ → Bool)
    (hM : M * ket (σ ∘ f) = ket z) (h1 : σ' ∘ f = z) (h2 : ∀ w', (∀ w, f w ≠ w') → σ' w' = σ w') :
    liftMat f M * ket σ = ket σ' := by
  ext x u
  have hx := congrFun (congrFun hM (x ∘ f)) ()
  simp only [Matrix.mul_apply, ket, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hx ⊢
  simp only [liftMat, Matrix.of_apply]
  by_cases e : x = σ'
  · subst e
    rw [ite_eq_left (fun w' hw => h2 w' hw), hx, ite_eq_left h1, ite_eq_left rfl]
  · rw [ite_eq_right e]
    by_cases hoff : ∀ w', (∀ w, f w ≠ w') → x w' = σ w'
    · rw [ite_eq_left hoff, hx, ite_eq_right]
      intro hxf
      apply e
      funext w'
      by_cases hr : ∃ w, f w = w'
      · obtain ⟨w, rfl⟩ := hr
        exact (congrFun hxf w).trans (congrFun h1 w).symm
      · push Not at hr
        exact (hoff w' hr).trans (h2 w' hr).symm
    · rw [ite_eq_right hoff]

end Ket

/-! ### Circuits acting on the clean basis states -/

section Acts

variable {b k s h m P t wM wR wP : ℕ}

/-- The data words of the arithmetic registers. -/
abbrev Dat (s h m P t : ℕ) := WordReg s h m t → CWord (wl P) → Bool

/-- **A circuit acts on the clean basis states by a map of the data words**: it maps every
clean basis state `|λ, j, a, f, wd, pw, 0⟩` to `|λ, j, a, f, A wd, pw, 0⟩`. -/
def Acts (c : Circ (Wire b s h m P t wM wR wP)) (A : Dat s h m P t → Dat s h m P t) : Prop :=
  ∀ (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool) (wd : Dat s h m P t)
    (pw : Fin s → CWord (P + 2) → Bool),
    c.eval * ket (mkState l jc a f wd pw : Wire b s h m P t wM wR wP → Bool) =
      ket (mkState l jc a f (A wd) pw : Wire b s h m P t wM wR wP → Bool)

theorem acts_nil : Acts ([] : Circ (Wire b s h m P t wM wR wP)) id :=
  fun _ _ _ _ _ _ => by simp [Circ.eval]

theorem acts_append {c₁ c₂ : Circ (Wire b s h m P t wM wR wP)}
    {A₁ A₂ : Dat s h m P t → Dat s h m P t} (h₁ : Acts c₁ A₁) (h₂ : Acts c₂ A₂) :
    Acts (c₁ ++ c₂) (A₂ ∘ A₁) := fun _ _ _ _ _ _ => by
  rw [Circ.eval_append, Matrix.mul_assoc, h₁, h₂]; rfl

theorem acts_flatMap {ι : Type*} (L : List ι) (F : ι → Circ (Wire b s h m P t wM wR wP))
    (A : ι → Dat s h m P t → Dat s h m P t) (h : ∀ x ∈ L, Acts (F x) (A x)) :
    Acts (L.flatMap F) (fun wd => L.foldl (fun wd x => A x wd) wd) := by
  induction L with
  | nil => exact acts_nil
  | cons x L ih =>
    rw [List.flatMap_cons]
    exact acts_append (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem acts_congr {c : Circ (Wire b s h m P t wM wR wP)} {A A' : Dat s h m P t → Dat s h m P t}
    (hc : Acts c A) (e : ∀ wd, A wd = A' wd) : Acts c A' := fun _ _ _ _ _ _ => by rw [hc, e]

theorem inst_flatMap {W M ι : Type*} (L : List ι) (F : ι → MCirc W M) (mem : M → Bool) :
    MCirc.inst (L.flatMap F) mem = L.flatMap fun x => (F x).inst mem := by
  simp [MCirc.inst, List.flatMap_assoc]

/-! ### The pieces of the recurrence on clean basis states -/

/-- The multiply–accumulate step on the data words: `ra ← ra ⊞ g(rx, ry)`. -/
def mulA (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ) (rx ry ra : WordReg s h m t)
    (wd : Dat s h m P t) : Dat s h m P t :=
  Function.update wd ra (cwAdd (wl P) (wd ra) (g (wd rx) (wd ry)))

/-- XOR of a word into a register. -/
def xorA (r : WordReg s h m t) (w : CWord (wl P) → Bool) (wd : Dat s h m P t) : Dat s h m P t :=
  Function.update wd r fun c => xor (wd r c) (w c)

theorem mkState_update (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool) (wd : Dat s h m P t)
    (pw : Fin s → CWord (P + 2) → Bool) (r : WordReg s h m t) (c : CWord (wl P)) (v : Bool) :
    Function.update (mkState l jc a f wd pw : Wire b s h m P t wM wR wP → Bool) (wWd r c) v =
      mkState l jc a f (Function.update wd r (Function.update (wd r) c v)) pw := by
  funext x
  rcases x with x | x | x | x | x | ⟨r', c'⟩ | x | x | x | x
  all_goals simp only [mkState, wWd, wk, Function.update_apply, Sum.elim_inl, Sum.elim_inr,
    reduceCtorEq, ite_false, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  by_cases hr : r' = r
  · subst hr; by_cases hc : c' = c <;> simp [hc]
  · simp [hr]

/-- The multiply–accumulate circuit relabelled onto three distinct registers. -/
theorem acts_mulT {mul : Circ (MW P wM)} {g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ}
    (hmul : MulSem mul g) {rx ry ra : WordReg s h m t} (hxy : rx ≠ ry) (hxa : rx ≠ ra)
    (hya : ry ≠ ra) :
    Acts (mulT mul rx ry ra : Circ (Wire b s h m P t wM wR wP)) (mulA g rx ry ra) := by
  intro l jc a f wd pw
  have hinj : Function.Injective (mulEmb rx ry ra : MW P wM → Wire b s h m P t wM wR wP) := by
    intro x y e
    rcases x with x | x | x | x <;> rcases y with y | y | y | y <;>
      simp_all [mulEmb, wWd, wMulS, wk]
  rw [mulT, Circ.eval_relabel hinj]
  have e0 : (mkState l jc a f wd pw : Wire b s h m P t wM wR wP → Bool) ∘ mulEmb rx ry ra =
      Sum.elim (wd rx) (Sum.elim (wd ry) (Sum.elim (wd ra) (zeros (Fin wM)))) := by
    funext x; rcases x with x | x | x | x <;> rfl
  refine liftMat_mul_ket _ _ _ _ _ (e0 ▸ hmul (wd rx) (wd ry) (wd ra)) ?_ ?_
  · funext x; rcases x with x | x | x | x
    · exact congrFun (Function.update_of_ne hxa _ _) x
    · exact congrFun (Function.update_of_ne hya _ _) x
    · exact congrFun (Function.update_self ra _ wd) x
    · rfl
  · intro w' hw
    rcases w' with x | x | x | x | x | ⟨r', c'⟩ | x | x | x | x
    all_goals try rfl
    have hr : r' ≠ ra := by
      rintro rfl
      exact hw (Sum.inr (Sum.inr (Sum.inl c'))) rfl
    exact congrFun (Function.update_of_ne hr _ wd) c'

/-- Gates XORing, bit by bit over `L`, a value not read from `r` into the register `r`. -/
theorem acts_xorBits {r : WordReg s h m t} (F : CWord (wl P) → Circ (Wire b s h m P t wM wR wP))
    (val : CWord (wl P) → Dat s h m P t → Bool)
    (hval : ∀ c wd X, val c (Function.update wd r X) = val c wd)
    (hF : ∀ c, Acts (F c) fun wd =>
      Function.update wd r (Function.update (wd r) c (xor (wd r c) (val c wd))))
    (L : List (CWord (wl P))) (hL : L.Nodup) :
    Acts (L.flatMap F) fun wd =>
      Function.update wd r fun c => if c ∈ L then xor (wd r c) (val c wd) else wd r c := by
  induction L with
  | nil => exact acts_congr acts_nil fun wd => by simp
  | cons x L ih =>
    rw [List.flatMap_cons]
    refine acts_congr (acts_append (hF x) (ih (List.nodup_cons.1 hL).2)) fun wd => ?_
    have hxL : x ∉ L := (List.nodup_cons.1 hL).1
    simp only [Function.comp, Function.update_idem, Function.update_self, hval]
    congr 1
    funext c
    by_cases hc : c = x
    · subst hc; simp [hxL]
    · simp [hc]

/-- **The direct load** `loadM e r` XORs the stored word of `e` into `r`. -/
theorem acts_loadM (mem : ColMem k s h m P → Bool) (e : ColEntry k s h m) (r : WordReg s h m t) :
    Acts (MCirc.inst (loadM e r : TM b k s h m P t wM wR wP) mem) (xorA r (mWord mem e)) := by
  have hi : MCirc.inst (loadM e r : TM b k s h m P t wM wR wP) mem =
      (wordBits (wl P)).flatMap fun c => if mem (mBit e c) then [Gate.X (wWd r c)] else [] := by
    simp only [loadM, MCirc.inst, List.flatMap_map]
    rfl
  rw [hi]
  refine acts_congr (acts_xorBits (r := r) _ (fun c _ => mWord mem e c) (fun _ _ _ => rfl)
    (fun c => ?_) _ (nodup_wordBits _)) fun wd => by simp [xorA, mem_wordBits]
  by_cases hb : mem (mBit e c)
  · rw [ite_eq_left hb]
    intro l jc a f wd pw
    rw [eval_mul_ket_cl (by simp [IsCl])]
    simp only [clRun, clFun]
    rw [mkState_update]
    simp [mWord, hb, mkState, wWd, wk]
  · rw [ite_eq_right hb]
    exact acts_congr acts_nil fun wd => by simp [mWord, hb]

/-- **The copy** `copyW src dst` XORs `src` into `dst`. -/
theorem acts_copyW {src dst : WordReg s h m t} (hsd : src ≠ dst) :
    Acts (copyW src dst : Circ (Wire b s h m P t wM wR wP)) (fun wd => xorA dst (wd src) wd) := by
  rw [copyW, List.map_eq_flatMap]
  refine acts_congr (acts_xorBits _ (fun c wd => wd src c)
    (fun c wd X => by rw [Function.update_of_ne hsd]) (fun c => ?_) _ (nodup_wordBits _))
    fun wd => by simp [xorA, mem_wordBits]
  intro l jc a f wd pw
  rw [eval_mul_ket_cl (by simp [IsCl])]
  simp only [clRun, clFun, Gate.cnotFun]
  rw [mkState_update]
  rfl

end Acts

/-! ### The data words by register kind -/

section Pack

variable {k s h m P t : ℕ}

/-- The data words, given by register kind (`WordReg` order). -/
def pack (cj : Fin s → CWord (wl P) → Bool) (aj : (Fin m → Bool) → CWord (wl P) → Bool)
    (zx : Fin s → CWord (wl P) → Bool) (zv : Fin (t + 1) × Fin s → CWord (wl P) → Bool)
    (u : Fin t × Fin h → CWord (wl P) → Bool) (v : Fin (t + 1) × Fin s → CWord (wl P) → Bool)
    (br : Fin s → CWord (wl P) → Bool) (mc : Fin 4 → CWord (wl P) → Bool) : Dat s h m P t :=
  Sum.elim cj (Sum.elim aj (Sum.elim zx (Sum.elim zv (Sum.elim u (Sum.elim v (Sum.elim br mc))))))

/-- The four single words, all zero. -/
abbrev zm (P : ℕ) : Fin 4 → CWord (wl P) → Bool := fun _ => zw _

variable (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)

@[simp] theorem pack_rCj (cj aj zx zv u v br mc) (i : Fin s) :
    pack (P := P) (h := h) (m := m) (t := t) cj aj zx zv u v br mc (rCj i) = cj i := rfl
@[simp] theorem pack_rZx (cj aj zx zv u v br mc) (i : Fin s) :
    pack (P := P) (h := h) (m := m) (t := t) cj aj zx zv u v br mc (rZx i) = zx i := rfl
@[simp] theorem pack_rZv (cj aj zx zv u v br mc) (τ : Fin (t + 1)) (i : Fin s) :
    pack (P := P) (h := h) (m := m) cj aj zx zv u v br mc (rZv τ i) = zv (τ, i) := rfl
@[simp] theorem pack_rU (cj aj zx zv u v br mc) (τ : Fin t) (l : Fin h) :
    pack (P := P) (s := s) (m := m) cj aj zx zv u v br mc (rU τ l) = u (τ, l) := rfl
@[simp] theorem pack_rV (cj aj zx zv u v br mc) (τ : Fin (t + 1)) (i : Fin s) :
    pack (P := P) (h := h) (m := m) cj aj zx zv u v br mc (rV τ i) = v (τ, i) := rfl
@[simp] theorem pack_rCoef (cj aj zx zv u v br mc) :
    pack (P := P) (s := s) (h := h) (m := m) (t := t) cj aj zx zv u v br mc rCoef = mc 0 := rfl

theorem update_pack_zv (cj aj zx zv u v br mc) (τ : Fin (t + 1)) (i : Fin s)
    (X : CWord (wl P) → Bool) :
    Function.update (pack (h := h) (m := m) cj aj zx zv u v br mc) (rZv τ i) X =
      pack cj aj zx (Function.update zv (τ, i) X) u v br mc := by
  funext r
  rcases r with r | r | r | r | r | r | r | r
  any_goals rw [Function.update_of_ne (by simp [rZv])]; rfl
  by_cases hr : r = (τ, i)
  · subst hr
    change Function.update (pack cj aj zx zv u v br mc : Dat s h m P t) (rZv τ i) X (rZv τ i) =
      Function.update zv (τ, i) X (τ, i)
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (by simpa [rZv] using hr)]
    exact (Function.update_of_ne hr X zv).symm

theorem update_pack_u (cj aj zx zv u v br mc) (τ : Fin t) (l : Fin h)
    (X : CWord (wl P) → Bool) :
    Function.update (pack (s := s) (m := m) cj aj zx zv u v br mc) (rU τ l) X =
      pack cj aj zx zv (Function.update u (τ, l) X) v br mc := by
  funext r
  rcases r with r | r | r | r | r | r | r | r
  any_goals rw [Function.update_of_ne (by simp [rU])]; rfl
  by_cases hr : r = (τ, l)
  · subst hr
    change Function.update (pack cj aj zx zv u v br mc : Dat s h m P t) (rU τ l) X (rU τ l) =
      Function.update u (τ, l) X (τ, l)
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (by simpa [rU] using hr)]
    exact (Function.update_of_ne hr X u).symm

theorem update_pack_v (cj aj zx zv u v br mc) (τ : Fin (t + 1)) (i : Fin s)
    (X : CWord (wl P) → Bool) :
    Function.update (pack (h := h) (m := m) cj aj zx zv u v br mc) (rV τ i) X =
      pack cj aj zx zv u (Function.update v (τ, i) X) br mc := by
  funext r
  rcases r with r | r | r | r | r | r | r | r
  any_goals rw [Function.update_of_ne (by simp [rV])]; rfl
  by_cases hr : r = (τ, i)
  · subst hr
    change Function.update (pack cj aj zx zv u v br mc : Dat s h m P t) (rV τ i) X (rV τ i) =
      Function.update v (τ, i) X (τ, i)
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (by simpa [rV] using hr)]
    exact (Function.update_of_ne hr X v).symm

theorem update_pack_coef (cj aj zx zv u v br mc) (X : CWord (wl P) → Bool) :
    Function.update (pack (s := s) (h := h) (m := m) (t := t) cj aj zx zv u v br mc) rCoef X =
      pack cj aj zx zv u v br (Function.update mc 0 X) := by
  funext r
  rcases r with r | r | r | r | r | r | r | r
  any_goals rw [Function.update_of_ne (by simp [rCoef, rMisc])]; rfl
  by_cases hr : r = 0
  · subst hr
    change Function.update (pack cj aj zx zv u v br mc : Dat s h m P t) rCoef X rCoef =
      Function.update mc 0 X 0
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (by simpa [rCoef, rMisc] using hr)]
    exact (Function.update_of_ne hr X mc).symm

theorem mulA_zv (τ : Fin (t + 1)) (i : Fin s) (cj aj zx zv u v br mc) :
    mulA g (rZx i) (rV τ i) (rZv τ i) (pack (h := h) (m := m) cj aj zx zv u v br mc) =
      pack cj aj zx (Function.update zv (τ, i) (cwAdd (wl P) (zv (τ, i)) (g (zx i) (v (τ, i)))))
        u v br mc := by
  rw [mulA, update_pack_zv, pack_rZv, pack_rZx, pack_rV]

/-- Loading a coefficient into the clear coefficient register, using it once and clearing it. -/
theorem xorA_coef_twice (w : CWord (wl P) → Bool) (cj aj zx zv u v br) :
    xorA rCoef w (pack (s := s) (h := h) (m := m) (t := t) cj aj zx zv u v br (zm P)) =
      pack cj aj zx zv u v br (Function.update (zm P) 0 w) := by
  rw [xorA, update_pack_coef, pack_rCoef]
  congr 2
  funext c
  simp [zeros]

theorem xorA_coef_clear (w : CWord (wl P) → Bool) (cj aj zx zv u v br) :
    xorA rCoef w (pack (s := s) (h := h) (m := m) (t := t) cj aj zx zv u v br
        (Function.update (zm P) 0 w)) =
      pack cj aj zx zv u v br (zm P) := by
  rw [xorA, update_pack_coef, pack_rCoef, Function.update_idem, Function.update_self]
  congr 1
  funext n c
  by_cases hn : n = 0
  · subst hn; simp [zeros]
  · simp [hn]

theorem triY_pack (w : CWord (wl P) → Bool) (τz : Fin (t + 1)) (i : Fin s) (τ : Fin t) (l : Fin h)
    (cj aj zx zv u v br) :
    (xorA rCoef w ∘ (mulA g rCoef (rZv τz i) (rU τ l) ∘ xorA rCoef w))
        (pack (m := m) cj aj zx zv u v br (zm P)) =
      pack cj aj zx zv (Function.update u (τ, l) (cwAdd (wl P) (u (τ, l)) (g w (zv (τz, i)))))
        v br (zm P) := by
  simp only [Function.comp]
  rw [xorA_coef_twice, mulA, update_pack_u, pack_rU, pack_rZv, pack_rCoef, Function.update_self,
    xorA_coef_clear]

theorem triX_pack (w : CWord (wl P) → Bool) (τ : Fin t) (l : Fin h) (τv : Fin (t + 1)) (i : Fin s)
    (cj aj zx zv u v br) :
    (xorA rCoef w ∘ (mulA g rCoef (rU τ l) (rV τv i) ∘ xorA rCoef w))
        (pack (m := m) cj aj zx zv u v br (zm P)) =
      pack cj aj zx zv u (Function.update v (τv, i) (cwAdd (wl P) (v (τv, i)) (g w (u (τ, l)))))
        br (zm P) := by
  simp only [Function.comp]
  rw [xorA_coef_twice, mulA, update_pack_v, pack_rV, pack_rU, pack_rCoef, Function.update_self,
    xorA_coef_clear]

theorem copy_pack (τv : Fin (t + 1)) (i : Fin s) (cj aj zx zv u v br mc) :
    xorA (rV τv i) (cj i) (pack (P := P) (h := h) (m := m) cj aj zx zv u v br mc) =
      pack cj aj zx zv u (Function.update v (τv, i) fun c => xor (v (τv, i) c) (cj i c)) br mc := by
  rw [xorA, update_pack_v, pack_rV]

/-! ### The three phases of a step on the data words -/

/-- **`Z v⁽τ⁾`** (`s` products): `(Z v)_i ← (Z v)_i ⊞ g(ẑ_i, v_i)`. -/
theorem phaseA (τ : Fin (t + 1)) (cj aj zx zv u v br mc) :
    (List.finRange s).foldl (fun wd i => mulA g (rZx i) (rV τ i) (rZv τ i) wd)
        (pack (h := h) (m := m) cj aj zx zv u v br mc) =
      pack cj aj zx (fun p => if p.1 = τ then cwAdd (wl P) (zv p) (g (zx p.2) (v (τ, p.2)))
        else zv p) u v br mc := by
  refine (List.foldl_hom (fun zv => pack (h := h) (m := m) cj aj zx zv u v br mc)
    (g₁ := fun zv i => Function.update zv (τ, i) (cwAdd (wl P) (zv (τ, i)) (g (zx i) (v (τ, i)))))
    (g₂ := fun wd i => mulA g (rZx i) (rV τ i) (rZv τ i) wd)
    (fun zv i => mulA_zv g τ i cj aj zx zv u v br mc)).trans ?_
  rw [foldl_upd_row τ _ (List.nodup_finRange s)
    (fun i acc => cwAdd (wl P) acc (g (zx i) (v (τ, i)))) zv]
  simp [List.mem_finRange]

variable (mem : ColMem k s h m P → Bool)

/-- **`Yᴴ Z v⁽τ⁾`** (`hs` products, each coefficient `Yᴴ_{li}` loaded and cleared):
`u_l ← u_l ⊞ g(Yᴴ_{li}, (Z v)_i)` for `i = 0, …, s - 1`. -/
theorem phaseB (τ : Fin t) (cj aj zx zv u v br) :
    (List.finRange h).foldl (fun wd l => (List.finRange s).foldl (fun wd i =>
        xorA rCoef (mWord mem (eY l i)) (mulA g rCoef (rZv τ.castSucc i) (rU τ l)
          (xorA rCoef (mWord mem (eY l i)) wd))) wd)
        (pack (m := m) cj aj zx zv u v br (zm P)) =
      pack cj aj zx zv (fun p => if p.1 = τ then (List.finRange s).foldl (fun acc i =>
        cwAdd (wl P) acc (g (mWord mem (eY p.2 i)) (zv (τ.castSucc, i)))) (u p) else u p)
        v br (zm P) := by
  have inner : ∀ (l : Fin h) (u : Fin t × Fin h → CWord (wl P) → Bool),
      (List.finRange s).foldl (fun wd i =>
        xorA rCoef (mWord mem (eY l i)) (mulA g rCoef (rZv τ.castSucc i) (rU τ l)
          (xorA rCoef (mWord mem (eY l i)) wd))) (pack (m := m) cj aj zx zv u v br (zm P)) =
      pack cj aj zx zv (Function.update u (τ, l) ((List.finRange s).foldl (fun acc i =>
        cwAdd (wl P) acc (g (mWord mem (eY l i)) (zv (τ.castSucc, i)))) (u (τ, l)))) v br
        (zm P) := by
    intro l u
    refine (List.foldl_hom (fun u => pack (m := m) cj aj zx zv u v br (zm P))
      (g₁ := fun u i => Function.update u (τ, l)
        (cwAdd (wl P) (u (τ, l)) (g (mWord mem (eY l i)) (zv (τ.castSucc, i)))))
      (g₂ := fun wd i => xorA rCoef (mWord mem (eY l i)) (mulA g rCoef (rZv τ.castSucc i) (rU τ l)
          (xorA rCoef (mWord mem (eY l i)) wd)))
      (fun u i => triY_pack g _ τ.castSucc i τ l cj aj zx zv u v br)).trans ?_
    rw [foldl_upd_same (List.finRange s) (τ, l)
      (fun i acc => cwAdd (wl P) acc (g (mWord mem (eY l i)) (zv (τ.castSucc, i)))) u]
  refine (List.foldl_hom (fun u => pack (m := m) cj aj zx zv u v br (zm P))
    (g₁ := fun u l => Function.update u (τ, l) ((List.finRange s).foldl (fun acc i =>
        cwAdd (wl P) acc (g (mWord mem (eY l i)) (zv (τ.castSucc, i)))) (u (τ, l))))
    (fun u l => inner l u)).trans ?_
  rw [foldl_upd_row τ _ (List.nodup_finRange h) (fun l acc => (List.finRange s).foldl (fun acc i =>
        cwAdd (wl P) acc (g (mWord mem (eY l i)) (zv (τ.castSucc, i)))) acc) u]
  simp [List.mem_finRange]

/-- **`v⁽τ+1⁾ = C_j + X (Yᴴ Z v⁽τ⁾)`** (the copy of `C_j`, then `sh` products, each coefficient
`X_{il}` loaded and cleared): `v_i ← C_{ij}`, then `v_i ← v_i ⊞ g(X_{il}, u_l)` for
`l = 0, …, h - 1`. -/
theorem phaseC (τ : Fin t) (cj aj zx zv u v br) :
    (List.finRange s).foldl (fun (wd : Dat s h m P t) i =>
        (List.finRange h).foldl (fun wd l =>
          xorA rCoef (mWord mem (eX i l)) (mulA g rCoef (rU τ l) (rV τ.succ i)
            (xorA rCoef (mWord mem (eX i l)) wd))) (xorA (rV τ.succ i) (wd (rCj i)) wd))
        (pack cj aj zx zv u v br (zm P)) =
      pack cj aj zx zv u (fun p => if p.1 = τ.succ then (List.finRange h).foldl (fun acc l =>
        cwAdd (wl P) acc (g (mWord mem (eX p.2 l)) (u (τ, l)))) (fun c => xor (v p c) (cj p.2 c))
        else v p) br (zm P) := by
  have inner : ∀ (i : Fin s) (v : Fin (t + 1) × Fin s → CWord (wl P) → Bool),
      (List.finRange h).foldl (fun wd l =>
          xorA rCoef (mWord mem (eX i l)) (mulA g rCoef (rU τ l) (rV τ.succ i)
            (xorA rCoef (mWord mem (eX i l)) wd)))
        (xorA (rV τ.succ i) ((pack cj aj zx zv u v br (zm P) : Dat s h m P t) (rCj i))
          (pack cj aj zx zv u v br (zm P))) =
      pack cj aj zx zv u (Function.update v (τ.succ, i) ((List.finRange h).foldl (fun acc l =>
        cwAdd (wl P) acc (g (mWord mem (eX i l)) (u (τ, l))))
          (fun c => xor (v (τ.succ, i) c) (cj i c)))) br (zm P) := by
    intro i v
    rw [pack_rCj, copy_pack]
    refine (List.foldl_hom (fun v => pack (m := m) cj aj zx zv u v br (zm P))
      (g₁ := fun v l => Function.update v (τ.succ, i)
        (cwAdd (wl P) (v (τ.succ, i)) (g (mWord mem (eX i l)) (u (τ, l)))))
      (g₂ := fun wd l => xorA rCoef (mWord mem (eX i l)) (mulA g rCoef (rU τ l) (rV τ.succ i)
          (xorA rCoef (mWord mem (eX i l)) wd)))
      (fun v l => triX_pack g _ τ l τ.succ i cj aj zx zv u v br)).trans ?_
    rw [foldl_upd_same (List.finRange h) (τ.succ, i)
      (fun l acc => cwAdd (wl P) acc (g (mWord mem (eX i l)) (u (τ, l)))), Function.update_idem,
      Function.update_self]
  refine (List.foldl_hom (fun v => pack (m := m) cj aj zx zv u v br (zm P))
    (g₁ := fun v i => Function.update v (τ.succ, i) ((List.finRange h).foldl (fun acc l =>
        cwAdd (wl P) acc (g (mWord mem (eX i l)) (u (τ, l))))
          (fun c => xor (v (τ.succ, i) c) (cj i c))))
    (fun v i => inner i v)).trans ?_
  rw [foldl_upd_row τ.succ _ (List.nodup_finRange s) (fun i acc => (List.finRange h).foldl
    (fun acc l => cwAdd (wl P) acc (g (mWord mem (eX i l)) (u (τ, l))))
      (fun c => xor (acc c) (cj i c))) v]
  simp [List.mem_finRange]

end Pack

/-! ### The invariant of the recurrence -/

section Inv

variable {b k s h m P t : ℕ} (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
  (mem : ColMem k s h m P → Bool) (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool)
  (lb : Fin b → Bool) (j : Fin k)

/-- The registers `Z v⁽τ'⁾` after `n` steps: written for `τ' < n`, zero otherwise. -/
def zvK (n : ℕ) : Fin (t + 1) × Fin s → CWord (wl P) → Bool := fun p =>
  if (p.1 : ℕ) < n then zvOf g (zxOf yph lb) (iterV g mem j (zxOf yph lb) p.1) p.2 else zw _

/-- The registers `Yᴴ Z v⁽τ'⁾` after `n` steps: written for `τ' < n`, zero otherwise. -/
def uK (n : ℕ) : Fin t × Fin h → CWord (wl P) → Bool := fun p =>
  if (p.1 : ℕ) < n then uOf g mem (zvOf g (zxOf yph lb) (iterV g mem j (zxOf yph lb) p.1)) p.2
  else zw _

/-- The registers `v⁽τ'⁾` after `n` steps: written for `τ' ≤ n`, zero otherwise. -/
def vK (n : ℕ) : Fin (t + 1) × Fin s → CWord (wl P) → Bool := fun p =>
  if (p.1 : ℕ) ≤ n then iterV g mem j (zxOf yph lb) p.1 p.2 else zw _

/-- **The data words after `n` steps of the recurrence**: `C_j`, `Ā_{:,j}`, `ẑ` loaded, the
iterates written so far, every other register (the row, the entry words and the coefficient
register) zero. -/
def Wk (n : ℕ) : Dat s h m P t :=
  pack (fun i => mWord mem (eC i j)) (fun a => mWord mem (eA a j)) (zxOf yph lb)
    (zvK g mem yph lb j n) (uK g mem yph lb j n) (vK g mem yph lb j n) (fun _ => zw _) (zm P)

/-- One step of the recurrence on the data words, as run by `stepT`. -/
def stepA (τ : Fin t) (wd : Dat s h m P t) : Dat s h m P t :=
  (List.finRange s).foldl (fun (wd : Dat s h m P t) i =>
      (List.finRange h).foldl (fun wd l =>
        xorA rCoef (mWord mem (eX i l)) (mulA g rCoef (rU τ l) (rV τ.succ i)
          (xorA rCoef (mWord mem (eX i l)) wd))) (xorA (rV τ.succ i) (wd (rCj i)) wd))
    ((List.finRange h).foldl (fun wd l => (List.finRange s).foldl (fun wd i =>
        xorA rCoef (mWord mem (eY l i)) (mulA g rCoef (rZv τ.castSucc i) (rU τ l)
          (xorA rCoef (mWord mem (eY l i)) wd))) wd)
      ((List.finRange s).foldl (fun wd i => mulA g (rZx i) (rV τ.castSucc i) (rZv τ.castSucc i) wd)
        wd))

theorem zvK_step (τ : Fin t) :
    (fun p : Fin (t + 1) × Fin s => if p.1 = τ.castSucc then
        cwAdd (wl P) (zvK g mem yph lb j τ p)
          (g (zxOf yph lb p.2) (vK g mem yph lb j τ (τ.castSucc, p.2)))
      else zvK g mem yph lb j τ p) = zvK g mem yph lb j ((τ : ℕ) + 1) := by
  funext ⟨τ', i⟩
  by_cases hτ : τ' = τ.castSucc
  · subst hτ; simp [zvK, vK, zvOf]
  · have hne : (τ' : ℕ) ≠ τ := fun e => hτ (Fin.ext (by simpa using e))
    have hiff : (τ' : ℕ) < τ + 1 ↔ (τ' : ℕ) < τ := by omega
    simp only [hτ, ite_false, zvK, hiff]

theorem uK_step (τ : Fin t) :
    (fun p : Fin t × Fin h => if p.1 = τ then (List.finRange s).foldl (fun acc i =>
        cwAdd (wl P) acc
          (g (mWord mem (eY p.2 i)) (zvK g mem yph lb j ((τ : ℕ) + 1) (τ.castSucc, i))))
        (uK g mem yph lb j τ p)
      else uK g mem yph lb j τ p) = uK g mem yph lb j ((τ : ℕ) + 1) := by
  funext ⟨τ', l⟩
  by_cases hτ : τ' = τ
  · subst hτ; simp [uK, zvK, uOf]
  · have hne : (τ' : ℕ) ≠ τ := fun e => hτ (Fin.ext e)
    have hiff : (τ' : ℕ) < τ + 1 ↔ (τ' : ℕ) < τ := by omega
    simp only [hτ, ite_false, uK, hiff]

theorem vK_step (τ : Fin t) :
    (fun p : Fin (t + 1) × Fin s => if p.1 = τ.succ then (List.finRange h).foldl (fun acc l =>
        cwAdd (wl P) acc (g (mWord mem (eX p.2 l)) (uK g mem yph lb j ((τ : ℕ) + 1) (τ, l))))
        (fun c => xor (vK g mem yph lb j τ p c) (mWord mem (eC p.2 j) c))
      else vK g mem yph lb j τ p) = vK g mem yph lb j ((τ : ℕ) + 1) := by
  funext ⟨τ', i⟩
  by_cases hτ : τ' = τ.succ
  · subst hτ; simp [vK, uK, iterV, vOf, zeros]
  · have hne : (τ' : ℕ) ≠ τ + 1 := fun e => hτ (Fin.ext (by simpa using e))
    have hiff : (τ' : ℕ) ≤ τ + 1 ↔ (τ' : ℕ) ≤ τ := by omega
    simp only [hτ, ite_false, vK, hiff]

/-- **One step of the recurrence** maps the words after `τ` steps to those after
`τ + 1` steps. -/
theorem stepA_Wk (τ : Fin t) :
    stepA g mem τ (Wk g mem yph lb j τ) = Wk (h := h) g mem yph lb j ((τ : ℕ) + 1) := by
  rw [stepA, Wk, phaseA, zvK_step, phaseB, uK_step, phaseC, vK_step]
  rfl

/-- The words after the phases are those after zero steps. -/
theorem phWords_eq_Wk : (phWords mem yph lb j : Dat s h m P t) = Wk g mem yph lb j 0 := by
  funext r
  rcases r with r | r | r | ⟨⟨_ | n, hn⟩, i⟩ | r | ⟨⟨_ | n, hn⟩, i⟩ | r | r
  all_goals simp [phWords, Wk, pack, zvK, uK, vK, iterV]

/-- **The `t` steps** of the recurrence from zero. -/
theorem foldl_stepA :
    (List.finRange t).foldl (fun wd τ => stepA g mem τ wd) (Wk (h := h) g mem yph lb j 0) =
      Wk g mem yph lb j t := by
  have key : ∀ n, n ≤ t → ((List.finRange t).take n).foldl (fun wd τ => stepA g mem τ wd)
      (Wk (h := h) g mem yph lb j 0) = Wk g mem yph lb j n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < t := by omega
      have hget : (List.finRange t)[n]? = some ⟨n, hn'⟩ := by simp [hn']
      rw [List.take_add_one, List.foldl_append, ih (by omega), hget]
      exact stepA_Wk g mem yph lb j ⟨n, hn'⟩
  have := key t le_rfl
  rwa [List.take_of_length_le (by simp)] at this

/-- **The final products** `w = Z v⁽ᵗ⁾` give the words `ldWords` of the classical stage. -/
theorem final_Wk :
    (List.finRange s).foldl
        (fun wd i => mulA g (rZx i) (rV (Fin.last t) i) (rZv (Fin.last t) i) wd)
        (Wk (h := h) g mem yph lb j t) = ldWords g mem yph t lb j := by
  rw [Wk, phaseA]
  funext r
  rcases r with r | r | r | ⟨τ', i⟩ | ⟨τ', l⟩ | ⟨τ', i⟩ | r | r
  any_goals rfl
  · by_cases hτ : τ' = Fin.last t
    · subst hτ; simp [pack, ldWords, zvK, vK, zvOf]
    · have hlt : (τ' : ℕ) < t := Fin.val_lt_last hτ
      simp [pack, ldWords, zvK, hτ, hlt]
  · simp [pack, ldWords, uK]
  · simp [pack, ldWords, vK, Fin.is_le]

end Inv

/-! ### The circuit of the recurrence -/

section Circuit

variable {b k s h m P t wM wR wP : ℕ} {mul : Circ (MW P wM)}
  {g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ} (mem : ColMem k s h m P → Bool)

/-- **One step** `stepT` of the recurrence acts by `stepA`. -/
theorem acts_stepT (hmul : MulSem mul g) (τ : Fin t) :
    Acts (MCirc.inst (stepT mul τ : TM b k s h m P t wM wR wP) mem) (stepA g mem τ) := by
  rw [stepT, inst_append', inst_append', inst_lift, inst_flatMap, inst_flatMap]
  simp only [inst_flatMap, inst_append', inst_lift]
  refine acts_congr (acts_append (acts_append
    (acts_flatMap _ _ _ fun i _ =>
      acts_mulT hmul (by simp [rZx, rV]) (by simp [rZx, rZv]) (by simp [rV, rZv]))
    (acts_flatMap _ _ _ fun l _ => acts_flatMap _ _ _ fun i _ =>
      acts_append (acts_append (acts_loadM mem _ _)
        (acts_mulT hmul (by simp [rCoef, rMisc, rZv]) (by simp [rCoef, rMisc, rU])
          (by simp [rZv, rU])))
        (acts_loadM mem _ _)))
    (acts_flatMap _ _ _ fun i _ => acts_append (acts_copyW (by simp [rCj, rV]))
      (acts_flatMap _ _ _ fun l _ =>
        acts_append (acts_append (acts_loadM mem _ _)
          (acts_mulT hmul (by simp [rCoef, rMisc, rU]) (by simp [rCoef, rMisc, rV])
            (by simp [rU, rV])))
          (acts_loadM mem _ _)))) fun wd => rfl

/-- **The recurrence** `recT`: the `t` steps, then the final products. -/
theorem acts_recT (hmul : MulSem mul g) :
    Acts (MCirc.inst (recT mul : TM b k s h m P t wM wR wP) mem) (fun wd =>
      (List.finRange s).foldl
        (fun wd i => mulA g (rZx i) (rV (Fin.last t) i) (rZv (Fin.last t) i) wd)
        ((List.finRange t).foldl (fun wd τ => stepA g mem τ wd) wd)) := by
  rw [recT, inst_append', inst_flatMap, inst_lift]
  exact acts_append (acts_flatMap _ _ _ fun τ _ => acts_stepT mem hmul τ)
    (acts_flatMap _ _ _ fun i _ =>
      acts_mulT hmul (by simp [rZx, rV]) (by simp [rZx, rZv]) (by simp [rV, rZv]))

end Circuit

end BRec

open BRec in
/-- **Block B (recurrence)** of Theorem F.1: after the phases, the `t` steps of
`v ← C_j + X(Yᴴ Z v)` from zero and the final products `w = Z v⁽ᵗ⁾` write the words `ldWords` on
every clean basis state. Each step writes `Z v⁽τ⁾`, `Yᴴ Z v⁽τ⁾` and `v⁽τ+1⁾` into fresh registers,
loading every coefficient from memory and clearing it after its single use (`stepA_Wk`); the only
semantic input is `MulSem`, on clean multiply scratch. -/
theorem Spec_B_rec_holds : Spec_B_rec := by
  intro b k s h m P t wM wR wP mul g yph mem hmul
  have hA := acts_recT (b := b) (t := t) (wR := wR) (wP := wP) mem hmul
  have hcol : ∀ p : Sm b k m, (MCirc.inst (recT mul : TM b k s h m P t wM wR wP) mem).eval *
      ket (mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (phWords mem yph p.1.1 p.1.2) (yph p.1.1) :
        Wire b s h m P t wM wR wP → Bool) =
      ket (mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (ldWords g mem yph t p.1.1 p.1.2)
        (yph p.1.1) : Wire b s h m P t wM wR wP → Bool) := by
    intro p
    rw [hA, phWords_eq_Wk g]
    beta_reduce
    rw [foldl_stepA, final_Wk]
  exact mul_basisCols_of_ket _ _ _ hcol

end LinearQuerySynthesis.Sec6.Col
