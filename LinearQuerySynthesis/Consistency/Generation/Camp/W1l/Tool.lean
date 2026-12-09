import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure

set_option autoImplicit false

/-!
# The machine toolkit of the template compiler

* Charges: `acc_le`, `cI_le` for names and values below `2^(Z+1)`; the register instructions `mv`, `mvi`,
  `opr`, `opi`, `rdA`, `wrA` (`*_run` by definition, `*_cost_le` at most `8 cB Z`).
* Frames: `KeepR` (registers below `BB` outside a set kept, arrays and tape unchanged), `Free` (a register a
  node at `(L, d)` may overwrite), and the transfer of `Rel`, `CtxAt`, `Fr`, `Win` (`*.of_frame`).
* The calls: `callN_spec`, `callZ_spec` (F1a), `callB_spec` (one instruction through B2), `rdVM_spec`,
  `setVM_spec`.
* The loop: `rep_spec` (an invariant indexed by the iteration, a charge per iteration).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

/-! ## Charges -/

theorem acc_le {a : ℕ} {x : ℤ} {Z : ℕ} (ha : a < 2 ^ (Z + 1)) (hx : x.natAbs < 2 ^ (Z + 1)) :
    acc a x ≤ cB Z := by
  have h1 := Nat.size_le.2 ha
  have h2 := Nat.size_le.2 hx
  unfold acc cB
  nlinarith

theorem cI_le {a b : ℤ} {Z : ℕ} (hZ : 1 ≤ Z) (ha : a.natAbs < 2 ^ (Z + 1)) (hb : b.natAbs < 2 ^ (Z + 1)) :
    cI a b ≤ 4 * cB Z := by
  have h1 := Nat.size_le.2 ha
  have h2 := Nat.size_le.2 hb
  unfold cI cN cB
  have : a.natAbs.size + b.natAbs.size + 1 ≤ 2 * (2 * Z + 1) := by omega
  nlinarith

theorem size_le_cB {n Z : ℕ} (h : n < 2 ^ (Z + 1)) : n.size ≤ cB Z := by
  have := Nat.size_le.2 h
  unfold cB; nlinarith

theorem lt_succ_pow {x Z : ℕ} (h : x < 2 ^ Z) : x < 2 ^ (Z + 1) := by
  rw [pow_succ]; omega

/-! ## States -/

@[simp] theorem sR_self (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).reg r = x  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, *]
theorem sR_ne (s : St) {r j : ℕ} (x : ℤ) (h : j ≠ r) : (s.setReg r x).reg j = s.reg j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, *]
@[simp] theorem sR_arr (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).arr = s.arr  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, *]
@[simp] theorem sR_out (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).out = s.out  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, *]
@[simp] theorem sA_reg : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr
@[simp] theorem sA_out : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr
@[simp] theorem sA_self : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self :=
  @_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self

/-! ## Register instructions -/

theorem mv_run (d x : ℕ) (s : St) :
    (mv d x).run s = ⟨s.setReg d (s.reg x), acc x (s.reg x) + acc d (s.reg x)⟩ := rfl

theorem mvi_run (d : ℕ) (k : ℤ) (s : St) : (mvi d k).run s = ⟨s.setReg d k, (k.natAbs.size + 1) + acc d k⟩ :=
  rfl

theorem opr_run (o : Op) (d x y : ℕ) (s : St) :
    (opr o d x y).run s = ⟨s.setReg d (o.app (s.reg x) (s.reg y)),
      acc x (s.reg x) + acc y (s.reg y) + cI (s.reg x) (s.reg y) + acc d (o.app (s.reg x) (s.reg y))⟩ := rfl

theorem opi_run (o : Op) (d x : ℕ) (k : ℤ) (s : St) :
    (opi o d x k).run s = ⟨s.setReg d (o.app (s.reg x) k),
      acc x (s.reg x) + (k.natAbs.size + 1) + cI (s.reg x) k + acc d (o.app (s.reg x) k)⟩ := rfl

theorem rdA_run (d A r : ℕ) (s : St) :
    (rdA d A r).run s = ⟨s.setReg d (s.arr A (s.reg r).toNat),
      acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.arr A (s.reg r).toNat)) +
        acc d (s.arr A (s.reg r).toNat)⟩ := rfl

theorem wrA_run (A r x : ℕ) (s : St) :
    (wrA A r x).run s = ⟨s.setArr A (s.reg r).toNat (s.reg x),
      acc x (s.reg x) + (acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.reg x)))⟩ := rfl

section Costs

variable {Z : ℕ}

theorem mv_cost_le {d x : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1))
    (hv : (s.reg x).natAbs < 2 ^ (Z + 1)) : ((mv d x).run s).cost ≤ 8 * cB Z := by
  rw [mv_run]; have := acc_le hx hv; have := acc_le hd hv; simp only; omega

theorem mvi_cost_le {d : ℕ} {k : ℤ} {s : St} (hd : d < 2 ^ (Z + 1)) (hk : k.natAbs < 2 ^ (Z + 1)) :
    ((mvi d k).run s).cost ≤ 8 * cB Z := by
  rw [mvi_run]; have := acc_le hd hk; have := size_le_cB hk; have := one_le_cB Z; simp only; omega

theorem opr_cost_le {o : Op} {d x y : ℕ} {s : St} (hZ : 1 ≤ Z) (hd : d < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1))
    (hy : y < 2 ^ (Z + 1)) (hvx : (s.reg x).natAbs < 2 ^ (Z + 1)) (hvy : (s.reg y).natAbs < 2 ^ (Z + 1))
    (hr : (o.app (s.reg x) (s.reg y)).natAbs < 2 ^ (Z + 1)) : ((opr o d x y).run s).cost ≤ 8 * cB Z := by
  rw [opr_run]
  have := acc_le hx hvx; have := acc_le hy hvy; have := acc_le hd hr; have := cI_le hZ hvx hvy
  simp only; omega

theorem opi_cost_le {o : Op} {d x : ℕ} {k : ℤ} {s : St} (hZ : 1 ≤ Z) (hd : d < 2 ^ (Z + 1))
    (hx : x < 2 ^ (Z + 1)) (hk : k.natAbs < 2 ^ (Z + 1)) (hvx : (s.reg x).natAbs < 2 ^ (Z + 1))
    (hr : (o.app (s.reg x) k).natAbs < 2 ^ (Z + 1)) : ((opi o d x k).run s).cost ≤ 8 * cB Z := by
  rw [opi_run]
  have := acc_le hx hvx; have := size_le_cB hk; have := acc_le hd hr; have := cI_le hZ hvx hk
  have := one_le_cB Z
  simp only; omega

theorem rdA_cost_le {d A r : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hA : A < 2 ^ (Z + 1)) (hr : r < 2 ^ (Z + 1))
    (hvr : (s.reg r).natAbs < 2 ^ (Z + 1)) (hv : (s.arr A (s.reg r).toNat).natAbs < 2 ^ (Z + 1)) :
    ((rdA d A r).run s).cost ≤ 8 * cB Z := by
  rw [rdA_run]
  have h1 : (s.reg r).toNat < 2 ^ (Z + 1) := by omega
  have := acc_le hr hvr; have := size_le_cB hA; have := acc_le h1 hv; have := acc_le hd hv
  simp only; omega

theorem wrA_cost_le {A r x : ℕ} {s : St} (hA : A < 2 ^ (Z + 1)) (hr : r < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1))
    (hvr : (s.reg r).natAbs < 2 ^ (Z + 1)) (hvx : (s.reg x).natAbs < 2 ^ (Z + 1)) :
    ((wrA A r x).run s).cost ≤ 8 * cB Z := by
  rw [wrA_run]
  have h1 : (s.reg r).toNat < 2 ^ (Z + 1) := by omega
  have := acc_le hx hvx; have := acc_le hr hvr; have := size_le_cB hA; have := acc_le h1 hvx
  simp only; omega

end Costs

/-! ## Frames -/

variable {Y : Lay} {F : Fx}

/-- **Registers below `BB` outside `Ch` kept, arrays and tape unchanged.** -/
def KeepR (Y : Lay) (Ch : ℕ → Prop) (s s' : St) : Prop :=
  (∀ j < Y.BB, ¬ Ch j → s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out

theorem KeepR.refl (Ch : ℕ → Prop) (s : St) : KeepR Y Ch s s := ⟨fun _ _ _ => rfl, rfl, rfl⟩

theorem KeepR.trans {C₁ C₂ : ℕ → Prop} {s s₁ s₂ : St} (h₁ : KeepR Y C₁ s s₁) (h₂ : KeepR Y C₂ s₁ s₂) :
    KeepR Y (fun j => C₁ j ∨ C₂ j) s s₂ :=
  ⟨fun j hj hc => by rw [h₂.1 j hj (fun h => hc (Or.inr h)), h₁.1 j hj (fun h => hc (Or.inl h))],
    by rw [h₂.2.1, h₁.2.1], by rw [h₂.2.2, h₁.2.2]⟩

theorem KeepR.mono {C C' : ℕ → Prop} {s s' : St} (h : KeepR Y C s s') (hC : ∀ j, C j → C' j) :
    KeepR Y C' s s' :=
  ⟨fun j hj hc => h.1 j hj (fun h' => hc (hC j h')), h.2.1, h.2.2⟩

theorem keepR_setReg (s : St) (r : ℕ) (x : ℤ) : KeepR Y (· = r) s (s.setReg r x) :=
  ⟨fun _ _ hc => sR_ne s x hc, rfl, rfl⟩

/-- **A register the node at context length `L` and depth `d` may overwrite**: from `b` on, not a loop
variable of the context, not a scratch register of a lower depth. -/
def Free (Y : Lay) (L d r : ℕ) : Prop :=
  Y.b ≤ r ∧ (∀ j < L, r ≠ Y.CB + j) ∧ ∀ j < 4 * d, r ≠ Y.SB + j

theorem free_S (Y : Lay) {L d i : ℕ} (hL : L ≤ Y.D) (hi : i < 4) : Free Y L d (Y.SB + 4 * d + i) := by
  refine ⟨by simp only [Lay.SB]; omega, fun j hj => ?_, fun j hj => by omega⟩
  simp only [Lay.SB, Lay.CB]; omega

theorem free_SR (Y : Lay) {L d : ℕ} (hL : L ≤ Y.D) : Free Y L d (Y.SR d) := free_S Y hL (i := 0) (by omega)
theorem free_SL (Y : Lay) {L d : ℕ} (hL : L ≤ Y.D) : Free Y L d (Y.SL d) := free_S Y hL (i := 1) (by omega)
theorem free_SC (Y : Lay) {L d : ℕ} (hL : L ≤ Y.D) : Free Y L d (Y.SC d) := free_S Y hL (i := 2) (by omega)
theorem free_ST (Y : Lay) {L d : ℕ} (hL : L ≤ Y.D) : Free Y L d (Y.ST d) := free_S Y hL (i := 3) (by omega)

theorem free_CB (Y : Lay) {L d : ℕ} (hL : L < Y.D) : Free Y L d (Y.CB + L) := by
  refine ⟨by simp only [Lay.CB]; omega, fun j hj => by omega, fun j hj => ?_⟩
  simp only [Lay.SB, Lay.CB]; omega

theorem free_mono {L L' d d' r : ℕ} (h : Free Y L d r) (hL : L' ≤ L) (hd : d' ≤ d) : Free Y L' d' r :=
  ⟨h.1, fun j hj => h.2.1 j (by omega), fun j hj => h.2.2 j (by omega)⟩

/-- **`Rel` is kept** when registers from `b + 8` on and arrays from `a` on change. -/
theorem Rel.of_frame {cs : CS} {s s' : St} {Ch : ℕ → Prop} (h : Rel Y F cs s)
    (hr : ∀ j < Y.BB, ¬ Ch j → s'.reg j = s.reg j) (ha : ∀ A < Y.a, s'.arr A = s.arr A)
    (hC : ∀ j, Ch j → Y.b + 8 ≤ j) (hb : 4 ≤ Y.b) (ha5 : 3 ≤ Y.a) (hga : Y.g + 2 + 2 * Y.T ≤ Y.a) :
    Rel Y F cs s' := by
  have hBB : Y.b + 8 ≤ Y.BB := by simp only [Lay.BB]; omega
  have kr : ∀ j < Y.b + 8, s'.reg j = s.reg j := fun j hj => hr j (by omega) (fun h' => by have := hC j h'; omega)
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

/-! ## Frames of nodes -/

theorem Fr.refl (L d : ℕ) (s : St) : Fr Y L d s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Fr.trans {L d : ℕ} {s s₁ s₂ : St} (h₁ : Fr Y L d s s₁) (h₂ : Fr Y L d s₁ s₂) : Fr Y L d s s₂ :=
  ⟨fun j hj => by rw [h₂.1 j hj, h₁.1 j hj], fun j hj => by rw [h₂.2.1 j hj, h₁.2.1 j hj],
    fun j hj => by rw [h₂.2.2.1 j hj, h₁.2.2.1 j hj],
    fun A hA h1 h2 => by rw [h₂.2.2.2 A hA h1 h2, h₁.2.2.2 A hA h1 h2]⟩

theorem Fr.mono {L L' d d' : ℕ} {s s' : St} (h : Fr Y L d s s') (hL : L' ≤ L) (hd : d' ≤ d) :
    Fr Y L' d' s s' :=
  ⟨h.1, fun j hj => h.2.1 j (by omega), fun j hj => h.2.2.1 j (by omega), fun A hA => h.2.2.2 A (by omega)⟩

/-- **A node frame from a register set and the arrays**: the changed registers below `BB` are free. -/
theorem fr_of {L d : ℕ} {Ch : ℕ → Prop} {s s' : St} (hL : L ≤ Y.D) (hd : d ≤ Y.D)
    (hr : ∀ j < Y.BB, ¬ Ch j → s'.reg j = s.reg j) (hC : ∀ j, Ch j → Free Y L d j)
    (ha : ∀ A < Y.a + d, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) : Fr Y L d s s' := by
  have hBB : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hCB : Y.CB = Y.b + 8 := rfl
  have hSB : Y.SB = Y.b + 8 + Y.D := rfl
  refine ⟨fun j hj => hr j (by omega) (fun h => by have := (hC j h).1; omega),
    fun j hj => hr _ (by omega) (fun h => (hC _ h).2.1 j hj rfl),
    fun j hj => hr _ (by omega) (fun h => (hC _ h).2.2 j hj rfl), ha⟩

theorem fr_of_keepR {L d : ℕ} {Ch : ℕ → Prop} {s s' : St} (hL : L ≤ Y.D) (hd : d ≤ Y.D)
    (h : KeepR Y Ch s s') (hC : ∀ j, Ch j → Free Y L d j) : Fr Y L d s s' :=
  fr_of hL hd h.1 hC (fun A _ _ _ => by rw [h.2.1])

theorem CtxAt.of_fr {L d : ℕ} {s s' : St} {ctx : List ℕ} (h : CtxAt s Y.CB ctx) (hl : ctx.length = L)
    (hf : Fr Y L d s s') : CtxAt s' Y.CB ctx :=
  fun i hi => by rw [hf.2.1 i (by omega)]; exact h i hi

theorem ctxAt_snoc {s : St} {ctx : List ℕ} {u : ℕ} (h : CtxAt s Y.CB ctx)
    (hu : s.reg (Y.CB + ctx.length) = u) : CtxAt s Y.CB (ctx ++ [u]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · rw [h i hi, List.getD_append _ _ _ _ hi]
  · subst hi; rw [hu, List.getD_append_right _ _ _ _ le_rfl]; simp

theorem Win.of_arr {W n n' : ℕ} {s s' : St} (h : s'.arr 1 = s.arr 1) : Win W n n' s s' :=
  fun x _ => by rw [h]

theorem Win.trans {W n n₁ n₂ : ℕ} {s s₁ s₂ : St} (h₁ : Win W n n₁ s s₁) (h₂ : Win W n₁ n₂ s₁ s₂)
    (hn : n ≤ n₁) (hn' : n₁ ≤ n₂) : Win W n n₂ s s₂ := by
  intro x hx
  have a : n * W ≤ n₁ * W := Nat.mul_le_mul_right _ hn
  have b : n₁ * W ≤ n₂ * W := Nat.mul_le_mul_right _ hn'
  rcases hx with hx | hx
  · rw [h₂ x (Or.inl (by omega)), h₁ x (Or.inl hx)]
  · rw [h₂ x (Or.inr hx), h₁ x (Or.inr (by omega))]

theorem tp_append (gs hs : List Gt) : tp F (gs ++ hs) = tp F gs ++ tp F hs := by
  simp only [tp, tapeOf]; split <;> simp [List.flatMap_append]

@[simp] theorem tp_nil : tp F [] = [] := by simp only [tp, tapeOf]; split <;> rfl


/-! ## Loading registers -/

theorem ldN_run (B : ℕ) : ∀ (xs : List ℕ) (o : ℕ) (s : St), (∀ x ∈ xs, x < B) →
    (∀ j, (j < B + o ∨ B + o + xs.length ≤ j) → ((ldN B xs o).run s).val.reg j = s.reg j) ∧
    ((ldN B xs o).run s).val.arr = s.arr ∧ ((ldN B xs o).run s).val.out = s.out ∧
    ∀ t (ht : t < xs.length), ((ldN B xs o).run s).val.reg (B + o + t) = s.reg xs[t]
  | [], o, s, _ => ⟨fun _ _ => rfl, rfl, rfl, fun t ht => by simp at ht⟩
  | x :: xs, o, s, h => by
    have hx : x < B := h x (by simp)
    have hxs : ∀ y ∈ xs, y < B := fun y hy => h y (by simp [hy])
    obtain ⟨i1, i2, i3, i4⟩ := ldN_run B xs (o + 1) (s.setReg (B + o) (s.reg x)) hxs
    have e : ((ldN B (x :: xs) o).run s).val = ((ldN B xs (o + 1)).run (s.setReg (B + o) (s.reg x))).val := rfl
    rw [e]
    refine ⟨fun j hj => ?_, i2, i3, fun t ht => ?_⟩
    · simp only [List.length_cons] at hj
      rw [i1 j (by omega), sR_ne _ _ (by omega)]
    · rcases t with _ | t
      · rw [i1 _ (Or.inl (by omega))]; simp
      · simp only [List.length_cons] at ht
        have hm : xs[t] < B := hxs _ (List.getElem_mem _)
        rw [show B + o + (t + 1) = B + (o + 1) + t by omega, i4 t (by omega), sR_ne _ _ (by omega)]
        simp

theorem ldN_cost {Z B : ℕ} : ∀ (xs : List ℕ) (o : ℕ) (s : St), (∀ x ∈ xs, x < B) →
    B + o + xs.length < 2 ^ (Z + 1) → (∀ x ∈ xs, (s.reg x).natAbs < 2 ^ (Z + 1)) →
    ((ldN B xs o).run s).cost ≤ xs.length * (8 * cB Z)
  | [], _, _, _, _, _ => by simp [ldN]
  | x :: xs, o, s, h, hB, hv => by
    have hx : x < B := h x (by simp)
    have hxs : ∀ y ∈ xs, y < B := fun y hy => h y (by simp [hy])
    simp only [List.length_cons] at hB ⊢
    rw [ldN, run_seq_cost]
    have c1 := mv_cost_le (s := s) (d := B + o) (x := x) (by omega) (by omega) (hv x (by simp))
    have c2 := ldN_cost (Z := Z) xs (o + 1) ((mv (B + o) x).run s).val hxs (by omega) (fun y hy => by
      rw [mv_run]; simp only
      rw [sR_ne _ _ (by have := hxs y hy; omega)]; exact hv y (by simp [hy]))
    rw [Nat.succ_mul]; omega

/-! ## The calls -/

variable {KN KZ KB : ℕ}

theorem callN_spec (H : Hyp Y F KN KZ KB) {L : ℕ} (e : NE) {r : ℕ} {ctx : List ℕ} {s : St}
    (hL : L ≤ Y.D) (hctx : ctx.length = L) (he : e.Lt F.E ctx F.Z) (hsz : szNE e ≤ Y.D)
    (henv : EnvAt s Y.g Y.T F.E) (hc : CtxAt s Y.CB ctx) (hr : r < Y.BB) :
    KeepR Y (· = r) s ((Y.callN L e r).run s).val ∧
      ((Y.callN L e r).run s).val.reg r = (e.eval F.E ctx : ℤ) ∧
      ((Y.callN L e r).run s).cost ≤ (e.evalC F.E ctx).cost + (2 * KN * szNE e + 8) * cB F.Z := by
  have hfr := H.fr
  have hBB' : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hBB : Y.CB + L ≤ Y.BB := by simp only [Lay.CB]; omega
  have hga : Y.g + 2 + 2 * Y.T ≤ Y.AA := by have := H.ga; simp only [Lay.AA]; omega
  obtain ⟨⟨h1, h2, h3, h4⟩, hcost⟩ := H.pn Y.g Y.T L e Y.CB Y.BB Y.AA hBB hga (by have := H.g3; omega)
    F.Z F.E ctx hctx hfr he s ⟨henv, hc⟩
  rw [NE.evalC_val] at h1
  have hv : e.eval F.E ctx < 2 ^ F.Z := NE.lt_root he
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hc2 := mv_cost_le (Z := F.Z) (s := ((Y.PN Y.g Y.T L e Y.CB Y.BB Y.AA).run s).val) (d := r) (x := Y.BB)
    (by omega) (by omega) (by rw [h1, Int.natAbs_natCast]; omega)
  have hs : (neSz e).size ≤ cB F.Z := size_le_cB (lt_succ_pow (by have := neSz_le e; omega))
  have hm : KN * neSz e * (cB F.Z + (neSz e).size) ≤ 2 * KN * szNE e * cB F.Z := by
    have := neSz_le e
    calc KN * neSz e * (cB F.Z + (neSz e).size) ≤ KN * szNE e * (cB F.Z + cB F.Z) := by gcongr
      _ = 2 * KN * szNE e * cB F.Z := by ring
  have hx : (2 * KN * szNE e + 8) * cB F.Z = 2 * KN * szNE e * cB F.Z + 8 * cB F.Z := by ring
  refine ⟨⟨fun j hj hne => ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Lay.callN, run_seq_val, mv_run]; rw [sR_ne _ _ hne, h2 j hj]
  · simp only [Lay.callN, run_seq_val, mv_run, sR_arr]; exact h3
  · simp only [Lay.callN, run_seq_val, mv_run, sR_out]; exact h4
  · simp only [Lay.callN, run_seq_val, mv_run, sR_self]; exact h1
  · rw [Lay.callN, run_seq_cost]; simp only at hcost; omega

theorem callZ_spec (H : Hyp Y F KN KZ KB) {L : ℕ} (e : ZE) {r : ℕ} {ctx : List ℕ} {s : St}
    (hL : L ≤ Y.D) (hctx : ctx.length = L) (he : e.Lt F.E ctx F.Z) (hsz : szZE e ≤ Y.D)
    (henv : EnvAt s Y.g Y.T F.E) (hc : CtxAt s Y.CB ctx) (hr : r < Y.BB) :
    KeepR Y (· = r) s ((Y.callZ L e r).run s).val ∧
      ((Y.callZ L e r).run s).val.reg r = e.eval F.E ctx ∧
      ((Y.callZ L e r).run s).cost ≤ (e.evalC F.E ctx).cost + (2 * KZ * szZE e + 8) * cB F.Z := by
  have hfr := H.fr
  have hBB' : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hBB : Y.CB + L ≤ Y.BB := by simp only [Lay.CB]; omega
  have hga : Y.g + 2 + 2 * Y.T ≤ Y.AA := by have := H.ga; simp only [Lay.AA]; omega
  obtain ⟨⟨h1, h2, h3, h4⟩, hcost⟩ := H.pz Y.g Y.T L e Y.CB Y.BB Y.AA hBB hga (by have := H.g3; omega)
    F.Z F.E ctx hctx hfr he s ⟨henv, hc⟩
  rw [ZE.evalC_val] at h1
  have hv : (e.eval F.E ctx).natAbs < 2 ^ F.Z := ZE.lt_root he
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hc2 := mv_cost_le (Z := F.Z) (s := ((Y.PZ Y.g Y.T L e Y.CB Y.BB Y.AA).run s).val) (d := r) (x := Y.BB)
    (by omega) (by omega) (by rw [h1]; omega)
  have hs : (zeSz e).size ≤ cB F.Z := size_le_cB (lt_succ_pow (by have := zeSz_le e; omega))
  have hm : KZ * zeSz e * (cB F.Z + (zeSz e).size) ≤ 2 * KZ * szZE e * cB F.Z := by
    have := zeSz_le e
    calc KZ * zeSz e * (cB F.Z + (zeSz e).size) ≤ KZ * szZE e * (cB F.Z + cB F.Z) := by gcongr
      _ = 2 * KZ * szZE e * cB F.Z := by ring
  have hx : (2 * KZ * szZE e + 8) * cB F.Z = 2 * KZ * szZE e * cB F.Z + 8 * cB F.Z := by ring
  refine ⟨⟨fun j hj hne => ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Lay.callZ, run_seq_val, mv_run]; rw [sR_ne _ _ hne, h2 j hj]
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_arr]; exact h3
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_out]; exact h4
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_self]; exact h1
  · rw [Lay.callZ, run_seq_cost]; simp only at hcost; omega

end F1bW1l

end IBC

end LinearQuerySynthesis

