import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks

set_option autoImplicit false

/-!
* lists of compile steps: `foldS_append`, `tapeOf_append`, the per-template cost `costF` and its relation
 to `stepsCostM` (`costF_eq`), `stepsCostM_add`;
* the loop with a ghost (`rep_ghost`): iteration `i` (counting down) moves the ghost by `f i` and costs
 `B i a`;
* register instructions as triples with an explicit final state (`tr_movR`, `tr_opR`, `tr_opI`,
 `tr_movI`) and the sum of registers into one register (`sumR`);
* `mstep` and **`stepsP_spec`**: a list of F1b steps (`F1bStmtT'`, Kit's `step_triple`), each after
 setting its shift register `b + 7 = 71`, run from the compile state `σ` to `foldS … σ`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1v

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin
open W1k

/-! ### Lists of steps -/

theorem foldS_append (W z0 z1 : ℕ) : ∀ (l₁ l₂ : List Step) (σ : CSt),
    foldS W z0 z1 (l₁ ++ l₂) σ =
      ((foldS W z0 z1 l₁ σ).1 ++ (foldS W z0 z1 l₂ (foldS W z0 z1 l₁ σ).2).1,
        (foldS W z0 z1 l₂ (foldS W z0 z1 l₁ σ).2).2)
  | [], l₂, σ => by simp [foldS]
  | st :: l₁, l₂, ⟨k, R, vm, t, nv⟩ => by
    simp only [List.cons_append, foldS]
    rw [foldS_append W z0 z1 l₁ l₂]
    simp only [List.append_assoc]

theorem foldS_cons (W z0 z1 : ℕ) (st : Step) (l : List Step) (σ : CSt) :
    foldS W z0 z1 (st :: l) σ =
      ((foldS W z0 z1 [st] σ).1 ++ (foldS W z0 z1 l (foldS W z0 z1 [st] σ).2).1,
        (foldS W z0 z1 l (foldS W z0 z1 [st] σ).2).2) :=
  foldS_append W z0 z1 [st] l σ

theorem foldS_nil (W z0 z1 : ℕ) (σ : CSt) : foldS W z0 z1 [] σ = ([], σ) := rfl

theorem tapeOf_append (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (a b : List Gt) :
    tapeOf e v kr B tab (a ++ b) = tapeOf e v kr B tab a ++ tapeOf e v kr B tab b  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append, *]


/-- The counters of a compile state: the gate counter and the instruction counter times `W + 1`. -/
def Phi (W : ℕ) (σ : CSt) : ℕ := σ.1 + σ.2.2.2.2 * (W + 1)

/--  **The cost of a list of steps as `F1bStmtT'` charges it** at constant `K` and multiplier `m`. -/
def costF (W z0 z1 K m : ℕ) : List Step → CSt → ℕ
  | [], _ => 0
  | st :: l, σ =>
    (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
      K * (RT.XP.ob st.2.1 [] st.1 +
        (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
        ((stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length + 1) *
          (W + 1)) * m + costF W z0 z1 K m l (foldS W z0 z1 [st] σ).2

theorem costF_append (W z0 z1 K m : ℕ) : ∀ (l₁ l₂ : List Step) (σ : CSt),
    costF W z0 z1 K m (l₁ ++ l₂) σ = costF W z0 z1 K m l₁ σ + costF W z0 z1 K m l₂ (foldS W z0 z1 l₁ σ).2
  | [], l₂, σ => by simp [costF, foldS]
  | st :: l₁, l₂, σ => by
    simp only [List.cons_append, costF]
    rw [costF_append W z0 z1 K m l₁ l₂, foldS_cons W z0 z1 st l₁ σ]
    dsimp only
    omega

/-- One step advances the counters by its gates and instructions. -/
theorem Phi_one (W z0 z1 : ℕ) (st : Step) (σ : CSt) :
    Phi W (foldS W z0 z1 [st] σ).2 = Phi W σ +
      ((stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
        (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length * (W + 1)) := by
  rw [foldS_one, stepC_val]
  obtain ⟨k, R, vm, t, nv⟩ := σ
  simp only [Phi, Step.xs]
  ring

/-- **`costF` is `stepsCostM` plus the counter advance.** -/
theorem costF_eq (W z0 z1 K m : ℕ) : ∀ (l : List Step) (σ : CSt),
    costF W z0 z1 K m l σ + K * m * Phi W σ =
      stepsCostM W z0 z1 (K * m) l σ + K * m * Phi W (foldS W z0 z1 l σ).2
  | [], σ => by simp [costF, stepsCostM, foldS]
  | st :: l, σ => by
    have ih := costF_eq W z0 z1 K m l (foldS W z0 z1 [st] σ).2
    have hP := Phi_one W z0 z1 st σ
    rw [foldS_cons W z0 z1 st l σ]
    simp only [costF, stepsCostM]
    rw [hP] at ih
    generalize (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2) = c at ih ⊢
    nlinarith [ih]

/-- The traffic term of `stepsCostM`, independent of the compile state. -/
def obSum (W : ℕ) (l : List Step) : ℕ := (l.map fun st => RT.XP.ob st.2.1 [] st.1 + W + 1).sum

theorem stepsCostM_add (W z0 z1 m m' : ℕ) : ∀ (l : List Step) (σ : CSt),
    stepsCostM W z0 z1 (m + m') l σ = stepsCostM W z0 z1 m l σ + obSum W l * m'
  | [], σ => by simp [stepsCostM, obSum]
  | st :: l, σ => by
    simp only [stepsCostM, obSum, List.map_cons, List.sum_cons]
    rw [stepsCostM_add W z0 z1 m m' l]
    simp only [obSum]
    ring

theorem stepsCostM_mono (W z0 z1 : ℕ) {m m' : ℕ} (h : m ≤ m') (l : List Step) (σ : CSt) :
    stepsCostM W z0 z1 m l σ ≤ stepsCostM W z0 z1 m' l σ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [stepsCostM_add]
  omega

theorem length_le_obSum (W : ℕ) : ∀ l : List Step, l.length ≤ obSum W l
  | [] => le_rfl
  | st :: l => by
    have := length_le_obSum W l
    simp only [obSum, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

/-! ### The loop with a ghost -/

/-- The ghost after `m` iterations (counting down). -/
def ghF {α : Type} (f : ℕ → α → α) : ℕ → α → α
  | 0, a => a
  | i + 1, a => ghF f i (f i a)

/-- The summed bounds along the ghost. -/
def ghG {α : Type} (f : ℕ → α → α) (B : ℕ → α → ℕ) : ℕ → α → ℕ
  | 0, _ => 0
  | i + 1, a => B i a + ghG f B i (f i a)

theorem iter_ghost {α : Type} (body : St → Cnt St) (c : ℕ) (I : ℕ → α → St → Prop) (f : ℕ → α → α)
    (B : ℕ → α → ℕ) (hstep : ∀ i a s, I (i + 1) a s → I i (f i a) (body s).val ∧ (body s).cost ≤ B i a) :
    ∀ (m : ℕ) (a : α) (s : St), I m a s →
      I 0 (ghF f m a) (iter body c m s).val ∧ (iter body c m s).cost ≤ m * c + ghG f B m a
  | 0, a, s, h => ⟨h, by simp [iter]⟩
  | m + 1, a, s, h => by
    obtain ⟨h1, h2⟩ := hstep m a s h
    obtain ⟨i1, i2⟩ := iter_ghost body c I f B hstep m (f m a) _ h1
    refine ⟨by rw [iter_succ_val]; exact i1, ?_⟩
    rw [iter_succ_cost, Nat.succ_mul]
    simp only [ghG]
    omega

/-- **The repetition with a ghost**: iteration `i` (counting down) moves the ghost by `f i` and costs at most
`B i a`. -/
theorem rep_ghost {α : Type} {x : ℕ} {body : Prog} (I : ℕ → α → St → Prop) (f : ℕ → α → α)
    (B : ℕ → α → ℕ) (hstep : ∀ i a s, I (i + 1) a s → I i (f i a) (body.run s).val ∧ (body.run s).cost ≤ B i a)
    (m : ℕ) (a : α) :
    Triple (fun s => I m a s ∧ s.reg x = m) (.rep (.reg x) body) (fun _ s' => I 0 (ghF f m a) s')
      (acc x m + 1 + (m * cN m 1 + ghG f B m a)) := by
  rintro s ⟨hI, hx⟩
  have hv : (Arg.reg x).val s = m := hx
  have hm : ((Arg.reg x).val s).toNat = m := by rw [hv]; simp
  have h := iter_ghost body.run (cN m 1) I f B hstep m a s hI
  refine ⟨?_, ?_⟩
  · rw [run_rep_val, hm]; exact h.1
  · rw [run_rep_cost, hm]
    have hc : (Arg.reg x).cost s = acc x m := by simp only [Arg.cost, hx]
    rw [hc]
    have := h.2
    omega

/-! ### Register instructions -/


theorem setReg_ne (s : St) {r j : ℕ} (x : ℤ) (h : j ≠ r) : (s.setReg r x).reg j = s.reg j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, *]

@[simp] theorem setReg_eq (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).reg r = x  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, *]

@[simp] theorem setReg_arr (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).arr = s.arr  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, *]

@[simp] theorem setReg_out (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).out = s.out  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, *]

theorem setReg_self (s : St) (r : ℕ) : s.setReg r (s.reg r) = s := by
  cases s; simp [St.setReg]

theorem setReg_setReg (s : St) (r : ℕ) (x y : ℤ) : (s.setReg r x).setReg r y = s.setReg r y  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.B1a.set_set, *]

theorem natAbs_lt {x : ℕ} {Z : ℕ} (h : x < 2 ^ Z) : ((x : ℤ)).natAbs < 2 ^ Z  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1y.natAbs_cast_lt, *]

theorem ins_cost_le {Z : ℕ} : 3 * (2 * Z + 1) + cB Z ≤ 2 * cB Z := by
  have := cB_ge Z; omega

theorem tr_movR (d x Z : ℕ) (hd : d < 2 ^ Z) (hx : x < 2 ^ Z) :
    Triple (fun s => (s.reg x).natAbs < 2 ^ Z) (.ins (.mov (.reg d) (.reg x)))
      (fun s s' => s' = s.setReg d (s.reg x)) (2 * cB Z) := by
  intro s hs
  refine ⟨rfl, ?_⟩
  show acc x (s.reg x) + acc d (s.reg x) ≤ _
  have a1 := acc_le' hx hs
  have a2 := acc_le' hd hs
  have := @ins_cost_le Z
  omega

theorem tr_movI (d Z : ℕ) (k : ℤ) (hd : d < 2 ^ Z) (hk : k.natAbs < 2 ^ Z) :
    Triple (fun _ => True) (.ins (.mov (.reg d) (.imm k)))
      (fun s s' => s' = s.setReg d k) (2 * cB Z) := by
  intro s _
  refine ⟨rfl, ?_⟩
  show (k.natAbs.size + 1) + acc d k ≤ _
  have a1 := Nat.size_le.2 hk
  have a2 := acc_le' hd hk
  have := @ins_cost_le Z
  omega

theorem tr_opR (o : Op) (d x y Z : ℕ) (hd : d < 2 ^ Z) (hx : x < 2 ^ Z) (hy : y < 2 ^ Z) :
    Triple (fun s => (s.reg x).natAbs < 2 ^ Z ∧ (s.reg y).natAbs < 2 ^ Z ∧
        (o.app (s.reg x) (s.reg y)).natAbs < 2 ^ Z) (.ins (.op o (.reg d) (.reg x) (.reg y)))
      (fun s s' => s' = s.setReg d (o.app (s.reg x) (s.reg y))) (2 * cB Z) := by
  rintro s ⟨h1, h2, h3⟩
  refine ⟨rfl, ?_⟩
  show acc x (s.reg x) + acc y (s.reg y) + cI (s.reg x) (s.reg y) + acc d (o.app (s.reg x) (s.reg y)) ≤ _
  have a1 := acc_le' hx h1
  have a2 := acc_le' hy h2
  have a3 := acc_le' hd h3
  have a4 : cI (s.reg x) (s.reg y) ≤ cB Z := cN_le_cB h1 h2
  have := @ins_cost_le Z
  omega

theorem tr_opI (o : Op) (d x Z : ℕ) (k : ℤ) (hd : d < 2 ^ Z) (hx : x < 2 ^ Z) (hk : k.natAbs < 2 ^ Z) :
    Triple (fun s => (s.reg x).natAbs < 2 ^ Z ∧ (o.app (s.reg x) k).natAbs < 2 ^ Z)
      (.ins (.op o (.reg d) (.reg x) (.imm k)))
      (fun s s' => s' = s.setReg d (o.app (s.reg x) k)) (2 * cB Z) := by
  rintro s ⟨h1, h3⟩
  refine ⟨rfl, ?_⟩
  show acc x (s.reg x) + (k.natAbs.size + 1) + cI (s.reg x) k + acc d (o.app (s.reg x) k) ≤ _
  have a1 := acc_le' hx h1
  have a2 := Nat.size_le.2 hk
  have a3 := acc_le' hd h3
  have a4 : cI (s.reg x) k ≤ cB Z := cN_le_cB h1 hk
  have := @ins_cost_le Z
  omega

/-- Sequencing two programs with explicit final states. -/
theorem Triple.seqEq {pre pre₂ : St → Prop} {P Q : Prog} {F G : St → St} {T₁ T₂ : ℕ}
    (h₁ : Triple pre P (fun s s' => s' = F s) T₁) (hm : ∀ s, pre s → pre₂ (F s))
    (h₂ : Triple pre₂ Q (fun s s' => s' = G s) T₂) :
    Triple pre (.seq P Q) (fun s s' => s' = G (F s)) (T₁ + T₂) :=
  Triple.seq h₁ (fun s s' hs e => e ▸ hm s hs) h₂ (fun s s' s'' _ e1 e2 => by rw [e2, e1])

/-! ### The sum of registers into one register -/

/-- `d := d + x` for each `x` in turn. -/
def addsP (d : ℕ) : List ℕ → Prog
  | [] => .skip
  | x :: xs => .seq (.ins (.op .add (.reg d) (.reg d) (.reg x))) (addsP d xs)

/-- `d := x₀ + x₁ + …`. -/
def sumR (d : ℕ) : List ℕ → Prog
  | [] => .skip
  | x :: xs => .seq (.ins (.mov (.reg d) (.reg x))) (addsP d xs)

/-- The natural value of a register. -/
def rN (s : St) (x : ℕ) : ℕ := (s.reg x).toNat

theorem addsP_run (d Z : ℕ) (hd : d < 2 ^ Z) : ∀ (xs : List ℕ) (s : St) (a : ℕ), s.reg d = a →
    (∀ x ∈ xs, x ≠ d ∧ x < 2 ^ Z ∧ 0 ≤ s.reg x) → a + (xs.map (rN s)).sum < 2 ^ Z →
    ((addsP d xs).run s).val = s.setReg d ((a + (xs.map (rN s)).sum : ℕ) : ℤ) ∧
      ((addsP d xs).run s).cost ≤ xs.length * (2 * cB Z)
  | [], s, a, ha, _, _ => by
    refine ⟨?_, by simp [addsP]⟩
    simp only [addsP, run_skip, List.map_nil, List.sum_nil, Nat.add_zero]
    rw [← ha, setReg_self]; rfl
  | x :: xs, s, a, ha, hx, hlt => by
    obtain ⟨hxd, hxZ, hx0⟩ := hx x (List.mem_cons_self ..)
    have hsum : a + (s.reg x).toNat + (xs.map (rN s)).sum < 2 ^ Z := by
      rw [List.map_cons, List.sum_cons] at hlt; change a + ((s.reg x).toNat + _) < _ at hlt; omega
    set s1 := s.setReg d ((a + (s.reg x).toNat : ℕ) : ℤ) with hs1
    have hmap : xs.map (rN s1) = xs.map (rN s) := by
      apply List.map_congr_left
      intro y hy
      have := (hx y (List.mem_cons_of_mem _ hy)).1
      simp only [rN, hs1, setReg_ne _ _ this]
    have ih := addsP_run d Z hd xs s1 (a + (s.reg x).toNat) (by rw [hs1, setReg_eq])
      (fun y hy => by
        obtain ⟨h1, h2, h3⟩ := hx y (List.mem_cons_of_mem _ hy)
        exact ⟨h1, h2, by simp only [hs1, setReg_ne _ _ h1]; exact h3⟩)
      (by rw [hmap]; exact hsum)
    rw [hmap] at ih
    have e1 : ((Prog.ins (.op .add (.reg d) (.reg d) (.reg x))).run s).val = s1 := by
      have : s.reg d + s.reg x = ((a + (s.reg x).toNat : ℕ) : ℤ) := by rw [ha]; push_cast; omega
      show s.setReg d (s.reg d + s.reg x) = _
      rw [this]
    have e2 : ((Prog.ins (.op .add (.reg d) (.reg d) (.reg x))).run s).cost =
        acc d (s.reg d) + acc x (s.reg x) + cI (s.reg d) (s.reg x) + acc d (s.reg d + s.reg x) := rfl
    have hxa : (s.reg x).natAbs < 2 ^ Z := by omega
    have hda : (s.reg d).natAbs < 2 ^ Z := by rw [ha]; simp; omega
    have hsa : (s.reg d + s.reg x).natAbs < 2 ^ Z := by rw [ha]; omega
    have c1 := acc_le' hd hda
    have c2 := acc_le' hxZ hxa
    have c3 := acc_le' hd hsa
    have c4 : cI (s.reg d) (s.reg x) ≤ cB Z := cN_le_cB hda hxa
    have := @ins_cost_le Z
    refine ⟨?_, ?_⟩
    · rw [addsP, run_seq_val, e1]
      rw [ih.1, hs1, setReg_setReg]
      simp only [List.map_cons, List.sum_cons, rN]
      congr 2
      omega
    · rw [addsP, run_seq_cost, e1, e2]
      have := ih.2
      simp only [List.length_cons]
      nlinarith

/-- **The sum of registers into register `d`.** -/
theorem sumR_run (d Z : ℕ) (hd : d < 2 ^ Z) (x : ℕ) (xs : List ℕ) (s : St)
    (hx : ∀ y ∈ x :: xs, y ≠ d ∧ y < 2 ^ Z ∧ 0 ≤ s.reg y) (hlt : ((x :: xs).map (rN s)).sum < 2 ^ Z) :
    ((sumR d (x :: xs)).run s).val = s.setReg d ((((x :: xs).map (rN s)).sum : ℕ) : ℤ) ∧
      ((sumR d (x :: xs)).run s).cost ≤ (x :: xs).length * (2 * cB Z) := by
  obtain ⟨hxd, hxZ, hx0⟩ := hx x (List.mem_cons_self ..)
  set s1 := s.setReg d (s.reg x) with hs1
  have hmap : xs.map (rN s1) = xs.map (rN s) := by
    apply List.map_congr_left
    intro y hy
    have := (hx y (List.mem_cons_of_mem _ hy)).1
    simp only [rN, hs1, setReg_ne _ _ this]
  have hsum : (s.reg x).toNat + (xs.map (rN s)).sum < 2 ^ Z := by
    rw [List.map_cons, List.sum_cons] at hlt; exact hlt
  have ih := addsP_run d Z hd xs s1 (s.reg x).toNat (by rw [hs1, setReg_eq]; omega)
    (fun y hy => by
      obtain ⟨h1, h2, h3⟩ := hx y (List.mem_cons_of_mem _ hy)
      exact ⟨h1, h2, by simp only [hs1, setReg_ne _ _ h1]; exact h3⟩)
    (by rw [hmap]; exact hsum)
  rw [hmap] at ih
  have hxa : (s.reg x).natAbs < 2 ^ Z := by omega
  have c1 := acc_le' hxZ hxa
  have c2 := acc_le' hd hxa
  have := @ins_cost_le Z
  refine ⟨?_, ?_⟩
  · rw [sumR, run_seq_val]
    show ((addsP d xs).run s1).val = _
    rw [ih.1, hs1, setReg_setReg]
    simp only [List.map_cons, List.sum_cons, rN]
  · rw [sumR, run_seq_cost]
    show acc x (s.reg x) + acc d (s.reg x) + ((addsP d xs).run s1).cost ≤ _
    have := ih.2
    simp only [List.length_cons]
    nlinarith

/-! ### Frames -/

theorem ECtx_setReg {Z : ℕ} {s : St} {v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {d : ℕ} (hd : 4 ≤ d) (x : ℤ)
    (h : ECtx Z s v kr B tab e) : ECtx Z (s.setReg d x) v kr B tab e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h4, h5, h6, h7⟩ <;> rw [setReg_ne _ _ (by omega)] <;> assumption

theorem Enc_setReg {b W z0 z1 : ℕ} {σ : CSt} {s : St} {d : ℕ} (hd : d < b ∨ b + 7 ≤ d) (x : ℤ)
    (h : Enc b W z0 z1 σ s) : Enc b W z0 z1 σ (s.setReg d x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h7, h8⟩ <;> rw [setReg_ne _ _ (by omega)] <;> assumption

theorem EnvAt_of_arr {s s' : St} {g T : ℕ} {E : Env}
    (hk : ∀ A, g ≤ A → A < g + 2 + 2 * T → s'.arr A = s.arr A) (h : EnvAt s g T E) : EnvAt s' g T E := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => by rw [hk g le_rfl (by omega)]; exact h1 i,
    fun i => by rw [hk (g + 1) (by omega) (by omega)]; exact h2 i, fun t ht i => ?_, h4⟩
  rw [hk (g + 2 + 2 * t) (by omega) (by omega), hk (g + 3 + 2 * t) (by omega) (by omega)]
  exact h3 t ht i

theorem ECtx_of {Z : ℕ} {s s' : St} {v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool}
    (hr : ∀ j < 4, s'.reg j = s.reg j) (ha : s'.arr 0 = s.arr 0) (h : ECtx Z s v kr B tab e) :
    ECtx Z s' v kr B tab e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hr 0 (by omega)]; exact h0, by rw [hr 1 (by omega)]; exact h1,
    by rw [hr 2 (by omega)]; exact h2, by rw [hr 3 (by omega)]; exact h3,
    fun t ht => by rw [ha]; exact h4 t ht, h5, h6, h7⟩

/-! ### The F1b steps -/

theorem F1bFor_mono {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {q : RT.XP} {K K' : ℕ} (h : F1bFor P q K)
    (hK : K ≤ K') : F1bFor P q K' := by
  intro g T b a hb ha hg Z v sh W z0 z1 k t nv E R vm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 e kr B tab
  exact Sim.mono (h g T b a hb ha hg Z v sh W z0 z1 k t nv E R vm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    e kr B tab) (fun _ _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK))

/-- The side conditions of `F1bStmtT'` that depend on the compile state. -/
def Good (W z0 z1 Z : ℕ) (σ : CSt) (st : Step) : Prop :=
  XLetsOK st.xs σ.2.2.2.1 ∧ (∀ u < σ.2.2.2.1, σ.2.2.1 u < σ.2.2.2.2) ∧
    σ.2.2.2.1 + (st.1.eval st.2.1 []).length < 2 ^ Z ∧ z0 < σ.1 ∧ z1 < σ.1 ∧
    (∀ l < σ.2.2.2.2, ∀ x ∈ σ.2.1 l, x < σ.1) ∧
    σ.1 + ((stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
      (σ.2.2.2.2 + (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length +
        2) * (W + 1)) < 2 ^ Z

/-- The state conditions of a step element `(g, rs, st)`: its environment at block `g`, its shift the sum of
the registers `rs` (all below `64`). -/
def StaticE (T : ℕ) (s : St) (el : ℕ × List ℕ × Step) : Prop :=
  EnvAt s el.1 T el.2.2.2.1 ∧ el.2.1 ≠ [] ∧ (∀ x ∈ el.2.1, x < 64 ∧ 0 ≤ s.reg x) ∧
    (el.2.1.map (rN s)).sum = el.2.2.2.2

theorem StaticE_of {T : ℕ} {s s' : St} {el : ℕ × List ℕ × Step} {a : ℕ} (hg : 3 ≤ el.1)
    (hga : el.1 + 2 + 2 * T ≤ a) (hr : ∀ j < 64, s'.reg j = s.reg j)
    (harr : ∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) (h : StaticE T s el) : StaticE T s' el := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨EnvAt_of_arr (fun A hA hA' => harr A (by omega) (by omega) (by omega)) h1, h2,
    fun x hx => ⟨(h3 x hx).1, by rw [hr x (h3 x hx).1]; exact (h3 x hx).2⟩, ?_⟩
  rw [← h4]
  apply congrArg
  apply List.map_congr_left
  intro x hx
  simp only [rN, hr x (h3 x hx).1]

/-- The program of a list of step elements: per element, the shift into register `71`, then the step. -/
def stepsP (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (T a : ℕ) : List (ℕ × List ℕ × Step) → Prog
  | [] => .skip
  | el :: L => .seq (.seq (sumR 71 el.2.1) (P el.1 T el.2.2.1 64 a)) (stepsP P T a L)

/-- **One F1b step after its shift.** -/
theorem mstep {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {K : ℕ} {T a Z v W z0 z1 : ℕ} {kr B : ℕ}
    {tab : ℕ → ℕ} {e : Bool} (el : ℕ × List ℕ × Step) (σ : CSt) (hq : F1bFor P el.2.2.1 K)
    (hg : 8 ≤ el.1) (hga : el.1 + 2 + 2 * T ≤ a) (hW : 1 ≤ W) (hWZ : W < Z) (haZ : 64 + a < 2 ^ Z)
    (hsh : el.2.2.2.2 < 2 ^ Z) (hLt : RT.XP.Lt el.2.2.2.1 Z [] el.2.2.1) (hTab : el.2.2.2.1.TabOK)
    (hgood : Good W z0 z1 Z σ el.2.2) :
    Triple (fun s => ECtx Z s v kr B tab e ∧ Enc 64 W z0 z1 σ s ∧ StaticE T s el)
      (.seq (sumR 71 el.2.1) (P el.1 T el.2.2.1 64 a))
      (fun s s' => Enc 64 W z0 z1 (foldS W z0 z1 [el.2.2] σ).2 s' ∧
        s'.out = s.out ++ tapeOf e v kr B tab (foldS W z0 z1 [el.2.2] σ).1 ∧
        (∀ j < 64, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A))
      (costF W z0 z1 K (v + cB Z) [el.2.2] σ + el.2.1.length * (2 * cB Z)) := by
  obtain ⟨g, rs, q, E, sh⟩ := el
  simp only at hq hg hga hsh hLt hTab hgood ⊢
  obtain ⟨hok, hvm, ht, hz0, hz1, hR, hk⟩ := hgood
  have h64 : (64 : ℕ) < 2 ^ Z := by omega
  have hst := step_triple (b := 64) (a := a) (g := g) (T := T) (Z := Z) (v := v) (sh := sh) (W := W)
    (z0 := z0) (z1 := z1) (E := E) (σ := σ) hq (le_refl 64) (by omega) (by omega) hW hWZ haZ hsh hLt hTab hok hvm ht
    hz0 hz1 hR hk e kr B tab
  intro s ⟨hE, hEnc, hS⟩
  obtain ⟨hEnv, hne, hrs, hsum⟩ := hS
  simp only at hEnv hne hrs hsum
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hrun := sumR_run 71 Z (by omega) x xs s
    (fun y hy => ⟨by have := (hrs y hy).1; omega, by have := (hrs y hy).1; omega, (hrs y hy).2⟩)
    (by rw [hsum]; exact hsh)
  rw [hsum] at hrun
  set s1 := s.setReg 71 (sh : ℤ) with hs1
  have hpre : ECtx Z s1 v kr B tab e ∧ EnvAt s1 g T E ∧ Enc 64 W z0 z1 σ s1 ∧ s1.reg (64 + 7) = sh :=
    ⟨ECtx_setReg (by omega) _ hE, hEnv, Enc_setReg (by omega) _ hEnc, by rw [hs1, setReg_eq]⟩
  obtain ⟨⟨p1, p2, p3, p4, -⟩, pc⟩ := hst s1 hpre
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [run_seq_val, hrun.1]; exact p1
  · rw [run_seq_val, hrun.1, p2]; rfl
  · intro j hj; rw [run_seq_val, hrun.1, p3 j hj, hs1, setReg_ne _ _ (by omega)]
  · intro A hA h1 h2; rw [run_seq_val, hrun.1, p4 A hA h1 h2, hs1]; rfl
  · rw [run_seq_cost, hrun.1]
    have := hrun.2
    simp only [costF]
    omega

/-- **A list of F1b steps, each after its shift**, from the compile state `σ`. -/
theorem stepsP_spec {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {K : ℕ} {T a Z v W z0 z1 : ℕ} {kr B : ℕ}
    {tab : ℕ → ℕ} {e : Bool} (hW : 1 ≤ W) (hWZ : W < Z) (haZ : 64 + a < 2 ^ Z) :
    ∀ (L : List (ℕ × List ℕ × Step)) (σ : CSt), (∀ el ∈ L, F1bFor P el.2.2.1 K) →
      (∀ el ∈ L, 8 ≤ el.1 ∧ el.1 + 2 + 2 * T ≤ a) →
      (∀ el ∈ L, el.2.2.2.2 < 2 ^ Z ∧ RT.XP.Lt el.2.2.2.1 Z [] el.2.2.1 ∧ el.2.2.2.1.TabOK) →
      (∀ l₁ el l₂, L = l₁ ++ el :: l₂ → Good W z0 z1 Z (foldS W z0 z1 (l₁.map (·.2.2)) σ).2 el.2.2) →
      Triple (fun s => ECtx Z s v kr B tab e ∧ Enc 64 W z0 z1 σ s ∧ ∀ el ∈ L, StaticE T s el)
        (stepsP P T a L)
        (fun s s' => Enc 64 W z0 z1 (foldS W z0 z1 (L.map (·.2.2)) σ).2 s' ∧
          s'.out = s.out ++ tapeOf e v kr B tab (foldS W z0 z1 (L.map (·.2.2)) σ).1 ∧
          (∀ j < 64, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A))
        (costF W z0 z1 K (v + cB Z) (L.map (·.2.2)) σ + (L.map fun el => el.2.1.length).sum * (2 * cB Z))
  | [], σ, _, _, _, _ => by
    intro s hs
    refine ⟨⟨?_, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_⟩
    · simpa [stepsP, foldS_nil] using hs.2.1
    · simp [stepsP, foldS_nil, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil]
    · simp [stepsP]
  | el :: L, σ, hP, hg, hL, hgood => by
    have h1 := mstep (P := P) (K := K) (T := T) (a := a) (Z := Z) (v := v) (W := W) (z0 := z0) (z1 := z1)
      (kr := kr) (B := B) (tab := tab) (e := e) el σ (hP el (List.mem_cons_self ..))
      (hg el (List.mem_cons_self ..)).1 (hg el (List.mem_cons_self ..)).2 hW hWZ haZ
      (hL el (List.mem_cons_self ..)).1 (hL el (List.mem_cons_self ..)).2.1 (hL el (List.mem_cons_self ..)).2.2
      (by have := hgood [] el L rfl; rwa [List.map_nil, foldS_nil] at this)
    have ih := stepsP_spec (P := P) (K := K) (T := T) (a := a) (Z := Z) (v := v) (W := W) (z0 := z0)
      (z1 := z1) (kr := kr) (B := B) (tab := tab) (e := e) hW hWZ haZ L (foldS W z0 z1 [el.2.2] σ).2
      (fun x hx => hP x (List.mem_cons_of_mem _ hx)) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      (fun l₁ x l₂ hx => by
        have := hgood (el :: l₁) x l₂ (by rw [hx]; rfl)
        rw [List.map_cons, foldS_cons] at this
        exact this)
    intro s ⟨hE, hEnc, hS⟩
    have hg0 := hg el (List.mem_cons_self ..)
    obtain ⟨⟨q1, q2, q3, q4⟩, c1⟩ := h1 s ⟨hE, hEnc, hS el (List.mem_cons_self ..)⟩
    set s1 := ((Prog.seq (sumR 71 el.2.1) (P el.1 T el.2.2.1 64 a)).run s).val with hs1
    have hpre : ECtx Z s1 v kr B tab e ∧ Enc 64 W z0 z1 (foldS W z0 z1 [el.2.2] σ).2 s1 ∧
        ∀ x ∈ L, StaticE T s1 x :=
      ⟨ECtx_of (fun j hj => q3 j (by omega)) (q4 0 (by omega) (by omega) (by omega)) hE, q1,
        fun x hx => StaticE_of (by have := (hg x (List.mem_cons_of_mem _ hx)).1; omega)
          (hg x (List.mem_cons_of_mem _ hx)).2 q3 q4 (hS x (List.mem_cons_of_mem _ hx))⟩
    obtain ⟨⟨r1, r2, r3, r4⟩, c2⟩ := ih s1 hpre
    have e : stepsP P T a (el :: L) = .seq (.seq (sumR 71 el.2.1) (P el.1 T el.2.2.1 64 a)) (stepsP P T a L) :=
      rfl
    have em : (el :: L).map (·.2.2) = [el.2.2] ++ L.map (·.2.2) := rfl
    rw [e, run_seq_val, run_seq_cost, em, foldS_append, costF_append, ← hs1]
    refine ⟨⟨r1, ?_, fun j hj => (r3 j hj).trans (q3 j hj), fun A hA a1 a2 => (r4 A hA a1 a2).trans
      (q4 A hA a1 a2)⟩, ?_⟩
    · rw [r2, q2, tapeOf_append, List.append_assoc]
    · simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      omega

end W1v

end IBC

end LinearQuerySynthesis
