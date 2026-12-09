import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.AsmY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcIns
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcCmp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcEmit
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcMiss
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcStep
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

/-!
# The sharing cache between the block leaves

The interface (`CampW11af/DefsY.lean`, `AsmY.lean`) keeps the sharing cache of `YC.ycomp` in the six arrays
`Y.a - 6, …, Y.a - 1` (`cArr`) between the nodes; the block instruction `bcP b a` (`CampW11ae/BcIns.lean`)
reads and writes it in the arrays `a + 5, …, a + 9` of its own frame (`CacheAt s a`). This file gives:

* **`CacheB s c`**: the cache layout at an arbitrary base `c` (header in `c + 4`, the argument wires in `c`,
 the gates in `c + 1, c + 2, c + 3`); `CacheAt s a = CacheB s (a + 5)` (`cacheAt_iff`);
* **`crY`**: the cache representation of the block leaves (`CRep`): `CacheB` on the six arrays (base `0` of the
 arrays `cArr`), with the widths of `CacheOK` at `Z + 1` (`CFit`; the counter part `b' + |gs'| ≤ k` is
 `GoodY.cache`);
* **`clrY`**, **`clrY_at`**: the clearing program (`valid:= 0`) and `ClrAt`;
* **`cpR`** (a range of cells copied), **`cpC`** (a cache of known lengths copied between two bases),
 **`cpIn`** (the cache read into the frame: copied when it is valid with the lengths of the current block,
 else marked empty (`cpIn_spec`), which `ycompIns` cannot tell apart since a cache of other lengths never hits (`ycompIns_same`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCYc

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT BCY

/-! ## The cache at a base -/

/--
 **the cache at the base `c`**: header `[valid, |aw'|, |gs'|, b']` in array `c + 4`, the argument wires in
array `c`, the gates in arrays `c + 1, c + 2, c + 3` from cell `|aw'|`.
-/
def CacheB (s : St) (c : ℕ) : YC.Cache → Prop
  | none => s.arr (c + 4) 0 = 0
  | some (aw', gs', b') => s.arr (c + 4) 0 = 1 ∧ s.arr (c + 4) 1 = (aw'.length : ℤ) ∧
      s.arr (c + 4) 2 = (gs'.length : ℤ) ∧ s.arr (c + 4) 3 = (b' : ℤ) ∧ LSt s c 0 aw' ∧
      GSt s (c + 1) aw'.length gs'

theorem cacheAt_iff (s : St) (a : ℕ) (cc : YC.Cache) : CacheAt s a cc ↔ CacheB s (a + 5) cc := by
  have e9 : a + 5 + 4 = a + 9 := by omega
  have e6 : a + 5 + 1 = a + 6 := by omega
  rcases cc with _ | ⟨aw', gs', b'⟩
  · simp only [CacheAt, CacheB, e9]
  · simp only [CacheAt, CacheB, e9, e6]

/-- **The cache moves with its arrays.** -/
theorem CacheB.congr {s s' : St} {c c' : ℕ} {cc : YC.Cache} (h : CacheB s c cc)
    (he : ∀ i ≤ 4, ∀ j, s'.arr (c' + i) j = s.arr (c + i) j) : CacheB s' c' cc := by
  have e0 : ∀ j, s'.arr c' j = s.arr c j := fun j => by simpa using he 0 (by omega) j
  rcases cc with _ | ⟨aw', gs', b'⟩
  · show s'.arr (c' + 4) 0 = 0; rw [he 4 le_rfl]; exact h
  · obtain ⟨v1, v2, v3, v4, v5, v6⟩ := h
    refine ⟨by rw [he 4 le_rfl]; exact v1, by rw [he 4 le_rfl]; exact v2, by rw [he 4 le_rfl]; exact v3,
      by rw [he 4 le_rfl]; exact v4, fun j hj => by rw [e0]; exact v5 j hj, fun j hj => ?_⟩
    obtain ⟨w1, w2, w3⟩ := v6 j hj
    refine ⟨by rw [he 1 (by omega)]; exact w1, ?_, ?_⟩
    · rw [show c' + 1 + 1 = c' + 2 by omega, he 2 (by omega), show c + 2 = c + 1 + 1 by omega]; exact w2
    · rw [show c' + 1 + 2 = c' + 3 by omega, he 3 (by omega), show c + 3 = c + 1 + 2 by omega]; exact w3

/--  **The widths of a cache** (`CacheOK` without the counter part). -/
def CFit (Z : ℕ) : YC.Cache → Prop
  | none => True
  | some (aw', gs', _) => aw'.length + gs'.length < 2 ^ Z ∧ (∀ x ∈ aw', x < 2 ^ Z) ∧
      ∀ g ∈ gs', g.Reads (aw'.length + gs'.length)

theorem cacheOK_iff (Z k : ℕ) (cc : YC.Cache) :
    CacheOK Z k cc ↔ CFit Z cc ∧ ∀ aw' gs' b', cc = some (aw', gs', b') → b' + gs'.length ≤ k := by
  rcases cc with _ | ⟨aw', gs', b'⟩
  · simp [CacheOK, CFit]
  · simp only [CacheOK, CFit, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, fun _ _ _ ⟨e1, e2, e3⟩ => by subst e1 e2 e3; exact h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4 _ _ _ ⟨rfl, rfl, rfl⟩⟩


/-!  ## The representation in the six arrays -/

/-- The six cache arrays as the arrays `0, …, 5` of a state (the representation reads them only). -/
def stOf (A : Fin 6 → ℕ → ℤ) : St := ⟨fun _ => 0, fun i j => if h : i < 6 then A ⟨i, h⟩ j else 0, []⟩

/--
 **The cache representation of the block leaves**: the cache layout on the six arrays `Y.a - 6 + i`
(`i ≤ 4`) and its widths at `Z + 1`.
-/
def crY (_Y : F1bW1l.Lay) (F : F1bW1l.Fx) : GY.CRep := fun cc A => CacheB (stOf A) 0 cc ∧ CFit (F.Z + 1) cc

theorem stOf_cArr (Y : F1bW1l.Lay) (s : St) (i j : ℕ) (hi : i < 6) :
    (stOf (GY.cArr Y s)).arr (0 + i) j = s.arr (Y.a - 6 + i) j := by
  simp only [stOf, Nat.zero_add, hi, ↓reduceDIte, GY.cArr]

/-- `crY`'s layout is `CacheB` at the base `Y.a - 6`. -/
theorem crY_iff (Y : F1bW1l.Lay) (F : F1bW1l.Fx) (s : St) (cc : YC.Cache) :
    crY Y F cc (GY.cArr Y s) ↔ CacheB s (Y.a - 6) cc ∧ CFit (F.Z + 1) cc := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.congr fun i hi j => (stOf_cArr Y s i j (by omega)).symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.congr fun i hi j => stOf_cArr Y s i j (by omega), h2⟩

/-! ## Clearing -/

/-- **The clearing program**: `valid := 0` in the header array `Y.a - 2` (index register `BB`). -/
def clrY (Y : F1bW1l.Lay) : Prog := .seq (mvi Y.BB 0) (.ins (.mov (.idx (Y.a - 2) Y.BB) (.imm 0)))

theorem size_le_of_lt {n Z : ℕ} (h : n < 2 ^ Z) : n.size ≤ Z := Nat.size_le.2 h

/--
 **`ClrAt` for `clrY`** (cost `2 cB Z`), in every layout with room for the cache below `a` and the
frame `BB + AA < 2^Z`.
-/
theorem clrY_at {Y : F1bW1l.Lay} {F : F1bW1l.Fx} (hfr : Y.BB + Y.AA < 2 ^ F.Z) (hroom : 6 ≤ Y.a) :
    GY.ClrAt (clrY Y) (crY Y F) Y F 2 := by
  intro s
  have hBB : Y.BB < 2 ^ F.Z := by omega
  have ha2 : Y.a - 2 < 2 ^ F.Z := by simp only [F1bW1l.Lay.AA] at hfr; omega
  set s1 := s.setReg Y.BB 0 with hs1
  have r1 : s1.reg Y.BB = 0 := by rw [hs1, reg_set_self]
  have ev : ((clrY Y).run s).val = s1.setArr (Y.a - 2) 0 0 := by
    show (s1.setArr (Y.a - 2) (s1.reg Y.BB).toNat ((Arg.imm 0).val s1)) = _
    rw [r1]; rfl
  have ec : ((clrY Y).run s).cost = ((mvi Y.BB 0).run s).cost +
      ((Prog.ins (.mov (.idx (Y.a - 2) Y.BB) (.imm 0))).run s1).cost := rfl
  have c1 : ((mvi Y.BB 0).run s).cost = (Arg.imm 0).cost s + (Dst.reg Y.BB).cost s ((Arg.imm 0).val s) := rfl
  simp only [Arg.cost, Dst.cost, Arg.val, acc, Int.natAbs_zero, Nat.size_zero] at c1
  have c2 : ((Prog.ins (.mov (.idx (Y.a - 2) Y.BB) (.imm 0))).run s1).cost =
      (Arg.imm 0).cost s1 + (Dst.idx (Y.a - 2) Y.BB).cost s1 ((Arg.imm 0).val s1) := rfl
  simp only [Arg.cost, Dst.cost, Arg.val, acc, r1, Int.natAbs_zero, Nat.size_zero, Int.toNat_zero] at c2
  have hs1' := size_le_of_lt hBB
  have hs2' := size_le_of_lt ha2
  have hcB : 6 * F.Z + 8 ≤ 2 * cB F.Z := by unfold cB; nlinarith
  refine ⟨?_, fun j hj => ?_, fun A hA => ?_, ?_, ?_⟩
  · rw [crY_iff, ev]
    refine ⟨?_, trivial⟩
    show (s1.setArr (Y.a - 2) 0 0).arr (Y.a - 6 + 4) 0 = 0
    rw [show Y.a - 6 + 4 = Y.a - 2 by omega, arr_setArr_self]
  · rw [ev, reg_setArr, hs1, reg_set_ne _ _ (by omega)]
  · rw [ev]
    funext q
    rw [arr_setArr_ne _ _ (Or.inl (by omega)), hs1, arr_set]
  · rw [ev, out_setArr, hs1, out_set]
  · rw [ec, c1, c2]
    omega

/-! ## Copies -/

/-- **A range of cells copied**: cells `[o, o + n)` of array `A` into array `A'` (`o` in register `rs`, `n` in
register `rn`; scratch `b + 14`, `b + 15`). -/
def cpR (b A A' rs rn : ℕ) : Prog :=
  .seq (mv (b + 14) rs) (.rep (.reg rn) (.seq (cp1 b A A') (opi .add (b + 14) (b + 14) 1)))

theorem cpR_spec {Z b A A' rs rn v : ℕ} {s : St} {o n : ℕ} (hbZ : b + 24 < 2 ^ Z) (hA : A < 2 ^ Z)
    (hA' : A' < 2 ^ Z) (hAA : A ≠ A') (hrs : rs < 2 ^ Z) (hrn : rn < 2 ^ Z) (hrn14 : rn ≠ b + 14)
    (ho : s.reg rs = o) (hn : s.reg rn = n) (honZ : o + n < 2 ^ Z)
    (hv : ∀ i < n, (s.arr A (o + i)).natAbs < 2 ^ Z) :
    ∃ s', Step (cpR b A A' rs rn) s s' (4 * (n + 1) * U (Z + 1) v) ∧
      (∀ i < n, s'.arr A' (o + i) = s.arr A (o + i)) ∧
      (∀ B j, (B ≠ A' ∨ j < o ∨ o + n ≤ j) → s'.arr B j = s.arr B j) ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 14 → r ≠ b + 15 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hU := two_le_U (Z + 1) v
  have st1 := st_mv (Y := Z + 1) (W' := v) (d := b + 14) (x := rs) (s := s) (by omega) (by omega)
    (by rw [ho, natAbs_nat]; omega)
  set s1 := s.setReg (b + 14) (s.reg rs) with hs1
  let I : ℕ → St → Prop := fun j t =>
    t.reg (b + 14) = ((o + j : ℕ) : ℤ) ∧ (∀ i < j, t.arr A' (o + i) = s.arr A (o + i)) ∧
      (∀ B q, (B ≠ A' ∨ q < o ∨ o + j ≤ q) → t.arr B q = s.arr B q) ∧ t.out = s.out ∧
      ∀ r, r ≠ b + 14 → r ≠ b + 15 → t.reg r = s.reg r
  have h0 : I 0 s1 := ⟨by rw [hs1, reg_set_self, ho]; simp, fun i hi => absurd hi (by omega),
    fun B q _ => by simp [hs1], by simp [hs1], fun r a1 _ => reg_set_ne _ _ a1⟩
  have hstep : ∀ j t, j < n → I j t →
      I (j + 1) ((Prog.seq (cp1 b A A') (opi .add (b + 14) (b + 14) 1)).run t).val ∧
        ((Prog.seq (cp1 b A A') (opi .add (b + 14) (b + 14) 1)).run t).cost ≤ 3 * U (Z + 1) v := by
    intro j t hj ⟨i1, i2, i3, i4, i5⟩
    have cell : t.arr A (o + j) = s.arr A (o + j) := i3 A (o + j) (Or.inl hAA)
    obtain ⟨t1, st, c1, c2, o1, f1⟩ := cp1_spec (Z := Z) (b := b) (A := A) (A' := A') (v := v) (s := t)
      (i := o + j) (x := s.arr A (o + j)) hbZ hA hA' i1 (by omega) cell (hv j hj)
    have r14 : t1.reg (b + 14) = ((o + j : ℕ) : ℤ) := by rw [f1 _ (by omega), i1]
    have st2 := st_opi (Y := Z + 1) (W' := v) .add (d := b + 14) (x := b + 14) (k := 1) (s := t1) (by omega)
      (by omega) (by rw [r14, natAbs_nat]; omega) (by rw [n1]; omega) (by rw [r14]; simp only [Op.app]; omega)
    obtain ⟨e1, c3⟩ := st.seq st2
    rw [e1]
    refine ⟨⟨?_, fun i hi => ?_, fun B q hq => ?_, ?_, fun r a1 a2 => ?_⟩, by omega⟩
    · rw [reg_set_self, r14]; simp only [Op.app]; push_cast; ring
    · rw [arr_set]
      rcases Nat.lt_or_ge i j with h | h
      · rw [c2 _ _ (Or.inr (by omega)), i2 i h]
      · have : i = j := by omega
        subst this; exact c1
    · have q1 : B ≠ A' ∨ q ≠ o + j := by
        rcases hq with h | h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      have q2 : B ≠ A' ∨ q < o ∨ o + j ≤ q := by
        rcases hq with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by omega))
      rw [arr_set, c2 _ _ q1, i3 B q q2]
    · rw [out_set, o1, i4]
    · rw [reg_set_ne _ _ a1, f1 r a2, i5 r a1 a2]
  have hn1 : s1.reg rn = n := by rw [hs1, reg_set_ne _ _ hrn14, hn]
  obtain ⟨r1, c1⟩ := rep_inv (Y := Z + 1) (r := rn) (m := n) (T := 3 * U (Z + 1) v)
    (p := .seq (cp1 b A A') (opi .add (b + 14) (b + 14) 1)) (s := s1) I (by omega) (by omega) hn1 (by omega)
    h0 hstep
  obtain ⟨_, j2, j3, j4, j5⟩ := r1
  have hcB : cB (Z + 1) ≤ U (Z + 1) v := by simp only [U]; omega
  refine ⟨_, (st1.seq ⟨rfl, c1⟩).mono ?_, j2, j3, j4, j5⟩
  have : n * (cB (Z + 1) + 3 * U (Z + 1) v) ≤ n * (4 * U (Z + 1) v) := Nat.mul_le_mul_left _ (by omega)
  have e2 : 4 * (n + 1) * U (Z + 1) v = n * (4 * U (Z + 1) v) + 4 * U (Z + 1) v := by ring
  omega

/--
 **A cache of known lengths copied** from the base `src` to the base `dst` (the layout): the header cells
`0 … 3` of array `src + 4`, the cells `[0, na)` of array `src`, the cells `[na, na + ng)` of arrays `src + 1 …
src + 3` (`na` in register `b + 9`, `ng` in `b + 10`; scratch `b + 14 … b + 17`).
-/
def cpC (b src dst : ℕ) : Prog :=
  .seq (mvi (b + 16) 0) (.seq (mvi (b + 17) 4) (.seq (cpR b (src + 4) (dst + 4) (b + 16) (b + 17))
    (.seq (cpR b src dst (b + 16) (b + 9)) (.seq (cpR b (src + 1) (dst + 1) (b + 9) (b + 10))
      (.seq (cpR b (src + 2) (dst + 2) (b + 9) (b + 10)) (cpR b (src + 3) (dst + 3) (b + 9) (b + 10)))))))


theorem cpC_spec {Z b src dst v : ℕ} {s : St} {na ng : ℕ} (hbZ : b + 24 < 2 ^ Z) (hs : src + 4 < 2 ^ Z)
    (hd : dst + 4 < 2 ^ Z) (hdis : src + 5 ≤ dst ∨ dst + 5 ≤ src) (hna : s.reg (b + 9) = na)
    (hng : s.reg (b + 10) = ng) (hnZ : na + ng < 2 ^ Z) (hv4 : ∀ j < 4, (s.arr (src + 4) j).natAbs < 2 ^ Z)
    (hv0 : ∀ j < na, (s.arr src j).natAbs < 2 ^ Z)
    (hvg : ∀ i, 1 ≤ i → i ≤ 3 → ∀ j < ng, (s.arr (src + i) (na + j)).natAbs < 2 ^ Z) :
    ∃ s', Step (cpC b src dst) s s' (38 * (na + ng + 1) * U (Z + 1) v) ∧
      (∀ j < 4, s'.arr (dst + 4) j = s.arr (src + 4) j) ∧ (∀ j < na, s'.arr dst j = s.arr src j) ∧
      (∀ i, 1 ≤ i → i ≤ 3 → ∀ j < ng, s'.arr (dst + i) (na + j) = s.arr (src + i) (na + j)) ∧
      (∀ B, (B < dst ∨ dst + 4 < B) → s'.arr B = s.arr B) ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → r ≠ b + 17 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have h8 : 8 ≤ 2 ^ Z := by omega
  have st1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 16) (k := 0) (s := s) (by omega) (by rw [n0]; omega)
  set s1 := s.setReg (b + 16) 0 with hs1
  have st2 := st_mvi (Y := Z + 1) (W' := v) (d := b + 17) (k := 4) (s := s1) (by omega)
    (natAbs_lit 4 (by omega))
  set s2 := s1.setReg (b + 17) 4 with hs2
  have a2 : s2.arr = s.arr := rfl
  have r2 : ∀ r, r ≠ b + 16 → r ≠ b + 17 → s2.reg r = s.reg r := fun r a1 a2 => by
    rw [hs2, reg_set_ne _ _ a2, hs1, reg_set_ne _ _ a1]
  -- the header
  obtain ⟨t3, st3, c3, f3, o3, g3⟩ := cpR_spec (Z := Z) (b := b) (A := src + 4) (A' := dst + 4) (rs := b + 16)
    (rn := b + 17) (v := v) (s := s2) (o := 0) (n := 4) hbZ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by rw [hs2, reg_set_ne _ _ (by omega), hs1, reg_set_self]; rfl) (by rw [hs2, reg_set_self]; rfl)
    (by omega) (fun i hi => by rw [a2, Nat.zero_add]; exact hv4 i hi)
  have k3 : ∀ B, B ≠ dst + 4 → t3.arr B = s.arr B := fun B hB => by
    funext j; rw [f3 B j (Or.inl hB), a2]
  have q3 : ∀ r, r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → r ≠ b + 17 → t3.reg r = s.reg r := fun r x1 x2 x3 x4 => by
    rw [g3 r x1 x2, r2 r x3 x4]
  have z3 : t3.reg (b + 16) = ((0 : ℕ) : ℤ) := by
    rw [g3 _ (by omega) (by omega), hs2, reg_set_ne _ _ (by omega), hs1, reg_set_self]; rfl
  -- the argument wires
  obtain ⟨t4, st4, c4, f4, o4, g4⟩ := cpR_spec (Z := Z) (b := b) (A := src) (A' := dst) (rs := b + 16)
    (rn := b + 9) (v := v) (s := t3) (o := 0) (n := na) hbZ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) z3 (by rw [q3 _ (by omega) (by omega) (by omega) (by omega), hna]) (by omega)
    (fun i hi => by rw [k3 src (by omega), Nat.zero_add]; exact hv0 i hi)
  have k4 : ∀ B, B ≠ dst → t4.arr B = t3.arr B := fun B hB => by funext j; rw [f4 B j (Or.inl hB)]
  have q4 : ∀ r, r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → r ≠ b + 17 → t4.reg r = s.reg r := fun r x1 x2 x3 x4 => by
    rw [g4 r x1 x2, q3 r x1 x2 x3 x4]
  -- the gates, array by array
  have src_i : ∀ i, 1 ≤ i → i ≤ 3 → ∀ (t : St), (∀ B, B ≠ dst + 4 → B ≠ dst → B ≠ dst + 1 → B ≠ dst + 2 →
      B ≠ dst + 3 → t.arr B = s.arr B) → t.arr (src + i) = s.arr (src + i) := fun i h1 h2 t ht =>
    ht _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have r9 : t4.reg (b + 9) = (na : ℤ) := by rw [q4 _ (by omega) (by omega) (by omega) (by omega), hna]
  have r10 : t4.reg (b + 10) = (ng : ℤ) := by rw [q4 _ (by omega) (by omega) (by omega) (by omega), hng]
  obtain ⟨t5, st5, c5, f5, o5, g5⟩ := cpR_spec (Z := Z) (b := b) (A := src + 1) (A' := dst + 1) (rs := b + 9)
    (rn := b + 10) (v := v) (s := t4) (o := na) (n := ng) hbZ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) r9 r10 hnZ
    (fun i hi => by rw [k4 _ (by omega), k3 _ (by omega)]; exact hvg 1 le_rfl (by omega) i hi)
  have k5 : ∀ B, B ≠ dst + 1 → t5.arr B = t4.arr B := fun B hB => by funext j; rw [f5 B j (Or.inl hB)]
  have g5' : ∀ r, r ≠ b + 14 → r ≠ b + 15 → t5.reg r = t4.reg r := g5
  obtain ⟨t6, st6, c6, f6, o6, g6⟩ := cpR_spec (Z := Z) (b := b) (A := src + 2) (A' := dst + 2) (rs := b + 9)
    (rn := b + 10) (v := v) (s := t5) (o := na) (n := ng) hbZ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [g5' _ (by omega) (by omega), r9]) (by rw [g5' _ (by omega) (by omega), r10]) hnZ
    (fun i hi => by rw [k5 _ (by omega), k4 _ (by omega), k3 _ (by omega)]; exact hvg 2 (by omega) (by omega) i hi)
  have k6 : ∀ B, B ≠ dst + 2 → t6.arr B = t5.arr B := fun B hB => by funext j; rw [f6 B j (Or.inl hB)]
  obtain ⟨t7, st7, c7, f7, o7, g7⟩ := cpR_spec (Z := Z) (b := b) (A := src + 3) (A' := dst + 3) (rs := b + 9)
    (rn := b + 10) (v := v) (s := t6) (o := na) (n := ng) hbZ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [g6 _ (by omega) (by omega), g5' _ (by omega) (by omega), r9])
    (by rw [g6 _ (by omega) (by omega), g5' _ (by omega) (by omega), r10]) hnZ
    (fun i hi => by
      rw [k6 _ (by omega), k5 _ (by omega), k4 _ (by omega), k3 _ (by omega)]; exact hvg 3 (by omega) le_rfl i hi)
  have k7 : ∀ B, B ≠ dst + 3 → t7.arr B = t6.arr B := fun B hB => by funext j; rw [f7 B j (Or.inl hB)]
  have st := st1.seq (st2.seq (st3.seq (st4.seq (st5.seq (st6.seq st7)))))
  refine ⟨t7, st.mono ?_, fun j hj => ?_, fun j hj => ?_, fun i h1 h2 j hj => ?_, fun B hB => ?_, ?_, ?_⟩
  · have e1 : 4 * (na + 1) * U (Z + 1) v = 4 * (na * U (Z + 1) v) + 4 * U (Z + 1) v := by ring
    have e2 : 4 * (ng + 1) * U (Z + 1) v = 4 * (ng * U (Z + 1) v) + 4 * U (Z + 1) v := by ring
    have e3 : 38 * (na + ng + 1) * U (Z + 1) v =
        38 * (na * U (Z + 1) v) + 38 * (ng * U (Z + 1) v) + 38 * U (Z + 1) v := by ring
    have e4 : 4 * (4 + 1) * U (Z + 1) v = 20 * U (Z + 1) v := by ring
    omega
  · rw [k7 _ (by omega), k6 _ (by omega), k5 _ (by omega), k4 _ (by omega)]
    have := c3 j hj; rw [Nat.zero_add, a2] at this; exact this
  · rw [k7 _ (by omega), k6 _ (by omega), k5 _ (by omega)]
    have := c4 j hj; rw [Nat.zero_add, k3 _ (by omega)] at this; exact this
  · interval_cases i
    · rw [k7 _ (by omega), k6 _ (by omega), c5 j hj, k4 _ (by omega), k3 _ (by omega)]
    · rw [k7 _ (by omega), c6 j hj, k5 _ (by omega), k4 _ (by omega), k3 _ (by omega)]
    · rw [c7 j hj, k6 _ (by omega), k5 _ (by omega), k4 _ (by omega), k3 _ (by omega)]
  · rw [k7 _ (by omega), k6 _ (by omega), k5 _ (by omega), k4 _ (by omega), k3 _ (by omega)]
  · rw [o7, o6, o5, o4, o3]; simp [hs2, hs1]
  · intro r x1 x2 x3 x4
    rw [g7 r x1 x2, g6 r x1 x2, g5 r x1 x2, q4 r x1 x2 x3 x4]

/-- **A copied cache is the same cache** (lengths `na`, `ng`). -/
theorem CacheB.of_copy {s s' : St} {c c' na ng b' : ℕ} {aw : List ℕ} {gs : List Gt}
    (h : CacheB s c (some (aw, gs, b'))) (hna : aw.length = na) (hng : gs.length = ng)
    (h4 : ∀ j < 4, s'.arr (c' + 4) j = s.arr (c + 4) j) (h0 : ∀ j < na, s'.arr c' j = s.arr c j)
    (hg : ∀ i, 1 ≤ i → i ≤ 3 → ∀ j < ng, s'.arr (c' + i) (na + j) = s.arr (c + i) (na + j)) :
    CacheB s' c' (some (aw, gs, b')) := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := h
  refine ⟨by rw [h4 0 (by omega)]; exact v1, by rw [h4 1 (by omega)]; exact v2, by rw [h4 2 (by omega)]; exact v3,
    by rw [h4 3 (by omega)]; exact v4, fun j hj => ?_, fun j hj => ?_⟩
  · have := v5 j hj; rw [Nat.zero_add] at this ⊢; rw [h0 j (by omega)]; exact this
  obtain ⟨w1, w2, w3⟩ := v6 j hj
  subst hna hng
  refine ⟨by rw [hg 1 le_rfl (by omega) j hj]; exact w1, ?_, ?_⟩
  · rw [show c' + 1 + 1 = c' + 2 by omega, hg 2 (by omega) (by omega) j hj, show c + 2 = c + 1 + 1 by omega]
    exact w2
  · rw [show c' + 1 + 2 = c' + 3 by omega, hg 3 (by omega) le_rfl j hj, show c + 3 = c + 1 + 2 by omega]
    exact w3

/-- **The cells of a fitting cache are below `2^Z`** (its base `b'` too). -/
theorem CacheB.cells {s : St} {c Z b' : ℕ} {aw : List ℕ} {gs : List Gt} (h : CacheB s c (some (aw, gs, b')))
    (hf : CFit Z (some (aw, gs, b'))) (hb' : b' < 2 ^ Z) (h8 : 8 ≤ 2 ^ Z) :
    (∀ j < 4, (s.arr (c + 4) j).natAbs < 2 ^ Z) ∧ (∀ j < aw.length, (s.arr c j).natAbs < 2 ^ Z) ∧
      ∀ i, 1 ≤ i → i ≤ 3 → ∀ j < gs.length, (s.arr (c + i) (aw.length + j)).natAbs < 2 ^ Z := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := h
  obtain ⟨f1, f2, f3⟩ := hf
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun i h1 h2 j hj => ?_⟩
  · interval_cases j
    · rw [v1]; simp only [Int.natAbs_one]; omega
    · rw [v2, natAbs_nat]; omega
    · rw [v3, natAbs_nat]; omega
    · rw [v4, natAbs_nat]; exact hb'
  · have := v5 j hj; rw [Nat.zero_add] at this
    rw [this, natAbs_nat]; exact f2 _ (List.getElem_mem hj)
  · have := gst_cells v6 f3 f1 h8 j hj (i - 1) (by omega)
    rwa [show c + 1 + (i - 1) = c + i by omega] at this

/-!  ## The cache read into the frame -/

/-- The header test: `b + 19 := [cell 1 of c + 4 = reg (b + 9)] · [cell 2 of c + 4 = reg (b + 10)]`. -/
def hdrChk (b c : ℕ) : Prog :=
  .seq (mvi (b + 16) 1) (.seq (rdA (b + 19) (c + 4) (b + 16)) (.seq (opr .eq (b + 19) (b + 19) (b + 9))
    (.seq (mvi (b + 16) 2) (.seq (rdA (b + 20) (c + 4) (b + 16)) (.seq (opr .eq (b + 20) (b + 20) (b + 10))
      (opr .mul (b + 19) (b + 19) (b + 20)))))))

/--
 **The cache read in** (the frame `(b, a)`, the cache at the base `c`): if it is valid with the lengths
`|aw| = reg (b + 9)`, `|gs| = reg (b + 10)` of the current block, it is copied to `a + 5, …, a + 9`; else the base
cache is marked empty (`resetP`; scratch `b + 14 … b + 20`).
-/
def cpIn (b a c : ℕ) : Prog :=
  .seq (mvi (b + 16) 0) (.seq (rdA (b + 18) (c + 4) (b + 16))
    (.ite (.reg (b + 18)) (.seq (hdrChk b c) (.ite (.reg (b + 19)) (cpC b c (a + 5)) (resetP b a))) (resetP b a)))

/-- What `ycompIns` sees of the cache read in: the same cache, or the empty one in place of a cache of other
lengths. -/
def SameHit (na ng : ℕ) (cc cc' : YC.Cache) : Prop :=
  cc' = cc ∨ (cc' = none ∧ ∀ aw' gs' b', cc = some (aw', gs', b') → ¬ (aw'.length = na ∧ gs'.length = ng))

/-- **`ycompIns` cannot tell the cache read in from the cache.** -/
theorem ycompIns_same {W z0 z1 k : ℕ} {R : ℕ → List ℕ} {cc cc' : YC.Cache} {args : List (ℕ × ℕ)} {gs : List Gt}
    (os : List ℕ) (h : SameHit args.length gs.length cc cc') :
    YC.ycompIns W z0 z1 k R cc' (.bc args gs os) = YC.ycompIns W z0 z1 k R cc (.bc args gs os) := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · have hm : hitB cc (awR z0 R args) gs = false := by
      rcases cc with _ | ⟨aw', gs', b'⟩
      · rfl
      · show decide (aw' = awR z0 R args ∧ gs' = gs) = false
        rw [decide_eq_false_iff_not]
        rintro ⟨e1, e2⟩
        exact h aw' gs' b' rfl ⟨by rw [e1, awR_length], by rw [e2]⟩
    rw [ycompIns_miss os hm, ycompIns_miss (c := none) os rfl]

theorem resetP_spec' {Z b a v : ℕ} {s : St} (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z) :
    ∃ s', Step (resetP b a) s s' (2 * U (Z + 1) v) ∧ CacheAt s' a none ∧
      (∀ A, (A < a + 5 ∨ a + 9 < A) → s'.arr A = s.arr A) ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 14 → s'.reg r = s.reg r := by
  obtain ⟨s', st, h1, h2, h3, h4⟩ := resetP_spec (v := v) (s := s) hbZ haZ
  exact ⟨s', st, h1, fun A hA => by funext j; exact h2 A j (Or.inl (by omega)), h3, h4⟩

theorem bv_cases (x : ℤ) (h : x = 0 ∨ x = 1) : x.natAbs ≤ 1 := by rcases h with rfl | rfl <;> simp

theorem eq_bv_nat (x y : ℕ) : Op.app .eq (x : ℤ) (y : ℤ) = bv (decide (x = y)) := by
  rw [eq_bv]; congr 1; simp

/-- **The header test.** -/
theorem hdrChk_spec {Z b c v : ℕ} {s : St} {l1 l2 na ng : ℕ} (hbZ : b + 24 < 2 ^ Z) (hcZ : c + 4 < 2 ^ Z)
    (h1 : s.arr (c + 4) 1 = (l1 : ℤ)) (h2 : s.arr (c + 4) 2 = (l2 : ℤ)) (hn1 : l1 < 2 ^ Z) (hn2 : l2 < 2 ^ Z)
    (hna : s.reg (b + 9) = na) (hng : s.reg (b + 10) = ng) (hnaZ : na < 2 ^ Z) (hngZ : ng < 2 ^ Z) :
    ∃ s', Step (hdrChk b c) s s' (7 * U (Z + 1) v) ∧
      s'.reg (b + 19) = bv (decide (l1 = na) && decide (l2 = ng)) ∧ s'.arr = s.arr ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 16 → r ≠ b + 19 → r ≠ b + 20 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have st1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 16) (k := 1) (s := s) (by omega) (by rw [n1]; omega)
  set s1 := s.setReg (b + 16) 1 with hs1
  have t1 : (s1.reg (b + 16)).toNat = 1 := by rw [hs1, reg_set_self]; rfl
  have st2 := st_rdA (Y := Z + 1) (W' := v) (d := b + 19) (A := c + 4) (r := b + 16) (s := s1) (by omega)
    (by omega) (by omega) (by rw [hs1, reg_set_self, n1]; omega) (by rw [t1, hs1, arr_set, h1, natAbs_nat]; omega)
  set s2 := s1.setReg (b + 19) (s1.arr (c + 4) (s1.reg (b + 16)).toNat) with hs2
  have v2 : s2.reg (b + 19) = (l1 : ℤ) := by rw [hs2, reg_set_self, t1, hs1, arr_set, h1]
  have q2 : ∀ r, r ≠ b + 16 → r ≠ b + 19 → s2.reg r = s.reg r := fun r x1 x2 => by
    rw [hs2, reg_set_ne _ _ x2, hs1, reg_set_ne _ _ x1]
  have st3 := st_opr (Y := Z + 1) (W' := v) .eq (d := b + 19) (x := b + 19) (y := b + 9) (s := s2) (by omega)
    (by omega) (by omega) (by rw [v2, natAbs_nat]; omega) (by rw [q2 _ (by omega) (by omega), hna, natAbs_nat]; omega)
    (by have := eq_natAbs_le (s2.reg (b + 19)) (s2.reg (b + 9)); omega)
  set s3 := s2.setReg (b + 19) (Op.app .eq (s2.reg (b + 19)) (s2.reg (b + 9))) with hs3
  have v3 : s3.reg (b + 19) = bv (decide (l1 = na)) := by
    rw [hs3, reg_set_self, v2, q2 _ (by omega) (by omega), hna, eq_bv_nat]
  have q3 : ∀ r, r ≠ b + 16 → r ≠ b + 19 → s3.reg r = s.reg r := fun r x1 x2 => by
    rw [hs3, reg_set_ne _ _ x2, q2 r x1 x2]
  have st4 := st_mvi (Y := Z + 1) (W' := v) (d := b + 16) (k := 2) (s := s3) (by omega)
    (natAbs_lit 2 (by omega))
  set s4 := s3.setReg (b + 16) 2 with hs4
  have t4 : (s4.reg (b + 16)).toNat = 2 := by rw [hs4, reg_set_self]; rfl
  have a4 : s4.arr = s.arr := rfl
  have st5 := st_rdA (Y := Z + 1) (W' := v) (d := b + 20) (A := c + 4) (r := b + 16) (s := s4) (by omega)
    (by omega) (by omega) (by rw [hs4, reg_set_self]; exact natAbs_lit 2 (by omega))
    (by rw [t4, a4, h2, natAbs_nat]; omega)
  set s5 := s4.setReg (b + 20) (s4.arr (c + 4) (s4.reg (b + 16)).toNat) with hs5
  have v5 : s5.reg (b + 20) = (l2 : ℤ) := by rw [hs5, reg_set_self, t4, a4, h2]
  have q5 : ∀ r, r ≠ b + 16 → r ≠ b + 19 → r ≠ b + 20 → s5.reg r = s.reg r := fun r x1 x2 x3 => by
    rw [hs5, reg_set_ne _ _ x3, hs4, reg_set_ne _ _ x1, q3 r x1 x2]
  have st6 := st_opr (Y := Z + 1) (W' := v) .eq (d := b + 20) (x := b + 20) (y := b + 10) (s := s5) (by omega)
    (by omega) (by omega) (by rw [v5, natAbs_nat]; omega)
    (by rw [q5 _ (by omega) (by omega) (by omega), hng, natAbs_nat]; omega)
    (by have := eq_natAbs_le (s5.reg (b + 20)) (s5.reg (b + 10)); omega)
  set s6 := s5.setReg (b + 20) (Op.app .eq (s5.reg (b + 20)) (s5.reg (b + 10))) with hs6
  have v6 : s6.reg (b + 20) = bv (decide (l2 = ng)) := by
    rw [hs6, reg_set_self, v5, q5 _ (by omega) (by omega) (by omega), hng, eq_bv_nat]
  have w6 : s6.reg (b + 19) = bv (decide (l1 = na)) := by
    rw [hs6, reg_set_ne _ _ (by omega), hs5, reg_set_ne _ _ (by omega), hs4, reg_set_ne _ _ (by omega), v3]
  have st7 := st_opr (Y := Z + 1) (W' := v) .mul (d := b + 19) (x := b + 19) (y := b + 20) (s := s6) (by omega)
    (by omega) (by omega) (by rw [w6]; have := bv_natAbs (decide (l1 = na)); omega)
    (by rw [v6]; have := bv_natAbs (decide (l2 = ng)); omega)
    (by rw [w6, v6, mul_bv]; have := bv_natAbs (decide (l1 = na) && decide (l2 = ng)); omega)
  refine ⟨_, (st1.seq (st2.seq (st3.seq (st4.seq (st5.seq (st6.seq st7)))))).mono (by omega), ?_, rfl, ?_,
    fun r x1 x2 x3 => ?_⟩
  · rw [reg_set_self, w6, v6, mul_bv]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1]
  · rw [reg_set_ne _ _ x2, hs6, reg_set_ne _ _ x3, q5 r x1 x2 x3]

/--
 **The cache read in.** From a cache `cc` at the base `c` that fits (`CacheOK` at `Z`, counter `k`), with the
lengths `na`, `ng` of the current block in `b + 9`, `b + 10`: the cache `CacheAt s' a cc'` with `cc'` the
same as `cc` for `ycompIns` (`SameHit`), fitting; nothing else changed but `a + 5 … a + 9` and the scratch.
-/
theorem cpIn_spec {Z b a c v k : ℕ} {s : St} {cc : YC.Cache} {na ng : ℕ} (hbZ : b + 24 < 2 ^ Z)
    (haZ : a + 9 < 2 ^ Z) (hcZ : c + 4 < 2 ^ Z) (hdis : c + 5 ≤ a + 5 ∨ a + 10 ≤ c) (hca : CacheB s c cc)
    (hco : CacheOK Z k cc) (hkZ : k < 2 ^ Z) (hna : s.reg (b + 9) = na) (hng : s.reg (b + 10) = ng)
    (hnZ : na + ng < 2 ^ Z) :
    ∃ s' cc', Step (cpIn b a c) s s' (60 * (na + ng + 1) * U (Z + 1) v) ∧ CacheAt s' a cc' ∧ CacheOK Z k cc' ∧
      SameHit na ng cc cc' ∧ (∀ A, (A < a + 5 ∨ a + 9 < A) → s'.arr A = s.arr A) ∧ s'.out = s.out ∧
      ∀ r, (r < b + 14 ∨ b + 20 < r) → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have h8 : 8 ≤ 2 ^ Z := by omega
  have hU := two_le_U (Z + 1) v
  have hm60 : 60 * U (Z + 1) v ≤ 60 * (na + ng + 1) * U (Z + 1) v :=
    Nat.mul_le_mul_right (U (Z + 1) v) (show 60 ≤ 60 * (na + ng + 1) by omega)
  have st1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 16) (k := 0) (s := s) (by omega) (by rw [n0]; omega)
  set s1 := s.setReg (b + 16) 0 with hs1
  have t1 : (s1.reg (b + 16)).toNat = 0 := by rw [hs1, reg_set_self]; rfl
  have hval : s.arr (c + 4) 0 = 0 ∨ s.arr (c + 4) 0 = 1 := by
    rcases cc with _ | ⟨aw', gs', b'⟩
    · exact Or.inl hca
    · exact Or.inr hca.1
  have st2 := st_rdA (Y := Z + 1) (W' := v) (d := b + 18) (A := c + 4) (r := b + 16) (s := s1) (by omega)
    (by omega) (by omega) (by rw [hs1, reg_set_self, n0]; omega)
    (by rw [t1, hs1, arr_set]; have := bv_cases _ hval; omega)
  set s2 := s1.setReg (b + 18) (s1.arr (c + 4) (s1.reg (b + 16)).toNat) with hs2
  have v2 : s2.reg (b + 18) = s.arr (c + 4) 0 := by rw [hs2, reg_set_self, t1, hs1, arr_set]
  have a2 : s2.arr = s.arr := rfl
  have o2 : s2.out = s.out := rfl
  have q2 : ∀ r, r ≠ b + 16 → r ≠ b + 18 → s2.reg r = s.reg r := fun r x1 x2 => by
    rw [hs2, reg_set_ne _ _ x2, hs1, reg_set_ne _ _ x1]
  have c18 : (Arg.reg (b + 18)).cost s2 ≤ 2 * (Z + 1) + 1 :=
    cost_reg (by omega) (by rw [v2]; have := bv_cases _ hval; omega)
  -- the empty branch (reset)
  have reset_case : ∀ (t : St), t.arr = s.arr → t.out = s.out →
      (∀ r, (r < b + 14 ∨ b + 20 < r) → t.reg r = s.reg r) →
      (∀ aw' gs' b', cc = some (aw', gs', b') → ¬ (aw'.length = na ∧ gs'.length = ng)) →
      ∃ t', Step (resetP b a) t t' (2 * U (Z + 1) v) ∧ CacheAt t' a none ∧ CacheOK Z k none ∧
        SameHit na ng cc none ∧ (∀ A, (A < a + 5 ∨ a + 9 < A) → t'.arr A = s.arr A) ∧ t'.out = s.out ∧
        ∀ r, (r < b + 14 ∨ b + 20 < r) → t'.reg r = s.reg r := by
    intro t ha ho hr hne
    obtain ⟨t', st, h1, h2, h3, h4⟩ := resetP_spec' (v := v) (s := t) hbZ haZ
    exact ⟨t', st, h1, trivial, Or.inr ⟨rfl, hne⟩, fun A hA => by rw [h2 A hA, ha], by rw [h3, ho],
      fun r hr' => by rw [h4 r (by omega), hr r hr']⟩
  rcases cc with _ | ⟨aw', gs', b'⟩
  · -- no cache: the valid cell is 0
    have hca0 : s.arr (c + 4) 0 = 0 := hca
    have z2 : ¬ (Arg.reg (b + 18)).val s2 ≠ 0 := by
      show ¬ s2.reg (b + 18) ≠ 0
      rw [v2, hca0]; exact not_not.2 rfl
    obtain ⟨t', st, h1, h2, h3, h4, h5, h6⟩ := reset_case s2 a2 o2 (fun r hr => q2 r (by omega) (by omega))
      (fun _ _ _ h => by cases h)
    exact ⟨t', none, (st1.seq (st2.seq (Step.ite_neg z2 c18 st))).mono (by omega), h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hca
    obtain ⟨o1, o2', o3, o4⟩ := hco
    have nz2 : (Arg.reg (b + 18)).val s2 ≠ 0 := by
      show s2.reg (b + 18) ≠ 0
      rw [v2, w1]; exact one_ne_zero
    obtain ⟨s9, st9, e9, a9, o9, q9⟩ := hdrChk_spec (Z := Z) (b := b) (c := c) (v := v) (s := s2)
      (l1 := aw'.length) (l2 := gs'.length) (na := na) (ng := ng) hbZ hcZ (by rw [a2]; exact w2)
      (by rw [a2]; exact w3) (by omega) (by omega) (by rw [q2 _ (by omega) (by omega), hna])
      (by rw [q2 _ (by omega) (by omega), hng]) (by omega) (by omega)
    have a9' : s9.arr = s.arr := by rw [a9, a2]
    have o9' : s9.out = s.out := by rw [o9, o2]
    have q9' : ∀ r, (r < b + 14 ∨ b + 20 < r) → s9.reg r = s.reg r := fun r hr => by
      rw [q9 r (by omega) (by omega) (by omega), q2 r (by omega) (by omega)]
    have c19 : (Arg.reg (b + 19)).cost s9 ≤ 2 * (Z + 1) + 1 :=
      cost_reg (by omega) (by rw [e9]; have := bv_natAbs (decide (aw'.length = na) && decide (gs'.length = ng)); omega)
    by_cases hm : aw'.length = na ∧ gs'.length = ng
    · -- the same lengths: copy
      obtain ⟨m1, m2⟩ := hm
      have nz9 : (Arg.reg (b + 19)).val s9 ≠ 0 := by
        show s9.reg (b + 19) ≠ 0
        rw [e9, m1, m2]; simp [bv]
      have hcb : CacheB s9 c (some (aw', gs', b')) := by
        refine CacheB.congr (s := s) (c := c) ⟨w1, w2, w3, w4, w5, w6⟩ fun i _ j => ?_; rw [a9']
      obtain ⟨u1, u2, u3⟩ := CacheB.cells hcb ⟨o1, o2', o3⟩ (by omega) h8
      obtain ⟨t', st, h4c, h0c, hgc, hfr, ho, hr⟩ := cpC_spec (Z := Z) (b := b) (src := c) (dst := a + 5) (v := v)
        (s := s9) (na := na) (ng := ng) hbZ hcZ (by omega) (by omega)
        (by rw [q9' _ (by omega), hna]) (by rw [q9' _ (by omega), hng]) hnZ u1 (by rw [← m1]; exact u2)
        (by rw [← m1, ← m2]; exact u3)
      have hca' : CacheAt t' a (some (aw', gs', b')) := by
        rw [cacheAt_iff]
        exact CacheB.of_copy hcb m1 m2 h4c h0c hgc
      refine ⟨t', some (aw', gs', b'), (st1.seq (st2.seq (Step.ite_pos nz2 c18 (st9.seq
        (Step.ite_pos nz9 c19 st))))).mono ?_, hca', ⟨o1, o2', o3, o4⟩, Or.inl rfl, fun A hA => ?_, by rw [ho, o9'],
        fun r hr' => ?_⟩
      · have : 22 * U (Z + 1) v ≤ 22 * (na + ng + 1) * U (Z + 1) v :=
          Nat.mul_le_mul_right (U (Z + 1) v) (show 22 ≤ 22 * (na + ng + 1) by omega)
        have e : 60 * (na + ng + 1) * U (Z + 1) v = 38 * (na + ng + 1) * U (Z + 1) v +
            22 * (na + ng + 1) * U (Z + 1) v := by ring
        omega
      · rw [hfr A (by omega), a9']
      · rw [hr r (by omega) (by omega) (by omega) (by omega), q9' r hr']
    · -- other lengths: reset
      have z9 : ¬ (Arg.reg (b + 19)).val s9 ≠ 0 := by
        show ¬ s9.reg (b + 19) ≠ 0
        rw [e9, not_not]
        rcases Classical.em (aw'.length = na) with h1 | h1
        · have h2 : ¬ gs'.length = ng := fun h2 => hm ⟨h1, h2⟩
          simp [h1, h2, bv]
        · simp [h1, bv]
      obtain ⟨t', st, h1, h2, h3, h4, h5, h6⟩ := reset_case s9 a9' o9' q9'
        (fun aw'' gs'' b'' e => by cases e; exact hm)
      exact ⟨t', none, (st1.seq (st2.seq (Step.ite_pos nz2 c18 (st9.seq (Step.ite_neg z9 c19 st))))).mono (by omega),
        h1, h2, h3, h4, h5, h6⟩

end BCYc

end D11G

end IBC

end LinearQuerySynthesis
