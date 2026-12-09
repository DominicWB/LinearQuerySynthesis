import LinearQuerySynthesis.Consistency.SubcubicCounts.TermCountM
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Prog
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.TabI

set_option autoImplicit false

/-!
* `regsAfter`, `BlkOK`, **`block_spec`**: a block of register operations and moves on register or literal
  operands leaves the registers `regsAfter is s.reg`, keeps the arrays and the tape, and costs at most
  `|is| (3 (Zr + D + 1) + cB D)` when every register named is below `2^Zr` and every value read or written is
  below `2^D` (explicit; the registers may be far above the values);
* **`clogS_spec`**: `clogS` leaves `⌈log₂ X⌉` in register `kr` after `Wv ≥ ⌈log₂ X⌉` rounds, within
  `3 (Zr + D + 3) + Wv (5 cB D + 12 (Zr + D + 1))` when `2X + 2 ≤ 2^D` and `Wv < 2^D`;
* `cB_add`: `cB (x + y) ≤ 2 cB x + 2 cB y`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB

/-- Close a side goal of a block: a register bound or a value bound. -/
macro "blkc" : tactic => `(tactic| first | assumption | trivial | omega | (norm_cast; omega) | (simp; omega))

/-- Close a cast identity. -/
macro "fcK" : tactic => `(tactic| first | (push_cast; ring) | push_cast | norm_cast | simp)

theorem cB_add (x y : ℕ) : cB (x + y) ≤ 2 * cB x + 2 * cB y := by
  unfold cB; zify
  nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ)), (Nat.cast_nonneg x : (0 : ℤ) ≤ x), (Nat.cast_nonneg y : (0 : ℤ) ≤ y)]


theorem le_cB (Z : ℕ) : Z + 1 ≤ cB Z := by
  unfold cB; nlinarith

/-! ### Straight-line blocks -/

/-- The value of a register or literal operand in a register file. -/
def aV (f : ℕ → ℤ) : Arg → ℤ
  | .imm k => k
  | .reg r => f r
  | .idx _ _ => 0

/-- A cheap register or literal operand. -/
def AOK (Zr D : ℕ) (f : ℕ → ℤ) : Arg → Prop
  | .imm k => k.natAbs < 2 ^ D
  | .reg r => r < 2 ^ Zr ∧ (f r).natAbs < 2 ^ D
  | .idx _ _ => False

/-- The register file after one register instruction. -/
def insR : Ins → (ℕ → ℤ) → (ℕ → ℤ)
  | .op o (.reg d) x y, f => Function.update f d (o.app (aV f x) (aV f y))
  | .mov (.reg d) x, f => Function.update f d (aV f x)
  | _, f => f

/-- The register file after a block. -/
def regsAfter : List Ins → (ℕ → ℤ) → (ℕ → ℤ)
  | [], f => f
  | i :: is, f => regsAfter is (insR i f)

/-- One cheap register instruction. -/
def InsOK (Zr D : ℕ) : Ins → (ℕ → ℤ) → Prop
  | .op o (.reg d) x y, f => d < 2 ^ Zr ∧ AOK Zr D f x ∧ AOK Zr D f y ∧ (o.app (aV f x) (aV f y)).natAbs < 2 ^ D
  | .mov (.reg d) x, f => d < 2 ^ Zr ∧ AOK Zr D f x
  | _, _ => False

/-- Every instruction of the block is cheap. -/
def BlkOK (Zr D : ℕ) : List Ins → (ℕ → ℤ) → Prop
  | [], _ => True
  | i :: is, f => InsOK Zr D i f ∧ BlkOK Zr D is (insR i f)

theorem AOK.val_eq {Zr D : ℕ} {s : St} : ∀ {x : Arg}, AOK Zr D s.reg x → x.val s = aV s.reg x
  | .imm _, _ => rfl
  | .reg _, _ => rfl
  | .idx _ _, h => h.elim

theorem AOK.cost_le {Zr D : ℕ} {s : St} : ∀ {x : Arg}, AOK Zr D s.reg x → x.cost s ≤ Zr + D + 1
  | .imm k, h => by have := Nat.size_le.2 h; show k.natAbs.size + 1 ≤ _; omega
  | .reg _, h => acc_le h.1 h.2
  | .idx _ _, h => h.elim

theorem AOK.abs_lt {Zr D : ℕ} {f : ℕ → ℤ} : ∀ {x : Arg}, AOK Zr D f x → (aV f x).natAbs < 2 ^ D
  | .imm _, h => h
  | .reg _, h => h.2
  | .idx _ _, h => h.elim

/-- **One cheap register instruction.** -/
theorem ins_spec {Zr D : ℕ} (i : Ins) (s : St) (h : InsOK Zr D i s.reg) :
    ((Prog.ins i).run s).val = { s with reg := insR i s.reg } ∧
      ((Prog.ins i).run s).cost ≤ 3 * (Zr + D + 1) + cB D := by
  match i, h with
  | .op o (.reg d) x y, ⟨hd, hx, hy, hr⟩ =>
    have ex := AOK.val_eq hx
    have ey := AOK.val_eq hy
    refine ⟨?_, ?_⟩
    · show s.setReg d (o.app (x.val s) (y.val s)) = _
      rw [ex, ey]; rfl
    · show x.cost s + y.cost s + cI (x.val s) (y.val s) + acc d (o.app (x.val s) (y.val s)) ≤ _
      have h1 := AOK.cost_le hx
      have h2 := AOK.cost_le hy
      rw [ex, ey]
      have h3 : cI (aV s.reg x) (aV s.reg y) ≤ cB D := cI_le_cB (AOK.abs_lt hx) (AOK.abs_lt hy)
      have h4 : acc d (o.app (aV s.reg x) (aV s.reg y)) ≤ Zr + D + 1 := acc_le hd hr
      omega
  | .mov (.reg d) x, ⟨hd, hx⟩ =>
    have ex := AOK.val_eq hx
    refine ⟨?_, ?_⟩
    · show s.setReg d (x.val s) = _
      rw [ex]; rfl
    · show x.cost s + acc d (x.val s) ≤ _
      have h1 := AOK.cost_le hx
      rw [ex]
      have h4 : acc d (aV s.reg x) ≤ Zr + D + 1 := acc_le hd (AOK.abs_lt hx)
      omega

/-- **A cheap block**: the registers `regsAfter`, the arrays and the tape kept, an explicit time. -/
theorem block_spec {Zr D : ℕ} : ∀ (is : List Ins) (s : St), BlkOK Zr D is s.reg →
    ((Prog.block is).run s).val = { s with reg := regsAfter is s.reg } ∧
      ((Prog.block is).run s).cost ≤ is.length * (3 * (Zr + D + 1) + cB D)
  | [], s, _ => ⟨rfl, by simp [Prog.block]⟩
  | i :: is, s, ⟨h1, h2⟩ => by
    obtain ⟨e1, c1⟩ := ins_spec i s h1
    have h2' : BlkOK Zr D is ({ s with reg := insR i s.reg } : St).reg := h2
    obtain ⟨e2, c2⟩ := block_spec is _ h2'
    refine ⟨?_, ?_⟩
    · show ((Prog.block is).run ((Prog.ins i).run s).val).val = _
      rw [e1, e2]; rfl
    · show ((Prog.ins i).run s).cost + ((Prog.block is).run ((Prog.ins i).run s).val).cost ≤
        (is.length + 1) * (3 * (Zr + D + 1) + cB D)
      rw [e1, Nat.add_one_mul]
      generalize is.length * (3 * (Zr + D + 1) + cB D) = Q at c2 ⊢
      omega

theorem block_val {Zr D : ℕ} {is : List Ins} {s : St} (h : BlkOK Zr D is s.reg) :
    ((Prog.block is).run s).val.reg = regsAfter is s.reg ∧ ((Prog.block is).run s).val.arr = s.arr ∧
      ((Prog.block is).run s).val.out = s.out := by
  rw [(block_spec is s h).1]; exact ⟨rfl, rfl, rfl⟩

/-! ### The ceiling logarithm -/

theorem pow_clog_le (X : ℕ) : 2 ^ Nat.clog 2 X ≤ 2 * X + 1  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.SubcubicFile.TermCount.pow_clog_le, *]

/-- The test of a round: `2^{min i c} < X` exactly when `i < ⌈log₂ X⌉`. -/
theorem clog_test (X i : ℕ) : 2 ^ min i (Nat.clog 2 X) < X ↔ i < Nat.clog 2 X := by
  by_cases hi : i < Nat.clog 2 X
  · rw [min_eq_left hi.le]; exact ⟨fun _ => hi, fun _ => Nat.pow_lt_of_lt_clog hi⟩
  · rw [min_eq_right (by omega)]
    exact ⟨fun h => absurd (Nat.le_pow_clog (b := 2) (by norm_num) X) (by omega), fun h => absurd h hi⟩

/-- The instructions of one round of the ceiling logarithm. -/
def clogL (xr kr yr cr tr : ℕ) : List Ins :=
  [.op .lt (.reg cr) (.reg yr) (.reg xr), .op .add (.reg kr) (.reg kr) (.reg cr),
    .op .mul (.reg tr) (.reg yr) (.reg cr), .op .add (.reg yr) (.reg yr) (.reg tr)]

theorem clogBody_eq (xr kr yr cr tr : ℕ) : clogBody xr kr yr cr tr = Prog.block (clogL xr kr yr cr tr) := rfl

/-- **One round of the ceiling logarithm.** -/
theorem clogBody_spec (xr kr yr cr tr Zr D : ℕ) (hky : kr ≠ yr) (hkc : kr ≠ cr) (hkt : kr ≠ tr)
    (hyc : yr ≠ cr) (hyt : yr ≠ tr) (hct : cr ≠ tr) (hxk : xr ≠ kr) (hxy : xr ≠ yr) (hxc : xr ≠ cr)
    (hxt : xr ≠ tr) (hx : xr < 2 ^ Zr) (hk : kr < 2 ^ Zr) (hy : yr < 2 ^ Zr) (hc : cr < 2 ^ Zr)
    (ht : tr < 2 ^ Zr) (X Wv i : ℕ) (hXD : 2 * X + 2 ≤ 2 ^ D) (hWD : Wv < 2 ^ D) (hcW : Nat.clog 2 X ≤ Wv)
    (s : St) (hX : s.reg xr = X) (hy0 : s.reg yr = ((2 ^ min i (Nat.clog 2 X) : ℕ) : ℤ))
    (hk0 : s.reg kr = (min i (Nat.clog 2 X) : ℕ)) :
    ((clogBody xr kr yr cr tr).run s).val.reg yr = ((2 ^ min (i + 1) (Nat.clog 2 X) : ℕ) : ℤ) ∧
    ((clogBody xr kr yr cr tr).run s).val.reg kr = (min (i + 1) (Nat.clog 2 X) : ℕ) ∧
    (∀ r, r ≠ kr → r ≠ yr → r ≠ cr → r ≠ tr → ((clogBody xr kr yr cr tr).run s).val.reg r = s.reg r) ∧
    ((clogBody xr kr yr cr tr).run s).val.arr = s.arr ∧ ((clogBody xr kr yr cr tr).run s).val.out = s.out ∧
    ((clogBody xr kr yr cr tr).run s).cost ≤ 4 * (3 * (Zr + D + 1) + cB D) := by
  set c := Nat.clog 2 X with hcdef
  have hpc : 2 ^ c ≤ 2 * X + 1 := pow_clog_le X
  have hXD' : X < 2 ^ D := by omega
  have hcD : c < 2 ^ D := by omega
  have hc2 : 2 ^ c < 2 ^ D := by omega
  have hD1 : 1 < 2 ^ D := by omega
  rw [clogBody_eq]
  by_cases hic : i < c
  · have hk1 : min i c = i := min_eq_left hic.le
    have hk2 : min (i + 1) c = i + 1 := min_eq_left hic
    have hpi : 2 ^ i < X := Nat.pow_lt_of_lt_clog hic
    have hp1 : 2 ^ (i + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hic
    have hp2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; ring
    rw [hk1] at hy0 hk0
    rw [hk2]
    have htest : ((2 ^ i : ℕ) : ℤ) < (X : ℤ) := by exact_mod_cast hpi
    have hB : BlkOK Zr D (clogL xr kr yr cr tr) s.reg := by
      simp (disch := omega) only [clogL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
        Function.update_of_ne, hX, hy0, hk0, Op.app, htest, ↓reduceIte]
      repeat' apply And.intro
      all_goals blkc
    obtain ⟨e1, c1⟩ := block_spec _ s hB
    refine ⟨?_, ?_, ?_, by rw [e1], by rw [e1], by simpa [clogL] using c1⟩
    · rw [e1]
      simp (disch := omega) only [clogL, regsAfter, insR, aV, Function.update_self, Function.update_of_ne, hX,
        hy0, hk0, Op.app, htest, ↓reduceIte]
      rw [hp2]; fcK
    · rw [e1]
      simp (disch := omega) only [clogL, regsAfter, insR, aV, Function.update_self, Function.update_of_ne, hX,
        hy0, hk0, Op.app, htest, ↓reduceIte]
      fcK
    · intro r h1 h2 h3 h4
      rw [e1]
      simp (disch := omega) only [clogL, regsAfter, insR, Function.update_of_ne]
  · have hk1 : min i c = c := min_eq_right (by omega)
    have hk2 : min (i + 1) c = c := min_eq_right (by omega)
    have hXc : X ≤ 2 ^ c := Nat.le_pow_clog (b := 2) (by norm_num) X
    have htest : ¬ ((2 ^ c : ℕ) : ℤ) < (X : ℤ) := by
      have : ¬ 2 ^ c < X := by omega
      exact_mod_cast this
    rw [hk1] at hy0 hk0
    rw [hk2]
    have hB : BlkOK Zr D (clogL xr kr yr cr tr) s.reg := by
      simp (disch := omega) only [clogL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
        Function.update_of_ne, hX, hy0, hk0, Op.app, htest, ↓reduceIte]
      repeat' apply And.intro
      all_goals blkc
    obtain ⟨e1, c1⟩ := block_spec _ s hB
    refine ⟨?_, ?_, ?_, by rw [e1], by rw [e1], by simpa [clogL] using c1⟩
    · rw [e1]
      simp (disch := omega) only [clogL, regsAfter, insR, aV, Function.update_self, Function.update_of_ne, hX,
        hy0, hk0, Op.app, htest, ↓reduceIte]
      fcK
    · rw [e1]
      simp (disch := omega) only [clogL, regsAfter, insR, aV, Function.update_self, Function.update_of_ne, hX,
        hy0, hk0, Op.app, htest, ↓reduceIte]
      fcK
    · intro r h1 h2 h3 h4
      rw [e1]
      simp (disch := omega) only [clogL, regsAfter, insR, Function.update_of_ne]

/-- **The ceiling logarithm**: `⌈log₂ X⌉` in register `kr`, registers outside `kr, yr, cr, tr`, the arrays
and the tape kept, an explicit time. -/
theorem clogS_spec (xr kr yr cr tr Wr Zr D : ℕ) (hky : kr ≠ yr) (hkc : kr ≠ cr) (hkt : kr ≠ tr)
    (hyc : yr ≠ cr) (hyt : yr ≠ tr) (hct : cr ≠ tr) (hxk : xr ≠ kr) (hxy : xr ≠ yr) (hxc : xr ≠ cr)
    (hxt : xr ≠ tr) (hWk : Wr ≠ kr) (hWy : Wr ≠ yr) (hx : xr < 2 ^ Zr) (hk : kr < 2 ^ Zr) (hy : yr < 2 ^ Zr)
    (hc : cr < 2 ^ Zr) (ht : tr < 2 ^ Zr) (hW : Wr < 2 ^ Zr) (X Wv : ℕ) (hXD : 2 * X + 2 ≤ 2 ^ D)
    (hWD : Wv < 2 ^ D) (hcW : Nat.clog 2 X ≤ Wv) (s : St) (hX : s.reg xr = X) (hWv : s.reg Wr = Wv) :
    ((clogS xr kr yr cr tr Wr).run s).val.reg kr = (Nat.clog 2 X : ℤ) ∧
    (∀ r, r ≠ kr → r ≠ yr → r ≠ cr → r ≠ tr → ((clogS xr kr yr cr tr Wr).run s).val.reg r = s.reg r) ∧
    ((clogS xr kr yr cr tr Wr).run s).val.arr = s.arr ∧ ((clogS xr kr yr cr tr Wr).run s).val.out = s.out ∧
    ((clogS xr kr yr cr tr Wr).run s).cost ≤ 3 * (Zr + D + 3) + Wv * (5 * cB D + 12 * (Zr + D + 1)) := by
  set c := Nat.clog 2 X with hcdef
  have hD1 : 1 < 2 ^ D := by omega
  set s1 := s.setReg yr 1 with hs1
  set s2 := s1.setReg kr 0 with hs2
  have e12 : ((Prog.seq (.ins (.mov (.reg yr) (.imm 1))) (.seq (.ins (.mov (.reg kr) (.imm 0)))
      (.rep (.reg Wr) (clogBody xr kr yr cr tr)))).run s).val =
      ((Prog.rep (.reg Wr) (clogBody xr kr yr cr tr)).run s2).val := rfl
  have c12 : ((Prog.seq (.ins (.mov (.reg yr) (.imm 1))) (.seq (.ins (.mov (.reg kr) (.imm 0)))
      (.rep (.reg Wr) (clogBody xr kr yr cr tr)))).run s).cost =
      ((1 : ℤ).natAbs.size + 1 + acc yr 1) + (((0 : ℤ).natAbs.size + 1 + acc kr 0) +
        ((Prog.rep (.reg Wr) (clogBody xr kr yr cr tr)).run s2).cost) := rfl
  let I : ℕ → St → Prop := fun m u => m ≤ Wv ∧ u.reg yr = ((2 ^ min (Wv - m) c : ℕ) : ℤ) ∧
    u.reg kr = (min (Wv - m) c : ℕ) ∧ (∀ r, r ≠ kr → r ≠ yr → r ≠ cr → r ≠ tr → u.reg r = s.reg r) ∧
    u.arr = s.arr ∧ u.out = s.out
  have hstep : ∀ m u, I (m + 1) u → I m ((clogBody xr kr yr cr tr).run u).val ∧
      ((clogBody xr kr yr cr tr).run u).cost ≤ 4 * (3 * (Zr + D + 1) + cB D) := by
    intro m u ⟨hm, huy, huk, hur, hua, huo⟩
    have hux : u.reg xr = X := by rw [hur xr hxk hxy hxc hxt, hX]
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := clogBody_spec xr kr yr cr tr Zr D hky hkc hkt hyc hyt hct hxk hxy hxc
      hxt hx hk hy hc ht X Wv (Wv - (m + 1)) hXD hWD hcW u hux huy huk
    have e : Wv - (m + 1) + 1 = Wv - m := by omega
    rw [e] at b1 b2
    exact ⟨⟨by omega, b1, b2, fun r h1 h2 h3 h4 => (b3 r h1 h2 h3 h4).trans (hur r h1 h2 h3 h4),
      b4.trans hua, b5.trans huo⟩, b6⟩
  have hI : I Wv s2 := by
    refine ⟨le_rfl, ?_, ?_, ?_, rfl, rfl⟩
    · rw [Nat.sub_self]; simp [hs2, hs1, St.setReg, Function.update_of_ne hky.symm]
    · rw [Nat.sub_self]; simp [hs2, St.setReg]
    · intro r h1 h2 _ _; simp [hs2, hs1, St.setReg, h1, h2]
  have hit := iter_rule (clogBody xr kr yr cr tr).run (cN Wv 1) (4 * (3 * (Zr + D + 1) + cB D)) I hstep Wv s2 hI
  have hcnt : (Arg.val s2 (.reg Wr)).toNat = Wv := by
    show (s2.reg Wr).toNat = Wv
    rw [show s2.reg Wr = s.reg Wr by simp [hs2, hs1, St.setReg, hWk, hWy], hWv]; simp
  obtain ⟨⟨_, _, hfk, hfr, hfa, hfo⟩, hfc⟩ := hit
  rw [Nat.sub_zero, min_eq_right hcW] at hfk
  have hval : ((clogS xr kr yr cr tr Wr).run s).val =
      (iter (clogBody xr kr yr cr tr).run (cN Wv 1) Wv s2).val := by
    show ((Prog.seq (.ins (.mov (.reg yr) (.imm 1))) (.seq (.ins (.mov (.reg kr) (.imm 0)))
      (.rep (.reg Wr) (clogBody xr kr yr cr tr)))).run s).val = _
    rw [e12, run_rep_val, hcnt]
  refine ⟨by rw [hval]; exact hfk, fun r h1 h2 h3 h4 => by rw [hval]; exact hfr r h1 h2 h3 h4,
    by rw [hval]; exact hfa, by rw [hval]; exact hfo, ?_⟩
  show ((Prog.seq (.ins (.mov (.reg yr) (.imm 1))) (.seq (.ins (.mov (.reg kr) (.imm 0)))
      (.rep (.reg Wr) (clogBody xr kr yr cr tr)))).run s).cost ≤ _
  rw [c12, run_rep_cost, hcnt]
  have hs2W : s2.reg Wr = Wv := by rw [show s2.reg Wr = s.reg Wr by simp [hs2, hs1, St.setReg, hWk, hWy], hWv]
  have f1 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
  have f0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
  have a1 : acc yr (1 : ℤ) ≤ Zr + D + 1 := acc_le hy (by simpa using hD1)
  have a0 : acc kr (0 : ℤ) ≤ Zr + D + 1 := acc_le hk (by simp)
  have aW : Arg.cost s2 (.reg Wr) ≤ Zr + D + 1 := by
    show acc Wr (s2.reg Wr) ≤ _; rw [hs2W]; exact acc_le hW (by simpa using hWD)
  have hN : cN Wv 1 ≤ cB D := cN_le_cB hWD hD1
  have e3 : Wv * (cN Wv 1 + 4 * (3 * (Zr + D + 1) + cB D)) ≤ Wv * (5 * cB D + 12 * (Zr + D + 1)) :=
    Nat.mul_le_mul le_rfl (by omega)
  generalize Wv * (cN Wv 1 + 4 * (3 * (Zr + D + 1) + cB D)) = Q at hfc e3
  generalize Wv * (5 * cB D + 12 * (Zr + D + 1)) = R at e3 ⊢
  omega

end W1gb

end IBC

end LinearQuerySynthesis

