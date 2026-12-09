import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Bound
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb6

set_option autoImplicit false

/-!
A level table is written by `wrLoop` (`IBC.W1jB.wrLoop_spec`) over the levels `k < J n`; its body loads the
13 level atoms `asL n p k` into `B + 20 … B + 32` (`loadP`: the level, six cells of the level arrays, `oc k`
from `ocR k` and `oc 0`) and evaluates one expression (`evP_spec`), or subtracts one after it, or copies
a constant register.

* `LvBase`: the level arrays, the level block, `oc 0` and the four constants in place;
* **`loadP_spec`** (atom loader; downstream `bodyT_spec`, `tabW_spec`, and `tabsW_spec` are proved in
 `W1gc/Cb8.lean` and `W1gc/Cb9.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- The kind of a level table. -/
inductive TK where
  | nat (e : AE)
  | dec (e : AE)
  | cst (m : ℕ)

/-- The load of the level atoms. -/
def loadP (B a : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg (B + 24)) (.reg (B + 12))),
  .ins (.mov (.reg (B + 25)) (.idx (a + 1) (B + 12))),
  .ins (.mov (.reg (B + 26)) (.idx (a + 2) (B + 12))),
  .ins (.mov (.reg (B + 27)) (.idx (a + 3) (B + 12))),
  .ins (.mov (.reg (B + 28)) (.idx (a + 4) (B + 12))),
  .ins (.mov (.reg (B + 29)) (.idx (a + 5) (B + 12))),
  .ins (.mov (.reg (B + 30)) (.idx (a + 6) (B + 12))),
  .ins (.mov (.reg (B + 31)) (.idx (a + 7) (B + 12))),
  .ins (.op .add (.reg (B + 31)) (.reg (B + 31)) (.reg (B + 73)))]

/-- The body of a level table. -/
def bodyT (B a : ℕ) : TK → Prog
  | .nat e => .seq (loadP B a) (evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e)
  | .dec e => .seq (loadP B a)
      (.seq (evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e) (.ins (.op .sub (.reg (B + 13)) (.reg (B + 13)) (.imm 1))))
  | .cst m => .ins (.mov (.reg (B + 13)) (.reg (B + m)))

/-- **A level table** in array `A`. -/
def tabW (B a A : ℕ) (tk : TK) : Prog := wrLoop A (B + 12) (B + 13) (B + 14) (bodyT B a tk)

/-- The four constants of the level tables. -/
def cv (n p : ℕ) : ℕ → ℤ
  | 91 => ClC.CPar.wim (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0)
  | 92 => WireT.wrR n p (RS.rCh n p)
  | 93 => WireT.wiR n p (RS.rCh n p)
  | _ => ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) - 2 ^ Bin.PrmB.bZ n p

/-- The entries of a level table. -/
def fT (n p : ℕ) : TK → ℕ → ℤ
  | .nat e, k => (e.eval (asL n p k) : ℤ)
  | .dec e, k => (e.eval (asL n p k) : ℤ) - 1
  | .cst m, _ => cv n p m

/-- **The level invariant.** -/
def LvBase (B a n p : ℕ) (s : St) : Prop :=
  (∀ i < Prm.J n, ∀ m, 1 ≤ m → m ≤ 7 → s.arr (a + m) i = lvA n p i m) ∧
    s.reg (B + 20) = n ∧ s.reg (B + 21) = p ∧ s.reg (B + 22) = RS.rCh n p ∧ s.reg (B + 23) = Prm.J n ∧
    s.reg (B + 32) = (WireC.iB n p (RS.rCh n p) (Prm.J n) : ℤ) ∧ s.reg (B + 33) = (ZT n p : ℤ) ∧
    s.reg (B + 73) = (WireC.oc n p (RS.rCh n p) 0 : ℤ) ∧ ∀ m, 91 ≤ m → m ≤ 94 → s.reg (B + m) = cv n p m

/-- A kind is admissible: an expression of the level lists, or one of the four constants. -/
def TKok : TK → Prop
  | .nat e => e ∈ cbE ∨ e ∈ czE
  | .dec e => e ∈ cbE ∨ e ∈ czE
  | .cst m => 91 ≤ m ∧ m ≤ 94

/-- The charge of one evaluation of a level expression. -/
def EVt (n p Y : ℕ) : ℕ := 8 * (AE.opsL cbE + AE.opsL czE + 1) * AE.opC (ZT n p) * cB Y

/-- The time of one body. -/
def cBody (n p Y : ℕ) : ℕ :=
  2 * ((Y + ZT n p) + ZT n p + 1) + 7 * (5 * ((Y + ZT n p) + ZT n p + 1)) +
    (3 * ((Y + ZT n p) + ZT n p + 1) + cB (ZT n p)) + EVt n p Y + (3 * ((Y + ZT n p) + ZT n p + 1) + cB (ZT n p))

/-- The time of one table. -/
def cTab (n p Y : ℕ) : ℕ :=
  (3 * (Y + ZT n p) + 4) + Prm.J n * (3 * cB (Y + ZT n p) + cBody n p Y + 10 * (Y + ZT n p) + 2 * ZT n p + 8)

theorem lvA_lt (n p i m : ℕ) (hi : i < Prm.J n) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) : (lvA n p i m).natAbs < 2 ^ ZT n p := by
  have hZe : ZT n p = 1048576 * (n + p + 1) + 2 := by unfold ZT; simp only [pow_one]
  have hn2 : 2 ^ n < 2 ^ ZT n p := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natAbs_cast_lt (lt_of_le_of_lt (_root_.LinearQuerySynthesis.IBC.W12n.kL_le n i (by omega)) hn2)
  · exact natAbs_cast_lt (lt_of_le_of_lt (_root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (i + 1)) hn2)
  · exact natAbs_cast_lt (lt_of_le_of_lt (_root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (i + 1 + 1)) hn2)
  · exact natAbs_cast_lt (lt_of_le_of_lt (_root_.LinearQuerySynthesis.IBC.W12n.kL_le n (i + 1) (by omega)) hn2)
  · exact natAbs_cast_lt (lt_of_le_of_lt (_root_.LinearQuerySynthesis.IBC.W12n.eS_le4096 n p (i + 1)) (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self))
  · exact natAbs_cast_lt (lt_Z n p _ 397 (_root_.LinearQuerySynthesis.IBC.W12n.iB_le n p i (by omega)) (by norm_num))
  · exact natAbs_cast_lt (lt_Z n p _ 420 ((ocR_le _ _ _ _).trans (oc_le n p i (by omega))) (by norm_num))

theorem cv_lt (n p m : ℕ) (h1 : 91 ≤ m) (h2 : m ≤ 94) : (cv n p m).natAbs < 2 ^ ZT n p := by
  obtain ⟨_, _, hzb, _⟩ := cg_bounds n p
  have hK3 := eK_ge n p
  obtain ⟨hwre, hwim⟩ := wre_lt n p
  obtain ⟨hwr, hwi⟩ := wrR_lt n p
  have hb3 : (2 : ℕ) ^ (Bin.PrmB.bZ n p + 3) ≤ 2 ^ ZT n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb2 : (2 : ℕ) ^ (Bin.PrmB.bZ n p + 3) = 2 * 2 ^ (Bin.PrmB.bZ n p + 2) := by rw [pow_succ]; ring
  have hp2 : 2 ^ Bin.PrmB.bZ n p < 2 ^ (Bin.PrmB.bZ n p + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rcases (show m = 91 ∨ m = 92 ∨ m = 93 ∨ m = 94 by omega) with rfl | rfl | rfl | rfl
  · show (ClC.CPar.wim _).natAbs < _; omega
  · exact hwr
  · exact hwi
  · show (ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) - 2 ^ Bin.PrmB.bZ n p).natAbs < _
    have := Int.natAbs_sub_le (ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0))
      ((2 : ℤ) ^ Bin.PrmB.bZ n p)
    have e : ((2 : ℤ) ^ Bin.PrmB.bZ n p).natAbs = 2 ^ Bin.PrmB.bZ n p := by
      rw [Int.natAbs_pow]; rfl
    rw [e] at this
    omega

set_option maxHeartbeats 1000000 in
/-- **The load of the level atoms.** -/
theorem loadP_spec (B a Y n p k : ℕ) (hY : B + 128 + ScC < 2 ^ Y) (ha : a + 8 < 2 ^ Y) (hk : k < Prm.J n)
    (u : St) (hb : LvBase B a n p u) (h12 : u.reg (B + 12) = (k : ℤ)) :
    (AtomsAt ((loadP B a).run u).val (B + 20) (asL n p k) (B + 33) (ZT n p) ∧
      (∀ j, (j < B + 24 ∨ B + 31 < j) → ((loadP B a).run u).val.reg j = u.reg j) ∧
      ((loadP B a).run u).val.arr = u.arr ∧ ((loadP B a).run u).val.out = u.out) ∧
      ((loadP B a).run u).cost ≤ 2 * ((Y + ZT n p) + ZT n p + 1) + 7 * (5 * ((Y + ZT n p) + ZT n p + 1)) +
        (3 * ((Y + ZT n p) + ZT n p + 1) + cB (ZT n p)) := by
  obtain ⟨harr, h20, h21, h22, h23, h32, h33, h73, _⟩ := hb
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  set Yw := Y + Z with hYw
  have hYle : ∀ x, x < 2 ^ Y → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZle : ∀ x, x < 2 ^ Z → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR : ∀ j, j ≤ 128 + ScC → B + j < 2 ^ Yw := fun j hj => hYle _ (by omega)
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hJ := Prm.J_le n
  have hkY : k < 2 ^ Yw := hZle _ (lt_of_lt_of_le hk (by omega) |>.trans hZpow)
  have hA : ∀ m, 1 ≤ m → m ≤ 7 → a + m < 2 ^ Yw := fun m _ _ => hYle _ (by omega)
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 24) (B + 12) Yw Z (hR 24 (by omega)) (hR 12 (by omega)) u
    (by rw [h12]; exact natAbs_cast_lt (lt_of_lt_of_le hk (by omega) |>.trans hZpow))
  set u1 := u.setReg (B + 24) (u.reg (B + 12)) with hu1
  have rd : ∀ (d m : ℕ) (t : St), 25 ≤ d → d ≤ 31 → 1 ≤ m → m ≤ 7 → t.reg (B + 12) = (k : ℤ) → t.arr = u.arr →
      ((Prog.ins (.mov (.reg (B + d)) (.idx (a + m) (B + 12)))).run t).val = t.setReg (B + d) (lvA n p k m) ∧
      ((Prog.ins (.mov (.reg (B + d)) (.idx (a + m) (B + 12)))).run t).cost ≤ 5 * (Yw + Z + 1) :=
    fun d m t hd1 hd2 hm1 hm7 ht ha' => by
      obtain ⟨x1, x2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + d) (a + m) (B + 12) Yw Z (hR d (by omega)) (hA m hm1 hm7) (hR 12 (by omega)) t
        k ht hkY (by rw [ha', harr k hk m hm1 hm7]; exact lvA_lt n p k m hk hm1 hm7)
      exact ⟨by rw [x1, ha', harr k hk m hm1 hm7], x2⟩
  have j1 : u1.reg (B + 12) = (k : ℤ) := by rw [hu1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h12]
  obtain ⟨e2, c2⟩ := rd 25 1 u1 (by omega) (by omega) (by omega) (by omega) j1 rfl
  set u2 := u1.setReg (B + 25) (lvA n p k 1) with hu2
  obtain ⟨e3, c3⟩ := rd 26 2 u2 (by omega) (by omega) (by omega) (by omega)
    (by rw [hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), j1]) rfl
  set u3 := u2.setReg (B + 26) (lvA n p k 2) with hu3
  obtain ⟨e4, c4⟩ := rd 27 3 u3 (by omega) (by omega) (by omega) (by omega)
    (by rw [hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), j1]) rfl
  set u4 := u3.setReg (B + 27) (lvA n p k 3) with hu4
  have j4 : u4.reg (B + 12) = (k : ℤ) := by
    rw [hu4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), j1]
  obtain ⟨e5, c5⟩ := rd 28 4 u4 (by omega) (by omega) (by omega) (by omega) j4 rfl
  set u5 := u4.setReg (B + 28) (lvA n p k 4) with hu5
  obtain ⟨e6, c6⟩ := rd 29 5 u5 (by omega) (by omega) (by omega) (by omega)
    (by rw [hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), j4]) rfl
  set u6 := u5.setReg (B + 29) (lvA n p k 5) with hu6
  obtain ⟨e7, c7⟩ := rd 30 6 u6 (by omega) (by omega) (by omega) (by omega)
    (by rw [hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), j4]) rfl
  set u7 := u6.setReg (B + 30) (lvA n p k 6) with hu7
  obtain ⟨e8, c8⟩ := rd 31 7 u7 (by omega) (by omega) (by omega) (by omega)
    (by rw [hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      j4]) rfl
  set u8 := u7.setReg (B + 31) (lvA n p k 7) with hu8
  have k8 : ∀ j, (j < B + 24 ∨ B + 31 < j) → u8.reg j = u.reg j := fun j hj => by
    rw [hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
  have hoc := oc_le n p k (by omega)
  have hocv : WireC.oc n p (RS.rCh n p) k < 2 ^ Z := lt_Z n p _ 420 hoc (by norm_num)
  have hoc0 : WireC.oc n p (RS.rCh n p) 0 < 2 ^ Z := lt_Z n p _ 420 (oc_le n p 0 (by omega)) (by norm_num)
  have hocE := oc_eq n p (RS.rCh n p) k
  have hoc0E := oc_eq n p (RS.rCh n p) 0
  have r31 : u8.reg (B + 31) = (ocR n p (RS.rCh n p) k : ℤ) := by rw [hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
  have r73 : u8.reg (B + 73) = (WireC.oc n p (RS.rCh n p) 0 : ℤ) := by rw [k8 _ (by omega), h73]
  obtain ⟨e9, c9⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 31) (.reg (B + 31)) (.reg (B + 73)) u8 (Y := Yw) (D := Z) (hR 31 (by omega))
    ⟨hR 31 (by omega), by rw [r31]; exact natAbs_cast_lt (lt_of_le_of_lt (ocR_le _ _ _ _) hocv)⟩
    ⟨hR 73 (by omega), by rw [r73]; exact natAbs_cast_lt hoc0⟩
    (by show (u8.reg (B + 31) + u8.reg (B + 73)).natAbs < _; rw [r31, r73]
        exact (natAbs_cast_lt hocv).trans_le' (by
          rw [hocE, show ocR n p (RS.rCh n p) 0 = 0 from rfl] at *; push_cast; omega))
  set u9 := u8.setReg (B + 31) (Op.app .add (Arg.val u8 (.reg (B + 31))) (Arg.val u8 (.reg (B + 73)))) with hu9
  have key := _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e1 c1 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e2 c2 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e3 c3 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e4 c4 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e5 c5 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e6 c6 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e7 c7 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e8 c8 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u9) e9 c9 <| chain_nil (Q := fun t => t = u9) rfl
  have hval : ((loadP B a).run u).val = u9 := key.1
  rw [hval]
  refine ⟨⟨⟨fun i hi => ?_, by rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k8 _ (by omega), h33]⟩, fun j hj => by
    rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k8 j hj], rfl, rfl⟩, ?_⟩
  · simp only [asL, List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
      i = 12 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k8 _ (by omega), add_zero, h20]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k8 _ (by omega), h21]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k8 _ (by omega), h22]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k8 _ (by omega), h23]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, h12]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [show B + 20 + 11 = B + 31 by omega, hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
      show u8.reg (B + 31) + u8.reg (B + 73) = _
      rw [r31, r73]
      show _ = ((WireC.oc n p (RS.rCh n p) k : ℕ) : ℤ)
      rw [hocE, hoc0E, show ocR n p (RS.rCh n p) 0 = 0 from rfl]; push_cast; ring
    · rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k8 _ (by omega), h32]; rfl
  · refine key.2.trans ?_
    clear * - hZdef hYw
    omega

end W1gc

end IBC

end LinearQuerySynthesis

