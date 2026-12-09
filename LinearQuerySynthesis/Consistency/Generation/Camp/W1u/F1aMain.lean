import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Code
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Main
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.F1aCode

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Ev.envAt`, `Ev.ctxAt`, `flag_lt`, `bin_case`, `rd_case`, `prm_case`, ...). -/


/-! ## Section definitions (`Ev.envAt`, `Ev.ctxAt`, `flag_lt`, `bin_case`, `rd_case`, ...) -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1uF

open Exec Gen

namespace TmplM

theorem Ev.envAt {P : Prog} {d : ℕ} {s : St} {v : ℤ} {C : ℕ} (h : Ev P d s v C) {g T : ℕ} {E : Env}
    (hE : EnvAt s g T E) : EnvAt (P.run s).val g T E := by
  unfold EnvAt at hE ⊢; rw [h.2.2.1]; exact hE

theorem Ev.ctxAt {P : Prog} {d : ℕ} {s : St} {v : ℤ} {C : ℕ} (h : Ev P d s v C) {c L : ℕ}
    {ctx : List ℕ} (hL : ctx.length = L) (hd : c + L ≤ d) (hC : CtxAt s c ctx) :
    CtxAt (P.run s).val c ctx :=
  fun i hi => by rw [h.2.1 (c + i) (by omega)]; exact hC i hi




theorem flag_lt (cm : Cmp) (u v : ℕ) {Z : ℕ} (hZ : 1 ≤ Z) : ((cmpOp cm).app (u : ℤ) v).natAbs < 2 ^ Z := by
  have h1 := (cmp_flag cm u v).2
  have h2 : 2 ≤ 2 ^ Z := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  omega

/-- A binary operation of the template. -/
theorem bin_case {α : Type} (ι : α → ℤ) {o : Op} {f : α → α → Cnt α}
    (hf : ∀ a b : α, (f a b).cost = cI (ι a) (ι b) ∧ ι (f a b).val = o.app (ι a) (ι b))
    {P Q : Prog} {d R Z W : ℕ} {s : St} {cx cy : Cnt α} {Sx Sy : ℕ}
    (hP : Ev P d s (ι cx.val) (cx.cost + Sx * W))
    (hQ : Ev Q (d + 1) (P.run s).val (ι cy.val) (cy.cost + Sy * W))
    (hd : d + 1 ≤ R) (hu : (ι cx.val).natAbs < 2 ^ Z) (hv : (ι cy.val).natAbs < 2 ^ Z)
    (hw : (ι (f cx.val cy.val).val).natAbs < 2 ^ Z) (hW : 12 * (R.size + Z + 1) ≤ W) :
    Ev (bin o P Q d) d s (ι (cx >>= fun u => cy >>= fun v => f u v).val)
      ((cx >>= fun u => cy >>= fun v => f u v).cost + (Sx + Sy + 1) * W) := by
  refine (ev_bin hP hQ).mono ?_ ?_
  · simp only [val_bind]; exact ((hf _ _).2).symm
  · have h1 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := ι cx.val) (by omega) hu
    have h2 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d + 1) (R := R) (x := ι cy.val) hd hv
    have h3 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := o.app (ι cx.val) (ι cy.val)) (by omega)
      (by rw [← (hf _ _).2]; exact hw)
    simp only [cost_bind, (hf _ _).1]
    rw [add_mul, add_mul, one_mul]
    omega

/-- A table read of the template (`A` the array of the table, `i` the index template). -/
theorem rd_case {P : Prog} {A d R Z W : ℕ} {s : St} {j : ℕ} {Ci Si : ℕ} {x : ℤ}
    (hP : Ev P d s (j : ℤ) (Ci + Si * W)) (hx : s.arr A j = x) (hd : d ≤ R) (hA : A < 2 ^ Z)
    (hj : j < 2 ^ Z) (hxZ : x.natAbs < 2 ^ Z) (hW : 12 * (R.size + Z + 1) ≤ W) :
    Ev (rd P A d) d s x (Ci + (Si + 1) * W) := by
  refine (ev_rd (A := A) hP).mono hx ?_
  have h1 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := (j : ℤ)) hd (by simpa using hj)
  have h2 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := s.arr A j) hd (by rw [hx]; exact hxZ)
  have h3 := Nat.size_le.2 hA
  have h4 := Nat.size_le.2 hj
  have h5 := Nat.size_le.2 (show (s.arr A j).natAbs < 2 ^ Z by rw [hx]; exact hxZ)
  have h6 := Nat.size_le_size hd
  unfold acc at h1 h2 ⊢
  rw [add_mul, one_mul]
  omega

/-- A parameter read (`A` the array, `i` the index). -/
theorem prm_case {A d R Z W : ℕ} {s : St} {i : ℕ} {x : ℤ} (hx : s.arr A i = x) (hd : d ≤ R)
    (hA : A < 2 ^ Z) (hxZ : x.natAbs < 2 ^ Z) (hW : 12 * (R.size + Z + 1) ≤ W) :
    Ev (rd (ldI i d) A d) d s x (0 + (i.size + 1) * W) := by
  refine (ev_rd (A := A) (ev_ldI (i : ℤ) d s)).mono hx ?_
  have h2 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := s.arr A i) hd (by rw [hx]; exact hxZ)
  have h3 := Nat.size_le.2 hA
  have h5 := Nat.size_le.2 (show (s.arr A i).natAbs < 2 ^ Z by rw [hx]; exact hxZ)
  have h6 := Nat.size_le_size hd
  have h7 : i.size * 12 ≤ i.size * W := Nat.mul_le_mul_left _ (by omega)
  unfold acc at h2 ⊢
  simp only [Int.natAbs_natCast]
  rw [add_mul, one_mul]
  omega

/-- A constant. -/
theorem ld_case {d R Z W : ℕ} {s : St} {k : ℤ} {C S : ℕ} (hk : k.natAbs < 2 ^ Z) (hd : d ≤ R)
    (hS : 1 ≤ S) (hW : 12 * (R.size + Z + 1) ≤ W) : Ev (ldI k d) d s k (C + S * W) := by
  refine (ev_ldI k d s).mono rfl ?_
  have h1 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := k) hd hk
  have h2 := Nat.size_le.2 hk
  have h3 : W ≤ S * W := Nat.le_mul_of_pos_left W hS
  omega

/-- **The code of a natural-number template**: correct, at the counted cost plus `W` per unit of
`neSz`. -/
theorem neP_ev {g T L c : ℕ} {E : Env} {ctx : List ℕ} {Z R W : ℕ} (hL : ctx.length = L)
    (hA : g + 2 + 2 * T ≤ 2 ^ Z) (hZ : 1 ≤ Z) (hW : 12 * (R.size + Z + 1) ≤ W) :
    ∀ (t : NE) (d : ℕ), c + L ≤ d → d + neSz t ≤ R → t.Lt E ctx Z →
      ∀ s, EnvAt s g T E → CtxAt s c ctx →
        Ev (neP g T L c t d) d s ((t.evalC E ctx).val : ℤ) ((t.evalC E ctx).cost + neSz t * W)
  | .lit k, d, _, hR, hlt, s, _, _ => by
    have hk : k < 2 ^ Z := hlt
    exact ld_case (by simpa using hk) (by simp only [neSz] at hR; omega) le_rfl hW
  | .prm i, d, _, hR, hlt, s, hE, _ => by
    have hi : E.en i < 2 ^ Z := hlt
    exact prm_case (hE.1 i) (by simp only [neSz] at hR; omega) (by omega)
      (by simp only [NE.evalC, val_pure, Int.natAbs_natCast]; exact hi) hW
  | .lv i, d, hd, hR, hlt, s, _, hC => by
    have hv : ctx.getD i 0 < 2 ^ Z := hlt
    by_cases hi : i < L
    · have e : neP g T L c (.lv i) d = .ins (.mov (.reg d) (.reg (c + i))) := by
        simp only [neP, hi, ↓reduceIte]
      rw [e]
      have hr : s.reg (c + i) = (ctx.getD i 0 : ℤ) := hC i (by omega)
      refine (ev_movReg d (c + i) s).mono hr ?_
      have h1 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := c + i) (R := R) (x := s.reg (c + i)) (by simp only [neSz] at hR; omega)
        (by rw [hr]; simpa using hv)
      have h2 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := s.reg (c + i)) (by simp only [neSz] at hR; omega)
        (by rw [hr]; simpa using hv)
      simp only [NE.evalC, cost_pure, neSz]
      omega
    · have e : neP g T L c (.lv i) d = ldI 0 d := by simp only [neP, hi, ↓reduceIte]
      rw [e]
      have h0 : ctx.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
      refine (ld_case (k := 0) (d := d) (s := s) (C := 0) (S := 1) (by simp)
        (by simp only [neSz] at hR; omega) le_rfl hW).mono ?_ (by simp only [NE.evalC, cost_pure, neSz]; omega)
      simp only [NE.evalC, val_pure, h0, Nat.cast_zero]
  | .tab t i, d, hd, hR, hlt, s, hE, hC => by
    have hRi : d + neSz i ≤ R := by simp only [neSz] at hR; omega
    have ih := neP_ev hL hA hZ hW i d hd hRi hlt.1 s hE hC
    have hj : (i.evalC E ctx).val < 2 ^ Z := by rw [NE.evalC_val]; exact NE.lt_root hlt.1
    by_cases ht : t < T
    · have e : neP g T L c (.tab t i) d = rd (neP g T L c i d) (g + 3 + 2 * t) d := by
        simp only [neP, ht, ↓reduceIte]
      rw [e]
      exact rd_case ih ((hE.2.2.1 t ht _).2) (by omega) (by omega) hj
        (by simpa [NE.evalC_val, NE.eval] using hlt.2) hW
    · have e : neP g T L c (.tab t i) d = ldI 0 d := by simp only [neP, ht, ↓reduceIte]
      rw [e]
      have h0 : E.tn t (i.evalC E ctx).val = 0 := (hE.2.2.2 t (by omega) _).2
      refine (ld_case (k := 0) (d := d) (s := s) (C := (i.evalC E ctx).cost) (S := neSz i + 1)
        (by simp) (by omega) (by omega) hW).mono ?_ ?_
      · simp only [NE.evalC, val_bind, val_pure, h0, Nat.cast_zero]
      · simp only [NE.evalC, cost_bind, cost_pure, neSz]; omega
  | .add x y, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + neSz x ≤ R := by simp only [neSz] at hR; omega
    have hRy : d + 1 + neSz y ≤ R := by simp only [neSz] at hR; omega
    have ihx := neP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := neP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    exact bin_case (fun n : ℕ => (n : ℤ)) (f := addN) (cx := x.evalC E ctx) (cy := y.evalC E ctx)
      (fun a b => ⟨(_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).1, (_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.1⟩) ihx ihy (by omega)
      (by simpa [NE.evalC_val] using NE.lt_root hlt.1) (by simpa [NE.evalC_val] using NE.lt_root hlt.2.1)
      (by simp only [addN_val, NE.evalC_val, Int.natAbs_natCast]
          exact hlt.2.2) hW
  | .sub x y, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + neSz x ≤ R := by simp only [neSz] at hR; omega
    have hRy : d + 1 + neSz y ≤ R := by simp only [neSz] at hR; omega
    have ihx := neP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := neP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    exact bin_case (fun n : ℕ => (n : ℤ)) (f := subN) (cx := x.evalC E ctx) (cy := y.evalC E ctx)
      (fun a b => ⟨(_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.2.1, (_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.2.2.1⟩) ihx ihy (by omega)
      (by simpa [NE.evalC_val] using NE.lt_root hlt.1) (by simpa [NE.evalC_val] using NE.lt_root hlt.2.1)
      (by simp only [subN_val, NE.evalC_val, Int.natAbs_natCast]
          exact hlt.2.2) hW
  | .mul x y, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + neSz x ≤ R := by simp only [neSz] at hR; omega
    have hRy : d + 1 + neSz y ≤ R := by simp only [neSz] at hR; omega
    have ihx := neP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := neP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    exact bin_case (fun n : ℕ => (n : ℤ)) (f := mulN) (cx := x.evalC E ctx) (cy := y.evalC E ctx)
      (fun a b => ⟨(_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.2.2.2.1, (_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.2.2.2.2.1⟩) ihx ihy (by omega)
      (by simpa [NE.evalC_val] using NE.lt_root hlt.1) (by simpa [NE.evalC_val] using NE.lt_root hlt.2.1)
      (by simp only [mulN_val, NE.evalC_val, Int.natAbs_natCast]
          exact hlt.2.2) hW
  | .div x y, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + neSz x ≤ R := by simp only [neSz] at hR; omega
    have hRy : d + 1 + neSz y ≤ R := by simp only [neSz] at hR; omega
    have ihx := neP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := neP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    exact bin_case (fun n : ℕ => (n : ℤ)) (f := divN) (cx := x.evalC E ctx) (cy := y.evalC E ctx)
      (fun a b => ⟨(_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.2.2.2.2.2.1, (_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.2.2.2.2.2.2.1⟩) ihx ihy (by omega)
      (by simpa [NE.evalC_val] using NE.lt_root hlt.1) (by simpa [NE.evalC_val] using NE.lt_root hlt.2.1)
      (by simp only [divN_val, NE.evalC_val, Int.natAbs_natCast]
          exact hlt.2.2) hW
  | .mod x y, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + neSz x ≤ R := by simp only [neSz] at hR; omega
    have hRy : d + 1 + neSz y ≤ R := by simp only [neSz] at hR; omega
    have ihx := neP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := neP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    exact bin_case (fun n : ℕ => (n : ℤ)) (f := modN) (cx := x.evalC E ctx) (cy := y.evalC E ctx)
      (fun a b => ⟨(_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.2.2.2.2.2.2.2.1, (_root_.LinearQuerySynthesis.IBC.F1aD.prim_nat a b).2.2.2.2.2.2.2.2.2.1⟩) ihx ihy (by omega)
      (by simpa [NE.evalC_val] using NE.lt_root hlt.1) (by simpa [NE.evalC_val] using NE.lt_root hlt.2.1)
      (by simp only [modN_val, NE.evalC_val, Int.natAbs_natCast]
          exact hlt.2.2) hW
  | .min x y, d, hd, hR, hlt, s, hE, hC => by
    have h1x := one_le_neSz x
    have h1y := one_le_neSz y
    have hRx : d + neSz x ≤ R := by simp only [neSz] at hR; omega
    have hRy : d + 1 + neSz y ≤ R := by simp only [neSz] at hR; omega
    have hR2 : d + 2 ≤ R := by simp only [neSz] at hR; omega
    have ihx := neP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := neP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    have hu : (x.evalC E ctx).val < 2 ^ Z := by rw [NE.evalC_val]; exact NE.lt_root hlt.1
    have hv : (y.evalC E ctx).val < 2 ^ Z := by rw [NE.evalC_val]; exact NE.lt_root hlt.2.1
    refine (ev_min ihx ihy).mono ?_ ?_
    · simp only [NE.evalC, val_bind, minN_val]
    · have a1 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := ((x.evalC E ctx).val : ℤ)) (by omega) (by simpa using hu)
      have a2 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d + 1) (R := R) (x := ((y.evalC E ctx).val : ℤ)) (by omega)
        (by simpa using hv)
      have a3 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := ((y.evalC E ctx).val : ℤ)) (by omega) (by simpa using hv)
      have a4 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d + 2) (R := R)
        (x := Op.app .lt ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ)) hR2
        (flag_lt .lt _ _ hZ)
      simp only [NE.evalC, cost_bind, minN_cost, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.cI_nat, neSz]
      rw [add_mul, add_mul, one_mul]
      omega
  | .ite cm x y a b, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + neSz x ≤ R := by simp only [neSz] at hR; omega
    have hRy : d + 1 + neSz y ≤ R := by simp only [neSz] at hR; omega
    have hRa : d + neSz a ≤ R := by simp only [neSz] at hR; omega
    have hRb : d + neSz b ≤ R := by simp only [neSz] at hR; omega
    have ihx := neP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := neP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    have hE3 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.envAt_setReg (ihy.envAt (ihx.envAt hE)) d
      ((cmpOp cm).app ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ))
    have hC3 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.ctxAt_setReg hL (ihy.ctxAt hL (by omega) (ihx.ctxAt hL hd hC)) hd
      ((cmpOp cm).app ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ))
    have hX : Ev (if cm.test (x.evalC E ctx).val (y.evalC E ctx).val then neP g T L c a d else neP g T L c b d)
        d (((neP g T L c y (d + 1)).run ((neP g T L c x d).run s).val).val.setReg d
          ((cmpOp cm).app ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ)))
        ((if cm.test (x.evalC E ctx).val (y.evalC E ctx).val then a.evalC E ctx else b.evalC E ctx).val : ℤ)
        ((if cm.test (x.evalC E ctx).val (y.evalC E ctx).val then a.evalC E ctx else b.evalC E ctx).cost +
          (if cm.test (x.evalC E ctx).val (y.evalC E ctx).val then neSz a else neSz b) * W) := by
      by_cases ht : cm.test (x.evalC E ctx).val (y.evalC E ctx).val = true
      · simp only [ht, ↓reduceIte]
        exact neP_ev hL hA hZ hW a d hd hRa hlt.2.2.1 _ hE3 hC3
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        exact neP_ev hL hA hZ hW b d hd hRb hlt.2.2.2 _ hE3 hC3
    refine (ev_ite ihx ihy hX).mono ?_ ?_
    · rfl
    · have hu : (x.evalC E ctx).val < 2 ^ Z := by rw [NE.evalC_val]; exact NE.lt_root hlt.1
      have hv : (y.evalC E ctx).val < 2 ^ Z := by rw [NE.evalC_val]; exact NE.lt_root hlt.2.1
      have a1 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := ((x.evalC E ctx).val : ℤ)) (by omega) (by simpa using hu)
      have a2 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d + 1) (R := R) (x := ((y.evalC E ctx).val : ℤ)) (by omega)
        (by simpa using hv)
      have a4 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R)
        (x := (cmpOp cm).app ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ)) (by omega)
        (flag_lt cm _ _ hZ)
      simp only [NE.evalC, cost_bind, Cmp.testC_cost, Cmp.testC_val, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.cI_nat, neSz]
      by_cases ht : cm.test (x.evalC E ctx).val (y.evalC E ctx).val = true
      · simp only [ht, ↓reduceIte]
        have e : (neSz x + neSz y + neSz a + neSz b + 1) * W =
            neSz x * W + neSz y * W + neSz a * W + neSz b * W + W := by ring
        rw [e]; omega
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        have e : (neSz x + neSz y + neSz a + neSz b + 1) * W =
            neSz x * W + neSz y * W + neSz a * W + neSz b * W + W := by ring
        rw [e]; omega


/-- **The code of an integer template**: correct, at the counted cost plus `W` per unit of `zeSz`. -/
theorem zeP_ev {g T L c : ℕ} {E : Env} {ctx : List ℕ} {Z R W : ℕ} (hL : ctx.length = L)
    (hA : g + 2 + 2 * T ≤ 2 ^ Z) (hZ : 1 ≤ Z) (hW : 12 * (R.size + Z + 1) ≤ W) :
    ∀ (t : ZE) (d : ℕ), c + L ≤ d → d + zeSz t ≤ R → t.Lt E ctx Z →
      ∀ s, EnvAt s g T E → CtxAt s c ctx →
        Ev (zeP g T L c t d) d s (t.evalC E ctx).val ((t.evalC E ctx).cost + zeSz t * W)
  | .ofN a, d, hd, hR, hlt, s, hE, hC =>
    (neP_ev hL hA hZ hW a d hd hR hlt s hE hC).mono rfl
      (le_of_eq (by simp only [ZE.evalC, cost_bind, cost_pure, add_zero, zeSz]))
  | .prm i, d, _, hR, hlt, s, hE, _ => by
    have hi : (E.ez i).natAbs < 2 ^ Z := hlt
    exact prm_case (hE.2.1 i) (by simp only [zeSz] at hR; omega) (by omega)
      (by simp only [ZE.evalC, val_pure]; exact hi) hW
  | .tab t i, d, hd, hR, hlt, s, hE, hC => by
    have hRi : d + neSz i ≤ R := by simp only [zeSz] at hR; omega
    have ih := neP_ev hL hA hZ hW i d hd hRi hlt.1 s hE hC
    have hj : (i.evalC E ctx).val < 2 ^ Z := by rw [NE.evalC_val]; exact NE.lt_root hlt.1
    by_cases ht : t < T
    · have e : zeP g T L c (.tab t i) d = rd (neP g T L c i d) (g + 2 + 2 * t) d := by
        simp only [zeP, ht, ↓reduceIte]
      rw [e]
      exact rd_case ih ((hE.2.2.1 t ht _).1) (by omega) (by omega) hj
        (by simp only [ZE.evalC, val_bind, val_pure, NE.evalC_val]; exact hlt.2) hW
    · have e : zeP g T L c (.tab t i) d = ldI 0 d := by simp only [zeP, ht, ↓reduceIte]
      rw [e]
      have h0 : E.tz t (i.evalC E ctx).val = 0 := (hE.2.2.2 t (by omega) _).1
      refine (ld_case (k := 0) (d := d) (s := s) (C := (i.evalC E ctx).cost) (S := neSz i + 1)
        (by simp) (by omega) (by omega) hW).mono ?_ ?_
      · simp only [ZE.evalC, val_bind, val_pure, h0]
      · simp only [ZE.evalC, cost_bind, cost_pure, zeSz]; omega
  | .add x y, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + zeSz x ≤ R := by simp only [zeSz] at hR; omega
    have hRy : d + 1 + zeSz y ≤ R := by simp only [zeSz] at hR; omega
    have ihx := zeP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := zeP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    exact bin_case (fun z : ℤ => z) (f := addI) (cx := x.evalC E ctx) (cy := y.evalC E ctx)
      (fun _ _ => ⟨rfl, rfl⟩) ihx ihy (by omega)
      (by simpa [ZE.evalC_val] using ZE.lt_root hlt.1) (by simpa [ZE.evalC_val] using ZE.lt_root hlt.2.1)
      (by simp only [addI_val, ZE.evalC_val]; exact hlt.2.2) hW
  | .sub x y, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + zeSz x ≤ R := by simp only [zeSz] at hR; omega
    have hRy : d + 1 + zeSz y ≤ R := by simp only [zeSz] at hR; omega
    have ihx := zeP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := zeP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    exact bin_case (fun z : ℤ => z) (f := subI) (cx := x.evalC E ctx) (cy := y.evalC E ctx)
      (fun _ _ => ⟨rfl, rfl⟩) ihx ihy (by omega)
      (by simpa [ZE.evalC_val] using ZE.lt_root hlt.1) (by simpa [ZE.evalC_val] using ZE.lt_root hlt.2.1)
      (by simp only [subI_val, ZE.evalC_val]; exact hlt.2.2) hW
  | .mul x y, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + zeSz x ≤ R := by simp only [zeSz] at hR; omega
    have hRy : d + 1 + zeSz y ≤ R := by simp only [zeSz] at hR; omega
    have ihx := zeP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := zeP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    exact bin_case (fun z : ℤ => z) (f := mulI) (cx := x.evalC E ctx) (cy := y.evalC E ctx)
      (fun _ _ => ⟨rfl, rfl⟩) ihx ihy (by omega)
      (by simpa [ZE.evalC_val] using ZE.lt_root hlt.1) (by simpa [ZE.evalC_val] using ZE.lt_root hlt.2.1)
      (by simp only [mulI_val, ZE.evalC_val]; exact hlt.2.2) hW
  | .ite cm x y a b, d, hd, hR, hlt, s, hE, hC => by
    have hRx : d + neSz x ≤ R := by simp only [zeSz] at hR; omega
    have hRy : d + 1 + neSz y ≤ R := by simp only [zeSz] at hR; omega
    have hRa : d + zeSz a ≤ R := by simp only [zeSz] at hR; omega
    have hRb : d + zeSz b ≤ R := by simp only [zeSz] at hR; omega
    have ihx := neP_ev hL hA hZ hW x d hd hRx hlt.1 s hE hC
    have ihy := neP_ev hL hA hZ hW y (d + 1) (by omega) hRy hlt.2.1 _ (ihx.envAt hE) (ihx.ctxAt hL hd hC)
    have hE3 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.envAt_setReg (ihy.envAt (ihx.envAt hE)) d
      ((cmpOp cm).app ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ))
    have hC3 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.ctxAt_setReg hL (ihy.ctxAt hL (by omega) (ihx.ctxAt hL hd hC)) hd
      ((cmpOp cm).app ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ))
    have hX : Ev (if cm.test (x.evalC E ctx).val (y.evalC E ctx).val then zeP g T L c a d else zeP g T L c b d)
        d (((neP g T L c y (d + 1)).run ((neP g T L c x d).run s).val).val.setReg d
          ((cmpOp cm).app ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ)))
        (if cm.test (x.evalC E ctx).val (y.evalC E ctx).val then a.evalC E ctx else b.evalC E ctx).val
        ((if cm.test (x.evalC E ctx).val (y.evalC E ctx).val then a.evalC E ctx else b.evalC E ctx).cost +
          (if cm.test (x.evalC E ctx).val (y.evalC E ctx).val then zeSz a else zeSz b) * W) := by
      by_cases ht : cm.test (x.evalC E ctx).val (y.evalC E ctx).val = true
      · simp only [ht, ↓reduceIte]
        exact zeP_ev hL hA hZ hW a d hd hRa hlt.2.2.1 _ hE3 hC3
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        exact zeP_ev hL hA hZ hW b d hd hRb hlt.2.2.2 _ hE3 hC3
    refine (ev_ite ihx ihy hX).mono ?_ ?_
    · rfl
    · have hu : (x.evalC E ctx).val < 2 ^ Z := by rw [NE.evalC_val]; exact NE.lt_root hlt.1
      have hv : (y.evalC E ctx).val < 2 ^ Z := by rw [NE.evalC_val]; exact NE.lt_root hlt.2.1
      have a1 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R) (x := ((x.evalC E ctx).val : ℤ)) (by omega) (by simpa using hu)
      have a2 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d + 1) (R := R) (x := ((y.evalC E ctx).val : ℤ)) (by omega)
        (by simpa using hv)
      have a4 := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.acc_le_Q (r := d) (R := R)
        (x := (cmpOp cm).app ((x.evalC E ctx).val : ℤ) ((y.evalC E ctx).val : ℤ)) (by omega)
        (flag_lt cm _ _ hZ)
      simp only [ZE.evalC, cost_bind, Cmp.testC_cost, Cmp.testC_val, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.cI_nat, zeSz]
      by_cases ht : cm.test (x.evalC E ctx).val (y.evalC E ctx).val = true
      · simp only [ht, ↓reduceIte]
        have e : (neSz x + neSz y + zeSz a + zeSz b + 1) * W =
            neSz x * W + neSz y * W + zeSz a * W + zeSz b * W + W := by ring
        rw [e]; omega
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        have e : (neSz x + neSz y + zeSz a + zeSz b + 1) * W =
            neSz x * W + neSz y * W + zeSz a * W + zeSz b * W + W := by ring
        rw [e]; omega

end TmplM

end W1uF

end IBC

end LinearQuerySynthesis
