import LinearQuerySynthesis.Consistency.UniformQGen.W3i.LPLoop
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.QOutDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPTop

set_option autoImplicit false

/-!
`prog T`: read `n`, `p` (registers `0`, `1` of `Input.ofLists [n, p] []`), run the list program `T`
on the environment `[n, p]`, then write every number of the output at the width
`wQ n p = 128 (n + p + 1)`. `writes_of_lp`: if `T` writes `code n p`, its values have
`O(n + p)` bits and its work is `O((n + p + 1)^k)`, then `prog T` writes `serN (wQ n p) (code n p)` in
time `(4c + 9) · Cw c D · (n + p + 1)^(k + 2)` (explicit constant, `D` the depth and the largest
literal of `T`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2

/-! ### Monotonicity in the width; literals -/

theorem iterF_mono {f : ℕ → Mem → Mem} {F G : ℕ → Mem → Prop} (h : ∀ i m, F i m → G i m) :
    ∀ k i m, iterF f F i k m → iterF f G i k m
  | 0, _, _, _ => trivial
  | k + 1, i, m, hF => ⟨h i m hF.1, iterF_mono h k (i + 1) (f i m) hF.2⟩

theorem Fits_mono {Z Z' : ℕ} (hZ : Z ≤ Z') :
    ∀ (P : LProg) (env : List ℤ) (m : Mem), P.Fits Z env m → P.Fits Z' env m
  | .skip, _, _, _ => trivial
  | .seq p q, env, m, h => ⟨Fits_mono hZ p env m h.1, Fits_mono hZ q env _ h.2⟩
  | .out _, _, _, h => lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hZ)
  | .push _, _, _, h => lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hZ)
  | .bind _ _ _ body, _, m, h =>
    ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by norm_num) hZ), Fits_mono hZ body _ m h.2⟩
  | .loop _ body, env, m, h => iterF_mono (fun i m' => Fits_mono hZ body (env ++ [(i : ℤ)]) m') _ 0 m h
  | .ite c p q, env, m, h => by
    simp only [LProg.Fits] at h ⊢
    split_ifs at h ⊢
    · exact Fits_mono hZ p env m h
    · exact Fits_mono hZ q env m h
  | .hget _ body, _, m, h => ⟨h.1, Fits_mono hZ body _ m h.2⟩
  | .count p body, _, _, h => ⟨Fits_mono hZ p _ _ h.1, Fits_mono hZ body _ _ h.2⟩
  | .hlen body, _, m, h => Fits_mono hZ body _ m h
  | .blen body, _, m, h => Fits_mono hZ body _ m h
  | .bget _ body, _, m, h => ⟨h.1, Fits_mono hZ body _ m h.2⟩





/-! ### The writer -/

/-- One iteration of the writer: write cell `reg 2` of the output array at the width in register `5`,
then advance register `2`. -/
def wBody : Prog := .seq (.ins (.emit (.reg 5) (.idx 0 2))) (.ins (.op .add (.reg 2) (.reg 2) (.imm 1)))

/-- **The writer**: register `5 := 128 (n + p + 1)`, then every cell of the output array. -/
def writer : Prog :=
  .seq (.ins (.op .add (.reg 5) (.reg 3) (.reg 4)))
    (.seq (.ins (.op .add (.reg 5) (.reg 5) (.imm 1)))
      (.seq (.ins (.op .mul (.reg 5) (.reg 5) (.imm 128)))
        (.seq (.ins (.mov (.reg 2) (.imm 0))) (.rep (.reg 0) wBody))))

/-- **The prologue**: `n`, `p` into registers `3`, `4` (variables `0`, `1`); output and heap empty. -/
def prologue : Prog :=
  .seq (.ins (.mov (.reg 3) (.reg 0)))
    (.seq (.ins (.mov (.reg 4) (.reg 1)))
      (.seq (.ins (.mov (.reg 0) (.imm 0))) (.ins (.mov (.reg 1) (.imm 0)))))

/-- **The generating program of a list program.** -/
def prog (T : LProg) : Prog := .seq prologue (.seq (comp 2 T) writer)

theorem getD_mem_nat {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem_mem]

theorem wloop {Z w : ℕ} (code : List ℕ) (hw : w < 2 ^ Z) (hc : ∀ x ∈ code, x < 2 ^ Z)
    (hl : code.length < 2 ^ Z) (h8 : 8 < 2 ^ Z) :
    ∀ (r i : ℕ) (s : St), i + r = code.length → s.reg 5 = w → s.reg 2 = i →
      (∀ j < code.length, s.arr 0 j = (code.getD j 0 : ℤ)) →
      (iter wBody.run (cN code.length 1) r s).val.out = s.out ++ serN w (code.drop i) ∧
      (iter wBody.run (cN code.length 1) r s).cost ≤ r * (3 * Kc Z + w)
  | 0, i, s, hir, _, _, _ => by
    have : code.drop i = [] := List.drop_eq_nil_of_le (by omega)
    simp [iter, this, serN]
  | r + 1, i, s, hir, h5, h2, harr => by
    have hi : i < code.length := by omega
    have hcell : s.arr 0 i = (code.getD i 0 : ℤ) := harr i hi
    have hci : code.getD i 0 < 2 ^ Z := hc _ (getD_mem_nat hi)
    have e1 : ((Ins.emit (.reg 5) (.idx 0 2)).run s).val =
        { s with out := s.out ++ bitsN w (code.getD i 0) } := by
      simp [Ins.run, Arg.val, h5, h2, hcell]
    have sm1 : (Ins.emit (.reg 5) (.idx 0 2)).Small Z s :=
      ⟨⟨by omega, by rw [h5]; omega⟩, ⟨by omega, by omega, by rw [h2]; omega,
        by rw [h2, Int.toNat_natCast, hcell]; omega⟩⟩
    have c1 : ((Ins.emit (.reg 5) (.idx 0 2)).run s).cost ≤ Kc Z + w := by
      have e := L0.ins_run_cost s (.emit (.reg 5) (.idx 0 2))
      have o := Ins.over_le_of_small sm1
      simp only [Ins.chg, Arg.val, h5, Int.toNat_natCast] at e
      unfold Kc
      omega
    set s1 : St := { s with out := s.out ++ bitsN w (code.getD i 0) } with hs1
    have r12 : s1.reg 2 = i := h2
    have e2 : ((Ins.op .add (.reg 2) (.reg 2) (.imm 1)).run s1).val = s1.setReg 2 ((i : ℤ) + 1) := by
      simp [Ins.run, Dst.put, Arg.val, Op.app, r12]
    have sm2 : (Ins.op .add (.reg 2) (.reg 2) (.imm 1)).Small Z s1 :=
      ⟨⟨by omega, by rw [r12]; omega⟩, by show (1 : ℤ).natAbs < 2 ^ Z; omega,
        ⟨by omega, by simp only [Arg.val, Op.app, r12]; omega⟩⟩
    have c2 := op_cost_le sm2
    obtain ⟨hBv, hBc⟩ := seq_bound (p := .ins (.emit (.reg 5) (.idx 0 2)))
      (q := .ins (.op .add (.reg 2) (.reg 2) (.imm 1))) e1 c1 e2 c2
    obtain ⟨J1, J2⟩ := wloop code hw hc hl h8 r (i + 1) (wBody.run s).val (by omega)
      (by rw [show wBody = Prog.seq _ _ from rfl, hBv, setReg_reg, ite_eq_right (by omega)]; exact h5)
      (by rw [show wBody = Prog.seq _ _ from rfl, hBv, setReg_reg, ite_eq_left rfl]; push_cast; ring)
      (by intro j hj; rw [show wBody = Prog.seq _ _ from rfl, hBv, setReg_arr]; exact harr j hj)
    have h1Z : (1 : ℕ) < 2 ^ Z := by omega
    have hcN : cN code.length 1 ≤ Kc Z := (cN_le_cB hl h1Z).trans (by unfold Kc; omega)
    refine ⟨?_, ?_⟩
    · rw [iter_succ_val, J1, show wBody = Prog.seq _ _ from rfl, hBv]
      show s.out ++ bitsN w (code.getD i 0) ++ serN w (code.drop (i + 1)) = s.out ++ serN w (code.drop i)
      have hg : code.getD i 0 = code[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hg, List.append_assoc, List.drop_eq_getElem_cons hi]
      simp only [serN, List.flatMap_cons]
    · rw [iter_succ_cost]
      have hB : (wBody.run s).cost ≤ Kc Z + w + Kc Z := hBc
      rw [Nat.succ_mul]
      omega

/-! ### Constants -/

/-- `128 t < 2^(8t)` for `t ≥ 1`. -/
theorem wq_lt {t : ℕ} (ht : 1 ≤ t) : 128 * t < 2 ^ (8 * t) := by
  have h1 : t < 2 ^ t := Nat.lt_two_pow_self
  have h2 : 2 ^ (t + 7) ≤ 2 ^ (8 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (t + 7) = 2 ^ t * 128 := by rw [pow_add]; norm_num
  omega

/-- The per-unit constant of `writes_of_lp`. -/
def Cw (c D : ℕ) : ℕ := 4 * (2 * (c + 8 + D) + 1) ^ 2 + 16 * (c + 8 + D) + 144

theorem kc_wq_le (c D t : ℕ) (ht : 1 ≤ t) :
    Kc ((c + 8 + D) * t) + 128 * t ≤ Cw c D * t ^ 2 := by
  unfold Kc Cw cB
  set a := c + 8 + D
  have e1 : 2 * (a * t) + 1 ≤ (2 * a + 1) * t := by nlinarith
  have e2 : (2 * (a * t) + 1) ^ 2 ≤ ((2 * a + 1) * t) ^ 2 := Nat.pow_le_pow_left e1 2
  have e3 : t ≤ t ^ 2 := by nlinarith
  have e4 : 16 * (a * t) ≤ 16 * a * t ^ 2 := by nlinarith
  nlinarith

/-- The arithmetic of the total time. -/
theorem fin_arith (K A W Lc x y : ℕ) (hx : x + 1 ≤ K) (hy : y ≤ Lc * (3 * K + A)) (hL : Lc ≤ W) :
    K + (K + (K + K)) + (W * K + (K + (K + (K + (K + (x + 1 + y)))))) ≤ (4 * W + 9) * (K + A) := by
  have e1 : Lc * (3 * K + A) ≤ W * (3 * K + A) := Nat.mul_le_mul_right _ hL
  have e2 : W * (3 * K + A) = 3 * (W * K) + W * A := by ring
  have e3 : (4 * W + 9) * (K + A) = 4 * (W * K) + 4 * (W * A) + 9 * K + 9 * A := by ring
  omega

theorem h1_arith (W c T K A Cw2 : ℕ) (hw : W ≤ c * T) (hT : 1 ≤ T) (hK : K + A ≤ Cw2) :
    (4 * W + 9) * (K + A) ≤ ((4 * c + 9) * T) * Cw2 := by
  apply Nat.mul_le_mul _ hK
  have : (4 * c + 9) * T = 4 * (c * T) + 9 * T := by ring
  omega

/-! ### The generating program -/

/-- **The time of a list program on the machine** (explicit constants): if `T` writes `code n p` from
the environment `[n, p]`, every value it writes has at most `c (n + p + 1)` bits and its work is at most
`c (n + p + 1)^k`, then `prog T` writes `serN (wQ n p) (code n p)` within
`(4c + 9) · Cw c D · (n + p + 1)^(k + 2)`, `D = depth T + lmax T`. -/
theorem writes_of_lp (T : LProg) (code : ℕ → ℕ → List ℕ) (c k : ℕ) (hWS : T.WS 2)
    (hrun : ∀ n p : ℕ, (T.run [(n : ℤ), (p : ℤ)] ⟨[], []⟩).buf = (code n p).map (fun x : ℕ => (x : ℤ)))
    (hfit : ∀ n p, T.Fits (c * (n + p + 1)) [(n : ℤ), (p : ℤ)] ⟨[], []⟩)
    (hwork : ∀ n p : ℕ, T.work [(n : ℤ), (p : ℤ)] ⟨[], []⟩ ≤ c * (n + p + 1) ^ k) (n p : ℕ) :
    Writes (prog T) (Input.ofLists [(n : ℤ), (p : ℤ)] []) (serN (wQ n p) (code n p))
      ((4 * c + 9) * Cw c (T.depth + T.lmax) * (n + p + 1) ^ (k + 2)) := by
  set t := n + p + 1 with ht
  have ht1 : 1 ≤ t := by omega
  set D := T.depth + T.lmax with hD
  set Z := (c + 8 + D) * t with hZ
  have hZt : 8 * t ≤ Z := by rw [hZ]; nlinarith
  have hZD : D + 8 ≤ Z := by rw [hZ]; nlinarith
  have hZc : c * t ≤ Z := by rw [hZ]; nlinarith
  have hpowZ : Z < 2 ^ Z := Nat.lt_two_pow_self
  have h8t : 2 ^ (8 * t) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZt
  have hwq : 128 * t < 2 ^ Z := lt_of_lt_of_le (wq_lt ht1) h8t
  have hn : n < 2 ^ Z := by omega
  have hp : p < 2 ^ Z := by omega
  have h8 : 8 < 2 ^ Z := by omega
  have hR : 3 + 2 + T.depth < 2 ^ Z := by omega
  have hLit : T.Lit Z := lit_of_lmax T (by omega)
  have hKc : Kc Z + 128 * t ≤ Cw c D * t ^ 2 := kc_wq_le c D t ht1
  -- the prologue
  set s0 := St.init (Input.ofLists [(n : ℤ), (p : ℤ)] []) with hs0
  have r00 : s0.reg 0 = n := rfl
  have r01 : s0.reg 1 = p := rfl
  set sA := s0.setReg 3 (n : ℤ)
  set sB := sA.setReg 4 (p : ℤ)
  set sC := sB.setReg 0 0
  set sD := sC.setReg 1 0
  have pe1 : ((Ins.mov (.reg 3) (.reg 0)).run s0).val = sA := by simp [Ins.run, Dst.put, Arg.val, r00, sA]
  have pe2 : ((Ins.mov (.reg 4) (.reg 1)).run sA).val = sB := by
    simp [Ins.run, Dst.put, Arg.val, sB, sA, r01]
  have pe3 : ((Ins.mov (.reg 0) (.imm 0)).run sB).val = sC := by simp [Ins.run, Dst.put, Arg.val, sC]
  have pe4 : ((Ins.mov (.reg 1) (.imm 0)).run sC).val = sD := by simp [Ins.run, Dst.put, Arg.val, sD]
  have pc1 : ((Ins.mov (.reg 3) (.reg 0)).run s0).cost ≤ Kc Z :=
    mov_cost_le ⟨⟨by omega, by rw [r00]; omega⟩, ⟨by omega, by simp only [Arg.val, r00]; omega⟩⟩
  have rA1 : sA.reg 1 = p := by simp [sA, r01]
  have pc2 : ((Ins.mov (.reg 4) (.reg 1)).run sA).cost ≤ Kc Z :=
    mov_cost_le ⟨⟨by omega, by rw [rA1]; omega⟩, ⟨by omega, by simp only [Arg.val, rA1]; omega⟩⟩
  have pc3 : ((Ins.mov (.reg 0) (.imm 0)).run sB).cost ≤ Kc Z :=
    mov_cost_le ⟨by show (0 : ℤ).natAbs < 2 ^ Z; omega, ⟨by omega, by show (0 : ℤ).natAbs < 2 ^ Z; omega⟩⟩
  have pc4 : ((Ins.mov (.reg 1) (.imm 0)).run sC).cost ≤ Kc Z :=
    mov_cost_le ⟨by show (0 : ℤ).natAbs < 2 ^ Z; omega, ⟨by omega, by show (0 : ℤ).natAbs < 2 ^ Z; omega⟩⟩
  obtain ⟨pv3, pk3⟩ := seq_bound (p := .ins (.mov (.reg 0) (.imm 0))) (q := .ins (.mov (.reg 1) (.imm 0)))
    pe3 pc3 pe4 pc4
  obtain ⟨pv2, pk2⟩ := seq_bound (p := .ins (.mov (.reg 4) (.reg 1))) pe2 pc2 pv3 pk3
  obtain ⟨pv1, pk1⟩ := seq_bound (p := .ins (.mov (.reg 3) (.reg 0))) pe1 pc1 pv2 pk2
  have ID : Inv [(n : ℤ), (p : ℤ)] ⟨[], []⟩ sD :=
    { env := fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i <;> simp [sD, sC, sB, sA]
      rp := by simp [sD, sC]
      hp := by simp [sD]
      ob := fun j hj => absurd hj (by simp)
      hb := fun j hj => absurd hj (by simp) }
  have EB : EnvB Z [(n : ℤ), (p : ℤ)] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have MB : MemB Z ⟨[], []⟩ := ⟨by simp, by simp, by simp, by simp⟩
  -- the list program
  obtain ⟨IL, ML, OL, CL⟩ := comp_spec Z T 2 [(n : ℤ), (p : ℤ)] ⟨[], []⟩ sD rfl hWS hLit hR EB MB ID
    (Fits_mono hZc T _ _ (hfit n p))
  set M := T.run [(n : ℤ), (p : ℤ)] ⟨[], []⟩ with hM
  set sL := ((comp 2 T).run sD).val with hsL
  have hbuf : M.buf = (code n p).map (fun x : ℕ => (x : ℤ)) := hrun n p
  have hlen : M.buf.length = (code n p).length := by rw [hbuf, List.length_map]
  have hlw : (code n p).length ≤ T.work [(n : ℤ), (p : ℤ)] ⟨[], []⟩ := by
    have := run_len_work T [(n : ℤ), (p : ℤ)] ⟨[], []⟩
    rw [← hM, hlen] at this
    simpa using this
  have hcode : ∀ x ∈ code n p, x < 2 ^ Z := by
    intro x hx
    have : ((x : ℕ) : ℤ) ∈ M.buf := by rw [hbuf]; exact List.mem_map_of_mem hx
    have := ML.1 _ this
    omega
  have hclen : (code n p).length < 2 ^ Z := by rw [← hlen]; exact ML.2.2.1
  have rL3 : sL.reg 3 = n := IL.env 0 (by simp)
  have rL4 : sL.reg 4 = p := IL.env 1 (by simp)
  have rL0 : sL.reg 0 = (code n p).length := by rw [IL.rp, hlen]
  have aL : ∀ j < (code n p).length, sL.arr 0 j = ((code n p).getD j 0 : ℤ) := by
    intro j hj
    rw [IL.ob j (by rw [hlen]; exact hj), hbuf]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  -- the writer
  set w1 := sL.setReg 5 ((n : ℤ) + p)
  set w2 := w1.setReg 5 ((n : ℤ) + p + 1)
  set w3 := w2.setReg 5 (((n : ℤ) + p + 1) * 128)
  set w4 := w3.setReg 2 0
  have we1 : ((Ins.op .add (.reg 5) (.reg 3) (.reg 4)).run sL).val = w1 := by
    simp [Ins.run, Dst.put, Arg.val, Op.app, rL3, rL4, w1]
  have r15 : w1.reg 5 = (n : ℤ) + p := by simp [w1]
  have we2 : ((Ins.op .add (.reg 5) (.reg 5) (.imm 1)).run w1).val = w2 := by
    simp [Ins.run, Dst.put, Arg.val, Op.app, r15, w2]
  have r25 : w2.reg 5 = (n : ℤ) + p + 1 := by simp [w2]
  have we3 : ((Ins.op .mul (.reg 5) (.reg 5) (.imm 128)).run w2).val = w3 := by
    simp [Ins.run, Dst.put, Arg.val, Op.app, r25, w3]
  have we4 : ((Ins.mov (.reg 2) (.imm 0)).run w3).val = w4 := by simp [Ins.run, Dst.put, Arg.val, w4]
  have wc1 : ((Ins.op .add (.reg 5) (.reg 3) (.reg 4)).run sL).cost ≤ Kc Z :=
    op_cost_le ⟨⟨by omega, by rw [rL3]; omega⟩, ⟨by omega, by rw [rL4]; omega⟩,
      ⟨by omega, by simp only [Arg.val, Op.app, rL3, rL4]; omega⟩⟩
  have wc2 : ((Ins.op .add (.reg 5) (.reg 5) (.imm 1)).run w1).cost ≤ Kc Z :=
    op_cost_le ⟨⟨by omega, by rw [r15]; omega⟩, by show (1 : ℤ).natAbs < 2 ^ Z; omega,
      ⟨by omega, by simp only [Arg.val, Op.app, r15]; omega⟩⟩
  have wc3 : ((Ins.op .mul (.reg 5) (.reg 5) (.imm 128)).run w2).cost ≤ Kc Z :=
    op_cost_le ⟨⟨by omega, by rw [r25]; omega⟩, by show (128 : ℤ).natAbs < 2 ^ Z; omega,
      ⟨by omega, by simp only [Arg.val, Op.app, r25]; omega⟩⟩
  have wc4 : ((Ins.mov (.reg 2) (.imm 0)).run w3).cost ≤ Kc Z :=
    mov_cost_le ⟨by show (0 : ℤ).natAbs < 2 ^ Z; omega, ⟨by omega, by show (0 : ℤ).natAbs < 2 ^ Z; omega⟩⟩
  have r45 : w4.reg 5 = (wQ n p : ℕ) := by simp [w4, w3, wQ]; ring
  have r42 : w4.reg 2 = ((0 : ℕ) : ℤ) := by simp [w4]
  have r40 : w4.reg 0 = (code n p).length := by simp [w4, w3, w2, w1, rL0]
  have a4 : ∀ j < (code n p).length, w4.arr 0 j = ((code n p).getD j 0 : ℤ) := by
    intro j hj; simp only [w4, w3, w2, w1, setReg_arr]; exact aL j hj
  have hwqZ : wQ n p < 2 ^ Z := by rw [wQ]; exact hwq
  obtain ⟨LV, LC⟩ := wloop (code n p) hwqZ hcode hclen h8 (code n p).length 0 w4 (by omega) r45 r42 a4
  have rv : ((Prog.rep (.reg 0) wBody).run w4).val =
      (iter wBody.run (cN (code n p).length 1) (code n p).length w4).val := by
    rw [run_rep_val]; simp [Arg.val, r40]
  have rc : ((Prog.rep (.reg 0) wBody).run w4).cost =
      (Arg.reg 0).cost w4 + 1 + (iter wBody.run (cN (code n p).length 1) (code n p).length w4).cost := by
    rw [run_rep_cost]; simp [Arg.val, r40]
  have kr := arg_cost_le_Kc (Z := Z) (s := w4) (x := .reg 0) ⟨by omega, by rw [r40]; omega⟩
  obtain ⟨wv4, wk4⟩ := seq_bound (p := .ins (.mov (.reg 2) (.imm 0))) (q := .rep (.reg 0) wBody) we4 wc4 rv
    (le_of_eq rc)
  obtain ⟨wv3, wk3⟩ := seq_bound (p := .ins (.op .mul (.reg 5) (.reg 5) (.imm 128))) we3 wc3 wv4 wk4
  obtain ⟨wv2, wk2⟩ := seq_bound (p := .ins (.op .add (.reg 5) (.reg 5) (.imm 1))) we2 wc2 wv3 wk3
  obtain ⟨wv1, wk1⟩ := seq_bound (p := .ins (.op .add (.reg 5) (.reg 3) (.reg 4))) we1 wc1 wv2 wk2
  obtain ⟨qv, qk⟩ := seq_bound (p := comp 2 T) (q := writer) hsL.symm CL wv1 wk1
  obtain ⟨tv, tk⟩ := seq_bound (p := prologue) (q := .seq (comp 2 T) writer) pv1 pk1 qv qk
  refine ⟨?_, ?_⟩
  · show ((prog T).run s0).val.out = _
    rw [show prog T = .seq prologue (.seq (comp 2 T) writer) from rfl, tv, LV]
    have o4 : w4.out = sL.out := by simp [w4, w3, w2, w1]
    rw [o4, hsL, OL]
    simp [sD, sC, sB, sA, hs0, St.init]
  · show ((prog T).run s0).cost ≤ _
    rw [show prog T = .seq prologue (.seq (comp 2 T) writer) from rfl]
    refine tk.trans ?_
    have hK2 : Kc Z + wQ n p ≤ Cw c D * t ^ 2 := hKc
    have hw' : T.work [(n : ℤ), (p : ℤ)] ⟨[], []⟩ ≤ c * t ^ k := hwork n p
    have hfin : (4 * c + 9) * t ^ k * (Cw c D * t ^ 2) = (4 * c + 9) * Cw c D * t ^ (k + 2) := by ring
    exact (fin_arith (Kc Z) (wQ n p) _ _ _ _ kr LC hlw).trans
      ((h1_arith _ c _ _ _ _ hw' (Nat.one_le_pow _ _ ht1) hK2).trans (le_of_eq hfin))

end LP

end IBC

end LinearQuerySynthesis

