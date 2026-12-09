import LinearQuerySynthesis.Refined.GenFirst
import LinearQuerySynthesis.Refined.WirePermV

set_option autoImplicit false

/-!
The let-program `WireQ.progQ n p` of the permutation stage of the wire circuit
(`Refined/WirePermP.lean`) as one constant program template `GenS.PermQT.progQX` of
`Refined/GenTmpl.lean` (`RT.XP`), interpreted in an environment of seven numbers and one table:

* `QOK n p E`: the environment holds `W - 1, K₁, N_m, n_in, B, J, L` and the table `n_l(i)`;
  **`progQX_eval`**: under `QOK`, the template evaluates to `WireQ.progQ n p`;
* `envQ n p`, `qOK_envQ`, **`progQX_eval_envQ`**: the environment computed from `(n, p)`;
  `progQX_evalC_val`: the counted evaluation (the package's `XP.evalC`) emits the program shifted by
  any offset;
* `progQX_cdA`, `progQX_ob`, `progQX_cost_le`: the crude bound, the operation count and the counted cost;
* `srcQN`, **`srcQN_eval`**: the source map `WireQ.srcQ n p r` of the stage (the variable of the first
  stage read by every input word) as a number template; `srcQC_cost_le`.

The block template reproduces the entries of `PermG.blk` (`Refined/PermBlk.lean`) term by term, as
`GenS.FirstT.permX` does for `AddrP.permP` (`Refined/GenFirst.lean`); every value theorem is
unconditional in `(n, p)`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

namespace PermQT

open Exec SLC SLC.WExp Gen RT XC

/-! ### The template (numbers: `W - 1, K₁, N_m, n_in, B, J, L`; table `1`: `n_l(i)`) -/

/-- Entry `r` (depth `1`) of the permutation block of level `i + 1` (`i` at depth `0`; the sums at
depth `2`): the entries of `PermG.ent` at the block `ob = n_in + i B`, the label at `K₁ + 3` and the
position words at `K₁ + 4 + (i N_m + u)`. -/
def permT : XT :=
  let i : NE := .lv 0
  let r : NE := .lv 1
  let u : NE := .lv 2
  let ob : NE := .add (.prm 3) (.mul i (.prm 4))
  let Nm : NE := .prm 2
  let nl : NE := .tab 1 i
  let pr : NE := .add (.prm 1) (.lit 3)
  .ite .lt r Nm (.ite .lt r nl (.e (FirstT.eqT (.prm 0) (.var pr) (.cst (.ofN r)))) (.e (.cst (SelT.zc 0)))) <|
  .ite .lt r (.mul (.lit 2) Nm) (.ite .lt (.sub r Nm) nl
      (.e (FirstT.eqT (.prm 0) (.var (.add (.add (.prm 1) (.lit 4)) (.add (.mul i Nm) (.sub r Nm))))
        (.var pr))) (.e (.cst (SelT.zc 0)))) <|
  .ite .eq r (.mul (.lit 2) Nm) (.e (.sumF nl (.var (.add ob u)))) <|
  .ite .eq r (.add (.mul (.lit 2) Nm) (.lit 1))
    (.e (.add (.sumF nl (.mul (.cst (.ofN u)) (.var (.add (.add ob Nm) u))))
      (.mul (.sub (.cst (SelT.zc 1)) (.var (.add ob (.mul (.lit 2) Nm)))) (.var pr)))) <|
  .ite .eq r (.add (.mul (.lit 2) Nm) (.lit 2))
    (.e (.add (.sumF nl (.mul (.var (.add ob u)) (.var (.add (.add (.prm 1) (.lit 4)) (.add (.mul i Nm) u)))))
      (.mul (.sub (.cst (SelT.zc 1)) (.var (.add ob (.mul (.lit 2) Nm)))) (.var pr)))) <|
  .ite .eq r (.add (.mul (.lit 2) Nm) (.lit 3))
    (.e (.sumF (.prm 1) (.mul (FirstT.bitT (.var (.add (.add ob (.mul (.lit 2) Nm)) (.lit 1))) u) (.var u)))) <|
  .e (.sumF (.prm 1) (.mul (FirstT.bitT (.var (.add (.add ob (.mul (.lit 2) Nm)) (.lit 2))) u) (.var u)))

/-- The bit `[X ≤ n_l + L - 1]` of the column number (`WireQ.vxE`). -/
def vxT : RE :=
  .add (.cst (SelT.zc 1)) (.sar (.sub (.cst (.ofN (.sub (.add (.tab 1 (.lv 0)) (.prm 6)) (.lit 1))))
    (.var (.add (.prm 1) (.lit 3)))) (.prm 0))

/-- The selection word of level `i + 1` (`WireQ.selE`). -/
def selT : RE :=
  let ob : NE := .add (.prm 3) (.mul (.lv 0) (.prm 4))
  let Nm : NE := .prm 2
  .mul (.mul (FirstT.eqT (.prm 0) (.var (.add (.prm 1) (.lit 1))) (.cst (.ofN (.add (.lv 0) (.lit 1)))))
      (.var (.add ob (.add (.mul (.lit 2) Nm) (.lit 5)))))
    (.add (.mul (FirstT.eqT (.prm 0) (.var (.add (.prm 1) (.lit 2))) (.cst (SelT.zc 6)))
        (.var (.add ob (.add (.mul (.lit 2) Nm) (.lit 3)))))
      (.mul (FirstT.eqT (.prm 0) (.var (.add (.prm 1) (.lit 2))) (.cst (SelT.zc 7)))
        (.var (.add ob (.add (.mul (.lit 2) Nm) (.lit 4))))))

/-- Entry `r` of the block of level `i + 1` (`WireQ.blkQ`): the permutation block, the bit of the
column number and the selection word. -/
def entQT : XT :=
  .ite .lt (.lv 1) (.add (.mul (.lit 2) (.prm 2)) (.lit 5)) permT <|
  .ite .eq (.lv 1) (.add (.mul (.lit 2) (.prm 2)) (.lit 5)) (.e vxT) (.e selT)

/-- The output word (`WireQ.finE`): the validity bit times the sum of the selection words. -/
def finQX : XP :=
  .one (.e (.mul (.var (.prm 1)) (.sumF (.prm 5)
    (.var (.add (.add (.prm 3) (.mul (.lv 0) (.prm 4))) (.add (.mul (.lit 2) (.prm 2)) (.lit 6)))))))

/-- **The template of the permutation stage**: the blocks of the levels `1, …, J`, then the output. -/
def progQX : XP := .app (.loop (.prm 5) (.ofFn (.prm 4) entQT)) finQX

/-- **The environment fits the permutation stage** `WireQ.progQ n p`. -/
structure QOK (n p : ℕ) (E : Env) : Prop where
  hw1 : E.en 0 = WireQ.Wq n p - 1
  hK : E.en 1 = Prm.K₁ n p
  hNm : E.en 2 = AddrP.Nm n
  hnIn : E.en 3 = WireQ.nInq n p
  hB : E.en 4 = WireQ.Bq n
  hJ : E.en 5 = Prm.J n
  hL : E.en 6 = Prm.L n p
  hnl : ∀ i < Prm.J n, E.tn 1 i = WireQ.nlq n i

/-! ### The value -/

theorem blksQ_eq_flatten (n p : ℕ) :
    ∀ j, WireQ.blksQ n p j = ((List.range j).map (WireQ.blkQ n p)).flatten
  | 0 => rfl
  | j + 1 => by
    rw [WireQ.blksQ, blksQ_eq_flatten n p j, List.range_succ, List.map_append, List.flatten_append]
    simp

section Eval

variable {n p : ℕ} {E : Env} (hE : QOK n p E)
include hE

theorem entQT_perm {i r : ℕ} (hi : i < Prm.J n) (hr : r < 2 * AddrP.Nm n + 5) :
    entQT.eval E [i, r] = PermG.ent (WireQ.Wq n p) (AddrP.Nm n) (WireQ.nlq n i) (Prm.K₁ n p)
      (WireQ.obq n p i) (WireQ.pxq n p) (WireQ.pPq n p i) r := by
  simp only [entQT, permT, FirstT.eqT, FirstT.bitT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt,
    Cmp.sel_eq, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, hE.hw1,
    hE.hK, hE.hNm, hE.hnIn, hE.hB, hE.hnl i hi, SelT.zc, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [ite_eq_left hr]
  simp only [PermG.ent, WireQ.pPq, WireQ.obq, WireQ.pxq, eqE, bitE]

theorem entQT_vx {i : ℕ} (hi : i < Prm.J n) :
    entQT.eval E [i, 2 * AddrP.Nm n + 5] = XE.e (WireQ.vxE n p i) := by
  simp only [entQT, vxT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq,
    List.getD_cons_zero, List.getD_cons_succ, hE.hw1, hE.hK, hE.hNm, hE.hL, hE.hnl i hi, SelT.zc,
    Nat.cast_one, ↓reduceIte]
  rw [ite_eq_right (lt_irrefl _)]
  simp only [WireQ.vxE, WireQ.pxq, geZ]

theorem entQT_sel (i : ℕ) :
    entQT.eval E [i, 2 * AddrP.Nm n + 6] = XE.e (WireQ.selE n p i) := by
  simp only [entQT, selT, FirstT.eqT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq,
    List.getD_cons_zero, List.getD_cons_succ, hE.hw1, hE.hK, hE.hNm, hE.hnIn, hE.hB, SelT.zc,
    Nat.cast_one, Nat.cast_ofNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [WireQ.selE, WireQ.kd6, WireQ.kd7, WireQ.obq, WireQ.vxq, WireQ.pdq, WireQ.pkq, eqE]

theorem blkQ_eval {i : ℕ} (hi : i < Prm.J n) :
    (List.range (WireQ.Bq n)).map (fun r => entQT.eval E [i, r]) = WireQ.blkQ n p i := by
  rw [show WireQ.Bq n = 2 * AddrP.Nm n + 5 + 1 + 1 from rfl, List.range_succ, List.range_succ,
    List.map_append, List.map_append, WireQ.blkQ, WireQ.pblk, PermG.blk, List.append_assoc]
  congr 1
  · exact range_map_eq_ofFn fun r => entQT_perm hE hi r.2
  · simp only [List.map_cons, List.map_nil, List.singleton_append]
    rw [entQT_vx hE hi, show 2 * AddrP.Nm n + 5 + 1 = 2 * AddrP.Nm n + 6 from rfl, entQT_sel hE i]

theorem finQX_eval : finQX.eval E [] = [XE.e (WireQ.finE n p)] := by
  simp only [finQX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_zero, List.nil_append, hE.hK,
    hE.hNm, hE.hnIn, hE.hB, hE.hJ]
  simp only [WireQ.finE, WireQ.selq, WireQ.obq, WireQ.pvq]

/-- **The template emits the program of the permutation stage.** -/
theorem progQX_eval : progQX.eval E [] = WireQ.progQ n p := by
  simp only [progQX, XP.eval, NE.eval, List.nil_append, hE.hJ, hE.hB, finQX_eval hE]
  rw [WireQ.progQ, blksQ_eq_flatten]
  congr 2
  refine List.map_congr_left fun _ hi => ?_
  simp only [List.cons_append, List.nil_append]
  exact blkQ_eval hE (List.mem_range.1 hi)

/-- The counted evaluation emits the program of the permutation stage, shifted by `c`. -/
theorem progQX_evalC_val (c : ℕ) : (progQX.evalC E c []).val = (WireQ.progQ n p).map (XE.shift c) := by
  rw [XP.evalC_val, progQX_eval hE]

end Eval

/-! ### The environment from `(n, p)` -/

/-- The numbers of the permutation stage. -/
def prmQ (n p : ℕ) : List ℕ :=
  [WireQ.Wq n p - 1, Prm.K₁ n p, AddrP.Nm n, WireQ.nInq n p, WireQ.Bq n, Prm.J n, Prm.L n p]

/-- **The environment of the permutation stage**, computed from `(n, p)`. -/
def envQ (n p : ℕ) : Env := envG (prmQ n p) [] [[], (List.range (Prm.J n)).map (WireQ.nlq n)] []

theorem qOK_envQ (n p : ℕ) : QOK n p (envQ n p) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hi => getD_map_range _ _ hi⟩

/-- **The template of the permutation stage in the environment from `(n, p)`.** -/
theorem progQX_eval_envQ (n p : ℕ) : progQX.eval (envQ n p) [] = WireQ.progQ n p :=
  progQX_eval (qOK_envQ n p)

/-! ### Source map of the permutation stage

Parameter layout: numbers `K₁, n_in(first stage), N_m, o_A, 1 + L m`; tables `0, 1, 2` (`n_l(i)`,
chain base `b_L(i + 1)` of level `i + 1`, and selection-count start `o_C`). -/

/-- **The source of input word `q`** of the permutation stage (`WireQ.srcQ`, loop variable `0`). -/
def srcQN : NE :=
  let q : NE := .lv 0
  let K : NE := .prm 0
  let d : NE := .sub q (.add K (.lit 4))
  let i : NE := .div d (.prm 2)
  let u : NE := .mod d (.prm 2)
  .ite .lt q K q <|
  .ite .eq q K (.add (.prm 1) (.lit 4)) <|
  .ite .eq q (.add K (.lit 1)) (.prm 1) <|
  .ite .eq q (.add K (.lit 2)) (.add (.prm 1) (.lit 1)) <|
  .ite .eq q (.add K (.lit 3)) (.add (.prm 1) (.lit 2)) <|
  .ite .lt u (.tab 0 i)
    (.add (.prm 3) (.add (.tab 1 i) (.add (.mul i (.prm 4)) (.add (.prm 4)
      (.add (.add (.tab 2 i) (.mul (.lit 5) u)) (.lit 4))))))
    (.lit 0)

/-- **The environment fits the source map** `WireQ.srcQ n p r`. -/
structure SrcOK (n p r : ℕ) (E : Env) : Prop where
  hK : E.en 0 = Prm.K₁ n p
  hnIn : E.en 1 = WireP.nIn n p r
  hNm : E.en 2 = AddrP.Nm n
  hoA : E.en 3 = WireP.oA n p r
  hnZ : E.en 4 = 1 + Prm.L n p * fieldDeg n
  hnl : ∀ i < Prm.J n, E.tn 0 i = WireQ.nlq n i
  hbL : ∀ i < Prm.J n, E.tn 1 i = AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Bin.PrmB.Wh n p)
    (Prm.Dτ n p) (Prm.s n) (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) (Prm.J n) (i + 1)
  hoC : ∀ i < Prm.J n, E.tn 2 i = SelC.oC (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1))

/-- **The template is the source map** on every input word of the stage. -/
theorem srcQN_eval {n p r : ℕ} {E : Env} (hE : SrcOK n p r E) {q : ℕ} (hq : q < WireQ.nInq n p) :
    srcQN.eval E [q] = WireQ.srcQ n p r q := by
  simp only [srcQN, NE.eval, Cmp.sel_lt, Cmp.sel_eq, List.getD_cons_zero, hE.hK, hE.hnIn, hE.hNm,
    hE.hoA, hE.hnZ]
  unfold WireQ.srcQ
  by_cases hlow : q < Prm.K₁ n p + 4
  · split_ifs <;> first | rfl | omega
  · have hN : 0 < AddrP.Nm n := by unfold AddrP.Nm; positivity
    have hi : (q - (Prm.K₁ n p + 4)) / AddrP.Nm n < Prm.J n := by
      apply Nat.div_lt_of_lt_mul
      unfold WireQ.nInq at hq
      rw [Nat.mul_comm]
      omega
    rw [hE.hnl _ hi, hE.hbL _ hi, hE.hoC _ hi]
    simp only [WireQ.posW, SelC.posI]

/-- The numbers of the source map. -/
def prmSrcQ (n p r : ℕ) : List ℕ :=
  [Prm.K₁ n p, WireP.nIn n p r, AddrP.Nm n, WireP.oA n p r, 1 + Prm.L n p * fieldDeg n]

/-- The tables of the source map. -/
def tabSrcQ (n p : ℕ) : List (List ℕ) :=
  [(List.range (Prm.J n)).map (WireQ.nlq n),
    (List.range (Prm.J n)).map fun i => AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Bin.PrmB.Wh n p)
      (Prm.Dτ n p) (Prm.s n) (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) (Prm.J n) (i + 1),
    (List.range (Prm.J n)).map fun i => SelC.oC (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1))]

/-- **The environment of the source map**, computed from `(n, p, r)`. -/
def envSrcQ (n p r : ℕ) : Env := envG (prmSrcQ n p r) [] (tabSrcQ n p) []

theorem srcOK_envSrcQ (n p r : ℕ) : SrcOK n p r (envSrcQ n p r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ hi => getD_map_range _ _ hi, fun _ hi => getD_map_range _ _ hi,
    fun _ hi => getD_map_range _ _ hi⟩

/-! ### The cost -/

theorem progQX_cdA : progQX.cdA [] = (10, 2) := by decide

/-- The operations of the template. -/
theorem progQX_ob (E : Env) : progQX.ob E [] = 1 + 8 * E.en 5 + 94 * (E.en 5 * E.en 4) +
    21 * (E.en 5 * E.en 4 * E.tnB 1) + 30 * (E.en 5 * E.en 4 * E.en 1) := by
  simp only [progQX, entQT, permT, vxT, selT, finQX, FirstT.eqT, FirstT.bitT, SelT.zc, XP.ob, XT.ob,
    RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

/-- **The cost of the counted permutation stage**, its numbers at most `M` and `10 M² < 2^Z`. -/
theorem progQX_cost_le {E : Env} {M Z c : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (hc : c < 2 ^ Z) (h : 10 * M ^ 2 < 2 ^ Z) :
    (progQX.evalC E c []).cost ≤ (1 + 8 * E.en 5 + 94 * (E.en 5 * E.en 4) +
      21 * (E.en 5 * E.en 4 * E.tnB 1) + 30 * (E.en 5 * E.en 4 * E.en 1)) * cB Z := by
  have := XP.cost_le_of_cdA progQX hM hE hT hZ hc (by rw [progQX_cdA]; exact h)
  rwa [progQX_ob] at this

/-- The operations of the permutation stage at its numbers: at most
`1 + 8 J + 94 J B + 21 J B N_m + 30 J B K₁`. -/
theorem progQX_ob_envQ (n p : ℕ) : progQX.ob (envQ n p) [] ≤ 1 + 8 * Prm.J n +
    94 * (Prm.J n * WireQ.Bq n) + 21 * (Prm.J n * WireQ.Bq n * AddrP.Nm n) +
    30 * (Prm.J n * WireQ.Bq n * Prm.K₁ n p) := by
  rw [progQX_ob]
  have hl : (envQ n p).tnB 1 ≤ AddrP.Nm n := by
    show lmax ((List.range (Prm.J n)).map (WireQ.nlq n)) ≤ _
    refine lmax_le fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact AddrP.nl_le n (List.mem_range.1 hi)
  have e5 : (envQ n p).en 5 = Prm.J n := rfl
  have e4 : (envQ n p).en 4 = WireQ.Bq n := rfl
  have e1 : (envQ n p).en 1 = Prm.K₁ n p := rfl
  rw [e5, e4, e1]
  have := Nat.mul_le_mul_left (Prm.J n * WireQ.Bq n) hl
  omega

/-! ### The cost of the source map -/

/-- **The counted source map** of the permutation stage. -/
def srcQC (E : Env) (q : ℕ) : Cnt ℕ := srcQN.evalC E [q]

theorem srcQC_val {n p r : ℕ} {E : Env} (hE : SrcOK n p r E) {q : ℕ} (hq : q < WireQ.nInq n p) :
    (srcQC E q).val = WireQ.srcQ n p r q := by
  rw [srcQC, NE.evalC_val, srcQN_eval hE hq]

theorem srcQN_ob : srcQN.ob = 38 := by decide

theorem srcQN_cdA : srcQN.cdA [(1, 1)] = (14, 2) := by decide

/-- **The cost of the counted source map**: at most `38 cB Z` at every `q ≤ M` when the numbers
of the environment are at most `M` and `14 M² < 2^Z`. -/
theorem srcQC_cost_le {E : Env} {M Z q : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hq : q ≤ M)
    (hZ : 14 * M ^ 2 < 2 ^ Z) : (srcQC E q).cost ≤ 38 * cB Z := by
  have hB : BndCD M [q] [(1, 1)] := by
    have := (BndCD.nil M).snoc (r := q) (x := (1, 1))
      (by show q ≤ 1 * M ^ 1; rw [pow_one, one_mul]; exact hq)
    simpa using this
  have hL := NE.lt_of_cdA hM hE.1 hB srcQN (by rw [srcQN_cdA]; exact hZ)
  have := NE.cost_le E [q] srcQN hL
  rwa [srcQN_ob] at this


end PermQT

end GenS

end Refined

end LinearQuerySynthesis
