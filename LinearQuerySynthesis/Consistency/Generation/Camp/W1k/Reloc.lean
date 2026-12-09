import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.PromiseA2WireMainT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.ChainW

set_option autoImplicit false

/-!
The emit pass writes `tapeOf true v kr B tab gs` per stage. Here:

* `tab1`, `relocS_tab1`, **`gates1_tab`**: the first stage's renumbering `relocW W_h (n_in W_h) n_in` is
  `relocS (tab1 W_h n_in) (n_in W_h) n_in`;
* **`ws1_fold`**: the output word of variable `u` of the first stage is row `vm u` of the final word table
  of its steps (`foldS`), so **`srcW_fold`**: each later stage's table `srcW … srcV W` (`WireM.srcW`) is
  `tabW` of the final state of the first stage and the stage's source map (`srcV`: the templates
  `src1N`, `srcRWN`, `srcCN`, and `srcQN`);
* `rows_read`, **`tabW_read`**: an entry of the table is read from arrays `1` (word store) and `2` (variable
  map by differences) with a constant number of operations;
* `serial_append`, `tapeOf_true`, **`serial_Gw`**: the serialised gate list of `WireM.oracleCircW` is the
  concatenation of the five stage tapes with their tables and bases and the three exclusive-or gates.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-! ### The first stage -/

/-- **The table of the first stage**: an input bit position `t < n_in W` reads address bit `t / W` when
`t % W = 0`, else wire `K`. -/
def tab1 (W K : ℕ) (t : ℕ) : ℕ := if t % W = 0 then t / W else K

theorem relocS_tab1 (W k K : ℕ) : relocS (tab1 W K) k K = relocW W k K := by
  funext t; unfold relocS relocW tab1; rfl

theorem gates1_tab (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    WireM.gates1 n p r Uin = (WireM.wordCirc n p r Uin).map
      (Gt.reloc (relocS (tab1 (PrmB.Wh n p) (WireP.nIn n p r)) (WireP.nIn n p r * PrmB.Wh n p)
        (WireP.nIn n p r))) := by
  rw [relocS_tab1]; rfl

/-! ### The final state of the first stage and the later tables -/

/-- The final compile state of the steps of the first stage. -/
noncomputable def fin1 (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : CSt :=
  (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1)
    (pwSteps (FirstWT.pWEnvs n p r Uin))
    (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r, WireP.nIn n p r)).2

/-- **The output word of variable `u` of the first stage** is row `vm u` of the final word table. -/
theorem ws1_fold (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (u : ℕ) :
    WireM.ws1 n p r Uin u = (fin1 n p r Uin).2.1 ((fin1 n p r Uin).2.2.1 u) := by
  unfold WireM.ws1 fin1
  rw [xwout_cmpX, ← pwSteps_at n p r Uin, foldS_eq]

/-- **The table of a later stage** from a word table `R`, a variable map `vm` and a source map `srcV`. -/
def tabW (Wh kIn K W : ℕ) (R : ℕ → List ℕ) (vm srcV : ℕ → ℕ) (t : ℕ) : ℕ :=
  relocW Wh kIn K ((R (vm (srcV (t / W)))).getD (min (t % W) (Wh - 1)) 0)

/-- **Each later stage's table is `tabW` of the final state of the first stage.** -/
theorem srcW_fold (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (srcV : ℕ → ℕ) (W : ℕ) :
    WireM.srcW n p r Uin srcV W =
      tabW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r) W (fin1 n p r Uin).2.1
        (fin1 n p r Uin).2.2.1 srcV := by
  funext t
  simp only [WireM.srcW, tabW, ws1_fold]

/-- The final state of the first stage: its counters are those of the whole stage (`foldS_eq`). -/
theorem fin1_eq (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (fin1 n p r Uin).2.2.2.1 = WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length ∧
      (fin1 n p r Uin).2.2.2.2 = WireP.nIn n p r +
        (xletsProg (WireP.nIn n p r) (WireP.prog n p r (AddrP.Mtop n p Uin))).length ∧
      (fin1 n p r Uin).2.2.1 = xletsReg (WireP.nIn n p r) (WireP.prog n p r (AddrP.Mtop n p Uin)) := by
  unfold fin1
  rw [foldS_eq, pwSteps_at]
  exact ⟨rfl, rfl, rfl⟩

/-- **Every source variable of a later stage lives in a row of the final word table** (under the input
promise; `srcV` reads the first stage). -/
theorem fin1_vm_lt {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.AdmW n p Uin) {u : ℕ}
    (hu : u < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length) :
    (fin1 n p r Uin).2.2.1 u < (fin1 n p r Uin).2.2.2.2 := by
  obtain ⟨_, h2, h3⟩ := fin1_eq n p r Uin
  rw [h2, h3]
  exact vm_lt_of_prefix (WireP.prog_ok'_w hA) u hu

/-! ### Reading the table in the machine -/

theorem rows_read {s : St} {W m : ℕ} {R : ℕ → List ℕ} (h : Rows s W m R) {i j : ℕ} (hi : i < m)
    (hj : j < W) : s.arr 1 (i * W + j) = (((R i).getD j 0 : ℕ) : ℤ) :=
  (h i hi).2 j (by rw [(h i hi).1]; exact hj)

/-- **An entry of a later table from the machine state**: the variable map in array `2` (by
differences), the word store in array `1`. -/
theorem tabW_read {s : St} {Wh kIn K W nv : ℕ} {R : ℕ → List ℕ} {vm srcV : ℕ → ℕ}
    (hR : Rows s Wh nv R) (hvm : ∀ i, s.arr 2 i = (vm i : ℤ) - i) (hWh : 1 ≤ Wh) {t : ℕ}
    (hlt : vm (srcV (t / W)) < nv) :
    tabW Wh kIn K W R vm srcV t =
      relocW Wh kIn K (s.arr 1 ((s.arr 2 (srcV (t / W)) + (srcV (t / W) : ℤ)).toNat * Wh +
        min (t % W) (Wh - 1))).toNat := by
  have e : (s.arr 2 (srcV (t / W)) + (srcV (t / W) : ℤ)).toNat = vm (srcV (t / W)) := by
    rw [hvm]; omega
  rw [e, rows_read hR hlt (by omega), Int.toNat_natCast]
  rfl

/-! ### The serial tape -/

theorem serial_append (v : ℕ) (a b : List Gt) : serial v (a ++ b) = serial v a ++ serial v b := by
  simp only [serial, Kill.emit_val, List.flatMap_append]

theorem tapeOf_true (v kr B : ℕ) (tab : ℕ → ℕ) (gs : List Gt) :
    tapeOf true v kr B tab gs = serial v (gs.map (Gt.reloc (relocS tab kr B))) := by
  simp only [tapeOf, ite_true, serial, Kill.emit_val]

/-- **The serialised gate list of the wire oracle is the five stage tapes and the three gates.** -/
theorem serial_Gw (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (v : ℕ) :
    serial v (Gw n p Uin) =
      tapeOf true v (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
          (tab1 (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) (WireM.wordCirc n p (RS.rCh n p) Uin) ++
        (tapeOf true v (WireT.nT n p (RS.rCh n p) * WireT.WT n p (RS.rCh n p)) (WireM.base2 n p (RS.rCh n p) Uin)
            (WireM.srcW n p (RS.rCh n p) Uin (WireT.src1 n p (RS.rCh n p)) (WireT.WT n p (RS.rCh n p)))
            (WireT.circT n p (RS.rCh n p)) ++
          (tapeOf true v (WireC.nC n p (RS.rCh n p) * WireC.WW n p (RS.rCh n p)) (WireM.bC n p (RS.rCh n p) Uin)
              (WireM.srcW n p (RS.rCh n p) Uin (WireC.srcC n p (RS.rCh n p)) (WireC.WW n p (RS.rCh n p)))
              (WireC.circC n p (RS.rCh n p)) ++
            (tapeOf true v (WireR.nIn n p (RS.rCh n p) * WireR.WWr n p (RS.rCh n p))
                (WireM.bR n p (RS.rCh n p) Uin)
                (WireM.srcW n p (RS.rCh n p) Uin (WireR.srcR n p (RS.rCh n p)) (WireR.WWr n p (RS.rCh n p)))
                (WireR.circR n p (RS.rCh n p)) ++
              (tapeOf true v (WireQ.nInq n p * WireQ.Wq n p) (WireM.bQ n p (RS.rCh n p) Uin)
                  (WireM.srcW n p (RS.rCh n p) Uin (WireQ.srcQ n p (RS.rCh n p)) (WireQ.Wq n p))
                  (WireQ.circQ n p) ++
                serial v (WireM.gX n p (RS.rCh n p) Uin))))) := by
  simp only [tapeOf_true, ← serial_append]
  rfl

end W1k

end IBC

end LinearQuerySynthesis

