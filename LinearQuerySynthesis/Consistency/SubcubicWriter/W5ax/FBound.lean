import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FEnv

set_option autoImplicit false

/-!
With `F = frontWork H`, `X_c = C_c · F` for each component constant and `N = frontNum H + Cfin · F`:
* `w*`: each component's work is at most a numeral times its `X_c`;
* `l*`: each copied output is at most a numeral times its `X_c` (`twin_out_len` on a witness memory);
* `b*`: each component's fit width is at most `Bfix H Cfin` (its argument is at most `2^j · N`);
* `v*`: each value bound by the program is at most `N`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace FrW

open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

noncomputable section

/-! ## Arithmetic helpers -/

theorem cmul {c a b k : ℕ} (h : a ≤ k * b) : c * a ≤ k * (c * b) :=
  calc c * a ≤ c * (k * b) := Nat.mul_le_mul_left _ h
    _ = k * (c * b) := by ring

theorem cmul2 {c a b X k : ℕ} (h : a * b ≤ k * X) : c * a * b ≤ k * (c * X) := by
  rw [Nat.mul_assoc]; exact cmul h

section Bounds

variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-! ## Widths, dimensions, public numbers -/

theorem pw (w : ℕ) (hw : w ≤ frontWid H) : (w + 1) ^ 4 ≤ frontWork H := by
  have h1 : 1 ≤ frontDim H ^ 2 := Nat.one_le_pow _ _ (dimF_pos H)
  have h2 : (w + 1) ^ 4 ≤ (frontWid H + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h3 : (frontWid H + 1) ^ 4 ≤ frontX H := by
    have := Nat.mul_le_mul h1 (le_refl ((frontWid H + 1) ^ 4))
    unfold frontX; rw [Nat.one_mul] at this; omega
  exact h2.trans (h3.trans (X_le_work H))

theorem W_wid : H.W ≤ frontWid H := by unfold frontWid; omega
theorem D_wid : AssembledBit.D H.C ≤ frontWid H := by unfold frontWid; omega
theorem e_wid : H.e ≤ frontWid H := by unfold frontWid; omega
theorem Qd_wid : H.Q.d ≤ frontWid H := by unfold frontWid; omega
theorem w_wid : H.F.layout.w ≤ frontWid H := by unfold frontWid; omega
theorem Vb_wid : H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) ≤ frontWid H := by
  unfold frontWid; omega
theorem d_dim : H.d ≤ frontDim H := by unfold frontDim; omega
theorem di_dim : dim H.C i ≤ frontDim H := (dimi_le H).trans (d_dim H)

theorem pubN (j : ℕ) {x : ℕ} (hx : (frontPub H).getD j 0 = x) : x ≤ frontNum H := hx ▸ pub_le H j

theorem base_N : H.base ≤ frontNum H := pubN H 8 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem W_N : H.W ≤ frontNum H := pubN H 4 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem D_N : AssembledBit.D H.C ≤ frontNum H := pubN H 5 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem e_N : H.e ≤ frontNum H := pubN H 6 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem d_N : H.d ≤ frontNum H := pubN H 1 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem card_N : card H.C i ≤ frontNum H := pubN H 9 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem div_N : WiredPhaseAddressIndex.divisor H.C i ≤ frontNum H := pubN H 10 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem P_N : H.C.prime ≤ frontNum H := pubN H 14 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem t_N : H.C.tolerance i + 1 ≤ frontNum H := pubN H 15 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem w_N : H.F.layout.w ≤ frontNum H := pubN H 19 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])
theorem V_N : H.V ≤ frontNum H := pubN H 22 (by simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero])

theorem kl_work : H.C.K * (H.C.L + 1) ≤ frontWork H := by
  have h1 : H.C.K + H.C.L + 1 ≤ frontCnt H := by unfold frontCnt; omega
  have h2 : H.C.K * (H.C.L + 1) ≤ frontCnt H * frontCnt H := Nat.mul_le_mul (by omega) (by omega)
  have h4 := cnt_four H
  have h5 : frontCnt H * frontCnt H ≤ frontCnt H ^ 4 := by
    rw [show frontCnt H ^ 4 = frontCnt H * frontCnt H * (frontCnt H * frontCnt H) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have h6 : frontCnt H ^ 4 ≤ frontWork H := by
    rw [work_eq]; exact Nat.le_mul_of_pos_right _ (X_pos H)
  omega

/-! ## Work of the components -/

theorem wR : K.Ca * (H.W + 1) ≤ 1 * (K.Ca * frontWork H) :=
  cmul (by rw [Nat.one_mul]; exact wid_work H (W_wid H))

theorem wQ : K.Cq * (H.regW.length + (H.Q.d + 1) ^ 2) ≤ 3 * (K.Cq * frontWork H) := by
  refine cmul ?_
  have h1 := wid_work H (W_wid H)
  have h2 := pw H _ (Qd_wid H)
  have h3 : (H.Q.d + 1) ^ 2 ≤ (H.Q.d + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [regW_length]; omega

theorem wG : K.Cr * (H.Q.d + 1) ^ 3 ≤ 1 * (K.Cr * frontWork H) := by
  refine cmul ?_
  have h2 := pw H _ (Qd_wid H)
  have h3 : (H.Q.d + 1) ^ 3 ≤ (H.Q.d + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem wP (b : ℕ) : K.Cp * phWork (WiredScreenNumber.Stage.template H.F.layout b) ≤
    1 * (K.Cp * frontWork H) :=
  cmul (by rw [Nat.one_mul]; exact phWork_le H b)

theorem wMx : K.Ca * (2 * H.d * H.d * (H.e + 4) + 1) ≤ 20 * (K.Ca * frontWork H) := by
  refine cmul ?_
  have h := master H (d_dim H) (e_wid H)
  have h1 : H.e + 4 ≤ 4 * (H.e + 1) ^ 4 := by have := lin_le4 H.e; omega
  have h2 : H.d * H.d * (H.e + 4) ≤ (H.d * H.d + 1) * (4 * (H.e + 1) ^ 4) :=
    Nat.mul_le_mul (by omega) h1
  have h3 : (H.d * H.d + 1) * (4 * (H.e + 1) ^ 4) = 4 * ((H.d * H.d + 1) * (H.e + 1) ^ 4) := by ring
  have h4 : 2 * H.d * H.d * (H.e + 4) = 2 * (H.d * H.d * (H.e + 4)) := by ring
  have := one_le_work H
  omega

theorem wS : K.Ci * (H.d * H.d + 1) * (H.F.layout.w + 2 + 1) ≤ 10 * (K.Ci * frontWork H) := by
  refine cmul2 ?_
  have h := master H (d_dim H) (w_wid H)
  have h1 : H.F.layout.w + 2 + 1 ≤ 3 * (H.F.layout.w + 1) ^ 4 := by have := lin_le4 H.F.layout.w; omega
  have h2 := Nat.mul_le_mul_left (H.d * H.d + 1) h1
  have h3 : (H.d * H.d + 1) * (3 * (H.F.layout.w + 1) ^ 4) = 3 * ((H.d * H.d + 1) * (H.F.layout.w + 1) ^ 4) := by
    ring
  omega

theorem wF : K.Cg * (dim H.C i * dim H.C i + 1) *
    (H.V + (H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 6) ^ 3) ≤
      1000 * (K.Cg * frontWork H) := by
  refine cmul2 ?_
  have h := master H (di_dim H) (Vb_wid H)
  set b := Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1)
  have hc : (H.V + b + 6) ^ 3 ≤ 6 ^ 3 * (H.V + b + 1) ^ 4 := cube_le (by omega)
  have hv : H.V ≤ (H.V + b + 1) ^ 4 := by have := lin_le4 (H.V + b); omega
  have h1 : H.V + (H.V + b + 6) ^ 3 ≤ 217 * (H.V + b + 1) ^ 4 := by norm_num at hc; omega
  have h2 := Nat.mul_le_mul_left (dim H.C i * dim H.C i + 1) h1
  have h3 : (dim H.C i * dim H.C i + 1) * (217 * (H.V + b + 1) ^ 4) =
      217 * ((dim H.C i * dim H.C i + 1) * (H.V + b + 1) ^ 4) := by ring
  omega

theorem wT : K.Ct * (H.regW.length + (AssembledBit.D H.C + 1) ^ 2) ≤ 3 * (K.Ct * frontWork H) := by
  refine cmul ?_
  have h1 := wid_work H (W_wid H)
  have h2 := pw H _ (D_wid H)
  have h3 : (AssembledBit.D H.C + 1) ^ 2 ≤ (AssembledBit.D H.C + 1) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [regW_length]; omega

theorem wK : K.Ck * (H.d * H.d + 1) * ((H.e + 4) + ((H.e + 4) + H.e + 6) ^ 3) ≤
    5000 * (K.Ck * frontWork H) := by
  refine cmul2 ?_
  have h := master H (d_dim H) (e_wid H)
  have hc : ((H.e + 4) + H.e + 6) ^ 3 ≤ 10 ^ 3 * (H.e + 1) ^ 4 := cube_le (by omega)
  have hv : H.e + 4 ≤ 4 * (H.e + 1) ^ 4 := by have := lin_le4 H.e; omega
  have h1 : (H.e + 4) + ((H.e + 4) + H.e + 6) ^ 3 ≤ 1004 * (H.e + 1) ^ 4 := by norm_num at hc; omega
  have h2 := Nat.mul_le_mul_left (H.d * H.d + 1) h1
  have h3 : (H.d * H.d + 1) * (1004 * (H.e + 1) ^ 4) = 1004 * ((H.d * H.d + 1) * (H.e + 1) ^ 4) := by ring
  omega

theorem wB : K.Cb * (H.d * H.d + 1) * ((H.e + 4) + H.e + 6) ^ 3 ≤ 5000 * (K.Cb * frontWork H) := by
  refine cmul2 ?_
  have h := master H (d_dim H) (e_wid H)
  have hc : ((H.e + 4) + H.e + 6) ^ 3 ≤ 10 ^ 3 * (H.e + 1) ^ 4 := cube_le (by omega)
  have h2 := Nat.mul_le_mul_left (H.d * H.d + 1) hc
  have h3 : (H.d * H.d + 1) * (10 ^ 3 * (H.e + 1) ^ 4) = 1000 * ((H.d * H.d + 1) * (H.e + 1) ^ 4) := by ring
  omega

/-! ## Witness memories and output lengths -/

theorem heapAt_mid' {m : Mem} {A l B : List ℤ} {a : ℕ} (h : m.heap = A ++ l ++ B) (ha : A.length = a) :
    HeapAt m a l := ha ▸ heapAt_mid h

theorem heap4 (l1 l2 l3 l4 : List ℤ) :
    HeapAt ⟨[], l1 ++ (l2 ++ (l3 ++ l4))⟩ 0 l1 ∧ HeapAt ⟨[], l1 ++ (l2 ++ (l3 ++ l4))⟩ l1.length l2 ∧
      HeapAt ⟨[], l1 ++ (l2 ++ (l3 ++ l4))⟩ (l1.length + l2.length) l3 ∧
      HeapAt ⟨[], l1 ++ (l2 ++ (l3 ++ l4))⟩ (l1.length + l2.length + l3.length) l4 :=
  ⟨heapAt_mid' (A := []) (B := l2 ++ (l3 ++ l4)) (by simp) rfl,
   heapAt_mid' (A := l1) (B := l3 ++ l4) (by simp) rfl,
   heapAt_mid' (A := l1 ++ l2) (B := l4) (by simp) (by simp only [List.length_append]),
   heapAt_mid' (A := l1 ++ l2 ++ l3) (B := []) (by simp) (by simp only [List.length_append])⟩

/-- The kernel emission, the codes, the source words and the grid word, one after the other. -/
theorem horHeap_wit (hgrid : List ℕ) : ∃ (m : Mem) (aK aU aS aG : ℕ),
    HorHeap H aK aU aS aG hgrid m := by
  obtain ⟨h1, h2, h3, h4⟩ := heap4 (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K))
    (H.ds.flatMap RowsTwin.encBits) (srcE H) (encL hgrid)
  exact ⟨_, _, _, _, _, ⟨⟨rfl, ⟨h1, h2⟩, h3⟩, h4⟩⟩

theorem lQ : (encGtL (qG H)).length ≤ 3 * (K.Cq * frontWork H) :=
  (twin_out_len (K.hq H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) H.regW 0)
    (xs := [(H.base : ℤ), (H.Q.d : ℤ), (WiredPhaseAddressIndex.divisor H.C i : ℤ), ((0 : ℕ) : ℤ),
      (H.regW.length : ℤ)]) (m := ⟨[], encL H.regW⟩) rfl ⟨rfl, heapAt_one _⟩).trans (wQ K H)

theorem lG : (encL (grid H)).length ≤ 1 * (K.Cr * frontWork H) :=
  (twin_out_len (K.hr H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) (H.C.K * (H.C.L + 1)) H.regW)
    (xs := [(H.base : ℤ), (H.Q.d : ℤ), (WiredPhaseAddressIndex.divisor H.C i : ℤ),
      ((H.C.K * (H.C.L + 1) : ℕ) : ℤ)]) (m := ⟨[], []⟩) rfl rfl).trans (wG K H)

theorem lP : (encGtL (phG H)).length ≤ 1 * (K.Cp * frontWork H) :=
  (twin_out_len (K.hp (WiredScreenNumber.Stage.template H.F.layout (after H)) (grid H) 0)
    (xs := phArgs (WiredScreenNumber.Stage.template H.F.layout (after H)) 0 (grid H))
    (m := ⟨[], encL (grid H)⟩) rfl ⟨rfl, heapAt_one _⟩).trans (wP K H _)

theorem lS : (srcE H).length ≤ 10 * (K.Ci * frontWork H) :=
  (twin_out_len (K.hi H.d (H.e + 4) (H.F.layout.w + 2) 0 (RecordRoot.matrix H.d H.W H.e) 0 (matrix_word H))
    (xs := [(H.d : ℤ), ((H.e + 4 : ℕ) : ℤ), ((H.F.layout.w + 2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
    (m := ⟨[], encAP (RecordRoot.matrix H.d H.W H.e)⟩) rfl ⟨rfl, heapAt_one _⟩).trans (wS K H)

theorem lC (hOK : FrontOK H) : (encGtL (circG H)).length ≤ 1 * (K.Cc * frontWork H) := by
  obtain ⟨m, aK, aU, aS, aG, hm⟩ := horHeap_wit H (grid H)
  rw [Nat.one_mul]
  exact twin_out_len (K.hc C₀ n p i H aK aU aS (after H) aG (grid H) hOK)
    (xs := horArgs H aK aU aS (after H) aG (grid H)) (m := m)
    (by simp only [horArgs, List.length_append, frontArgs_length, List.length_cons, List.length_nil]) ⟨rfl, hm⟩

theorem lA (hOK : FrontOK H) : (encAP (cpins H)).length ≤ 1 * (K.Cf * frontWork H) := by
  obtain ⟨m, aK, aU, aS, aG, hm⟩ := horHeap_wit H (grid H)
  rw [Nat.one_mul]
  exact twin_out_len (K.hf C₀ n p i H aK aU aS (after H) aG (grid H) hOK)
    (xs := horArgs H aK aU aS (after H) aG (grid H)) (m := m)
    (by simp only [horArgs, List.length_append, frontArgs_length, List.length_cons, List.length_nil]) ⟨rfl, hm⟩

theorem lM (hOK : FrontOK H) : (pinsE H).length ≤ 1 * (K.Cm * frontWork H) := by
  obtain ⟨m, aK, aU, aS, aG, hm⟩ := horHeap_wit H (grid H)
  rw [Nat.one_mul]
  exact twin_out_len (K.hm C₀ n p i H aK aU aS (nxt H) hOK)
    (xs := frontArgs H aK aU ++ [(aS : ℤ), ((nxt H : ℕ) : ℤ)]) (m := m)
    (by simp only [List.length_append, frontArgs_length, List.length_cons, List.length_nil]) ⟨rfl, hm.1⟩

theorem lF : (encGtL (finG H)).length ≤ 1000 * (K.Cg * frontWork H) :=
  (twin_out_len (K.hg (top H) H.V (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1))
      H.pass (dim H.C i) H.V (cpins H) 0 (cpins_word H))
    (xs := [((top H : ℕ) : ℤ), (H.V : ℤ),
      ((Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) : ℕ) : ℤ), (H.pass : ℤ),
      (dim H.C i : ℤ), (H.V : ℤ), ((0 : ℕ) : ℤ)])
    (m := ⟨[], encAP (cpins H)⟩) rfl ⟨rfl, heapAt_one _⟩).trans (wF K H)

theorem lT : (encGtL H.tailG).length ≤ 3 * (K.Ct * frontWork H) :=
  (twin_out_len (K.ht H.M (AssembledBit.D H.C) (card H.C i) H.regW 0)
    (xs := [((H.M : ℕ) : ℤ), (AssembledBit.D H.C : ℤ), (card H.C i : ℤ), ((0 : ℕ) : ℤ), (H.regW.length : ℤ)])
    (m := ⟨[], encL H.regW⟩) rfl ⟨rfl, heapAt_one _⟩).trans (wT K H)

theorem lK : (encGtL H.capG).length ≤ 5000 * (K.Ck * frontWork H) :=
  (twin_out_len (K.hk H.M₂ (H.e + 4) H.e H.d (H.e + 4) (RecordRoot.matrix H.d H.W H.e) 0 (matrix_word H))
    (xs := [((H.M₂ : ℕ) : ℤ), ((H.e + 4 : ℕ) : ℤ), (H.e : ℤ), (H.d : ℤ), ((H.e + 4 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
    (m := ⟨[], encAP (RecordRoot.matrix H.d H.W H.e)⟩) rfl ⟨rfl, heapAt_one _⟩).trans (wK K H)

/-! ## Wire positions -/

theorem qlen : (qG H).length ≤ (encGtL (qG H)).length := by rw [encGtL_len]; omega
theorem plen : (phG H).length ≤ (encGtL (phG H)).length := by rw [encGtL_len]; omega
theorem clen : (circG H).length ≤ (encGtL (circG H)).length := by rw [encGtL_len]; omega
theorem flen : (finG H).length ≤ (encGtL (finG H)).length := by rw [encGtL_len]; omega
theorem tlen : H.tailG.length ≤ (encGtL H.tailG).length := by rw [encGtL_len]; omega

theorem after_le : after H ≤ frontNum H + 3 * (K.Cq * frontWork H) := by
  have := lQ K H; have := qlen H; have := base_N H
  show H.base + (qG H).length ≤ _; omega

theorem nxt_le : nxt H ≤ frontNum H + 3 * (K.Cq * frontWork H) + K.Cp * frontWork H := by
  have := after_le K H; have := lP K H; have := plen H
  rw [nxt_eq]; omega

theorem top_le (hOK : FrontOK H) : top H ≤ frontNum H + 3 * (K.Cq * frontWork H) + K.Cp * frontWork H +
    K.Cc * frontWork H := by
  have := nxt_le K H; have := lC K H hOK; have := clen H
  rw [top_eq]; omega

theorem M_le (hOK : FrontOK H) : H.M ≤ frontNum H + 3 * (K.Cq * frontWork H) + K.Cp * frontWork H +
    K.Cc * frontWork H + 1000 * (K.Cg * frontWork H) := by
  have := top_le K H hOK; have := lF K H; have := flen H
  rw [M_eq]; omega

theorem M₂_le (hOK : FrontOK H) : H.M₂ ≤ frontNum H + 3 * (K.Cq * frontWork H) + K.Cp * frontWork H +
    K.Cc * frontWork H + 1000 * (K.Cg * frontWork H) + 3 * (K.Ct * frontWork H) := by
  have := M_le K H hOK; have := lT K H; have := tlen H
  rw [M₂_eq]; omega

/-! ## The fit width -/

theorem cfinF : K.Cfin * frontWork H = 1000000 * (K.Ca * frontWork H + K.Cq * frontWork H +
    K.Cr * frontWork H + K.Cp * frontWork H + K.Ci * frontWork H + K.Cc * frontWork H +
    K.Cm * frontWork H + K.Cf * frontWork H + K.Cg * frontWork H + K.Ct * frontWork H +
    K.Ck * frontWork H + K.Cb * frontWork H) + 1000000 * frontWork H := by
  unfold Subs.Cfin Subs.Csum; ring

theorem bfix_le {y c j : ℕ} (hy : y ≤ 2 ^ j * (frontNum H + K.Cfin * frontWork H)) (hc : c + j ≤ K.Cfin) :
    y.size + c ≤ Bfix H K.Cfin := by
  have := size_le_of_le_pow_mul hy; unfold Bfix; omega

theorem bfixL_le {y c j : ℕ} (hy : y ≤ 2 ^ j * (frontNum H + K.Cfin * frontWork H)) (hc : c + j ≤ K.Cfin) :
    y.size + frontLit H + c ≤ Bfix H K.Cfin := by
  have := size_le_of_le_pow_mul hy; unfold Bfix; omega

theorem size_le_bfix : (frontNum H + K.Cfin * frontWork H).size ≤ Bfix H K.Cfin := by unfold Bfix; omega

theorem cfin_ge : 1000000 ≤ K.Cfin := by unfold Subs.Cfin; omega

theorem bfix_ge : 1000000 ≤ Bfix H K.Cfin := by have := cfin_ge K; unfold Bfix; omega

/-- **A value at most `N` fits.** -/
theorem vB {P : Mem → Prop} {x : ℕ} (hx : x ≤ frontNum H + K.Cfin * frontWork H) :
    ∀ Z m, P m → Bfix H K.Cfin ≤ Z → MemB Z m → ((x : ℤ)).natAbs < 2 ^ Z :=
  natB hx (size_le_bfix K H)

macro "cx" : tactic => `(tactic| (unfold Subs.Cfin Subs.Csum; omega))

theorem bR : (H.W + 2 + 1 * H.W).size + K.Ca ≤ Bfix H K.Cfin := by
  refine bfix_le K H (j := 1) ?_ (by cx)
  have := W_N H; have := cfinF K H; have := one_le_work H; omega

theorem bQ : (H.base + 4 * WiredPhaseAddressIndex.divisor H.C i + H.regW.length + K.Cq * (H.Q.d + 1) ^ 2).size +
    K.Cq ≤ Bfix H K.Cfin := by
  refine bfix_le K H (j := 3) ?_ (by cx)
  have := W_N H; have := base_N H; have := div_N H; have := cfinF K H; have := wQ K H
  have : K.Cq * (H.Q.d + 1) ^ 2 ≤ K.Cq * (H.regW.length + (H.Q.d + 1) ^ 2) := Nat.mul_le_mul_left _ (by omega)
  rw [regW_length]; omega

theorem bG : (H.base + 4 * WiredPhaseAddressIndex.divisor H.C i + H.C.K * (H.C.L + 1) +
    K.Cr * (H.Q.d + 1) ^ 3).size + K.Cr ≤ Bfix H K.Cfin := by
  refine bfix_le K H (j := 3) ?_ (by cx)
  have := base_N H; have := div_N H; have := cfinF K H; have := wG K H; have := kl_work H
  omega

theorem bP : ((WiredScreenNumber.Stage.template H.F.layout (after H)).base +
    (WiredScreenNumber.Stage.template H.F.layout (after H)).z₀ +
    (WiredScreenNumber.Stage.template H.F.layout (after H)).P +
    (WiredScreenNumber.Stage.template H.F.layout (after H)).t +
    K.Cp * phWork (WiredScreenNumber.Stage.template H.F.layout (after H))).size + K.Cp ≤ Bfix H K.Cfin := by
  refine bfix_le K H (j := 2) ?_ (by cx)
  show after H + 0 + H.C.prime + (H.C.tolerance i + 1) + _ ≤ _
  have := after_le K H; have := P_N H; have := t_N H; have := cfinF K H; have := wP K H (after H)
  omega

theorem bMx : (2 + 2 * H.W + 1 * (2 * H.d * H.d * (H.e + 4))).size + K.Ca ≤ Bfix H K.Cfin := by
  refine bfix_le K H (j := 2) ?_ (by cx)
  have := W_N H; have := cfinF K H; have := one_le_work H
  have h2 : H.d * H.d * (H.e + 4) ≤ 8 * frontWork H := by
    have h := master H (d_dim H) (e_wid H)
    have h1 : H.e + 4 ≤ 4 * (H.e + 1) ^ 4 := by have := lin_le4 H.e; omega
    have h2 : H.d * H.d * (H.e + 4) ≤ (H.d * H.d + 1) * (4 * (H.e + 1) ^ 4) := Nat.mul_le_mul (by omega) h1
    have h3 : (H.d * H.d + 1) * (4 * (H.e + 1) ^ 4) = 4 * ((H.d * H.d + 1) * (H.e + 1) ^ 4) := by ring
    omega
  have h4 : 2 * H.d * H.d * (H.e + 4) = 2 * (H.d * H.d * (H.e + 4)) := by ring
  omega

theorem bS : (H.d + (H.e + 4) + (H.F.layout.w + 2) + 0 + 1).size + K.Ci ≤ Bfix H K.Cfin := by
  refine bfix_le K H (j := 3) ?_ (by cx)
  have := d_N H; have := e_N H; have := w_N H; have := cfinF K H; have := one_le_work H
  omega

theorem bC : (frontNum H + after H + K.Cc * frontWork H).size + frontLit H + K.Cc ≤ Bfix H K.Cfin := by
  refine bfixL_le K H (j := 1) ?_ (by cx)
  have := after_le K H; have := cfinF K H; omega

theorem bA : (frontNum H + after H + K.Cf * frontWork H).size + frontLit H + K.Cf ≤ Bfix H K.Cfin := by
  refine bfixL_le K H (j := 1) ?_ (by cx)
  have := after_le K H; have := cfinF K H; omega

theorem bM : (frontNum H + nxt H + K.Cm * frontWork H).size + frontLit H + K.Cm ≤ Bfix H K.Cfin := by
  refine bfixL_le K H (j := 1) ?_ (by cx)
  have := nxt_le K H; have := cfinF K H; omega

theorem bF (hOK : FrontOK H) : (top H + H.V + K.Cg * (dim H.C i * dim H.C i + 1) *
    (H.V + (H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 6) ^ 3)).size + K.Cg ≤
      Bfix H K.Cfin := by
  refine bfix_le K H (j := 2) ?_ (by cx)
  have := top_le K H hOK; have := V_N H; have := cfinF K H; have := wF K H; omega

theorem bT (hOK : FrontOK H) : (H.M + 4 * card H.C i + H.regW.length + K.Ct * (AssembledBit.D H.C + 1) ^ 2).size +
    K.Ct ≤ Bfix H K.Cfin := by
  refine bfix_le K H (j := 3) ?_ (by cx)
  have := M_le K H hOK; have := card_N H; have := W_N H; have := cfinF K H; have := wT K H
  have : K.Ct * (AssembledBit.D H.C + 1) ^ 2 ≤ K.Ct * (H.regW.length + (AssembledBit.D H.C + 1) ^ 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [regW_length]; omega

theorem bK (hOK : FrontOK H) : (H.M₂ + (H.e + 4) + K.Ck * (H.d * H.d + 1) * ((H.e + 4) + ((H.e + 4) + H.e + 6) ^ 3)).size +
    K.Ck ≤ Bfix H K.Cfin := by
  refine bfix_le K H (j := 2) ?_ (by cx)
  have := M₂_le K H hOK; have := e_N H; have := cfinF K H; have := wK K H; have := one_le_work H; omega

theorem bB (hOK : FrontOK H) : (H.M₂ + K.Cb * (H.d * H.d + 1) * ((H.e + 4) + H.e + 6) ^ 3).size + K.Cb ≤
    Bfix H K.Cfin := by
  refine bfix_le K H (j := 1) ?_ (by cx)
  have := M₂_le K H hOK; have := cfinF K H; have := wB K H; omega

/-! ## Values bound by the program -/

theorem nN {x : ℕ} (hx : x ≤ frontNum H + 1000000 * frontWork H) : x ≤ frontNum H + K.Cfin * frontWork H := by
  have := cfinF K H; omega

end Bounds

end

end FrW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
