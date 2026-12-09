import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb9

set_option autoImplicit false

/-!
The table with index `idx < 116` lives in array `arrOf g idx`: the natural tables `4 j + 1` (`j < 73`) and `4 j + 3`
(`j < 31`), then the integer tables `4 j + 1` (`j < 10`) and `4 j + 3` (`j < 2`); its kind is `kindOf idx`.

* `arrOf_inj`: the arrays are distinct; `kindOf_ok` and `mem_items`: every kind is admissible and matches its index;
* **`fT_cb`**, **`fT_cx`**, **`fT_cz`**, **`fT_cX`**: the table entries are `tnC`, `tzCb` of `envCb`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- The array of table `idx`. -/
def arrOf (g idx : ℕ) : ℕ :=
  if idx < 73 then g + 5 + 8 * idx
  else if idx < 104 then g + 9 + 8 * (idx - 73)
  else if idx < 114 then g + 4 + 8 * (idx - 104)
  else g + 8 + 8 * (idx - 114)

/-- The kinds of the integer tables `4 j + 1`. -/
def czKind (j : ℕ) : TK :=
  [.nat (ge czE 0), .nat (ge czE 1), .dec (ge czE 2), .dec (ge czE 3), .dec (ge czE 4), .nat (ge czE 5), .cst 94,
    .cst 91, .nat (ge czE 6), .nat (ge czE 7)].getD j (.cst 91)

/-- The kind of table `idx`. -/
def kindOf (idx : ℕ) : TK :=
  if idx < 104 then .nat (ge cbE idx) else if idx < 114 then czKind (idx - 104) else .cst (92 + (idx - 114))

/-- **The 116 level tables.** -/
def itemsCb (g : ℕ) : List (ℕ × TK) := (List.range 116).map fun idx => (arrOf g idx, kindOf idx)

theorem arrOf_inj (g : ℕ) {i j : ℕ} (hi : i < 116) (hj : j < 116) (h : arrOf g i = arrOf g j) : i = j := by
  unfold arrOf at h
  split_ifs at h <;> omega

theorem arrOf_bd (g idx : ℕ) (hi : idx < 116) : g + 4 ≤ arrOf g idx ∧ arrOf g idx ≤ g + 581 := by
  unfold arrOf; split_ifs <;> omega

theorem kindOf_ok (idx : ℕ) (hi : idx < 116) : TKok (kindOf idx) := by
  unfold kindOf
  split_ifs with h1 h2
  · exact Or.inl (ge_mem (by rw [cbE_length]; exact h1))
  · have hj : idx - 104 < 10 := by omega
    unfold czKind
    rcases (show idx - 104 = 0 ∨ idx - 104 = 1 ∨ idx - 104 = 2 ∨ idx - 104 = 3 ∨ idx - 104 = 4 ∨ idx - 104 = 5 ∨
        idx - 104 = 6 ∨ idx - 104 = 7 ∨ idx - 104 = 8 ∨ idx - 104 = 9 by omega) with h | h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> simp only [List.getD_cons_zero, List.getD_cons_succ, TKok]
    all_goals first | exact Or.inr (ge_mem (by decide)) | omega
  · show 91 ≤ 92 + (idx - 114) ∧ 92 + (idx - 114) ≤ 94; omega

theorem items_nodup (g : ℕ) : ((itemsCb g).map Prod.fst).Nodup := by
  unfold itemsCb
  rw [List.map_map]
  exact (List.nodup_range).map_on (fun i hi j hj h => arrOf_inj g (List.mem_range.1 hi) (List.mem_range.1 hj) h)

theorem mem_items {g : ℕ} {it : ℕ × TK} (h : it ∈ itemsCb g) : ∃ idx < 116, it = (arrOf g idx, kindOf idx) := by
  unfold itemsCb at h
  obtain ⟨idx, hi, he⟩ := List.mem_map.1 h
  exact ⟨idx, List.mem_range.1 hi, he.symm⟩

theorem items_mem (g idx : ℕ) (hi : idx < 116) : (arrOf g idx, kindOf idx) ∈ itemsCb g :=
  List.mem_map.2 ⟨idx, List.mem_range.2 hi, rfl⟩

/-! ### The values -/

section Vals

variable (n p x : ℕ)

theorem eval_cb (j : ℕ) (hj : j < 104) :
    (ge cbE j).eval (asL n p x) = (WCT.prmCB n p (RS.rCh n p) x ++ WCT.prmX n p (RS.rCh n p) x).getD j 0 := by
  rw [ge_eval _ _ (by rw [cbE_length]; exact hj)]
  rw [show asL n p x = [n, p, RS.rCh n p, Prm.J n, x, AddrC.kL n x, AddrC.sL n x, Prm.s n (x + 1 + 1),
    AddrC.kL n (x + 1), Bin.PrmB.eS n p (x + 1), WireC.iB n p (RS.rCh n p) x, WireC.oc n p (RS.rCh n p) x,
    WireC.iB n p (RS.rCh n p) (Prm.J n)] from rfl, cbE_val]

theorem prmCB_length (r : ℕ) : (WCT.prmCB n p r x).length = 73 := rfl
theorem prmX_length (r : ℕ) : (WCT.prmX n p r x).length = 31 := rfl

/-- The natural tables `4 j + 1`. -/
theorem fT_cb (j : ℕ) (hj : j < 73) :
    fT n p (kindOf j) x = (((WCT.prmCB n p (RS.rCh n p) x).getD j 0 : ℕ) : ℤ) := by
  have h1 : kindOf j = .nat (ge cbE j) := by unfold kindOf; rw [itT (by omega)]
  rw [h1]
  show (((ge cbE j).eval (asL n p x) : ℕ) : ℤ) = _
  rw [eval_cb n p x j (by omega), List.getD_append _ _ _ _ (by rw [prmCB_length]; exact hj)]

/-- The natural tables `4 j + 3`. -/
theorem fT_cx (j : ℕ) (hj : j < 31) :
    fT n p (kindOf (73 + j)) x = (((WCT.prmX n p (RS.rCh n p) x).getD j 0 : ℕ) : ℤ) := by
  have h1 : kindOf (73 + j) = .nat (ge cbE (73 + j)) := by unfold kindOf; rw [itT (by omega)]
  rw [h1]
  show (((ge cbE (73 + j)).eval (asL n p x) : ℕ) : ℤ) = _
  rw [eval_cb n p x (73 + j) (by omega), List.getD_append_right _ _ _ _ (by rw [prmCB_length]; omega),
    prmCB_length, show 73 + j - 73 = j by omega]

theorem eval_cz (j : ℕ) (hj : j < 8) :
    (ge czE j).eval (asL n p x) =
      ([2 ^ (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).eSc,
        2 ^ (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).qQ,
        (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).k,
        (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).d,
        2 * (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).D,
        2 ^ (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).bZ,
        2 ^ (2 * (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).bR),
        2 ^ ((WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).qQ -
          (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x).eM)] : List ℕ).getD j 0 := by
  rw [ge_eval _ _ (by rw [czE_length]; exact hj)]
  rw [show asL n p x = [n, p, RS.rCh n p, Prm.J n, x, AddrC.kL n x, AddrC.sL n x, Prm.s n (x + 1 + 1),
    AddrC.kL n (x + 1), Bin.PrmB.eS n p (x + 1), WireC.iB n p (RS.rCh n p) x, WireC.oc n p (RS.rCh n p) x,
    WireC.iB n p (RS.rCh n p) (Prm.J n)] from rfl, czE_val]

/-- The integer tables `4 j + 1`. -/
theorem fT_cz (j : ℕ) (hj : j < 10) :
    fT n p (kindOf (104 + j)) x =
      (ColT.zprms (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x)).getD j 0 := by
  have h1 : kindOf (104 + j) = czKind j := by
    unfold kindOf; rw [itF (by omega), itT (by omega), show 104 + j - 104 = j by omega]
  rw [h1]
  obtain ⟨C, hC⟩ : ∃ C, C = WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) x := ⟨_, rfl⟩
  have ez : ∀ i, i < 8 → (((ge czE i).eval (asL n p x) : ℕ) : ℤ) =
      ((([2 ^ C.eSc, 2 ^ C.qQ, C.k, C.d, 2 * C.D, 2 ^ C.bZ, 2 ^ (2 * C.bR), 2 ^ (C.qQ - C.eM)] : List ℕ).getD i 0 : ℕ) : ℤ) :=
    fun i hi => by rw [eval_cz n p x i hi, hC]
  rw [← hC]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show (((ge czE 0).eval (asL n p x) : ℕ) : ℤ) = (2 : ℤ) ^ C.eSc
    rw [ez 0 (by norm_num)]; show ((2 ^ C.eSc : ℕ) : ℤ) = _; push_cast; rfl
  · show (((ge czE 1).eval (asL n p x) : ℕ) : ℤ) = (2 : ℤ) ^ C.qQ
    rw [ez 1 (by norm_num)]; show ((2 ^ C.qQ : ℕ) : ℤ) = _; push_cast; rfl
  · show (((ge czE 2).eval (asL n p x) : ℕ) : ℤ) - 1 = (C.k : ℤ) - 1
    rw [ez 2 (by norm_num)]; rfl
  · show (((ge czE 3).eval (asL n p x) : ℕ) : ℤ) - 1 = (C.d : ℤ) - 1
    rw [ez 3 (by norm_num)]; rfl
  · show (((ge czE 4).eval (asL n p x) : ℕ) : ℤ) - 1 = 2 * (C.D : ℤ) - 1
    rw [ez 4 (by norm_num)]; show ((2 * C.D : ℕ) : ℤ) - 1 = _; push_cast; rfl
  · show (((ge czE 5).eval (asL n p x) : ℕ) : ℤ) = (2 : ℤ) ^ C.bZ
    rw [ez 5 (by norm_num)]; show ((2 ^ C.bZ : ℕ) : ℤ) = _; push_cast; rfl
  · show cv n p 94 = ClC.CPar.wre C - (2 : ℤ) ^ C.bZ
    rw [hC]; rfl
  · show cv n p 91 = ClC.CPar.wim C
    rw [hC]; rfl
  · show (((ge czE 6).eval (asL n p x) : ℕ) : ℤ) = (2 : ℤ) ^ (2 * C.bR)
    rw [ez 6 (by norm_num)]; show ((2 ^ (2 * C.bR) : ℕ) : ℤ) = _; push_cast; rfl
  · show (((ge czE 7).eval (asL n p x) : ℕ) : ℤ) = (2 : ℤ) ^ (C.qQ - C.eM)
    rw [ez 7 (by norm_num)]; show ((2 ^ (C.qQ - C.eM) : ℕ) : ℤ) = _; push_cast; rfl

/-- The integer tables `4 j + 3`. -/
theorem fT_cX (j : ℕ) (hj : j < 2) :
    fT n p (kindOf (114 + j)) x = (WCT.zprmX n p (RS.rCh n p)).getD j 0 := by
  have h1 : kindOf (114 + j) = .cst (92 + j) := by
    unfold kindOf; rw [itF (by omega), itF (by omega), show 114 + j - 114 = j by omega]
  rw [h1]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rfl
  · rfl

end Vals

end W1gc

end IBC

end LinearQuerySynthesis
