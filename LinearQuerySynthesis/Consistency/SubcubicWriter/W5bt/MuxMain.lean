import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bt.MuxSub

set_option autoImplicit false

/-! # B3M: `muxOut_twin` (unconditional) and `mux_twin_of` (from `payCode_twin`, `payOut_twin`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bt

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC GateTwin

/-! ## General helpers -/

/-- A twin's output is no longer than its work. -/
theorem outLen' {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {v : List ℤ} {W : ℕ}
    {B : List ℤ → ℕ} (h : IsTwin T k pre (fun _ _ => v) (fun _ => W) B) {xs : List ℤ} {m : Mem}
    (hl : xs.length = k) (hp : pre xs m) : v.length ≤ W := by
  have e := h.run xs m hl hp
  have w := h.work xs m hl hp
  have l1 := run_len_work T xs m
  rw [e, List.length_append] at l1
  omega

theorem encGtL_len' (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h1 : (TwinRC.encGt g).length = 3 := by cases g <;> rfl
    simp only [TwinRC.encGtL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, h1]; ring

theorem encRows_length (row : ℕ → List ℕ) (w k : ℕ) (h : ∀ i < 2 ^ k, (row i).length = w) :
    (GateTwin.encRows row k).length = 2 ^ k * w := by
  unfold GateTwin.encRows
  rw [List.length_flatMap]
  have heq : (List.range (2 ^ k)).map (fun i => (encL (row i)).length) = List.replicate (2 ^ k) w := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, encL, List.length_map, List.getElem_replicate]
    exact h i (by simpa using h2)
  rw [heq, List.sum_replicate, smul_eq_mul]

/-! ## Frozen B3P interfaces as propositions -/

/-- Frozen B3P statement `payCode_twin`. -/
def RowPayCode : Prop :=
  ∃ (T : LProg) (c : ℕ), ∀ (a Q B : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
      (fun _ _ => encGtL (RecordTerminalPayload.code a Q B))
      (fun _ => c * (a + 1) ^ 2) (fun _ => (Q + B + a + 2).size + c)

/-- Frozen B3P statement `payOut_twin`. -/
def RowPayOut : Prop :=
  ∃ (T : LProg) (c : ℕ), ∀ (a Q B : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
      (fun _ _ => encL (RecordTerminalPayload.out a Q B))
      (fun _ => c * (a + 1) ^ 3) (fun _ => (Q + B + a + 2).size + c)

/-! ## `muxOut_twin` (unconditional) -/

/-- Straight-line arithmetic for `muxOutP` starting at depth 26:
`26:w, 27:3w, 28:pI-1, 29:pJ-1, 30:3w(pI-1), 31:n, 32:3w(pJ-1), 33:m, 34:m+3w, 35:m+3w+2`. -/
def muxOutChain : List (Op × Atom × Atom) :=
  [(.add, .var 4, .var 5), (.mul, .lit 3, .var 26), (.sub, .var 20, .lit 1), (.sub, .var 25, .lit 1),
   (.mul, .var 27, .var 28), (.add, .var 9, .var 30), (.mul, .var 27, .var 29), (.add, .var 31, .var 32),
   (.add, .var 33, .var 27), (.add, .var 34, .lit 2)]

/-- Program for `muxOut_twin` (16 params: `muxArgs`). -/
def muxOutP (TAff : LProg) : LProg :=
  matP 16 (shiftP (powP.call 1 16 [.var 13]) 16 1) (
  .bind .add (.var 18) (.var 13) (
  .hget (.var 19) (
  matP 21 (shiftP (powP.call 1 21 [.var 15]) 21 1) (
  .bind .add (.var 23) (.var 15) (
  .hget (.var 24) (
  bindsP muxOutChain (
  TAff.call 3 36 [.var 35, .lit 3, .var 26])))))))

theorem muxOut_core {TAff : LProg} {CAff : ℕ}
    (hAff : ∀ a s m : ℕ, IsTwin TAff 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => CAff * (m + 1)) (fun _ => (a + s * m).size + CAff))
    (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ) (Btot : ℕ)
    (hSzI : I.length + 2 ≤ Btot) (hSzJ : J.length + 2 ≤ Btot) (hB4 : 4 ≤ Btot)
    (hAffFit : (top + 3 * (K₁ + K₂) * (2 ^ I.length - 1) + 3 * (K₁ + K₂) * (2 ^ J.length - 1) +
        3 * (K₁ + K₂) + 2 + 3 * (K₁ + K₂)).size + CAff ≤ Btot)
    (hval : ∀ x : ℕ, x ≤ top + 3 * (K₁ + K₂) * 2 ^ I.length + 3 * (K₁ + K₂) * 2 ^ J.length +
        3 * (K₁ + K₂) + 2 + 2 ^ I.length + 2 ^ J.length →
      ∀ Z, Btot ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z) :
    let w := K₁ + K₂
    let n := top + 3 * w * (2 ^ I.length - 1)
    let m := n + 3 * w * (2 ^ J.length - 1)
    PT (muxOutP TAff) (muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length)
      (fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J))
      (encL ((List.range w).map fun i => (m + 3 * w + 2) + 3 * i))
      ((1 + (2 + (2 + (I.length + 1) * (5 + 6)))) + 7 * (I.length + 1) +
       (1 + (2 + ((1 + (2 + (2 + (J.length + 1) * (5 + 6)))) + 7 * (J.length + 1) +
         (1 + (2 + (10 + CAff * (w + 1)))) + 10))) + 10)
      Btot := by
  intro w n m
  set lI := I.length
  set lJ := J.length
  set pI := 2 ^ lI
  set pJ := 2 ^ lJ
  set L0 := muxArgs a d Q B K₁ K₂ b z o top f g aI lI aJ lJ
  set Q0 : Mem → Prop := fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J)
  have hQ0 : HMono Q0 := hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)
  have hpI1 : 1 ≤ pI := Nat.one_le_two_pow
  have hpJ1 : 1 ≤ pJ := Nat.one_le_two_pow
  have hpowI := pt_callP (L := L0) (Q := Q0) (powP_pt lI) [.var 13] rfl (by simp [L0, muxArgs, Atom.WS])
    (by simp [L0, muxArgs, argVals, Atom.ev]) (fun _ _ => trivial)
  have hstep1 : ∀ aPI : ℕ,
      PT (.bind .add (.var 18) (.var 13) (.hget (.var 19)
        (matP 21 (shiftP (powP.call 1 21 [.var 15]) 21 1)
          (.bind .add (.var 23) (.var 15) (.hget (.var 24)
            (bindsP muxOutChain (TAff.call 3 36 [.var 35, .lit 3, .var 26])))))))
        (L0 ++ [((W5au.pows lI).length : ℤ), ((aPI + (W5au.pows lI).length : ℕ) : ℤ), (aPI : ℤ)])
        (fun mm => Q0 mm ∧ HeapAt mm aPI (W5au.pows lI))
        (encL ((List.range w).map fun i => (m + 3 * w + 2) + 3 * i))
        (1 + (2 + ((1 + (2 + (2 + (lJ + 1) * (5 + 6)))) + 7 * (lJ + 1) +
          (1 + (2 + (10 + CAff * (w + 1)))) + 10))) Btot := fun aPI => by
    set E19 := L0 ++ [((W5au.pows lI).length : ℤ), ((aPI + (W5au.pows lI).length : ℕ) : ℤ), (aPI : ℤ)]
    set E20 := E19 ++ [((aPI + lI : ℕ) : ℤ)]
    set E21 := E20 ++ [(pI : ℤ)]
    set Q1 : Mem → Prop := fun mm => Q0 mm ∧ HeapAt mm aPI (W5au.pows lI)
    have hQ1 : HMono Q1 := hmono_and hQ0 (hmono_heapAt _ _)
    have hpowJ := pt_callP (L := E21) (Q := Q1) (powP_pt lJ) [.var 15] rfl
      (by simp [E21, E20, E19, L0, muxArgs, Atom.WS])
      (by simp [E21, E20, E19, L0, muxArgs, argVals, Atom.ev]) (fun _ _ => trivial)
    have hstep2 : ∀ aPJ : ℕ,
        PT (.bind .add (.var 23) (.var 15) (.hget (.var 24)
          (bindsP muxOutChain (TAff.call 3 36 [.var 35, .lit 3, .var 26]))))
          (E21 ++ [((W5au.pows lJ).length : ℤ), ((aPJ + (W5au.pows lJ).length : ℕ) : ℤ), (aPJ : ℤ)])
          (fun mm => Q1 mm ∧ HeapAt mm aPJ (W5au.pows lJ))
          (encL ((List.range w).map fun i => (m + 3 * w + 2) + 3 * i))
          (1 + (2 + (10 + CAff * (w + 1)))) Btot := fun aPJ => by
      set E24 := E21 ++ [((W5au.pows lJ).length : ℤ), ((aPJ + (W5au.pows lJ).length : ℕ) : ℤ), (aPJ : ℤ)]
      set E25 := E24 ++ [((aPJ + lJ : ℕ) : ℤ)]
      set E26 := E25 ++ [(pJ : ℤ)]
      set Q2 : Mem → Prop := fun mm => Q1 mm ∧ HeapAt mm aPJ (W5au.pows lJ)
      set vs : List ℤ := [(w : ℤ), ((3 * w : ℕ) : ℤ), ((pI - 1 : ℕ) : ℤ), ((pJ - 1 : ℕ) : ℤ),
        ((3 * w * (pI - 1) : ℕ) : ℤ), (n : ℤ), ((3 * w * (pJ - 1) : ℕ) : ℤ), (m : ℤ),
        ((m + 3 * w : ℕ) : ℤ), ((m + 3 * w + 2 : ℕ) : ℤ)]
      have hc0 := pt_call (L := E26 ++ vs) (Q := Q2) (hAff (m + 3 * w + 2) 3 w) [.var 35, .lit 3, .var 26] rfl
        (by simp [E26, E25, E24, E21, E20, E19, L0, muxArgs, vs, Atom.WS])
        (fun _ _ => by simp [E26, E25, E24, E21, E20, E19, L0, muxArgs, vs, argVals, Atom.ev])
        (fun _ _ => rfl)
      have hc : PT (TAff.call 3 36 [.var 35, .lit 3, .var 26]) (E26 ++ vs) Q2
          (encL ((List.range w).map fun i => (m + 3 * w + 2) + 3 * i)) (CAff * (w + 1)) Btot := by
        refine pt_mono hc0 le_rfl ?_
        have hlm : argsLmax [.var 35, .lit 3, .var 26] ≤ 4 := by decide
        exact max_le (by simpa [m, n, w, pI, pJ] using hAffFit) (by omega)
      have hch : ChainOK muxOutChain vs E26 := by
        simp only [muxOutChain, vs, E26, E25, E24, E21, E20, E19, L0, muxArgs, ChainOK, Atom.WS, Atom.ev, Op.app,
          List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
          List.length_cons, List.length_nil]
        refine ⟨by norm_num, by norm_num, by dsimp [w],
          trivial, by norm_num, by push_cast; ring,
          by norm_num, trivial, by omega,
          by norm_num, trivial, by omega,
          by norm_num, by norm_num, by push_cast; ring,
          by norm_num, by norm_num, by dsimp [n, pI],
          by norm_num, by norm_num, by push_cast; ring,
          by norm_num, by norm_num, by dsimp [m, pJ],
          by norm_num, by norm_num, by push_cast; rfl,
          by norm_num, trivial, by push_cast; rfl, trivial⟩
      have hvs : ∀ x ∈ vs, ∀ Z, Btot ≤ Z → x.natAbs < 2 ^ Z := by
        intro x hx Z hZ
        simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hx
        have he1 : 3 * w * (2 ^ I.length - 1) ≤ 3 * w * pI := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have he2 : 3 * w * (2 ^ J.length - 1) ≤ 3 * w * pJ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        dsimp only [m, n] at hx
        have hval' : ∀ y : ℕ, y ≤ top + 3 * w * pI + 3 * w * pJ + 3 * w + 2 + pI + pJ →
            ((y : ℕ) : ℤ).natAbs < 2 ^ Z := fun y hy => hval y hy Z hZ
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hval' _ (by omega)
        · exact hval' _ (by omega)
        · exact hval' _ (by omega)
        · exact hval' _ (by omega)
        · exact hval' _ (by change 3 * w * (2 ^ I.length - 1) ≤ _; omega)
        · exact hval' _ (by omega)
        · exact hval' _ (by change 3 * w * (2 ^ J.length - 1) ≤ _; omega)
        · exact hval' _ (by omega)
        · exact hval' _ (by omega)
        · exact hval' _ (by omega)
      have hchain := pt_chain muxOutChain vs E26 hch hvs hc
      have hhget := pt_hget (L := E25) (.var 24) (by simp [E25, E24, E21, E20, E19, L0, muxArgs, Atom.WS])
        (x := (pJ : ℤ))
        (fun mm hm => by
          have hc' := hm.2.2 lJ (by rw [pows_length]; omega)
          rw [pows_getD lJ lJ le_rfl] at hc'
          simpa [E25, E24, E21, E20, E19, L0, muxArgs, Atom.ev, pJ] using hc')
        (fun mm hm => by
          have h1 := hm.2.1; rw [pows_length] at h1
          simp only [E25, E24, E21, E20, E19, L0, muxArgs, Atom.ev, List.append_assoc, List.cons_append,
            List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]; omega)
        hchain
      have hbind := pt_bind (L := E24) .add (.var 23) (.var 15)
        (by simp [E24, E21, E20, E19, L0, muxArgs, Atom.WS])
        (by simp [E24, E21, E20, E19, L0, muxArgs, Atom.WS])
        (x := ((aPJ + lJ : ℕ) : ℤ))
        (by simp [E24, E21, E20, E19, L0, muxArgs, Atom.ev, Op.app]) hhget
        (fun Z mm _ _ hM hm _ => by
          have h1 := hm.2.1; rw [pows_length] at h1
          have h2 := hM.2.2.2; simp only [Int.natAbs_natCast]; omega)
      exact hbind
    have hmatJ := pt_mat (L := E21) hQ1 hpowJ hstep2
    have hmatJ' : PT (matP 21 (shiftP (powP.call 1 21 [.var 15]) 21 1)
        (.bind .add (.var 23) (.var 15) (.hget (.var 24)
          (bindsP muxOutChain (TAff.call 3 36 [.var 35, .lit 3, .var 26])))))
        E21 Q1 (encL ((List.range w).map fun i => (m + 3 * w + 2) + 3 * i))
        ((1 + (2 + (2 + (lJ + 1) * (5 + 6)))) + 7 * (lJ + 1) +
          (1 + (2 + (10 + CAff * (w + 1)))) + 10) Btot := by
      refine pt_mono hmatJ (by rw [pows_length]) ?_
      have hlm : argsLmax [.var 15] = 0 := by decide
      rw [hlm]; exact max_le (max_le hSzJ (by omega)) le_rfl
    have hhgetI := pt_hget (L := E20) (.var 19) (by simp [E20, E19, L0, muxArgs, Atom.WS])
      (x := (pI : ℤ))
      (fun mm hm => by
        have hc' := hm.2.2 lI (by rw [pows_length]; omega)
        rw [pows_getD lI lI le_rfl] at hc'
        simpa [E20, E19, L0, muxArgs, Atom.ev, pI] using hc')
      (fun mm hm => by
        have h1 := hm.2.1; rw [pows_length] at h1
        simp only [E20, E19, L0, muxArgs, Atom.ev, List.append_assoc, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]; omega)
      hmatJ'
    exact pt_bind (L := E19) .add (.var 18) (.var 13)
      (by simp [E19, L0, muxArgs, Atom.WS]) (by simp [E19, L0, muxArgs, Atom.WS])
      (x := ((aPI + lI : ℕ) : ℤ)) (by simp [E19, L0, muxArgs, Atom.ev, Op.app]) hhgetI
      (fun Z mm _ _ hM hm _ => by
        have h1 := hm.2.1; rw [pows_length] at h1
        have h2 := hM.2.2.2; simp only [Int.natAbs_natCast]; omega)
  have hmatI := pt_mat (L := L0) hQ0 hpowI hstep1
  refine pt_mono hmatI (by rw [pows_length]) ?_
  have hlm : argsLmax [.var 13] = 0 := by decide
  rw [hlm]; exact max_le (max_le hSzI (by omega)) le_rfl

theorem muxOut_twin : ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ),
    K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 16 (fun xs m => xs = muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ∧
        HeapAt m aI (encL I) ∧ HeapAt m aJ (encL J))
      (fun _ _ => encL (muxC a d Q B K₁ K₂ b z o top f g I J).out)
      (fun _ => muxWork a d K₁ K₂ I.length J.length c j)
      (fun _ => (top + b + Q + B + muxWork a d K₁ K₂ I.length J.length c j).size + c) := by
  obtain ⟨TAff, CAff, hAff⟩ := GateTwin.affine_twin
  refine ⟨muxOutP TAff, CAff + 100, 2, fun a d Q B K₁ K₂ b z o top f g aI aJ I J hK => ?_⟩
  set lI := I.length
  set lJ := J.length
  set w := K₁ + K₂
  set pI := 2 ^ lI
  set pJ := 2 ^ lJ
  set c := CAff + 100
  set D := d + pI + pJ + 1
  set S := a + K₁ + K₂ + lI + lJ + 1
  set Wtot := muxWork a d K₁ K₂ lI lJ c 2
  set Btot := (top + b + Q + B + Wtot).size + c
  have hWdef : Wtot = c * (D * S ^ 2) := by
    change c * D * S ^ 2 = c * (D * S ^ 2); ring
  have hpI1 : 1 ≤ pI := Nat.one_le_two_pow
  have hpJ1 : 1 ≤ pJ := Nat.one_le_two_pow
  have hS1 : 1 ≤ S := by omega
  have hD1 : 1 ≤ D := by omega
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hDS : D * S ≤ D * S ^ 2 := Nat.mul_le_mul_left D hS2
  have h1DS2 : 1 ≤ D * S ^ 2 := le_trans (Nat.mul_pos hD1 hS1) hDS
  have hc100 : 100 ≤ c := by omega
  have hpI_W : pI ≤ Wtot := by
    have h1 : pI ≤ D * S ^ 2 := le_trans (show pI ≤ D by omega) (le_trans (Nat.le_mul_of_pos_right D hS1) hDS)
    rw [hWdef]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have hpJ_W : pJ ≤ Wtot := by
    have h1 : pJ ≤ D * S ^ 2 := le_trans (show pJ ≤ D by omega) (le_trans (Nat.le_mul_of_pos_right D hS1) hDS)
    rw [hWdef]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have hmax : top + 3 * w * pI + 3 * w * pJ + 3 * w + 2 + pI + pJ ≤ top + b + Q + B + Wtot := by
    have h1 : 3 * w * pI + 3 * w * pJ + 3 * w = 3 * w * (pI + pJ + 1) := by ring
    have h2 : w * (pI + pJ + 1) ≤ S * D := Nat.mul_le_mul (show w ≤ S by omega) (show pI + pJ + 1 ≤ D by omega)
    have h3 : 3 * (D * S) + 2 + pI + pJ ≤ 10 * (D * S ^ 2) := by
      have : pI + pJ ≤ D := by omega
      have : D ≤ D * S ^ 2 := Nat.le_mul_of_pos_right D (by nlinarith)
      nlinarith
    have h4 : 10 * (D * S ^ 2) ≤ Wtot := by
      rw [hWdef]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hAffFit : (top + 3 * w * (pI - 1) + 3 * w * (pJ - 1) + 3 * w + 2 + 3 * w).size + CAff ≤ Btot := by
    have hpI1 : 1 ≤ pI := Nat.one_le_two_pow
    have hpJ1 : 1 ≤ pJ := Nat.one_le_two_pow
    have hle : 3 * w * (pI - 1) + 3 * w * (pJ - 1) + 3 * w ≤ 3 * w * pI + 3 * w * pJ := by
      have : (pI - 1) + (pJ - 1) + 1 ≤ pI + pJ := by omega
      calc 3 * w * (pI - 1) + 3 * w * (pJ - 1) + 3 * w = 3 * w * ((pI - 1) + (pJ - 1) + 1) := by ring
        _ ≤ 3 * w * (pI + pJ) := Nat.mul_le_mul_left _ this
        _ = 3 * w * pI + 3 * w * pJ := by ring
    have hsz := Nat.size_le_size (le_trans (show top + 3 * w * (pI - 1) + 3 * w * (pJ - 1) + 3 * w + 2 + 3 * w ≤
        top + 3 * w * pI + 3 * w * pJ + 3 * w + 2 + pI + pJ by omega) hmax)
    omega
  have hSzI : lI + 2 ≤ Btot := by
    have h1 := Nat.size_le_size (show pI ≤ top + b + Q + B + Wtot by omega)
    rw [size_two_pow] at h1; omega
  have hSzJ : lJ + 2 ≤ Btot := by
    have h1 := Nat.size_le_size (show pJ ≤ top + b + Q + B + Wtot by omega)
    rw [size_two_pow] at h1; omega
  have hcore := muxOut_core hAff a d Q B K₁ K₂ b z o top f g aI aJ I J Btot hSzI hSzJ (by omega) hAffFit
    (fun x hx Z hZ => natAbs_lt_of_size (le_trans hx hmax) (by omega))
  refine of_pt hcore ?_ ?_ le_rfl
  · rw [(muxC_parts a d Q B K₁ K₂ b z o top f g I J hK).2]
  · rw [hWdef]
    have h1 : lI + 1 ≤ D * S ^ 2 := le_trans (show lI + 1 ≤ S by omega) (le_trans (Nat.le_mul_of_pos_left S hD1) hDS)
    have h2 : lJ + 1 ≤ D * S ^ 2 := le_trans (show lJ + 1 ≤ S by omega) (le_trans (Nat.le_mul_of_pos_left S hD1) hDS)
    have h3 : w + 1 ≤ D * S ^ 2 := le_trans (show w + 1 ≤ S by omega) (le_trans (Nat.le_mul_of_pos_left S hD1) hDS)
    have h4 : CAff * (w + 1) ≤ CAff * (D * S ^ 2) := Nat.mul_le_mul_left CAff h3
    have h5 : c * (D * S ^ 2) = CAff * (D * S ^ 2) + 100 * (D * S ^ 2) := by
      change (CAff + 100) * (D * S ^ 2) = _; ring
    dsimp only [lI, lJ, w] at h1 h2 h3 h4 ⊢
    omega

/-! ## `mux_twin_of`: from `RowPayCode` and `RowPayOut` -/

/-- Straight-line arithmetic for `muxP` starting at depth 30:
`30:Lcode, 31:3W, 32:tot, 33:cost, 34:w, 35:3w, 36:pI-1, 37:pJ-1, 38:3w(pI-1), 39:n, 40:3w(pJ-1), 41:m`. -/
def muxChain : List (Op × Atom × Atom) :=
  [(.div, .var 16, .lit 3), (.mul, .lit 3, .var 17), (.add, .var 31, .var 30), (.add, .var 32, .lit 1),
   (.add, .var 4, .var 5), (.mul, .lit 3, .var 34), (.sub, .var 24, .lit 1), (.sub, .var 29, .lit 1),
   (.mul, .var 35, .var 36), (.add, .var 9, .var 38), (.mul, .var 35, .var 37), (.add, .var 39, .var 40)]

/-- Candidate-list writer at depth 51 for `muxP`: `[⟨f, l.out⟩, ⟨g, r.out⟩].flatMap encCand`. -/
def muxCands (TAff : LProg) : LProg :=
  .seq (.out (.var 10)) (
  .seq ((treeOutP TAff).call 5 51 [.var 9, .var 34, .var 44, .var 13, .var 24]) (
  .seq (.out (.var 11))
       ((treeOutP TAff).call 5 51 [.var 39, .var 34, .var 47, .var 15, .var 29])))

/-- Continuation from depth 42 (after `muxChain`) for `muxP`. -/
def muxBody (TTab TSel TAff : LProg) : LProg :=
  matP 42 (shiftP ((rowsP true).call 10 42 [.var 1, .var 4, .var 5, .var 6, .var 7, .var 8, .var 32, .var 33, .var 19, .var 24]) 42 1) (
  matP 45 (shiftP ((rowsP false).call 10 45 [.var 1, .var 4, .var 5, .var 6, .var 7, .var 8, .var 32, .var 33, .var 19, .var 29]) 45 1) (
  matP 48 (shiftP (repP.call 2 48 [.var 34, .var 7]) 48 1) (
  matP 51 (shiftP (muxCands TAff) 51 1) (
  .seq (TTab.call 5 54 [.var 9, .var 34, .var 44, .var 12, .var 13]) (
  .seq (TTab.call 5 54 [.var 39, .var 34, .var 47, .var 14, .var 15])
       (TSel.call 5 54 [.var 41, .var 34, .var 50, .var 53, .lit 2]))))))

/-- Program for `mux_twin` (16 params: `muxArgs`). -/
def muxP (TPC TPO TTab TSel TAff : LProg) : LProg :=
  .count (TPC.call 3 17 [.var 0, .var 2, .var 3]) (
  matP 17 (shiftP (TPO.call 3 17 [.var 0, .var 2, .var 3]) 17 1) (
  matP 20 (shiftP (powP.call 1 20 [.var 13]) 20 1) (
  .bind .add (.var 22) (.var 13) (
  .hget (.var 23) (
  matP 25 (shiftP (powP.call 1 25 [.var 15]) 25 1) (
  .bind .add (.var 27) (.var 15) (
  .hget (.var 28) (
  bindsP muxChain (
  muxBody TTab TSel TAff)))))))))

/-- Environment at depth 42 after `muxChain`. -/
def env42 (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ) (aO aPI aPJ : ℕ) : List ℤ :=
  let Wp := RecordTerminalPayload.width a
  let Lcode := (RecordTerminalPayload.code a Q B).length
  let tot := 3 * Wp + Lcode
  let cost := RecordTerminalBatch.cost a Q B
  let w := K₁ + K₂
  let pI := 2 ^ I.length
  let pJ := 2 ^ J.length
  let n := top + 3 * w * (pI - 1)
  let m := n + 3 * w * (pJ - 1)
  muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ++
  [((3 * Lcode : ℕ) : ℤ)] ++
  [(Wp : ℤ), ((aO + Wp : ℕ) : ℤ), (aO : ℤ)] ++
  [((I.length + 1 : ℕ) : ℤ), ((aPI + (I.length + 1) : ℕ) : ℤ), (aPI : ℤ)] ++
  [((aPI + I.length : ℕ) : ℤ), (pI : ℤ)] ++
  [((J.length + 1 : ℕ) : ℤ), ((aPJ + (J.length + 1) : ℕ) : ℤ), (aPJ : ℤ)] ++
  [((aPJ + J.length : ℕ) : ℤ), (pJ : ℤ)] ++
  [(Lcode : ℤ), ((3 * Wp : ℕ) : ℤ), (tot : ℤ), (cost : ℤ), (w : ℤ), ((3 * w : ℕ) : ℤ),
   ((pI - 1 : ℕ) : ℤ), ((pJ - 1 : ℕ) : ℤ), ((3 * w * (pI - 1) : ℕ) : ℤ), (n : ℤ),
   ((3 * w * (pJ - 1) : ℕ) : ℤ), (m : ℤ)]

theorem env42_length (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ) (aO aPI aPJ : ℕ) :
    (env42 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI aPJ).length = 42 := rfl

set_option maxHeartbeats 1200000 in
theorem muxBody_pt {TTab TSel TAff : LProg} {CTab CSel CAff : ℕ}
    (hTab : ∀ (base w : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (aR aA : ℕ),
      (∀ i < 2 ^ as.length, (row i).length = w) →
      IsTwin TTab 5 (fun xs m => xs = [(base : ℤ), (w : ℤ), (aR : ℤ), (aA : ℤ), (as.length : ℤ)] ∧
          HeapAt m aR (GateTwin.encRows row as.length) ∧ HeapAt m aA (encL as))
        (fun _ _ => encGtL (RecordTerminalTable.emit base row as).code)
        (fun _ => CTab * 2 ^ as.length * (as.length + w + 1))
        (fun _ => (base + 3 * w * 2 ^ as.length + 2 ^ as.length + as.length).size + CTab))
    (hSel : ∀ (base w : ℕ) (fb : List ℕ) (cs : List SelectArray.Candidate) (aF aC : ℕ),
      fb.length = w → (∀ c ∈ cs, c.bits.length = w) →
      IsTwin TSel 5 (fun xs m => xs = [(base : ℤ), (w : ℤ), (aF : ℤ), (aC : ℤ), (cs.length : ℤ)] ∧
          HeapAt m aF (encL fb) ∧ HeapAt m aC (cs.flatMap GateTwin.encCand))
        (fun _ _ => encGtL (SelectArray.gates (SelectArray.select base fb cs)))
        (fun _ => CSel * (cs.length * (w + 1) + w + 1))
        (fun _ => (base + 3 * w * cs.length).size + CSel))
    (hAff : ∀ a s m : ℕ, IsTwin TAff 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => CAff * (m + 1)) (fun _ => (a + s * m).size + CAff))
    (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ) (aO aPI aPJ Btot : ℕ)
    (hK : K₂ ≤ RecordTerminalPayload.width a)
    (hB4 : 4 ≤ Btot)
    (hB_row : (b + d * RecordTerminalBatch.cost a Q B +
        (3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length) + 2 * d + 1).size + 2 ≤ Btot)
    (hB_to1 : (top + 3 * (K₁ + K₂) * 2 ^ I.length + 2).size + CAff + 2 ≤ Btot)
    (hB_to2 : (top + 3 * (K₁ + K₂) * (2 ^ I.length - 1) + 3 * (K₁ + K₂) * 2 ^ J.length + 2).size + CAff + 2 ≤ Btot)
    (hB_t1 : (top + 3 * (K₁ + K₂) * 2 ^ I.length + 2 ^ I.length + I.length).size + CTab ≤ Btot)
    (hB_t2 : (top + 3 * (K₁ + K₂) * (2 ^ I.length - 1) + 3 * (K₁ + K₂) * 2 ^ J.length +
        2 ^ J.length + J.length).size + CTab ≤ Btot)
    (hB_sel : (top + 3 * (K₁ + K₂) * (2 ^ I.length - 1) + 3 * (K₁ + K₂) * (2 ^ J.length - 1) +
        3 * (K₁ + K₂) * 2).size + CSel ≤ Btot) :
    let w := K₁ + K₂
    let pI := 2 ^ I.length
    let pJ := 2 ^ J.length
    let n := top + 3 * w * (pI - 1)
    let m := n + 3 * w * (pJ - 1)
    let r₁ := RecordTerminalWriter.row true a d Q B K₁ K₂ b z o
    let r₂ := RecordTerminalWriter.row false a d Q B K₁ K₂ b z o
    let lTree := RecordTerminalTable.emit top r₁ I
    let rTree := RecordTerminalTable.emit n r₂ J
    let cs : List SelectArray.Candidate := [⟨f, lTree.out⟩, ⟨g, rTree.out⟩]
    PT (muxBody TTab TSel TAff) (env42 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI aPJ)
      (fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
        HeapAt mm aO (encL (RecordTerminalPayload.out a Q B)))
      (encGtL lTree.code ++ (encGtL rTree.code ++ encGtL (SelectArray.gates (SelectArray.select m (List.replicate w z) cs))))
      ((2 + pI * (18 + 13 * K₁ + 10 * K₂)) + 7 * (pI * w) +
       ((2 + pJ * (18 + 13 * K₁ + 10 * K₂)) + 7 * (pJ * w) +
        ((2 + 4 * w) + 7 * w +
         ((2 + ((CAff * (w + 1) + 7 * w + 8) + (2 + (CAff * (w + 1) + 7 * w + 8)))) +
          7 * (2 * (w + 1)) +
          (CTab * pI * (I.length + w + 1) + (CTab * pJ * (J.length + w + 1) + CSel * (2 * (w + 1) + w + 1))) +
          10) + 10) + 10) + 10)
      Btot := by
  intro w pI pJ n m r₁ r₂ lTree rTree cs
  set lI := I.length
  set lJ := J.length
  set fb := List.replicate w z
  set E42 := env42 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI aPJ
  set Q42 : Mem → Prop := fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
    HeapAt mm aO (encL (RecordTerminalPayload.out a Q B))
  have hQ42 : HMono Q42 := hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _))
  have hr₁len : ∀ i < 2 ^ lI, (r₁ i).length = w := fun i _ => row_length true a d Q B K₁ K₂ b z o i hK
  have hr₂len : ∀ i < 2 ^ lJ, (r₂ i).length = w := fun i _ => row_length false a d Q B K₁ K₂ b z o i hK
  obtain ⟨_, hoL⟩ := emit_len_out w I top r₁ hr₁len
  obtain ⟨_, hoR⟩ := emit_len_out w J n r₂ hr₂len
  have hR1len : (GateTwin.encRows r₁ lI).length = pI * w := encRows_length r₁ w lI hr₁len
  have hR2len : (GateTwin.encRows r₂ lJ).length = pJ * w := encRows_length r₂ w lJ hr₂len
  have hFblen : (encL fb).length = w := by simp [fb, encL]
  have hCslen : (cs.flatMap GateTwin.encCand).length = 2 * (w + 1) := by
    simp [cs, GateTwin.encCand, encL, lTree, rTree, hoL, hoR]; omega
  have hR1 := pt_callP (L := E42)
    (rowsP_pt hQ42.stableM true a d Q B K₁ K₂ b z o aO lI hK (fun mm hm => hm.2.2))
    [.var 1, .var 4, .var 5, .var 6, .var 7, .var 8, .var 32, .var 33, .var 19, .var 24] rfl
    (by simp [E42, env42, muxArgs, Atom.WS])
    (by simp [E42, env42, muxArgs, argVals, Atom.ev, lI]) (fun _ hm => hm)
  have hstep1 : ∀ aR1 : ℕ,
      PT (matP 45 (shiftP ((rowsP false).call 10 45 [.var 1, .var 4, .var 5, .var 6, .var 7, .var 8, .var 32, .var 33, .var 19, .var 29]) 45 1) (
          matP 48 (shiftP (repP.call 2 48 [.var 34, .var 7]) 48 1) (
          matP 51 (shiftP (muxCands TAff) 51 1) (
          .seq (TTab.call 5 54 [.var 9, .var 34, .var 44, .var 12, .var 13]) (
          .seq (TTab.call 5 54 [.var 39, .var 34, .var 47, .var 14, .var 15])
               (TSel.call 5 54 [.var 41, .var 34, .var 50, .var 53, .lit 2]))))))
        (E42 ++ [((GateTwin.encRows r₁ lI).length : ℤ), ((aR1 + (GateTwin.encRows r₁ lI).length : ℕ) : ℤ), (aR1 : ℤ)])
        (fun mm => Q42 mm ∧ HeapAt mm aR1 (GateTwin.encRows r₁ lI))
        (encGtL lTree.code ++ (encGtL rTree.code ++ encGtL (SelectArray.gates (SelectArray.select m fb cs))))
        ((2 + pJ * (18 + 13 * K₁ + 10 * K₂)) + 7 * (pJ * w) +
         ((2 + 4 * w) + 7 * w +
          ((2 + ((CAff * (w + 1) + 7 * w + 8) + (2 + (CAff * (w + 1) + 7 * w + 8)))) +
           7 * (2 * (w + 1)) +
           (CTab * pI * (lI + w + 1) + (CTab * pJ * (lJ + w + 1) + CSel * (2 * (w + 1) + w + 1))) +
           10) + 10) + 10) Btot := fun aR1 => by
    set E45 := E42 ++ [((GateTwin.encRows r₁ lI).length : ℤ), ((aR1 + (GateTwin.encRows r₁ lI).length : ℕ) : ℤ), (aR1 : ℤ)]
    set Q45 : Mem → Prop := fun mm => Q42 mm ∧ HeapAt mm aR1 (GateTwin.encRows r₁ lI)
    have hQ45 : HMono Q45 := hmono_and hQ42 (hmono_heapAt _ _)
    have hR2 := pt_callP (L := E45)
      (rowsP_pt hQ45.stableM false a d Q B K₁ K₂ b z o aO lJ hK (fun mm hm => hm.1.2.2))
      [.var 1, .var 4, .var 5, .var 6, .var 7, .var 8, .var 32, .var 33, .var 19, .var 29] rfl
      (by simp [E45, E42, env42, muxArgs, Atom.WS])
      (by simp [E45, E42, env42, muxArgs, argVals, Atom.ev, lJ]) (fun _ hm => hm)
    have hstep2 : ∀ aR2 : ℕ,
        PT (matP 48 (shiftP (repP.call 2 48 [.var 34, .var 7]) 48 1) (
            matP 51 (shiftP (muxCands TAff) 51 1) (
            .seq (TTab.call 5 54 [.var 9, .var 34, .var 44, .var 12, .var 13]) (
            .seq (TTab.call 5 54 [.var 39, .var 34, .var 47, .var 14, .var 15])
                 (TSel.call 5 54 [.var 41, .var 34, .var 50, .var 53, .lit 2])))))
          (E45 ++ [((GateTwin.encRows r₂ lJ).length : ℤ), ((aR2 + (GateTwin.encRows r₂ lJ).length : ℕ) : ℤ), (aR2 : ℤ)])
          (fun mm => Q45 mm ∧ HeapAt mm aR2 (GateTwin.encRows r₂ lJ))
          (encGtL lTree.code ++ (encGtL rTree.code ++ encGtL (SelectArray.gates (SelectArray.select m fb cs))))
          ((2 + 4 * w) + 7 * w +
           ((2 + ((CAff * (w + 1) + 7 * w + 8) + (2 + (CAff * (w + 1) + 7 * w + 8)))) +
            7 * (2 * (w + 1)) +
            (CTab * pI * (lI + w + 1) + (CTab * pJ * (lJ + w + 1) + CSel * (2 * (w + 1) + w + 1))) +
            10) + 10) Btot := fun aR2 => by
      set E48 := E45 ++ [((GateTwin.encRows r₂ lJ).length : ℤ), ((aR2 + (GateTwin.encRows r₂ lJ).length : ℕ) : ℤ), (aR2 : ℤ)]
      set Q48 : Mem → Prop := fun mm => Q45 mm ∧ HeapAt mm aR2 (GateTwin.encRows r₂ lJ)
      have hQ48 : HMono Q48 := hmono_and hQ45 (hmono_heapAt _ _)
      have hFb := pt_callP (L := E48) (repP_pt hQ48.stableM w z) [.var 34, .var 7] rfl
        (by simp [E48, E45, E42, env42, muxArgs, Atom.WS])
        (by simp [E48, E45, E42, env42, muxArgs, argVals, Atom.ev, w]) (fun _ hm => hm)
      have hstep3 : ∀ aFb : ℕ,
          PT (matP 51 (shiftP (muxCands TAff) 51 1) (
              .seq (TTab.call 5 54 [.var 9, .var 34, .var 44, .var 12, .var 13]) (
              .seq (TTab.call 5 54 [.var 39, .var 34, .var 47, .var 14, .var 15])
                   (TSel.call 5 54 [.var 41, .var 34, .var 50, .var 53, .lit 2]))))
            (E48 ++ [((encL fb).length : ℤ), ((aFb + (encL fb).length : ℕ) : ℤ), (aFb : ℤ)])
            (fun mm => Q48 mm ∧ HeapAt mm aFb (encL fb))
            (encGtL lTree.code ++ (encGtL rTree.code ++ encGtL (SelectArray.gates (SelectArray.select m fb cs))))
            ((2 + ((CAff * (w + 1) + 7 * w + 8) + (2 + (CAff * (w + 1) + 7 * w + 8)))) +
             7 * (2 * (w + 1)) +
             (CTab * pI * (lI + w + 1) + (CTab * pJ * (lJ + w + 1) + CSel * (2 * (w + 1) + w + 1))) +
             10) Btot := fun aFb => by
        set E51 := E48 ++ [((encL fb).length : ℤ), ((aFb + (encL fb).length : ℕ) : ℤ), (aFb : ℤ)]
        set Q51 : Mem → Prop := fun mm => Q48 mm ∧ HeapAt mm aFb (encL fb)
        have hQ51 : HMono Q51 := hmono_and hQ48 (hmono_heapAt _ _)
        have hCs : PT (muxCands TAff) E51 Q51 (cs.flatMap GateTwin.encCand)
            (2 + ((CAff * (w + 1) + 7 * w + 8) + (2 + (CAff * (w + 1) + 7 * w + 8)))) Btot := by
          unfold muxCands
          have hto1 := pt_callP (L := E51)
            (treeOutP_pt hAff hQ51.stableM top w aR1 r₁ I hr₁len (fun mm hm => hm.1.1.2))
            [.var 9, .var 34, .var 44, .var 13, .var 24] rfl
            (by simp [E51, E48, E45, E42, env42, muxArgs, Atom.WS])
            (by simp [E51, E48, E45, E42, env42, muxArgs, argVals, Atom.ev, w]) (fun _ hm => hm)
          have hto2 := pt_callP (L := E51)
            (treeOutP_pt hAff hQ51.stableM n w aR2 r₂ J hr₂len (fun mm hm => hm.1.2))
            [.var 39, .var 34, .var 47, .var 15, .var 29] rfl
            (by simp [E51, E48, E45, E42, env42, muxArgs, Atom.WS])
            (by simp [E51, E48, E45, E42, env42, muxArgs, argVals, Atom.ev, w, n, pI]) (fun _ hm => hm)
          have ho1 := pt_out1 (L := E51) (Q := Q51) (.var 10)
            (by simp [E51, E48, E45, E42, env42, muxArgs, Atom.WS])
          have ho2 := pt_out1 (L := E51) (Q := Q51) (.var 11)
            (by simp [E51, E48, E45, E42, env42, muxArgs, Atom.WS])
          have hseq := pt_seq hQ51.stableM ho1 (pt_seq hQ51.stableM hto1 (pt_seq hQ51.stableM ho2 hto2))
          refine pt_mono (pt_eq hseq ?_) le_rfl ?_
          · simp [cs, GateTwin.encCand, E51, E48, E45, E42, env42, muxArgs, Atom.ev, lTree, rTree]
          · have hlm1 : argsLmax [.var 9, .var 34, .var 44, .var 13, .var 24] = 0 := by decide
            have hlm2 : argsLmax [.var 39, .var 34, .var 47, .var 15, .var 29] = 0 := by decide
            have hla1 : (Atom.var 10).lmax = 0 := rfl
            have hla2 : (Atom.var 11).lmax = 0 := rfl
            rw [hlm1, hlm2, hla1, hla2]
            exact max_le (by omega) (max_le (max_le hB_to1 (by omega)) (max_le (by omega) (max_le hB_to2 (by omega))))
        have hstep4 : ∀ aCs : ℕ,
            PT (.seq (TTab.call 5 54 [.var 9, .var 34, .var 44, .var 12, .var 13]) (
                .seq (TTab.call 5 54 [.var 39, .var 34, .var 47, .var 14, .var 15])
                     (TSel.call 5 54 [.var 41, .var 34, .var 50, .var 53, .lit 2])))
              (E51 ++ [((cs.flatMap GateTwin.encCand).length : ℤ),
                ((aCs + (cs.flatMap GateTwin.encCand).length : ℕ) : ℤ), (aCs : ℤ)])
              (fun mm => Q51 mm ∧ HeapAt mm aCs (cs.flatMap GateTwin.encCand))
              (encGtL lTree.code ++ (encGtL rTree.code ++ encGtL (SelectArray.gates (SelectArray.select m fb cs))))
              (CTab * pI * (lI + w + 1) + (CTab * pJ * (lJ + w + 1) + CSel * (2 * (w + 1) + w + 1))) Btot :=
          fun aCs => by
            set E54 := E51 ++ [((cs.flatMap GateTwin.encCand).length : ℤ),
              ((aCs + (cs.flatMap GateTwin.encCand).length : ℕ) : ℤ), (aCs : ℤ)]
            set Q54 : Mem → Prop := fun mm => Q51 mm ∧ HeapAt mm aCs (cs.flatMap GateTwin.encCand)
            have hQ54 : HMono Q54 := hmono_and hQ51 (hmono_heapAt _ _)
            have ht1 := pt_call (L := E54) (Q := Q54) (hTab top w r₁ I aR1 aI hr₁len)
              [.var 9, .var 34, .var 44, .var 12, .var 13] rfl
              (by simp [E54, E51, E48, E45, E42, env42, muxArgs, Atom.WS])
              (fun mm hm => ⟨by simp [E54, E51, E48, E45, E42, env42, muxArgs, argVals, Atom.ev, w],
                hm.1.1.1.2, hm.1.1.1.1.1⟩) (fun _ _ => rfl)
            have ht2 := pt_call (L := E54) (Q := Q54) (hTab n w r₂ J aR2 aJ hr₂len)
              [.var 39, .var 34, .var 47, .var 14, .var 15] rfl
              (by simp [E54, E51, E48, E45, E42, env42, muxArgs, Atom.WS])
              (fun mm hm => ⟨by simp [E54, E51, E48, E45, E42, env42, muxArgs, argVals, Atom.ev, w, n, pI],
                hm.1.1.2, hm.1.1.1.1.2.1⟩) (fun _ _ => rfl)
            have hselc := pt_call (L := E54) (Q := Q54)
              (hSel m w fb cs aFb aCs (by simp [fb]) (fun c hc => by
                simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl
                · exact hoL
                · exact hoR))
              [.var 41, .var 34, .var 50, .var 53, .lit 2] rfl
              (by simp [E54, E51, E48, E45, E42, env42, muxArgs, Atom.WS])
              (fun mm hm => ⟨by simp [E54, E51, E48, E45, E42, env42, muxArgs, argVals, Atom.ev, cs, w, m, n, pI, pJ],
                hm.1.2, hm.2⟩) (fun _ _ => rfl)
            refine pt_mono (pt_seq hQ54.stableM ht1 (pt_seq hQ54.stableM ht2 hselc)) le_rfl ?_
            have hlm1 : argsLmax [.var 9, .var 34, .var 44, .var 12, .var 13] = 0 := by decide
            have hlm2 : argsLmax [.var 39, .var 34, .var 47, .var 14, .var 15] = 0 := by decide
            have hlm3 : argsLmax [.var 41, .var 34, .var 50, .var 53, .lit 2] ≤ 4 := by decide
            rw [hlm1, hlm2]
            simp only [cs, List.length_cons, List.length_nil]
            exact max_le (max_le hB_t1 (by omega)) (max_le (max_le hB_t2 (by omega)) (max_le hB_sel (by omega)))
        have hmCs := pt_mat (L := E51) hQ51 hCs hstep4
        exact pt_mono hmCs (by rw [hCslen]) (max_le le_rfl le_rfl)
      have hmFb := pt_mat (L := E48) hQ48 hFb hstep3
      refine pt_mono hmFb (by rw [hFblen]) ?_
      have hlm : argsLmax [.var 34, .var 7] = 0 := by decide
      rw [hlm]; exact max_le (max_le (by omega) (by omega)) le_rfl
    have hmR2 := pt_mat (L := E45) hQ45 hR2 hstep2
    refine pt_mono hmR2 (by rw [hR2len]) ?_
    have hlm : argsLmax [.var 1, .var 4, .var 5, .var 6, .var 7, .var 8, .var 32, .var 33, .var 19, .var 29] = 0 := by decide
    rw [hlm]; exact max_le (max_le hB_row (by omega)) le_rfl
  have hmR1 := pt_mat (L := E42) hQ42 hR1 hstep1
  refine pt_mono hmR1 (by rw [hR1len]) ?_
  have hlm : argsLmax [.var 1, .var 4, .var 5, .var 6, .var 7, .var 8, .var 32, .var 33, .var 19, .var 24] = 0 := by decide
  rw [hlm]; exact max_le (max_le hB_row (by omega)) le_rfl

/-- Environment at depth 20 (after materializing `payOut`). -/
def env20 (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ) (aO : ℕ) : List ℤ :=
  let Wp := RecordTerminalPayload.width a
  let Lcode := (RecordTerminalPayload.code a Q B).length
  muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ++
  [((3 * Lcode : ℕ) : ℤ)] ++
  [(Wp : ℤ), ((aO + Wp : ℕ) : ℤ), (aO : ℤ)]

/-- Environment at depth 25 (after reading `2 ^ I.length`). -/
def env25 (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ) (aO aPI : ℕ) : List ℤ :=
  let pI : ℕ := 2 ^ I.length
  env20 a d Q B K₁ K₂ b z o top f g aI aJ I J aO ++
  [((I.length + 1 : ℕ) : ℤ), ((aPI + (I.length + 1) : ℕ) : ℤ), (aPI : ℤ)] ++
  [((aPI + I.length : ℕ) : ℤ), (pI : ℤ)]

set_option maxHeartbeats 800000 in
theorem muxPre2_pt {body : LProg} {Wb Btot : ℕ} {outV : List ℤ}
    (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ) (aO aPI : ℕ)
    (hSzJ : J.length + 2 ≤ Btot)
    (hval : ∀ x : ℕ, x ≤ top + 3 * (K₁ + K₂) * 2 ^ I.length + 3 * (K₁ + K₂) * 2 ^ J.length +
        2 ^ I.length + 2 ^ J.length + RecordTerminalBatch.cost a Q B + 3 * (K₁ + K₂) →
      ∀ Z, Btot ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hbody : ∀ aPJ : ℕ,
      PT body (env42 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI aPJ)
        (fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
          HeapAt mm aO (encL (RecordTerminalPayload.out a Q B)))
        outV Wb Btot) :
    PT (matP 25 (shiftP (powP.call 1 25 [.var 15]) 25 1) (
        .bind .add (.var 27) (.var 15) (
        .hget (.var 28) (
        bindsP muxChain body))))
      (env25 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI)
      (fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
        HeapAt mm aO (encL (RecordTerminalPayload.out a Q B)))
      outV
      ((1 + (2 + (2 + (J.length + 1) * (5 + 6)))) + 7 * (J.length + 1) +
        (1 + (2 + (12 + Wb))) + 10)
      Btot := by
  set lI := I.length
  set lJ := J.length
  set w := K₁ + K₂
  set pI := 2 ^ lI
  set pJ := 2 ^ lJ
  set Wp := RecordTerminalPayload.width a
  set Lcode := (RecordTerminalPayload.code a Q B).length
  set tot := 3 * Wp + Lcode
  set cost := RecordTerminalBatch.cost a Q B
  set n := top + 3 * w * (pI - 1)
  set m := n + 3 * w * (pJ - 1)
  have hpI1 : 1 ≤ pI := Nat.one_le_two_pow
  have hpJ1 : 1 ≤ pJ := Nat.one_le_two_pow
  set E25 := env25 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI
  set Q2 : Mem → Prop := fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
    HeapAt mm aO (encL (RecordTerminalPayload.out a Q B))
  have hQ2 : HMono Q2 := hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _))
  have hlen25 : E25.length = 25 := rfl
  have hpowJ := pt_callP (L := E25) (Q := Q2) (powP_pt lJ) [.var 15] rfl
    (by simp [E25, env25, env20, muxArgs, Atom.WS])
    (by simp [E25, env25, env20, muxArgs, argVals, Atom.ev, lJ]) (fun _ _ => trivial)
  rw [hlen25] at hpowJ
  have hstep3 : ∀ aPJ : ℕ,
      PT (.bind .add (.var 27) (.var 15) (.hget (.var 28) (bindsP muxChain body)))
        (E25 ++ [((W5au.pows lJ).length : ℤ), ((aPJ + (W5au.pows lJ).length : ℕ) : ℤ), (aPJ : ℤ)])
        (fun mm => Q2 mm ∧ HeapAt mm aPJ (W5au.pows lJ))
        outV (1 + (2 + (12 + Wb))) Btot := fun aPJ => by
    set E28 := E25 ++ [((W5au.pows lJ).length : ℤ), ((aPJ + (W5au.pows lJ).length : ℕ) : ℤ), (aPJ : ℤ)]
    set E29 := E28 ++ [((aPJ + lJ : ℕ) : ℤ)]
    set E30 := E29 ++ [(pJ : ℤ)]
    set Q3 : Mem → Prop := fun mm => Q2 mm ∧ HeapAt mm aPJ (W5au.pows lJ)
    set vs : List ℤ := [(Lcode : ℤ), ((3 * Wp : ℕ) : ℤ), (tot : ℤ), (cost : ℤ), (w : ℤ),
      ((3 * w : ℕ) : ℤ), ((pI - 1 : ℕ) : ℤ), ((pJ - 1 : ℕ) : ℤ), ((3 * w * (pI - 1) : ℕ) : ℤ),
      (n : ℤ), ((3 * w * (pJ - 1) : ℕ) : ℤ), (m : ℤ)]
    have henv : E30 ++ vs = env42 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI aPJ := by
      simp only [env42, E30, E29, E28, E25, env25, env20, vs, W5au.pows_length,
        Wp, Lcode, tot, cost, w, pI, pJ, n, m, lI, lJ, List.append_assoc, List.cons_append, List.nil_append]
    have hb0 : PT body (E30 ++ vs) Q3 outV Wb Btot := by
      rw [henv]
      exact pt_weak (hbody aPJ) (fun mm hm => hm.1)
    have hch : ChainOK muxChain vs E30 := by
      simp only [muxChain, vs, E30, E29, E28, E25, env25, env20, muxArgs, ChainOK, Atom.WS,
        Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.length_cons, List.length_nil]
      refine ⟨by norm_num, trivial, by dsimp [Lcode]; omega,
        trivial, by norm_num, by dsimp [Wp],
        by norm_num, by norm_num, by dsimp [tot],
        by norm_num, trivial, by dsimp [cost, RecordTerminalBatch.cost, tot],
        by norm_num, by norm_num, by dsimp [w],
        trivial, by norm_num, by push_cast; ring,
        by norm_num, trivial, by dsimp [pI, lI]; rw [Int.ofNat_sub Nat.one_le_two_pow]; simp,
        by norm_num, trivial, by omega,
        by norm_num, by norm_num, by push_cast; ring,
        by norm_num, by norm_num, by dsimp [n, pI],
        by norm_num, by norm_num, by push_cast; ring,
        by norm_num, by norm_num, by dsimp [m, pJ], trivial⟩
    have hvs : ∀ x ∈ vs, ∀ Z, Btot ≤ Z → x.natAbs < 2 ^ Z := by
      intro x hx Z hZ
      simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hx
      have he1 : 3 * w * (pI - 1) ≤ 3 * w * pI := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have he2 : 3 * w * (pJ - 1) ≤ 3 * w * pJ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hcost_def : cost = tot + 1 := rfl
      have hval' : ∀ y : ℕ, y ≤ top + 3 * w * pI + 3 * w * pJ + pI + pJ + cost + 3 * w →
          ((y : ℕ) : ℤ).natAbs < 2 ^ Z := fun y hy => hval y hy Z hZ
      dsimp only [m, n, tot] at hx hcost_def
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
      · exact hval' _ (by omega)
    have hchain := pt_chain muxChain vs E30 hch hvs hb0
    have hhgetJ := pt_hget (L := E29) (.var 28) (by simp [E29, E28, E25, env25, env20, muxArgs, Atom.WS])
      (x := (pJ : ℤ))
      (fun mm hm => by
        have hc' := hm.2.2 lJ (by rw [W5au.pows_length]; omega)
        rw [W5au.pows_getD lJ lJ le_rfl] at hc'
        simpa [E29, E28, E25, env25, env20, muxArgs, Atom.ev, pJ] using hc')
      (fun mm hm => by
        have h1 := hm.2.1; rw [W5au.pows_length] at h1
        simp only [E29, E28, E25, env25, env20, muxArgs, Atom.ev, List.append_assoc,
          List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
          Int.toNat_natCast]; omega)
      hchain
    exact pt_bind (L := E28) .add (.var 27) (.var 15)
      (by simp [E28, E25, env25, env20, muxArgs, Atom.WS])
      (by simp [E28, E25, env25, env20, muxArgs, Atom.WS])
      (x := ((aPJ + lJ : ℕ) : ℤ))
      (by simp [E28, E25, env25, env20, muxArgs, Atom.ev, Op.app, lJ]) hhgetJ
      (fun Z mm _ _ hM hm _ => by
        have h1 := hm.2.1; rw [W5au.pows_length] at h1
        have h2 := hM.2.2.2; simp only [Int.natAbs_natCast]; omega)
  have hmJ := pt_mat (L := E25) hQ2 hpowJ hstep3
  rw [hlen25] at hmJ
  refine pt_mono hmJ (by rw [W5au.pows_length]) ?_
  have hlm : argsLmax [.var 15] = 0 := by decide
  rw [hlm]; exact max_le (max_le hSzJ (by omega)) le_rfl

set_option maxHeartbeats 800000 in
theorem muxPre1_pt {body : LProg} {Wb Btot : ℕ} {outV : List ℤ}
    (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ) (aO : ℕ)
    (hSzI : I.length + 2 ≤ Btot) (hSzJ : J.length + 2 ≤ Btot)
    (hval : ∀ x : ℕ, x ≤ top + 3 * (K₁ + K₂) * 2 ^ I.length + 3 * (K₁ + K₂) * 2 ^ J.length +
        2 ^ I.length + 2 ^ J.length + RecordTerminalBatch.cost a Q B + 3 * (K₁ + K₂) →
      ∀ Z, Btot ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hbody : ∀ aPI aPJ : ℕ,
      PT body (env42 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI aPJ)
        (fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
          HeapAt mm aO (encL (RecordTerminalPayload.out a Q B)))
        outV Wb Btot) :
    PT (matP 20 (shiftP (powP.call 1 20 [.var 13]) 20 1) (
        .bind .add (.var 22) (.var 13) (
        .hget (.var 23) (
        matP 25 (shiftP (powP.call 1 25 [.var 15]) 25 1) (
        .bind .add (.var 27) (.var 15) (
        .hget (.var 28) (
        bindsP muxChain body)))))))
      (env20 a d Q B K₁ K₂ b z o top f g aI aJ I J aO)
      (fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
        HeapAt mm aO (encL (RecordTerminalPayload.out a Q B)))
      outV
      ((1 + (2 + (2 + (I.length + 1) * (5 + 6)))) + 7 * (I.length + 1) +
       (1 + (2 + ((1 + (2 + (2 + (J.length + 1) * (5 + 6)))) + 7 * (J.length + 1) +
         (1 + (2 + (12 + Wb))) + 10))) + 10)
      Btot := by
  set lI := I.length
  set lJ := J.length
  set pI : ℕ := 2 ^ lI
  set E20 := env20 a d Q B K₁ K₂ b z o top f g aI aJ I J aO
  have hlen20 : E20.length = 20 := rfl
  set Q1 : Mem → Prop := fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
    HeapAt mm aO (encL (RecordTerminalPayload.out a Q B))
  have hQ1 : HMono Q1 := hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _))
  have hpowI := pt_callP (L := E20) (Q := Q1) (powP_pt lI) [.var 13] rfl
    (by simp [E20, env20, muxArgs, Atom.WS])
    (by simp [E20, env20, muxArgs, argVals, Atom.ev, lI]) (fun _ _ => trivial)
  rw [hlen20] at hpowI
  have hstep2 : ∀ aPI : ℕ,
      PT (.bind .add (.var 22) (.var 13) (.hget (.var 23) (
          matP 25 (shiftP (powP.call 1 25 [.var 15]) 25 1) (
          .bind .add (.var 27) (.var 15) (.hget (.var 28) (
          bindsP muxChain body))))))
        (E20 ++ [((W5au.pows lI).length : ℤ), ((aPI + (W5au.pows lI).length : ℕ) : ℤ), (aPI : ℤ)])
        (fun mm => Q1 mm ∧ HeapAt mm aPI (W5au.pows lI))
        outV
        (1 + (2 + ((1 + (2 + (2 + (lJ + 1) * (5 + 6)))) + 7 * (lJ + 1) +
          (1 + (2 + (12 + Wb))) + 10))) Btot := fun aPI => by
    set E23 := E20 ++ [((W5au.pows lI).length : ℤ), ((aPI + (W5au.pows lI).length : ℕ) : ℤ), (aPI : ℤ)]
    set E24 := E23 ++ [((aPI + lI : ℕ) : ℤ)]
    have henv25 : E24 ++ [(pI : ℤ)] = env25 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI := by
      simp only [env25, E24, E23, E20, W5au.pows_length, pI, lI, List.append_assoc, List.cons_append, List.nil_append]
    have hpre2 : PT (matP 25 (shiftP (powP.call 1 25 [.var 15]) 25 1)
        (.bind .add (.var 27) (.var 15) (.hget (.var 28) (bindsP muxChain body))))
        (E24 ++ [(pI : ℤ)]) (fun mm => Q1 mm ∧ HeapAt mm aPI (W5au.pows lI)) outV
        ((1 + (2 + (2 + (lJ + 1) * (5 + 6)))) + 7 * (lJ + 1) +
          (1 + (2 + (12 + Wb))) + 10) Btot := by
      rw [henv25]
      exact pt_weak (muxPre2_pt a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI hSzJ hval (hbody aPI))
        (fun mm hm => hm.1)
    have hhgetI := pt_hget (L := E24) (.var 23) (by simp [E24, E23, E20, env20, muxArgs, Atom.WS])
      (x := (pI : ℤ))
      (fun mm hm => by
        have hc' := hm.2.2 lI (by rw [W5au.pows_length]; omega)
        rw [W5au.pows_getD lI lI le_rfl] at hc'
        simpa [E24, E23, E20, env20, muxArgs, Atom.ev, pI] using hc')
      (fun mm hm => by
        have h1 := hm.2.1; rw [W5au.pows_length] at h1
        simp only [E24, E23, E20, env20, muxArgs, Atom.ev, List.append_assoc, List.cons_append,
          List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]; omega)
      hpre2
    exact pt_bind (L := E23) .add (.var 22) (.var 13)
      (by simp [E23, E20, env20, muxArgs, Atom.WS]) (by simp [E23, E20, env20, muxArgs, Atom.WS])
      (x := ((aPI + lI : ℕ) : ℤ)) (by simp [E23, E20, env20, muxArgs, Atom.ev, Op.app, lI]) hhgetI
      (fun Z mm _ _ hM hm _ => by
        have h1 := hm.2.1; rw [W5au.pows_length] at h1
        have h2 := hM.2.2.2; simp only [Int.natAbs_natCast]; omega)
  have hmI := pt_mat (L := E20) hQ1 hpowI hstep2
  rw [hlen20] at hmI
  refine pt_mono hmI (by rw [W5au.pows_length]) ?_
  have hlm : argsLmax [.var 13] = 0 := by decide
  rw [hlm]; exact max_le (max_le hSzI (by omega)) le_rfl

set_option maxHeartbeats 800000 in
theorem muxPre_pt {TPC TPO body : LProg} {cPC cPO Wb Btot : ℕ} {outV : List ℤ}
    (hPC : ∀ a Q B : ℕ, IsTwin TPC 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
      (fun _ _ => encGtL (RecordTerminalPayload.code a Q B))
      (fun _ => cPC * (a + 1) ^ 2) (fun _ => (Q + B + a + 2).size + cPC))
    (hPO : ∀ a Q B : ℕ, IsTwin TPO 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
      (fun _ _ => encL (RecordTerminalPayload.out a Q B))
      (fun _ => cPO * (a + 1) ^ 3) (fun _ => (Q + B + a + 2).size + cPO))
    (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ)
    (hB_PC : (Q + B + a + 2).size + cPC ≤ Btot)
    (hB_PO : (Q + B + a + 2).size + cPO ≤ Btot)
    (hSzI : I.length + 2 ≤ Btot) (hSzJ : J.length + 2 ≤ Btot)
    (hval : ∀ x : ℕ, x ≤ top + 3 * (K₁ + K₂) * 2 ^ I.length + 3 * (K₁ + K₂) * 2 ^ J.length +
        2 ^ I.length + 2 ^ J.length + RecordTerminalBatch.cost a Q B + 3 * (K₁ + K₂) →
      ∀ Z, Btot ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hbody : ∀ aO aPI aPJ : ℕ,
      PT body (env42 a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI aPJ)
        (fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J) ∧
          HeapAt mm aO (encL (RecordTerminalPayload.out a Q B)))
        outV Wb Btot) :
    PT (.count (TPC.call 3 17 [.var 0, .var 2, .var 3]) (
        matP 17 (shiftP (TPO.call 3 17 [.var 0, .var 2, .var 3]) 17 1) (
        matP 20 (shiftP (powP.call 1 20 [.var 13]) 20 1) (
        .bind .add (.var 22) (.var 13) (
        .hget (.var 23) (
        matP 25 (shiftP (powP.call 1 25 [.var 15]) 25 1) (
        .bind .add (.var 27) (.var 15) (
        .hget (.var 28) (
        bindsP muxChain body)))))))))
      (muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length)
      (fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J))
      outV
      (4 + cPC * (a + 1) ^ 2 +
       (cPO * (a + 1) ^ 3 + 7 * RecordTerminalPayload.width a +
        ((1 + (2 + (2 + (I.length + 1) * (5 + 6)))) + 7 * (I.length + 1) +
         (1 + (2 + ((1 + (2 + (2 + (J.length + 1) * (5 + 6)))) + 7 * (J.length + 1) +
           (1 + (2 + (12 + Wb))) + 10))) + 10) + 10))
      Btot := by
  set Wp := RecordTerminalPayload.width a
  set Lcode := (RecordTerminalPayload.code a Q B).length
  set L0 := muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length
  set Q0 : Mem → Prop := fun mm => HeapAt mm aI (encL I) ∧ HeapAt mm aJ (encL J)
  have hQ0 : HMono Q0 := hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)
  have hLcode_enc : (encGtL (RecordTerminalPayload.code a Q B)).length = 3 * Lcode := encGtL_len' _
  have hPOlen : (encL (RecordTerminalPayload.out a Q B)).length = Wp := by simp [encL, payOut_length, Wp]
  set E17 := L0 ++ [((encGtL (RecordTerminalPayload.code a Q B)).length : ℤ)]
  have hlen17 : E17.length = 17 := rfl
  have hcallPO := pt_call (L := E17) (Q := Q0) (hPO a Q B) [.var 0, .var 2, .var 3] rfl
    (by simp [E17, L0, muxArgs, Atom.WS])
    (fun _ _ => by simp [E17, L0, muxArgs, argVals, Atom.ev]) (fun _ _ => rfl)
  rw [hlen17] at hcallPO
  have hstep1 : ∀ aO : ℕ,
      PT (matP 20 (shiftP (powP.call 1 20 [.var 13]) 20 1) (
          .bind .add (.var 22) (.var 13) (.hget (.var 23) (
          matP 25 (shiftP (powP.call 1 25 [.var 15]) 25 1) (
          .bind .add (.var 27) (.var 15) (.hget (.var 28) (
          bindsP muxChain body)))))))
        (E17 ++ [((encL (RecordTerminalPayload.out a Q B)).length : ℤ),
          ((aO + (encL (RecordTerminalPayload.out a Q B)).length : ℕ) : ℤ), (aO : ℤ)])
        (fun mm => Q0 mm ∧ HeapAt mm aO (encL (RecordTerminalPayload.out a Q B)))
        outV
        ((1 + (2 + (2 + (I.length + 1) * (5 + 6)))) + 7 * (I.length + 1) +
         (1 + (2 + ((1 + (2 + (2 + (J.length + 1) * (5 + 6)))) + 7 * (J.length + 1) +
           (1 + (2 + (12 + Wb))) + 10))) + 10) Btot := fun aO => by
    have henv20 : E17 ++ [((encL (RecordTerminalPayload.out a Q B)).length : ℤ),
        ((aO + (encL (RecordTerminalPayload.out a Q B)).length : ℕ) : ℤ), (aO : ℤ)] =
        env20 a d Q B K₁ K₂ b z o top f g aI aJ I J aO := by
      simp only [env20, E17, L0, hLcode_enc, hPOlen, Wp, Lcode, List.append_assoc, List.cons_append, List.nil_append]
    rw [henv20]
    exact pt_weak (muxPre1_pt a d Q B K₁ K₂ b z o top f g aI aJ I J aO hSzI hSzJ hval (hbody aO))
      (fun mm hm => ⟨hm.1.1, hm.1.2, hm.2⟩)
  have hmO := pt_mat (L := E17) hQ0 hcallPO hstep1
  rw [hlen17] at hmO
  have hmO' : PT (matP 17 (shiftP (TPO.call 3 17 [.var 0, .var 2, .var 3]) 17 1) (
      matP 20 (shiftP (powP.call 1 20 [.var 13]) 20 1) (
      .bind .add (.var 22) (.var 13) (.hget (.var 23) (
      matP 25 (shiftP (powP.call 1 25 [.var 15]) 25 1) (
      .bind .add (.var 27) (.var 15) (.hget (.var 28) (
      bindsP muxChain body)))))))) E17 Q0 outV
      (cPO * (a + 1) ^ 3 + 7 * Wp +
       ((1 + (2 + (2 + (I.length + 1) * (5 + 6)))) + 7 * (I.length + 1) +
        (1 + (2 + ((1 + (2 + (2 + (J.length + 1) * (5 + 6)))) + 7 * (J.length + 1) +
          (1 + (2 + (12 + Wb))) + 10))) + 10) + 10) Btot := by
    refine pt_mono hmO (by rw [hPOlen]) ?_
    have hlm : argsLmax [.var 0, .var 2, .var 3] = 0 := by decide
    rw [hlm]; exact max_le (max_le hB_PO (by omega)) le_rfl
  have hcallPC : IsTwin (TPC.call 3 17 [.var 0, .var 2, .var 3]) (L0.length + 1)
      (fun ys mm => (∃ t : ℤ, ys = L0 ++ [t]) ∧ Q0 mm)
      (fun _ _ => encGtL (RecordTerminalPayload.code a Q B))
      (fun _ => cPC * (a + 1) ^ 2) (fun _ => Btot) := by
    have hc := TW5.call (k := 17) (hPC a Q B) [.var 0, .var 2, .var 3] rfl (by simp [Atom.WS])
      (fun ys mm => (∃ t : ℤ, ys = L0 ++ [t]) ∧ Q0 mm)
      (fun ys mm _ ⟨⟨t, ht⟩, _⟩ => by subst ht; simp [L0, muxArgs, argVals, Atom.ev])
    refine TW5.weaken hc (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => ?_)
    have hlm : argsLmax [.var 0, .var 2, .var 3] = 0 := by decide
    rw [hlm]; exact max_le hB_PC (by omega)
  exact pt_mono (pt_count (L := L0) hQ0 hcallPC hmO') le_rfl (max_le le_rfl le_rfl)

set_option maxHeartbeats 1200000 in
theorem mux_twin_of (hPC : RowPayCode) (hPO : RowPayOut) :
    ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ),
    K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 16 (fun xs m => xs = muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ∧
        HeapAt m aI (encL I) ∧ HeapAt m aJ (encL J))
      (fun _ _ => encGtL (muxC a d Q B K₁ K₂ b z o top f g I J).code)
      (fun _ => muxWork a d K₁ K₂ I.length J.length c j)
      (fun _ => (top + b + Q + B + muxWork a d K₁ K₂ I.length J.length c j).size + c) := by
  obtain ⟨TPC, cPC, hPC⟩ := hPC
  obtain ⟨TPO, cPO, hPO⟩ := hPO
  obtain ⟨TTab, CTab, hTab⟩ := GateTwin.table_twin
  obtain ⟨TSel, CSel, hSel⟩ := GateTwin.select_twin
  obtain ⟨TAff, CAff, hAff⟩ := GateTwin.affine_twin
  set c := 3 * cPC + cPO + 2 * CTab + CSel + 2 * CAff + 20000
  refine ⟨muxP TPC TPO TTab TSel TAff, c, 3, fun a d Q B K₁ K₂ b z o top f g aI aJ I J hK => ?_⟩
  set lI := I.length
  set lJ := J.length
  set w := K₁ + K₂
  set pI := 2 ^ lI
  set pJ := 2 ^ lJ
  set Wp := RecordTerminalPayload.width a
  set Lcode := (RecordTerminalPayload.code a Q B).length
  set tot := 3 * Wp + Lcode
  set cost := RecordTerminalBatch.cost a Q B
  set D := d + pI + pJ + 1
  set S := a + K₁ + K₂ + lI + lJ + 1
  set Wtot := muxWork a d K₁ K₂ lI lJ c 3
  set Btot := (top + b + Q + B + Wtot).size + c
  have hWdef : Wtot = c * (D * S ^ 3) := by
    change c * D * S ^ 3 = c * (D * S ^ 3); ring
  have hpI1 : 1 ≤ pI := Nat.one_le_two_pow
  have hpJ1 : 1 ≤ pJ := Nat.one_le_two_pow
  have hS1 : 1 ≤ S := by omega
  have hD3 : 3 ≤ D := by omega
  have hD1 : 1 ≤ D := by omega
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have hDS : D * S ≤ D * S ^ 3 := Nat.mul_le_mul_left D (le_trans hS2 hS3)
  have hDS2 : D * S ^ 2 ≤ D * S ^ 3 := Nat.mul_le_mul_left D hS3
  have h1DS3 : 1 ≤ D * S ^ 3 := le_trans (Nat.mul_pos hD1 hS1) hDS
  have hS_DS3 : S ≤ D * S ^ 3 := le_trans (Nat.le_mul_of_pos_left S hD1) hDS
  have hD_DS3 : D ≤ D * S ^ 3 := le_trans (Nat.le_mul_of_pos_right D hS1) hDS
  have haS2 : (a + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have haS3 : (a + 1) ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hLcode3 : 3 * Lcode ≤ cPC * (a + 1) ^ 2 := by
    have := outLen' (hPC a Q B) (m := ⟨[], []⟩) rfl rfl
    rwa [encGtL_len'] at this
  have hWp : Wp ≤ 1004 * (a + 1) := by dsimp [Wp, RecordTerminalPayload.width]; omega
  have hcost_def : cost = tot + 1 := rfl
  have hcost_le : cost ≤ (cPC + 3013) * (a + 1) ^ 2 := by
    have ha1 : a + 1 ≤ (a + 1) ^ 2 := by nlinarith
    have h1 : 1 ≤ (a + 1) ^ 2 := by nlinarith
    have h3W : 3 * Wp ≤ 3012 * (a + 1) ^ 2 := by nlinarith
    have hLc : Lcode ≤ cPC * (a + 1) ^ 2 := by omega
    have e : (cPC + 3013) * (a + 1) ^ 2 = cPC * (a + 1) ^ 2 + 3012 * (a + 1) ^ 2 + (a + 1) ^ 2 := by ring
    omega
  have hCap : top + b + Q + B + d * cost + tot + cost + 3 * w * (pI + pJ + 3) + pI + pJ + lI + lJ + 2 * d + 10 ≤
      top + b + Q + B + Wtot := by
    have h1 : d * cost + tot + cost ≤ 2 * ((d + 1) * cost) := by
      have : (d + 1) * cost = d * cost + cost := by ring
      omega
    have h2 : (d + 1) * cost ≤ (cPC + 3013) * (D * S ^ 3) := by
      have h2a := Nat.mul_le_mul (show d + 1 ≤ D by omega) (le_trans hcost_le (Nat.mul_le_mul_left _ haS2))
      have h2b : D * ((cPC + 3013) * S ^ 2) = (cPC + 3013) * (D * S ^ 2) := by ring
      exact le_trans (by linarith) (Nat.mul_le_mul_left (cPC + 3013) hDS2)
    have h3 : 3 * w * (pI + pJ + 3) ≤ 9 * (D * S ^ 3) := by
      have h3a := Nat.mul_le_mul (show w ≤ S by omega) (show pI + pJ + 3 ≤ 3 * D by omega)
      have h3b : S * (3 * D) = 3 * (D * S) := by ring
      nlinarith
    have h4 : pI + pJ + lI + lJ + 2 * d + 10 ≤ 14 * (D * S ^ 3) := by
      have : pI + pJ + 2 * d ≤ 2 * D := by omega
      have : lI + lJ ≤ S := by omega
      omega
    have h5 : (2 * (cPC + 3013) + 23) * (D * S ^ 3) ≤ Wtot := by
      rw [hWdef]; exact Nat.mul_le_mul_right _ (by omega)
    have e : (2 * (cPC + 3013) + 23) * (D * S ^ 3) =
        2 * ((cPC + 3013) * (D * S ^ 3)) + 9 * (D * S ^ 3) + 14 * (D * S ^ 3) := by ring
    omega
  have hSz : ∀ x c' : ℕ, x ≤ top + b + Q + B + d * cost + tot + cost + 3 * w * (pI + pJ + 3) +
        pI + pJ + lI + lJ + 2 * d + 10 →
      c' ≤ c → x.size + c' ≤ Btot := fun x c' hx hc' => by
    have := Nat.size_le_size (le_trans hx hCap)
    omega
  have hSzI : lI + 2 ≤ Btot := by
    have h1 := Nat.size_le_size (le_trans (show pI ≤ top + b + Q + B + d * cost + tot + cost +
      3 * w * (pI + pJ + 3) + pI + pJ + lI + lJ + 2 * d + 10 by omega) hCap)
    rw [size_two_pow] at h1; omega
  have hSzJ : lJ + 2 ≤ Btot := by
    have h1 := Nat.size_le_size (le_trans (show pJ ≤ top + b + Q + B + d * cost + tot + cost +
      3 * w * (pI + pJ + 3) + pI + pJ + lI + lJ + 2 * d + 10 by omega) hCap)
    rw [size_two_pow] at h1; omega
  have h3w_eq : 3 * w * pI + 3 * w * pJ + 3 * w * 3 = 3 * w * (pI + pJ + 3) := by ring
  have he1 : 3 * w * (pI - 1) ≤ 3 * w * pI := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have he2 : 3 * w * (pJ - 1) ≤ 3 * w * pJ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hQBa : Q + B + a + 2 ≤ top + b + Q + B + Wtot := by
    have : a + 2 ≤ 2 * S := by omega
    have : 2 * S ≤ Wtot := by rw [hWdef]; exact le_trans (Nat.mul_le_mul_left 2 hS_DS3) (Nat.mul_le_mul_right _ (by omega))
    omega
  have hpre := muxPre_pt hPC hPO a d Q B K₁ K₂ b z o top f g aI aJ I J
    (by have := Nat.size_le_size hQBa; omega)
    (by have := Nat.size_le_size hQBa; omega)
    hSzI hSzJ
    (fun x hx Z hZ => natAbs_lt_of_size (le_trans (by
      have h1 : 3 * (K₁ + K₂) * 2 ^ I.length = 3 * w * pI := rfl
      have h2 : 3 * (K₁ + K₂) * 2 ^ J.length = 3 * w * pJ := rfl
      have h3 : 2 ^ I.length = pI := rfl
      have h4 : 2 ^ J.length = pJ := rfl
      have h5 : 3 * (K₁ + K₂) = 3 * w := rfl
      omega) hCap) (by omega))
    (fun aO aPI aPJ => muxBody_pt hTab hSel hAff a d Q B K₁ K₂ b z o top f g aI aJ I J aO aPI aPJ Btot hK
      (by omega)
      (hSz _ 2 (by change b + d * cost + tot + 2 * d + 1 ≤ _; omega) (by omega))
      (hSz _ (CAff + 2) (by change top + 3 * w * pI + 2 ≤ _; omega) (by omega))
      (hSz _ (CAff + 2) (by change top + 3 * w * (pI - 1) + 3 * w * pJ + 2 ≤ _; omega) (by omega))
      (hSz _ CTab (by change top + 3 * w * pI + pI + lI ≤ _; omega) (by omega))
      (hSz _ CTab (by change top + 3 * w * (pI - 1) + 3 * w * pJ + pJ + lJ ≤ _; omega) (by omega))
      (hSz _ CSel (by change top + 3 * w * (pI - 1) + 3 * w * (pJ - 1) + 3 * w * 2 ≤ _; omega) (by omega)))
  refine of_pt hpre ?_ ?_ le_rfl
  · rw [(muxC_parts a d Q B K₁ K₂ b z o top f g I J hK).1, encGtL_append, encGtL_append]
  · rw [hWdef]
    have h1 : cPC * (a + 1) ^ 2 ≤ cPC * (D * S ^ 3) :=
      Nat.mul_le_mul_left cPC (le_trans (le_trans haS2 hS3) (Nat.le_mul_of_pos_left _ hD1))
    have h2 : cPO * (a + 1) ^ 3 ≤ cPO * (D * S ^ 3) :=
      Nat.mul_le_mul_left cPO (le_trans haS3 (Nat.le_mul_of_pos_left _ hD1))
    have h3 : CTab * pI * (lI + w + 1) ≤ CTab * (D * S ^ 3) := by
      have h3a := Nat.mul_le_mul (show pI ≤ D by omega) (show lI + w + 1 ≤ S ^ 3 from le_trans (by omega) (le_trans hS2 hS3))
      calc CTab * pI * (lI + w + 1) = CTab * (pI * (lI + w + 1)) := by ring
        _ ≤ CTab * (D * S ^ 3) := Nat.mul_le_mul_left CTab h3a
    have h4 : CTab * pJ * (lJ + w + 1) ≤ CTab * (D * S ^ 3) := by
      have h4a := Nat.mul_le_mul (show pJ ≤ D by omega) (show lJ + w + 1 ≤ S ^ 3 from le_trans (by omega) (le_trans hS2 hS3))
      calc CTab * pJ * (lJ + w + 1) = CTab * (pJ * (lJ + w + 1)) := by ring
        _ ≤ CTab * (D * S ^ 3) := Nat.mul_le_mul_left CTab h4a
    have h5 : CSel * (2 * (w + 1) + w + 1) ≤ CSel * (D * S ^ 3) := by
      have h5a : 2 * (w + 1) + w + 1 ≤ D * S := by
        calc 2 * (w + 1) + w + 1 = 3 * (w + 1) := by ring
          _ ≤ D * S := Nat.mul_le_mul hD3 (by omega)
      exact Nat.mul_le_mul_left CSel (le_trans h5a hDS)
    have h6 : CAff * (w + 1) ≤ CAff * (D * S ^ 3) :=
      Nat.mul_le_mul_left CAff (le_trans (show w + 1 ≤ S by omega) hS_DS3)
    have h7 : pI * (18 + 13 * K₁ + 10 * K₂) + 7 * (pI * w) ≤ 30 * (D * S ^ 3) := by
      have h7a := Nat.mul_le_mul (show pI ≤ D by omega) (show 18 + 13 * K₁ + 10 * K₂ + 7 * w ≤ 30 * S by omega)
      have h7b : pI * (18 + 13 * K₁ + 10 * K₂) + 7 * (pI * w) = pI * (18 + 13 * K₁ + 10 * K₂ + 7 * w) := by ring
      have h7c : D * (30 * S) = 30 * (D * S) := by ring
      nlinarith
    have h8 : pJ * (18 + 13 * K₁ + 10 * K₂) + 7 * (pJ * w) ≤ 30 * (D * S ^ 3) := by
      have h8a := Nat.mul_le_mul (show pJ ≤ D by omega) (show 18 + 13 * K₁ + 10 * K₂ + 7 * w ≤ 30 * S by omega)
      have h8b : pJ * (18 + 13 * K₁ + 10 * K₂) + 7 * (pJ * w) = pJ * (18 + 13 * K₁ + 10 * K₂ + 7 * w) := by ring
      have h8c : D * (30 * S) = 30 * (D * S) := by ring
      nlinarith
    have h9 : 7 * Wp + 18 * (lI + 1) + 18 * (lJ + 1) + 40 * w + 200 ≤ 10000 * (D * S ^ 3) := by
      have : Wp ≤ 1004 * S := by omega
      omega
    have hsplit : c * (D * S ^ 3) = 3 * (cPC * (D * S ^ 3)) + cPO * (D * S ^ 3) +
        2 * (CTab * (D * S ^ 3)) + CSel * (D * S ^ 3) + 2 * (CAff * (D * S ^ 3)) + 20000 * (D * S ^ 3) := by
      change (3 * cPC + cPO + 2 * CTab + CSel + 2 * CAff + 20000) * (D * S ^ 3) = _; ring
    dsimp only [lI, lJ, w, pI, pJ, Wp] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
    omega

end W5bt

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
