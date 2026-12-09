import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1LeafLib

set_option autoImplicit false

/-!
# B1d: `encEs_twin` — encoding of `RecordColumnPrefix.es (degree L k) (dim L k) Q b`
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput W5at

namespace B1d

theorem degree_eq (L k j : ℕ) (hj : j < RecordColumnMass.dim L k) :
    RecordColumnMass.degree L k j = j / k := by
  unfold RecordColumnMass.degree
  rw [dite_eq_left hj]
  simp [RecordColumnMass.atLabel, Enum.equiv, finProdFinEquiv]
  rfl

theorem encLE_prefix0 (α : ℕ → ℕ) (D : ℕ) :
    TwinLX.encLE (.e (RecordColumnPrefix.prefixE α D 0)) = [1, 0, 0, 0, 6, -1, 0, 0] := rfl

theorem encLE_prefixS (α : ℕ → ℕ) (D j : ℕ) :
    TwinLX.encLE (.e (RecordColumnPrefix.prefixE α D (j + 1))) =
      [1, (α j : ℤ), 0, 0,
       4, ((2 * j : ℕ) : ℤ), ((2 * j : ℕ) : ℤ), 0,
       4, ((2 * j + 1 : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ), 0,
       2, -2, -1, 0,
       4, -4, -1, 0,
       2, ((2 * D + j : ℕ) : ℤ), -1, 0,
       6, -1, 0, 0] := by
  simp [RecordColumnPrefix.prefixE, RecordColumnPrefix.add, RecordColumnFloor.sq,
    TwinLX.encLE, TwinLX.encWE, TwinLX.opd, WExp.size]

theorem encLE_floor (D Q b j : ℕ) :
    TwinLX.encLE (.e (RecordColumnPrefix.floorE D Q b j)) =
      [1, (Q : ℤ), 0, 0,
       4, -1, ((2 * D + j : ℕ) : ℤ), 0,
       5, -1, ((2 * b + 2 : ℕ) : ℤ), 0,
       6, -1, 0, 0] := by
  simp [RecordColumnPrefix.floorE, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, WExp.size]

theorem encEs_eq (L k Q b : ℕ) :
    TwinLX.encLEs ((RecordColumnPrefix.es (RecordColumnMass.degree L k)
        (RecordColumnMass.dim L k) Q b).map Refined.LX.LE.e) =
      [1, 0, 0, 0, 6, -1, 0, 0] ++
      ((List.range (RecordColumnMass.dim L k)).flatMap fun j =>
        [1, ((j / k : ℕ) : ℤ), 0, 0,
         4, ((2 * j : ℕ) : ℤ), ((2 * j : ℕ) : ℤ), 0,
         4, ((2 * j + 1 : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ), 0,
         2, -2, -1, 0,
         4, -4, -1, 0,
         2, ((2 * RecordColumnMass.dim L k + j : ℕ) : ℤ), -1, 0,
         6, -1, 0, 0]) ++
      ((List.range (RecordColumnMass.dim L k + 1)).flatMap fun j =>
        [1, (Q : ℤ), 0, 0,
         4, -1, ((2 * RecordColumnMass.dim L k + j : ℕ) : ℤ), 0,
         5, -1, ((2 * b + 2 : ℕ) : ℤ), 0,
         6, -1, 0, 0]) := by
  set D := RecordColumnMass.dim L k
  unfold RecordColumnPrefix.es
  rw [encLEs_ofFn]
  have hsplit : List.range (2 * (D + 1)) = (0 :: (List.range D).map (· + 1)) ++ (List.range (D + 1)).map (D + 1 + ·) := by
    rw [show 2 * (D + 1) = (D + 1) + (D + 1) by omega, List.range_add]
    congr 1
    rw [List.range_succ_eq_map]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_map, List.flatMap_map]
  have hpart0 : (if _ : 0 < 2 * (D + 1) then
      TwinLX.encLE (.e (RecordColumnPrefix.shape (RecordColumnMass.degree L k) D Q b 0)) else []) =
      [1, 0, 0, 0, 6, -1, 0, 0] := by
    rw [dite_eq_left (by omega)]
    rfl
  rw [hpart0]
  congr 1
  · congr 1
    refine List.flatMap_congr fun j hj => ?_
    have hjD : j < D := List.mem_range.1 hj
    simp only [dite_eq_left (show j + 1 < 2 * (D + 1) by omega),
      RecordColumnPrefix.shape, ite_eq_left (show j + 1 ≤ D by omega), encLE_prefixS,
      degree_eq L k j hjD]
  · refine List.flatMap_congr fun j hj => ?_
    have hjD : j < D + 1 := List.mem_range.1 hj
    simp only [dite_eq_left (show D + 1 + j < 2 * (D + 1) by omega),
      RecordColumnPrefix.shape, ite_eq_right (show ¬ D + 1 + j ≤ D by omega),
      Nat.add_sub_cancel_left, encLE_floor]

/-- Prefix: `0=L, 1=k, 2=Q, 3=b` → `4=L+1, 5=D, 6=2D, 7=D+1, 8=2b, 9=2b+2`. -/
def esSS1 : List Stp :=
  [.bd .add (.var 0) (.lit 1), .bd .mul (.var 4) (.var 1), .bd .mul (.lit 2) (.var 5),
   .bd .add (.var 5) (.lit 1), .bd .mul (.lit 2) (.var 3), .bd .add (.var 8) (.lit 2)]

/-- Prefix loop body (counter `10=j`): `11=j/k, 12=2j, 13=2j+1, 14=2D+j`. -/
def esSS2 : List Stp :=
  [.bd .div (.var 10) (.var 1), .bd .mul (.lit 2) (.var 10),
   .bd .add (.var 12) (.lit 1), .bd .add (.var 6) (.var 10)]

/-- Floor loop body (counter `10=j`): `11=2D+j`. -/
def esSS3 : List Stp :=
  [.bd .add (.var 6) (.var 10)]

def esOut0 : List Atom := [.lit 1, .lit 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

def esOut1 : List Atom :=
  [.lit 1, .var 11, .lit 0, .lit 0,
   .lit 4, .var 12, .var 12, .lit 0,
   .lit 4, .var 13, .var 13, .lit 0,
   .lit 2, .lit (-2), .lit (-1), .lit 0,
   .lit 4, .lit (-4), .lit (-1), .lit 0,
   .lit 2, .var 14, .lit (-1), .lit 0,
   .lit 6, .lit (-1), .lit 0, .lit 0]

def esOut2 : List Atom :=
  [.lit 1, .var 2, .lit 0, .lit 0,
   .lit 4, .lit (-1), .var 11, .lit 0,
   .lit 5, .lit (-1), .var 9, .lit 0,
   .lit 6, .lit (-1), .lit 0, .lit 0]

def esBody1 : LProg := chain esSS2 (outsP esOut1)
def esBody2 : LProg := chain esSS3 (outsP esOut2)

def encEsP : LProg :=
  chain esSS1 (.seq (outsP esOut0) (.seq (.loop (.var 5) esBody1) (.loop (.var 7) esBody2)))

theorem esBody1_ws : esBody1.WS 11 :=
  chain_ws 11 esSS2 _ (by simp [esSS2, cWS, Stp.WS, Atom.WS]) (by simp [esSS2, esOut1, outsP, LProg.WS, Atom.WS])

theorem esBody2_ws : esBody2.WS 11 :=
  chain_ws 11 esSS3 _ (by simp [esSS3, cWS, Stp.WS, Atom.WS]) (by simp [esSS3, esOut2, outsP, LProg.WS, Atom.WS])

theorem encEs_PT (L k Q b : ℕ) :
    PT encEsP 4 [(L : ℤ), (k : ℤ), (Q : ℤ), (b : ℤ)] (fun _ => True)
      (TwinLX.encLEs ((RecordColumnPrefix.es (RecordColumnMass.degree L k)
        (RecordColumnMass.dim L k) Q b).map Refined.LX.LE.e))
      (6 + (16 + ((2 + RecordColumnMass.dim L k * (60 + 2)) + (2 + (RecordColumnMass.dim L k + 1) * (33 + 2)))))
      (((L + 1) * (k + 1) + Q + b).size + 20) := by
  set D := RecordColumnMass.dim L k with hD
  set M := (L + 1) * (k + 1) + Q + b with hM
  set BF := M.size + 20 with hBF
  have hDM : D ≤ M := by
    rw [hD, hM, RecordColumnMass.dim]
    nlinarith
  have hfit : ∀ (v Z : ℕ), v ≤ 4 * M + 8 → BF ≤ Z → ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro v Z hv hZ
    have hpow : 4 * M + 8 < 2 ^ (M.size + 4) := by
      have hm : M < 2 ^ M.size := Nat.lt_size_self M
      have h16 : 2 ^ (M.size + 4) = 2 ^ M.size * 16 := by rw [pow_add]; norm_num
      omega
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt hv (lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hBF20 : 20 ≤ BF := by omega
  set X10 : List ℤ := [(L : ℤ), (k : ℤ), (Q : ℤ), (b : ℤ),
    ((L + 1 : ℕ) : ℤ), (D : ℤ), ((2 * D : ℕ) : ℤ), ((D + 1 : ℕ) : ℤ),
    ((2 * b : ℕ) : ℤ), ((2 * b + 2 : ℕ) : ℤ)] with hX10
  have h0 : PT (outsP esOut0) 10 X10 (fun _ => True) [1, 0, 0, 0, 6, -1, 0, 0] (2 * 8) BF :=
    PT.outs esOut0 (by simp [esOut0, Atom.WS]) BF (by simp [esOut0, Atom.lmax]; omega) _
      (by simp [esOut0, Atom.ev])
  have h1 : PT (.loop (.var 5) esBody1) 10 X10 (fun _ => True)
      ((List.range D).flatMap fun j =>
        [1, ((j / k : ℕ) : ℤ), 0, 0,
         4, ((2 * j : ℕ) : ℤ), ((2 * j : ℕ) : ℤ), 0,
         4, ((2 * j + 1 : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ), 0,
         2, -2, -1, 0,
         4, -4, -1, 0,
         2, ((2 * D + j : ℕ) : ℤ), -1, 0,
         6, -1, 0, 0])
      (2 + D * (60 + 2)) BF := by
    refine PT.loop hmp_true D (.var 5) (by simp [Atom.WS]) rfl (by simp [hX10]) (by simp [hX10, Atom.ev])
      esBody1_ws _ 60 BF fun j hj => ?_
    have hout : PT (outsP esOut1) (11 + esSS2.length)
        (X10 ++ [(j : ℤ)] ++ [((j / k : ℕ) : ℤ), ((2 * j : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ), ((2 * D + j : ℕ) : ℤ)])
        (fun _ => True)
        [1, ((j / k : ℕ) : ℤ), 0, 0,
         4, ((2 * j : ℕ) : ℤ), ((2 * j : ℕ) : ℤ), 0,
         4, ((2 * j + 1 : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ), 0,
         2, -2, -1, 0,
         4, -4, -1, 0,
         2, ((2 * D + j : ℕ) : ℤ), -1, 0,
         6, -1, 0, 0] (2 * 28) BF :=
      PT.outs esOut1 (by simp [esOut1, esSS2, Atom.WS]) BF (by simp [esOut1, Atom.lmax]; omega) _
        (by simp only [esOut1, Atom.ev, hX10, List.map_cons, List.map_nil,
          List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append])
    refine (PT.chain hout (by simp [esSS2, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, esSS2, Stp.cost]) le_rfl
    · simp [cEnv, esSS2, Stp.val, Atom.ev, Op.app, hX10]
    · refine cOK_of_env esSS2 _ (by simp [esSS2]) ?_
      have he : cEnv m esSS2 (X10 ++ [(j : ℤ)]) =
          X10 ++ [(j : ℤ)] ++ [((j / k : ℕ) : ℤ), ((2 * j : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ), ((2 * D + j : ℕ) : ℤ)] := by
        simp [cEnv, esSS2, Stp.val, Atom.ev, Op.app, hX10]
      rw [he, List.drop_left]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hfit _ Z (le_trans (Nat.div_le_self j k) (by omega)) hZ
      · exact hfit _ Z (by omega) hZ
      · exact hfit _ Z (by omega) hZ
      · exact hfit _ Z (by omega) hZ
  have h2 : PT (.loop (.var 7) esBody2) 10 X10 (fun _ => True)
      ((List.range (D + 1)).flatMap fun j =>
        [1, (Q : ℤ), 0, 0,
         4, -1, ((2 * D + j : ℕ) : ℤ), 0,
         5, -1, ((2 * b + 2 : ℕ) : ℤ), 0,
         6, -1, 0, 0])
      (2 + (D + 1) * (33 + 2)) BF := by
    refine PT.loop hmp_true (D + 1) (.var 7) (by simp [Atom.WS]) rfl (by simp [hX10]) (by simp [hX10, Atom.ev])
      esBody2_ws _ 33 BF fun j hj => ?_
    have hout : PT (outsP esOut2) (11 + esSS3.length)
        (X10 ++ [(j : ℤ)] ++ [((2 * D + j : ℕ) : ℤ)]) (fun _ => True)
        [1, (Q : ℤ), 0, 0,
         4, -1, ((2 * D + j : ℕ) : ℤ), 0,
         5, -1, ((2 * b + 2 : ℕ) : ℤ), 0,
         6, -1, 0, 0] (2 * 16) BF :=
      PT.outs esOut2 (by simp [esOut2, esSS3, Atom.WS]) BF (by simp [esOut2, Atom.lmax]; omega) _
        (by simp only [esOut2, Atom.ev, hX10, List.map_cons, List.map_nil,
          List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append])
    refine (PT.chain hout (by simp [esSS3, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, esSS3, Stp.cost]) le_rfl
    · simp [cEnv, esSS3, Stp.val, Atom.ev, Op.app, hX10]
    · refine cOK_of_env esSS3 _ (by simp [esSS3]) ?_
      have he : cEnv m esSS3 (X10 ++ [(j : ℤ)]) = X10 ++ [(j : ℤ)] ++ [((2 * D + j : ℕ) : ℤ)] := by
        simp [cEnv, esSS3, Stp.val, Atom.ev, Op.app, hX10]
      rw [he, List.drop_left]
      intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx]; exact hfit _ Z (by omega) hZ
  have hseq := PT.seq hmp_true h0 (PT.seq hmp_true h1 h2)
  rw [max_self, max_self] at hseq
  refine (PT.chain hseq (by simp [esSS1, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
    (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) ?_ (by simp [cCost, esSS1, Stp.cost]) le_rfl
  · simp [cEnv, esSS1, Stp.val, Atom.ev, Op.app, hX10, hD, RecordColumnMass.dim]
  · refine cOK_of_env esSS1 _ (by simp [esSS1]) ?_
    have he : cEnv m esSS1 [(L : ℤ), (k : ℤ), (Q : ℤ), (b : ℤ)] = X10 := by
      simp [cEnv, esSS1, Stp.val, Atom.ev, Op.app, hX10, hD, RecordColumnMass.dim]
    rw [he]
    have hd : X10.drop 4 = [((L + 1 : ℕ) : ℤ), (D : ℤ), ((2 * D : ℕ) : ℤ), ((D + 1 : ℕ) : ℤ),
        ((2 * b : ℕ) : ℤ), ((2 * b + 2 : ℕ) : ℤ)] := rfl
    rw [show ([(L : ℤ), (k : ℤ), (Q : ℤ), (b : ℤ)] : List ℤ).length = 4 from rfl, hd]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfit _ Z (by rw [hM]; nlinarith) hZ
    · exact hfit _ Z (by omega) hZ
    · exact hfit _ Z (by omega) hZ
    · exact hfit _ Z (by omega) hZ
    · exact hfit _ Z (by omega) hZ
    · exact hfit _ Z (by omega) hZ
  · rw [encEs_eq, List.append_assoc]

end B1d

/--
**The prefix-floor program** `RecordColumnPrefix.es (degree L k) (dim L k) Q b`, encoded for the
word compiler.
-/
theorem encEs_twin : ∃ (T : LProg) (c : ℕ), ∀ (L k Q b : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(L : ℤ), (k : ℤ), (Q : ℤ), (b : ℤ)])
      (fun _ _ => TwinLX.encLEs ((RecordColumnPrefix.es (RecordColumnMass.degree L k)
        (RecordColumnMass.dim L k) Q b).map Refined.LX.LE.e))
      (fun _ => c * (L + 1) * (k + 1))
      (fun _ => ((L + 1) * (k + 1) + Q + b).size + c) := by
  refine ⟨B1d.encEsP, 200, fun L k Q b => ?_⟩
  refine TW5.weaken (B1d.encEs_PT L k Q b) (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
  · have hD : RecordColumnMass.dim L k ≤ (L + 1) * (k + 1) := by
      unfold RecordColumnMass.dim; nlinarith
    have h1 : 1 ≤ (L + 1) * (k + 1) := by nlinarith
    have e : 200 * (L + 1) * (k + 1) = 200 * ((L + 1) * (k + 1)) := by ring
    rw [e]
    omega
  · omega

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
