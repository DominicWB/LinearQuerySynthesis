import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PPorts

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen
/-! ## The output tail (level 92) -/

/-- Reading a guarded cell of a heap-held `ℕ` list via an index equality. -/
theorem hget_cell_at {m : Mem} {a j k : ℕ} {l : List ℕ} (h : HeapAt m a (encL l))
    (hj : j < l.length) (hk : k = a + j) :
    k < m.heap.length ∧ m.heap.getD k 0 = ((l.getD j 0 : ℕ) : ℤ) := by
  rw [hk]
  exact heap_cell h hj

/-- Output the three wires. -/
def wiresP : LProg := outsP [.var 88, .var 87, .var 74]

/-- Output `encL H.winner` via `winner_loop`. -/
def winP : LProg :=
  .loop (.var 25)
    (.bind .add (.lit 1) (.var 92)
    (.bind .lt (.var 93) (.var 65)
    (.ite (.var 94)
      (.bind .add (.var 67) (.var 93) (.hget (.var 95) (outsP [.var 96])))
      (outsP []))))

/-- Output `encL [0, 1]`. -/
def fcConstP : LProg := outsP [.lit 0, .lit 1]

/-- Output `encL ((List.range H.W).map (fun j => H.tagW.getD j 0))`. -/
def fcTagP : LProg :=
  .loop (.var 4) (.bind .add (.lit 2) (.var 92) (outsP [.var 93]))

/-- Output `encL ((List.range H.W).map (fun j => H.refs.getD j 0))` (length-guarded). -/
def fcRegP : LProg :=
  .loop (.var 4)
    (.bind .lt (.var 92) (.var 89)
    (.ite (.var 93)
      (.bind .add (.var 91) (.var 92) (.hget (.var 94) (outsP [.var 95])))
      (outsP [.lit 0])))

/-- Output `encL (fcVals (dim H.C i) (exponent C₀ n p i) (bw H) H.flag)`. -/
def fcValsP : LProg :=
  .bind .add (.var 7) (.lit 4)
  (.loop (.var 78)
    (.bind .mul (.var 93) (.var 76)
    (.bind .add (.var 75) (.var 94)
    (.loop (.var 92)
      (.bind .lt (.var 96) (.var 76)
      (.ite (.var 97)
        (.bind .add (.var 95) (.var 96) (outsP [.var 98]))
        (outsP [.lit 0])))))))

def fcP : LProg := .seq fcConstP (.seq fcTagP (.seq fcRegP fcValsP))

def outP : LProg := .seq wiresP (.seq winP fcP)

noncomputable def winCell {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (r : ℕ) : List ℤ :=
  if 1 + r < (H.F.layout.mux (nxt H) H.ds).pins.length
  then [(((H.F.layout.mux (nxt H) H.ds).pins.getD (1 + r) 0 : ℕ) : ℤ)] else []

theorem win_cells {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    (List.range (H.C.K₁ + H.C.K₂)).flatMap (winCell H) = encL H.winner := by
  rw [winner_eq, ← winner_loop, encL, List.map_flatMap]
  refine List.flatMap_congr (fun r _ => ?_)
  unfold winCell
  split_ifs <;> rfl

theorem tag_cells {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    (List.range H.W).flatMap (fun j => [((2 + j : ℕ) : ℤ)]) =
      encL ((List.range H.W).map (fun j => H.tagW.getD j 0)) := by
  rw [flatMap_single, encL, List.map_map]
  refine List.map_congr_left (fun j hj => ?_)
  simp only [Function.comp_apply]
  rw [tagW_eq, getD_map_range _ _ _ (List.mem_range.mp hj)]

theorem reg_cells {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    (List.range H.W).flatMap (fun j => [((H.refs.getD j 0 : ℕ) : ℤ)]) =
      encL ((List.range H.W).map (fun j => H.refs.getD j 0)) := by
  rw [flatMap_single, encL, List.map_map]
  rfl

noncomputable def fcCell {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (q l : ℕ) : ℤ :=
  (((if l < bw H + 4 then H.flag + 1 + q * (bw H + 4) + l else 0 : ℕ) : ℤ))

theorem fcVals_cells {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    (List.range (dim H.C i * dim H.C i * 2)).flatMap
      (fun q => (List.range (exponent C₀ n p i + 4)).flatMap fun l => [fcCell H q l]) =
      encL (fcVals (dim H.C i) (exponent C₀ n p i) (bw H) H.flag) := by
  rw [fcVals, encL, List.map_flatMap,
    show dim H.C i * (dim H.C i * 2) = dim H.C i * dim H.C i * 2 by ring]
  refine List.flatMap_congr (fun q _ => ?_)
  rw [flatMap_single, List.map_map]
  rfl

theorem fc_out_eq {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    encL [0, 1] ++ (encL ((List.range H.W).map (fun j => H.tagW.getD j 0)) ++
      (encL ((List.range H.W).map (fun j => H.refs.getD j 0)) ++
        encL (fcVals (dim H.C i) (exponent C₀ n p i) (bw H) H.flag))) =
      encL H.fullChild := by
  rw [fullChild_eq, fcList]
  change encL [0, 1] ++ _ =
    encL ([0, 1] ++ _ ++ _ ++ fcVals (dim H.C i) (exponent C₀ n p i) (bw H) H.flag)
  simp only [encL, List.map_append, List.append_assoc]


end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
