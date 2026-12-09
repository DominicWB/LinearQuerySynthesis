import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopB3

set_option autoImplicit false

/-! Supporting definitions and lemmas (`S_floorsG_twin`, `S_phaseG_twin`, `S_massF_twin`, `S_phaseAp_twin`, `S_F_length`, `S_Ap_length`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5auCheck

open IBC IBC.LP SLC TwinRC HornerTwin RecordColumn RecordColumn.Arrays ColumnWords

/--  The interface statement `floorsG_twin`. -/
def S_floorsG_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encGtL G.floorsG)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/-- Interface specification `S_phaseG_twin` (proved by `phaseG_twin_of`). -/
def S_phaseG_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encGtL G.phaseG)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/--  The interface statement `massF_twin`. -/
def S_massF_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encF G)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/-- Interface specification `S_phaseAp_twin` (proved by `phaseAp_twin_of`). -/
def S_phaseAp_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encA G)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/--  The interface statement `F_length`. -/
def S_F_length : Prop :=
  ∀ {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) {t : ℕ} (_ht : t ≤ G.D), (G.F t).length = G.w'

/--  The interface statement `Ap_length`. -/
def S_Ap_length : Prop :=
  ∀ {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (t : ℕ), (G.Ap t).length = Wp G.w G.prec G.bB

/--  The interface statement `size_twin`. -/
def S_size_twin : Prop :=
  ∃ (T : LProg) (c : ℕ), ∀ (x m : ℕ), x < 2 ^ m →
    IsTwin T 2 (fun xs _ => xs = [(x : ℤ), (m : ℤ)]) (fun _ _ => [(x.size : ℤ)])
      (fun _ => c * (m + 1)) (fun _ => c)

/--  The interface statement `resize_twin`. -/
def S_resize_twin : Prop :=
  ∃ (T : LProg) (c : ℕ), ∀ (ws : List ℕ) (V a : ℕ),
    IsTwin T 3 (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => c * (V + 1)) (fun _ => c)

/-- Interface specification `S_c1_twin` (proved by `c1_twin_of`). -/
def S_c1_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encGtL G.c₁.code)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/-- Interface specification `S_c1out_twin` (proved by `c1out_twin_of`). -/
def S_c1out_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encL G.c₁.out)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/-- Interface specification `S_c2_twin` (proved by `c2_twin_of`). -/
def S_c2_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encGtL G.c₂.code)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/-- Interface specification `S_c2out_twin` (proved by `c2out_twin_of`). -/
def S_c2out_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encL G.c₂.out)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/--  The interface statement `conn_twin`. -/
def S_conn_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ), K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA ∧
        HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => encGtL (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).code)
      (fun _ => connWork d a K₁ K₂ c j) (fun _ => (base + Q + B + connWork d a K₁ K₂ c j).size + c)

/--  The interface statement `connOut_twin`. -/
def S_connOut_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ), K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA ∧
        HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => encL (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).out)
      (fun _ => connWork d a K₁ K₂ c j) (fun _ => (base + Q + B + connWork d a K₁ K₂ c j).size + c)

/-- **`check_c1_twin`**: proves `S_c1_twin` from the nine explicit component hypotheses `S_*` (`c1_twin_of`). -/
theorem check_c1_twin (h_floorsG_twin : S_floorsG_twin) (h_phaseG_twin : S_phaseG_twin) (h_massF_twin : S_massF_twin) (h_phaseAp_twin : S_phaseAp_twin) (h_F_length : S_F_length) (h_Ap_length : S_Ap_length) (h_size_twin : S_size_twin) (h_resize_twin : S_resize_twin)
    (h_conn_twin : S_conn_twin) : S_c1_twin :=
  W5au.c1_twin_of h_floorsG_twin h_phaseG_twin h_massF_twin h_phaseAp_twin h_F_length h_Ap_length h_size_twin h_resize_twin h_conn_twin

/-- **`check_c1out_twin`**: proves `S_c1out_twin` from the nine explicit component hypotheses `S_*` (`c1out_twin_of`). -/
theorem check_c1out_twin (h_floorsG_twin : S_floorsG_twin) (h_phaseG_twin : S_phaseG_twin) (h_massF_twin : S_massF_twin) (h_phaseAp_twin : S_phaseAp_twin) (h_F_length : S_F_length) (h_Ap_length : S_Ap_length) (h_size_twin : S_size_twin) (h_resize_twin : S_resize_twin)
    (h_connOut_twin : S_connOut_twin) : S_c1out_twin :=
  W5au.c1out_twin_of h_floorsG_twin h_phaseG_twin h_massF_twin h_phaseAp_twin h_F_length h_Ap_length h_size_twin h_resize_twin h_connOut_twin

/-- **`check_c2_twin`**: proves `S_c2_twin` from the nine explicit component hypotheses `S_*` (`c2_twin_of`). -/
theorem check_c2_twin (h_floorsG_twin : S_floorsG_twin) (h_phaseG_twin : S_phaseG_twin) (h_massF_twin : S_massF_twin) (h_phaseAp_twin : S_phaseAp_twin) (h_F_length : S_F_length) (h_Ap_length : S_Ap_length) (h_size_twin : S_size_twin) (h_resize_twin : S_resize_twin)
    (h_conn_twin : S_conn_twin) : S_c2_twin :=
  W5au.c2_twin_of h_floorsG_twin h_phaseG_twin h_massF_twin h_phaseAp_twin h_F_length h_Ap_length h_size_twin h_resize_twin h_conn_twin

/-- **`check_c2out_twin`**: proves `S_c2out_twin` from the ten explicit component hypotheses `S_*` (`c2out_twin_of`). -/
theorem check_c2out_twin (h_floorsG_twin : S_floorsG_twin) (h_phaseG_twin : S_phaseG_twin) (h_massF_twin : S_massF_twin) (h_phaseAp_twin : S_phaseAp_twin) (h_F_length : S_F_length) (h_Ap_length : S_Ap_length) (h_size_twin : S_size_twin) (h_resize_twin : S_resize_twin)
    (h_conn_twin : S_conn_twin) (h_connOut_twin : S_connOut_twin) : S_c2out_twin :=
  W5au.c2out_twin_of h_floorsG_twin h_phaseG_twin h_massF_twin h_phaseAp_twin h_F_length h_Ap_length h_size_twin h_resize_twin h_conn_twin h_connOut_twin

end W5auCheck

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

