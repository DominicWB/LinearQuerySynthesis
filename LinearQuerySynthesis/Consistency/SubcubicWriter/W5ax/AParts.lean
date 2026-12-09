import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FSegB

set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain
variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem matrix_mass_le : 2 * H.d * H.d * (H.e + 4) ≤ 20 * frontWork H := by
  have h := master H (d_dim H) (e_wid H)
  have h1 : H.e + 4 ≤ 4 * (H.e + 1) ^ 4 := by have := lin_le4 H.e; omega
  have h2 : H.d * H.d * (H.e + 4) ≤ (H.d * H.d + 1) * (4 * (H.e + 1) ^ 4) :=
    Nat.mul_le_mul (by omega) h1
  have h3 : (H.d * H.d + 1) * (4 * (H.e + 1) ^ 4) = 4 * ((H.d * H.d + 1) * (H.e + 1) ^ 4) := by ring
  have h4 : 2 * H.d * H.d * (H.e + 4) = 2 * (H.d * H.d * (H.e + 4)) := by ring
  omega

def A0P (Ta Tq Tr body : LProg) : LProg :=
    .bind .add (.var 4) (.lit 2)
    (mc 39 Ta 3 [.var 38, .lit 1, .var 4]
    (mc 42 Tq 5 [.var 8, .var 11, .var 10, .var 41, .var 39]
    (.bind .div (.var 42) (.lit 3)
    (.bind .add (.var 8) (.var 45)
    (.bind .add (.var 13) (.lit 1)
    (.bind .mul (.var 12) (.var 47)
    (mc 49 Tr 4 [.var 8, .var 11, .var 10, .var 48]
    body)))))))
def A1P (Tp body : LProg) : LProg :=
    mc 52 Tp 9 [.var 12, .var 13, .var 3, .var 14, .var 15, .var 46, .lit 0, .var 51, .var 49]
    (.bind .div (.var 52) (.lit 3)
    (.bind .add (.var 46) (.var 55)
    (.bind .mul (.var 4) (.lit 2)
    (.bind .add (.var 57) (.lit 2)
    (.bind .add (.var 6) (.lit 4)
    (.bind .mul (.var 1) (.var 1)
    (.bind .mul (.var 60) (.lit 2)
    (.bind .mul (.var 61) (.var 59)
    body))))))))
def A2P (Ta Ti body : LProg) : LProg :=
    mc 63 Ta 3 [.var 58, .lit 1, .var 62]
    (.bind .add (.var 19) (.lit 2)
    (mc 67 Ti 5 [.var 1, .var 59, .var 66, .lit 0, .var 65]
    body))

theorem phaseArgs_here (b aG : ℕ) (gs : List ℕ) : phArgs (WiredScreenNumber.Stage.template H.F.layout b) aG gs = [(H.C.K : ℤ),(H.C.L : ℤ),(H.C.drop (i+1) : ℤ),(H.C.prime : ℤ),((H.C.tolerance i+1 : ℕ) : ℤ),(b : ℤ),((0 : ℕ) : ℤ),(aG : ℤ),(gs.length : ℤ)] := rfl
noncomputable def E1 (aK aU aR aQ aG : ℕ) : List ℤ := frontArgs H aK aU ++ [((H.W + 2 : ℕ) : ℤ),
  ((encL H.regW).length : ℤ),
  ((aR + (encL H.regW).length : ℕ) : ℤ),
  (aR : ℤ),
  ((encGtL (qG H)).length : ℤ),
  ((aQ + (encGtL (qG H)).length : ℕ) : ℤ),
  (aQ : ℤ),
  ((qG H).length : ℤ),
  ((after H : ℕ) : ℤ),
  ((H.C.L + 1 : ℕ) : ℤ),
  ((H.C.K * (H.C.L + 1) : ℕ) : ℤ),
  ((encL (grid H)).length : ℤ),
  ((aG + (encL (grid H)).length : ℕ) : ℤ),
  (aG : ℤ)]
theorem E1_length (aK aU aR aQ aG : ℕ) : (E1 H aK aU aR aQ aG).length = 52 := by simp only [E1,List.length_append,List.length_cons,List.length_nil,frontArgs_length]
noncomputable def E2 (aK aU aR aQ aG aP : ℕ) : List ℤ := frontArgs H aK aU ++ [((H.W + 2 : ℕ) : ℤ),
  ((encL H.regW).length : ℤ),
  ((aR + (encL H.regW).length : ℕ) : ℤ),
  (aR : ℤ),
  ((encGtL (qG H)).length : ℤ),
  ((aQ + (encGtL (qG H)).length : ℕ) : ℤ),
  (aQ : ℤ),
  ((qG H).length : ℤ),
  ((after H : ℕ) : ℤ),
  ((H.C.L + 1 : ℕ) : ℤ),
  ((H.C.K * (H.C.L + 1) : ℕ) : ℤ),
  ((encL (grid H)).length : ℤ),
  ((aG + (encL (grid H)).length : ℕ) : ℤ),
  (aG : ℤ),
  ((encGtL (phG H)).length : ℤ),
  ((aP + (encGtL (phG H)).length : ℕ) : ℤ),
  (aP : ℤ),
  ((phG H).length : ℤ),
  ((nxt H : ℕ) : ℤ),
  ((H.W * 2 : ℕ) : ℤ),
  ((2 + 2 * H.W : ℕ) : ℤ),
  ((H.e + 4 : ℕ) : ℤ),
  ((H.d * H.d : ℕ) : ℤ),
  ((H.d * H.d * 2 : ℕ) : ℤ),
  ((2 * H.d * H.d * (H.e + 4) : ℕ) : ℤ)]
theorem E2_length (aK aU aR aQ aG aP : ℕ) : (E2 H aK aU aR aQ aG aP).length = 63 := by simp only [E2,List.length_append,List.length_cons,List.length_nil,frontArgs_length]
abbrev Q1 (aK aU aR aQ aG : ℕ) (m : Mem) := ((FrontHeap H aK aU m ∧ HeapAt m aR (encL H.regW)) ∧ HeapAt m aQ (encGtL (qG H))) ∧ HeapAt m aG (encL (grid H))
abbrev Q2 (aK aU aR aQ aG aP : ℕ) (m : Mem) := Q1 H aK aU aR aQ aG m ∧ HeapAt m aP (encGtL (phG H))
noncomputable def A0W := 30*(K.Ca*frontWork H)+30*(K.Cq*frontWork H)+30*(K.Cr*frontWork H)+100*frontWork H
noncomputable def A1W := 20*(K.Cp*frontWork H)+100*frontWork H
noncomputable def A2W := 30*(K.Ca*frontWork H)+100*(K.Ci*frontWork H)+200*frontWork H

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
