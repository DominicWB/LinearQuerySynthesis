import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.Lib
set_option autoImplicit false

/-!
`p2_pt`: at the arguments `In2.L2` (the configuration numbers computed by phase 1), `p2` copies the
state array (`matT`), the tag word and the register word to the heap, counts the gates of the guard
and of the three field reads (`base₁ … base₆`), then writes the flag, `q₁ q₂ base₆ |jP| |tP| |nP|`, the
three pin lists and the six gate lists (`In2.out2`). The sub-twins enter through their interface statements (`CGSpec`, `CFSpec`, `FGSpec`, `FPSpec`; the tag twin `tag_pt`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin TermTwin.FR TwinRC

/-- The tag word wires `2, …, W + 1`. -/
def tagL (W : ℕ) : List ℕ := (List.range W).map fun t => 2 + t

/-- The register word wires `W + 2, …, 2W + 1`. -/
def regL (W : ℕ) : List ℕ := (List.range W).map fun t => W + 2 + t

/-- The numbers phase 2 starts from. -/
structure In2 where
  d : ℕ
  Q : ℕ
  e : ℕ
  W : ℕ
  b0 : ℕ
  p1 : ℕ
  colD : ℕ
  dL : ℕ
  labD : ℕ
  cb : ℕ
  iw : ℕ

namespace In2

variable (I : In2)

def bJ : ℕ := FieldRead.bits I.W I.colD I.dL
def bT : ℕ := FieldRead.bits I.W 1 I.Q
def bN : ℕ := FieldRead.bits I.W I.labD I.p1
def P : ComplexFeedbackInput.ArrayPins I.d := RecordRoot.matrix I.d I.W I.e
def g0 : List SLC.Gt := WiredArrayCap.gates I.b0 (I.e + 4) I.e I.P
def b1 : ℕ := I.b0 + I.g0.length
def b2 : ℕ := I.b1 + (I.W + I.W) + 1
def b3 : ℕ := I.b2 + (I.W + I.W) + 1
def gJ : List SLC.Gt := FieldRead.gates I.b3 I.W I.colD I.dL (regL I.W)
def b4 : ℕ := I.b3 + I.gJ.length
def gT : List SLC.Gt := FieldRead.gates I.b4 I.W 1 I.Q (regL I.W)
def b5 : ℕ := I.b4 + I.gT.length
def gN : List SLC.Gt := FieldRead.gates I.b5 I.W I.labD I.p1 (regL I.W)
def b6 : ℕ := I.b5 + I.gN.length
def pJ : List ℕ := FieldRead.pins I.b3 I.W I.colD I.dL I.cb (regL I.W)
def pT : List ℕ := FieldRead.pins I.b4 I.W 1 I.Q I.iw (regL I.W)
def pN : List ℕ := FieldRead.pins I.b5 I.W I.labD I.p1 I.iw (regL I.W)
def t1 : List SLC.Gt := RecordDispatchTags.test I.b1 (tagL I.W) 0
def t2 : List SLC.Gt := RecordDispatchTags.test I.b2 (tagL I.W) 1

/-- The arguments of phase 2. -/
def L2 : List ℤ :=
  [(I.d : ℤ), (I.Q : ℤ), (I.e : ℤ), (I.W : ℤ), ((I.e + 4 : ℕ) : ℤ), ((I.W + I.W : ℕ) : ℤ), (I.b0 : ℤ),
    (I.p1 : ℤ), (I.colD : ℤ), (I.dL : ℤ), (I.labD : ℤ), (I.bJ : ℤ), (I.bT : ℤ), (I.bN : ℤ), (I.cb : ℤ),
    (I.iw : ℤ)]

/-- The output of phase 2. -/
def out2 : List ℤ :=
  [(WiredArrayCap.flag I.b0 I.d (I.e + 4) I.e : ℤ)] ++
    ([((I.b1 + (I.W + I.W) : ℕ) : ℤ), ((I.b2 + (I.W + I.W) : ℕ) : ℤ), (I.b6 : ℤ), (I.cb : ℤ), (I.iw : ℤ),
      (I.iw : ℤ)] ++
    (encL I.pJ ++ (encL I.pT ++ (encL I.pN ++ (encGtL I.g0 ++ (encGtL I.t1 ++ (encGtL I.t2 ++
      (encGtL I.gJ ++ (encGtL I.gT ++ encGtL I.gN)))))))))

/-- The work budget of phase 2. -/
def W2 (Ccg Ccf Cfg Cfp : ℕ) : ℕ :=
  500 + 10 * (I.d * I.d * (I.e + 4) + 1) + 7 * ((I.d * I.d * I.e + I.d * I.d * 4) * 2) + 24 * I.W +
    2 * (Ccg * (I.d * I.d + 1) * (I.e + 4 + I.e + (I.e + 4) + 6) ^ 3) +
    Ccf * (I.d * I.d + 1) * (I.e + 4 + I.e + 6) ^ 3 + 2 * (17 + 40 * I.W) +
    2 * (Cfg * (I.bJ + I.W + 1) ^ 3 + Cfg * (I.bT + I.W + 1) ^ 3 + Cfg * (I.bN + I.W + 1) ^ 3) +
    Cfp * (I.bJ + I.W + I.cb + 1) ^ 3 + Cfp * (I.bT + I.W + I.iw + 1) ^ 3 + Cfp * (I.bN + I.W + I.iw + 1) ^ 3

end In2

macro "avT2" : tactic => `(tactic| (simp only [argVals, List.map_cons, List.map_nil, Atom.ev,
  List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, In2.L2, regL, tagL,
  List.length_map, List.length_range, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, In2.bJ, In2.bT,
  In2.bN] <;> rfl))

macro "lenT2" : tactic => `(tactic| simp only [In2.L2, List.length_append, List.length_cons,
  List.length_nil])

macro "ev2" : tactic => `(tactic| simp only [Atom.ev, List.cons_append, List.nil_append,
  List.getD_cons_succ, List.getD_cons_zero, Op.app, In2.L2])

theorem p2_pt (TCG TCF TFG TFP : LProg) (Ccg Ccf Cfg Cfp : ℕ) (hCG : CGSpec TCG Ccg)
    (hCF : CFSpec TCF Ccf) (hFG : FGSpec TFG Cfg) (hFP : FPSpec TFP Cfp) (I : In2) (BF : ℕ)
    (hB3 : 3 ≤ BF) (hBm : (RecordRoot.cap I.d I.W I.e).size + 3 ≤ BF) (hBl : (I.W + 2 + I.W).size ≤ BF)
    (hBcg : (I.b0 + Ccg * (I.d * I.d + 1) * (I.e + 4 + I.e + 6) ^ 3).size + Ccg * (I.e + 2) ≤ BF)
    (hBcf : (I.b0 + Ccf * (I.d * I.d + 1) * (I.e + 4 + I.e + 6) ^ 3).size + Ccf * (I.e + 2) ≤ BF)
    (hBt1 : (I.b1 + 2 * I.W + 1).size + 2 ≤ BF) (hBt2 : (I.b2 + 2 * I.W + 1).size + 2 ≤ BF)
    (hBgJ : (I.b3 + Cfg * (I.bJ + I.W + 1) ^ 3).size + Cfg * (I.bJ + 1) ≤ BF)
    (hBgT : (I.b4 + Cfg * (I.bT + I.W + 1) ^ 3).size + Cfg * (I.bT + 1) ≤ BF)
    (hBgN : (I.b5 + Cfg * (I.bN + I.W + 1) ^ 3).size + Cfg * (I.bN + 1) ≤ BF)
    (hBpJ : (I.b3 + Cfp * (I.bJ + I.W + 1) ^ 3).size + Cfp * (I.bJ + 1) ≤ BF)
    (hBpT : (I.b4 + Cfp * (I.bT + I.W + 1) ^ 3).size + Cfp * (I.bT + 1) ≤ BF)
    (hBpN : (I.b5 + Cfp * (I.bN + I.W + 1) ^ 3).size + Cfp * (I.bN + 1) ≤ BF)
    (hval : I.b6 + I.W + I.W + 3 < 2 ^ BF) :
    PT (p2 TermTwin.matT (Subs.uni TCG TCF TFG TFP tagP)) I.L2 (fun _ => True) I.out2
      (I.W2 Ccg Ccf Cfg Cfp) BF := by
  have hreg : (regL I.W).length = I.W := by simp [regL]
  have htag : (tagL I.W).length = I.W := by simp [tagL]
  have hmatL : ∀ i j k, (I.P i j k).length = I.e + 4 := fun i j k => TermTwin.matrix_length _ _ _ i j k
  have e1 : I.b1 = I.b0 + I.g0.length := rfl
  have e2 : I.b2 = I.b1 + (I.W + I.W) + 1 := rfl
  have e3 : I.b3 = I.b2 + (I.W + I.W) + 1 := rfl
  have e4 : I.b4 = I.b3 + I.gJ.length := rfl
  have e5 : I.b5 = I.b4 + I.gT.length := rfl
  have e6 : I.b6 = I.b5 + I.gN.length := rfl
  have hvB : ∀ x : ℕ, x ≤ I.b6 + I.W + I.W + 3 → ∀ Z, BF ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z :=
    fun x hx Z hZ => by
      simp only [Int.natAbs_natCast]
      exact lt_of_le_of_lt hx (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by norm_num) hZ))
  have hl0 : ∀ as : List Atom, argsLmax as ≤ 2 → argsLmax as ≤ BF := fun _ h => le_trans h (by omega)
  have hBl2 : (2 + I.W).size ≤ BF := le_trans (Nat.size_le_size (by omega)) hBl
  have hBt1' : (I.b1 + 2 * (tagL I.W).length + 1).size + 2 ≤ BF := by rw [htag]; exact hBt1
  have hBt2' : (I.b2 + 2 * (tagL I.W).length + 1).size + 2 ≤ BF := by rw [htag]; exact hBt2
  unfold p2 p2c emitP
  apply pt_of_ex
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · exact
    pt_matK 16 (by lenT2) (by hmono_tac) (pt_callK 16 (by lenT2)
      (pt_trueQ (TermTwin.matrix_twin_explicit I.d I.W I.e)) [.var 0, .var 3, .var 2] rfl
      (by simp [Atom.WS]) (by avT2) (fun _ _ => trivial) hBm (hl0 _ (by simp [argsLmax, Atom.lmax]))) (fun aM =>
    pt_matK 19 (by lenT2) (by hmono_tac) (pt_callK 19 (by lenT2) (listP_pt 2 I.W hmono_true)
      [.lit 2, .var 3] rfl (by simp [Atom.WS]) (by avT2) (fun _ _ => trivial) hBl2
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (fun aT =>
    pt_bindK 22 (by lenT2) .add (.var 3) (.lit 2) (by wsT) (by wsT) (x := ((I.W + 2 : ℕ) : ℤ))
      (by ev2; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_matK 23 (by lenT2) (by hmono_tac) (pt_callK 23 (by lenT2) (listP_pt (I.W + 2) I.W hmono_true)
      [.var 22, .var 3] rfl (by simp [Atom.WS]) (by avT2) (fun _ _ => trivial) hBl
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (fun aR =>
    pt_countK (by hmono_tac) (fun bl => pt_callK 27 (by lenT2)
      (hCG I.b0 I.d (I.e + 4) I.e (I.e + 4) I.P aM hmatL) [.var 6, .var 0, .var 4, .var 2, .var 4, .var 18]
      rfl (by simp [Atom.WS]) (by avT2) (fun m hm => hm.1.1.2) hBcg
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_bindK 27 (by lenT2) .div (.var 26) (.lit 3) (by wsT) (by wsT) (x := ((I.g0.length : ℕ) : ℤ))
      (by ev2; rw [encGtL_length]; push_cast; unfold In2.g0 In2.P; omega)
      (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 28 (by lenT2) .add (.var 6) (.var 27) (by wsT) (by wsT) (x := ((I.b1 : ℕ) : ℤ))
      (by ev2; rw [e1]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 29 (by lenT2) .add (.var 28) (.var 5) (by wsT) (by wsT)
      (x := ((I.b1 + (I.W + I.W) : ℕ) : ℤ))
      (by ev2; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 30 (by lenT2) .add (.var 29) (.lit 1) (by wsT) (by wsT) (x := ((I.b2 : ℕ) : ℤ))
      (by ev2; rw [e2]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 31 (by lenT2) .add (.var 30) (.var 5) (by wsT) (by wsT)
      (x := ((I.b2 + (I.W + I.W) : ℕ) : ℤ))
      (by ev2; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 32 (by lenT2) .add (.var 31) (.lit 1) (by wsT) (by wsT) (x := ((I.b3 : ℕ) : ℤ))
      (by ev2; rw [e3]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_countK (by hmono_tac) (fun bl => pt_callK 34 (by lenT2)
      (hFG I.b3 I.W I.colD I.dL (regL I.W) aR) [.var 32, .var 3, .var 8, .var 9, .var 25, .var 3, .var 11]
      rfl (by simp [Atom.WS]) (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBgJ)
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_bindK 34 (by lenT2) .div (.var 33) (.lit 3) (by wsT) (by wsT) (x := ((I.gJ.length : ℕ) : ℤ))
      (by ev2; rw [encGtL_length]; push_cast; unfold In2.gJ; omega)
      (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 35 (by lenT2) .add (.var 32) (.var 34) (by wsT) (by wsT) (x := ((I.b4 : ℕ) : ℤ))
      (by ev2; rw [e4]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_countK (by hmono_tac) (fun bl => pt_callK 37 (by lenT2)
      (hFG I.b4 I.W 1 I.Q (regL I.W) aR) [.var 35, .var 3, .lit 1, .var 1, .var 25, .var 3, .var 12]
      rfl (by simp [Atom.WS]) (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBgT)
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_bindK 37 (by lenT2) .div (.var 36) (.lit 3) (by wsT) (by wsT) (x := ((I.gT.length : ℕ) : ℤ))
      (by ev2; rw [encGtL_length]; push_cast; unfold In2.gT; omega)
      (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 38 (by lenT2) .add (.var 35) (.var 37) (by wsT) (by wsT) (x := ((I.b5 : ℕ) : ℤ))
      (by ev2; rw [e5]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_countK (by hmono_tac) (fun bl => pt_callK 40 (by lenT2)
      (hFG I.b5 I.W I.labD I.p1 (regL I.W) aR) [.var 38, .var 3, .var 10, .var 7, .var 25, .var 3, .var 13]
      rfl (by simp [Atom.WS]) (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBgN)
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_bindK 40 (by lenT2) .div (.var 39) (.lit 3) (by wsT) (by wsT) (x := ((I.gN.length : ℕ) : ℤ))
      (by ev2; rw [encGtL_length]; push_cast; unfold In2.gN; omega)
      (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 41 (by lenT2) .add (.var 38) (.var 40) (by wsT) (by wsT) (x := ((I.b6 : ℕ) : ℤ))
      (by ev2; rw [e6]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (pt_trueQ (hCF I.b0 I.d (I.e + 4) I.e)) [.var 6, .var 0, .var 4, .var 2] rfl (by simp [Atom.WS])
      (by avT2) (fun _ _ => trivial) hBcf (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_mono (pt_eq (pt_outs [.var 29, .var 31, .var 41, .var 14,
      .var 15, .var 15] (by simp [Atom.WS, In2.L2]))
      (o' := [((I.b1 + (I.W + I.W) : ℕ) : ℤ), ((I.b2 + (I.W + I.W) : ℕ) : ℤ), (I.b6 : ℤ), (I.cb : ℤ),
        (I.iw : ℤ), (I.iw : ℤ)]) (by simp only [List.map_cons, List.map_nil, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, In2.L2])) le_rfl
      (by simp [argsLmax, Atom.lmax])) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (hFP I.b3 I.W I.colD I.dL I.cb (regL I.W) aR)
      [.var 32, .var 3, .var 8, .var 9, .var 14, .var 25, .var 3, .var 11] rfl (by simp [Atom.WS])
      (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBpJ) (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (hFP I.b4 I.W 1 I.Q I.iw (regL I.W) aR)
      [.var 35, .var 3, .lit 1, .var 1, .var 15, .var 25, .var 3, .var 12] rfl (by simp [Atom.WS])
      (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBpT) (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (hFP I.b5 I.W I.labD I.p1 I.iw (regL I.W) aR)
      [.var 38, .var 3, .var 10, .var 7, .var 15, .var 25, .var 3, .var 13] rfl (by simp [Atom.WS])
      (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBpN) (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (hCG I.b0 I.d (I.e + 4) I.e (I.e + 4) I.P aM hmatL) [.var 6, .var 0, .var 4, .var 2, .var 4, .var 18]
      rfl (by simp [Atom.WS]) (by avT2) (fun m hm => hm.1.1.2) hBcg
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (tag_pt I.b1 0 aT (tagL I.W)) [.var 28, .lit 0, .var 21, .var 3] rfl (by simp [Atom.WS])
      (by avT2) (fun m hm => hm.1.2) hBt1' (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (tag_pt I.b2 1 aT (tagL I.W)) [.var 30, .lit 1, .var 21, .var 3] rfl (by simp [Atom.WS])
      (by avT2) (fun m hm => hm.1.2) hBt2' (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (hFG I.b3 I.W I.colD I.dL (regL I.W) aR) [.var 32, .var 3, .var 8, .var 9, .var 25, .var 3, .var 11]
      rfl (by simp [Atom.WS]) (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBgJ)
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 42 (by lenT2)
      (hFG I.b4 I.W 1 I.Q (regL I.W) aR) [.var 35, .var 3, .lit 1, .var 1, .var 25, .var 3, .var 12]
      rfl (by simp [Atom.WS]) (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBgT)
      (hl0 _ (by simp [argsLmax, Atom.lmax]))) (
    pt_callK 42 (by lenT2)
      (hFG I.b5 I.W I.labD I.p1 (regL I.W) aR) [.var 38, .var 3, .var 10, .var 7, .var 25, .var 3, .var 13]
      rfl (by simp [Atom.WS]) (by avT2) (fun m hm => hm.2) (by rw [hreg]; exact hBgN)
      (hl0 _ (by simp [argsLmax, Atom.lmax]))))))))))))))))))))))))))))))))
  · simp only [TermTwin.encAP_matrix, encL, List.length_map, List.length_range, regL, tagL, In2.W2,
      In2.bJ, In2.bT, In2.bN, List.length_cons, List.length_nil]
    linarith

end PreTwin

end RandomSubcubic

end LinearQuerySynthesis
