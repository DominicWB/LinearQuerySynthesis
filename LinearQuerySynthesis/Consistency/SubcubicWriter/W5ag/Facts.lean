import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.PayDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.Lib

set_option autoImplicit false

/-!
# Facts about the permutation part (record kinds 6, 7)

The values the twins write, in closed or table form:
* `regPins_eq`, `zeroPin_eq`: the live register word is the wires `W + 2, …, 2W + 1`, the zero pin
 is wire `0`;
* `divr_mul`: the public divisor times `dim (i+1) + L` is `card (i+1)` (so the twin computes it by
 one division of public numbers);
* `layout_d`: below the top level (`i + 1 ≤ J`) the working width of both reads is
 `max W K₁ + 1`;
* `layout_gates`, `layout_pins`: one read as the address quotient, then the linked front
 permutation circuit, and its pins as a relabelled output word;
* `encFP_eq`, `letsOK_expr`, `fp_reads`, `word_eq`, `srcTab_eq`: the inputs of the twins.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5ag

open SLC OracleRecords WiredProduct IBC IBC.LP

attribute [-instance] Refined.instEnumPiFin

/-! ## Register and zero pins -/

theorem regPins_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) :
    PermKinds.regPins C es i = (List.range (AssembledBit.W C)).map fun t => 2 + AssembledBit.W C + t := by
  unfold PermKinds.regPins RecordRoot.word WiredScreen.wordPins
  rw [List.range_eq_range']
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range'_1] at ht
  simp only [RecordRoot.idx, dite_eq_left (show t < AssembledBit.W C by omega), RecordRoot.num]
  have e : ((Enum.equiv (@RecordRoot.reg (dim C (i + 1)) (AssembledBit.W C) (es (i + 1)) ⟨t, by omega⟩)) : ℕ) =
      2 + (AssembledBit.W C + t) := rfl
  omega

theorem zeroPin_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) : PermKinds.zeroPin C es i = 0 := rfl

theorem regPins_length (C : Config) (es : ℕ → ℕ) (i : ℕ) :
    (PermKinds.regPins C es i).length = AssembledBit.W C := by
  rw [regPins_eq]; simp

/-! ## The public divisor -/

theorem card_succ (C : Config) (i : ℕ) :
    card C (i + 1) = Enum.card (EncReg (2 ^ C.K) C.L (C.drop (i + 1)) (Fin (dim C i))
      (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)) * card C i := rfl

theorem divr_mul (C : Config) (i : ℕ) :
    RecordWordPermAddress.divr C i * (dim C (i + 1) + C.L) = card C (i + 1) := by
  rw [card_succ]
  unfold RecordWordPermAddress.divr
  have e : Enum.card (EncReg (2 ^ C.K) C.L (C.drop (i + 1)) (Fin (dim C i))
      (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)) =
      (dim C i + C.drop (i + 1) + C.L) * Enum.card (RecordWordPermAddress.Rest C i) := rfl
  rw [e, show dim C (i + 1) = dim C i + C.drop (i + 1) from rfl]
  ring

theorem divr_eq (C : Config) (i : ℕ) :
    RecordWordPermAddress.divr C i = card C (i + 1) / (dim C (i + 1) + C.L) := by
  have hp : 0 < dim C (i + 1) + C.L := by
    have : 1 ≤ dim C (i + 1) := dimR_pos C.drop C.positive (i + 1)
    omega
  rw [← divr_mul C i, Nat.mul_div_cancel _ hp]

theorem divr_le (C : Config) (i : ℕ) : RecordWordPermAddress.divr C i ≤ card C (i + 1) := by
  rw [← divr_mul C i]
  have : 1 ≤ dim C (i + 1) := dimR_pos C.drop C.positive (i + 1)
  exact Nat.le_mul_of_pos_right _ (by omega)

/-! ## The working width below the top level -/

theorem dim_mono (C : Config) {i j : ℕ} (h : i ≤ j) : dim C i ≤ dim C j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- Below the top level the divisor and the dimension are at most `2^D`. -/
theorem caps_level (C : Config) [NeZero C.Q] {i : ℕ} (hi : i + 1 ≤ C.J) :
    RecordWordPermAddress.divr C i ≤ 2 ^ AssembledBit.D C ∧ dim C (i + 1) ≤ 2 ^ AssembledBit.D C := by
  obtain ⟨_, hr, hnr, hR, _⟩ := AssembledBit.caps C
  have h1 : card C (i + 1) ≤ AssembledBit.R C := RecordRoot.card_mono C hi
  have h2 : dim C (i + 1) ≤ AssembledBit.N C := dim_mono C hi
  refine ⟨(divr_le C i).trans (h1.trans hR), h2.trans ?_⟩
  exact (Nat.le_mul_of_pos_right _ hr).trans hnr

theorem size_le_of_le_pow {x D : ℕ} (h : x ≤ 2 ^ D) : x.size ≤ D + 1 :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))

/-- **The working width of both reads** below the top level. -/
theorem layout_d (C : Config) [NeZero C.Q] (es : ℕ → ℕ) {i : ℕ} (hi : i + 1 ≤ C.J) (base : ℕ)
    (inv : Bool) : (PermKinds.layout C es i base inv).d = max (AssembledBit.W C) C.K₁ + 1 := by
  obtain ⟨h1, h2⟩ := caps_level C hi
  have s1 := size_le_of_le_pow h1
  have s2 := size_le_of_le_pow h2
  have hW : AssembledBit.W C = 11 * AssembledBit.D C + 1 := rfl
  have e : dim C i + C.drop (i + 1) = dim C (i + 1) := rfl
  show max (max (AssembledBit.W C) (RecordWordPermAddress.divr C i).size)
      (max C.K₁ (dim C i + C.drop (i + 1)).size) + 1 = _
  rw [e]
  omega

/-! ## One read: gates and pins -/

/-- The quotient's low digits of one read. -/
def qiL (base d m : ℕ) (reg : List ℕ) : List ℕ := WiredPhaseQuot.refs base d m (d + 2) reg

/-- **The gates of one read** at `base`: the address quotient, then the front permutation circuit
linked to the resized quotient digits. -/
def layG (base d m : ℕ) (reg : List ℕ) (k s : ℕ) : List Gt :=
  WiredPhaseQuot.gates base d m reg ++
    link (base + (WiredPhaseQuot.gates base d m reg).length)
      (WiredScreen.resize (qiL base d m reg) (FrontPermutation.width d)) (FrontPermutation.gates d k s)

/-- **The pins of one read** at `base`. -/
def layPins (base d m : ℕ) (reg : List ℕ) (k s K₁ K₂ : ℕ) : List ℕ :=
  ((FrontPermutation.word d k s).map (port (base + (WiredPhaseQuot.gates base d m reg).length)
      (FrontPermutation.width d + (FrontPermutation.gates d k s).length))).take K₁ ++ List.replicate K₂ 0

theorem layout_gates (C : Config) (es : ℕ → ℕ) (i base : ℕ) (inv : Bool) :
    (PermKinds.layout C es i base inv).gates =
      layG base (PermKinds.layout C es i base inv).d (RecordWordPermAddress.divr C i)
        (PermKinds.regPins C es i) (RecordWordPerm.k' inv (dim C i) (C.drop (i + 1)))
        (RecordWordPerm.s' inv (dim C i) (C.drop (i + 1))) := rfl

theorem layout_pins (C : Config) (es : ℕ → ℕ) (i base : ℕ) (inv : Bool) :
    (PermKinds.layout C es i base inv).pins =
      layPins base (PermKinds.layout C es i base inv).d (RecordWordPermAddress.divr C i)
        (PermKinds.regPins C es i) (RecordWordPerm.k' inv (dim C i) (C.drop (i + 1)))
        (RecordWordPerm.s' inv (dim C i) (C.drop (i + 1))) C.K₁ C.K₂ := by
  show RecordWordPerm.output _ _ _ _ C.K₁ C.K₂ (PermKinds.zeroPin C es i) _ = _
  unfold RecordWordPerm.output RecordWordPerm.loc RecordWordPerm.src
  rw [zeroPin_eq, WiredScreen.resize_length]
  rfl

/-- `resize` as a table read. -/
theorem resize_eq (l : List ℕ) (hl : l ≠ []) (V : ℕ) :
    WiredScreen.resize l V = (List.range V).map fun t => l.getD (min t (l.length - 1)) 0 := by
  have hn : 0 < l.length := List.length_pos_of_ne_nil hl
  apply List.ext_getElem
  · simp [WiredScreen.resize_length]
  · intro t h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_map, List.getElem_range]
    unfold WiredScreen.resize
    split_ifs with hV
    · rw [List.getElem_take, min_eq_left (by omega), List.getD_eq_getElem _ _ (by omega)]
    · by_cases ht : t < l.length
      · rw [List.getElem_append_left ht, min_eq_left (by omega), List.getD_eq_getElem _ _ ht]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate, min_eq_right (by omega)]
        rfl

/-!  ## Inputs of the twins -/

/-- The let-program of the front permutation circuit, encoded (TwinLX's `encLEs`). -/
def encFP (W k s : ℕ) : List ℤ :=
  [1, (s : ℤ), 0, 0, 2, 0, -1, 0, 1, ((k + s : ℕ) : ℤ), 0, 0, 1, 1, 0, 0, 1, (k : ℤ), 0, 0, 3, 0, -1, 0,
    5, -1, ((W - 1 : ℕ) : ℤ), 0, 2, -4, -1, 0, 4, -6, -1, 0, 3, -8, -1, 0, 1, (k : ℤ), 0, 0, 1, 1, 0, 0,
    1, ((k + s : ℕ) : ℤ), 0, 0, 3, 0, -1, 0, 5, -1, ((W - 1 : ℕ) : ℤ), 0, 2, -4, -1, 0, 4, -6, -1, 0,
    2, -8, -1, 0, 6, -1, 0, 0]

theorem encFP_eq (W k s : ℕ) :
    TwinLX.encLEs ([FrontPermutation.expr W k s].map Refined.LX.LE.e) = encFP W k s := by
  simp [TwinLX.encLEs, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, FrontPermutation.expr, WExp.geZ,
    WExp.size, encFP]

theorem encFP_length (W k s : ℕ) : (encFP W k s).length = 76 := rfl

theorem letsOK_expr (W k s : ℕ) : LetsOK [FrontPermutation.expr W k s] 1 := by
  intro j hj
  obtain rfl : j = 0 := by simpa using hj
  simp [FrontPermutation.expr, WExp.geZ, WExp.VarsLt]

theorem reads_mono {g : Gt} {a b : ℕ} (h : g.Reads a) (hab : a ≤ b) : g.Reads b := by
  cases g with
  | const _ => trivial
  | not i => exact lt_of_lt_of_le h hab
  | and i j => exact ⟨lt_of_lt_of_le h.1 hab, lt_of_lt_of_le h.2 hab⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hab, lt_of_lt_of_le h.2 hab⟩

theorem reads_of_wf {n : ℕ} {gs : List Gt} (h : WF n gs) : ∀ g ∈ gs, g.Reads (n + gs.length) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact reads_mono (h j hj) (by omega)

theorem fp_reads {d k s : ℕ} (hks : k + s ≤ 2 ^ d) :
    ∀ g ∈ FrontPermutation.gates d k s,
      g.Reads (FrontPermutation.width d + (FrontPermutation.gates d k s).length) :=
  reads_of_wf (FrontPermutation.rotate (x := 0) hks (Nat.zero_le _)).1

theorem fp_length {d k s : ℕ} (hks : k + s ≤ 2 ^ d) :
    (FrontPermutation.gates d k s).length ≤ 2 + 144 * (FrontPermutation.width d) ^ 2 :=
  (FrontPermutation.rotate (x := 0) hks (Nat.zero_le _)).2.1

/--  The output word of the front permutation circuit, in the form of `compLetsOut_twin`. -/
theorem word_eq (d k s : ℕ) :
    FrontPermutation.word d k s =
      [1].flatMap fun u => (SLC.comp (FrontPermutation.width d) (FrontPermutation.width d)
        (FrontPermutation.width d + 1) (FrontPermutation.width d + 2) (inWords (FrontPermutation.width d)) 1
        (letsProg 1 [FrontPermutation.expr (FrontPermutation.width d) k s])).2
        (letsReg 1 [FrontPermutation.expr (FrontPermutation.width d) k s] u) := by
  simp [FrontPermutation.word, wout]

theorem srcTab_eq (W : ℕ) : GateTwin.srcTab 1 (inWords W) W (W + 1) = List.range (W + 2) := by
  rw [show W + 2 = W + 1 + 1 by omega, List.range_succ, List.range_succ]
  simp [GateTwin.srcTab, inWords, List.range_eq_range']

theorem encGtL_length (gs : List Gt) : (TwinRC.encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [TwinRC.encGtL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; cases g <;> simp [TwinRC.encGt] <;> ring

end W5ag

end RandomSubcubic

end LinearQuerySynthesis
