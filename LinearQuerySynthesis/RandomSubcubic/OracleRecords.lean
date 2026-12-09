import LinearQuerySynthesis.OracleBit
import LinearQuerySynthesis.RandomSubcubic.TraceQC
import LinearQuerySynthesis.RandomSubcubic.WordNumerics
import LinearQuerySynthesis.RandomSubcubic.Certified
import LinearQuerySynthesis.RandomSubcubic.ExactQArr

/-!
# The addressed random oracle, after sampling the public candidate lists

This is an executable reference evaluator for the equal-register grid. It
uses a sparse row interpreter, rational trace screening, the selected
full-precision array, exact Horner with a rounded stage boundary, the
original record routines, and a distinct site for loading the actual word.
The register index, parity mask and idle-tag convention are those of
`oracleN`; doubling site levels reserves room for the extra lookup without
changing any of the eight ordinary record tags.

A code-to-rows function and sampled code lists are inputs. No table of
histories or records is an input. This is value semantics, not a cost
bound on evaluating Lean functions or on producing the full Boolean list.
-/
namespace LinearQuerySynthesis.RandomSubcubic.OracleRecords
open Matrix Exec
open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192

structure Config where
  J : ℕ
  d₀ : ℕ
  positive : 1 ≤ d₀
  drop : ℕ → ℕ
  L : ℕ
  K : ℕ
  K₁ : ℕ
  K₂ : ℕ
  Q : ℕ
  Bbits : ℕ
  prime : ℕ
  prec : ℕ
  rowBits : ℕ
  zBits : ℕ
  mixBits : ℕ → ℕ
  testBits : ℕ → ℕ
  tolerance : ℕ → ℕ

abbrev dim (C : Config) (i : ℕ) := dimR C.d₀ C.drop i
abbrev Code (C : Config) := Fin (C.K₁+C.K₂) → ZMod 2
abbrev ArrayAt (C : Config) (i : ℕ) := QArr (dim C i) (dim C i)
abbrev Split (C : Config) (i : ℕ) := Fin (dim C i) ⊕ Fin (C.drop (i+1))
abbrev Tag (C : Config) := Fin ((2*C.J+1)+1) × Fin 8

/-- The source row order is `0,...,s-1,s,...,s+k-1`; the encoder
expects the kept rows first and its internal rows last. This fixed
permutation moves exactly the tested prefix into the internal block. -/
def frontPerm (k s : ℕ) : Equiv.Perm (Fin k ⊕ Fin s) :=
  (Equiv.sumComm (Fin k) (Fin s)).trans
    (finSumFinEquiv.trans ((finCongr (Nat.add_comm s k)).trans finSumFinEquiv.symm))

theorem frontPerm_internal (k s : ℕ) (j : Fin s) :
    ((finSumFinEquiv (frontPerm k s (.inr j)) : Fin (k+s)) : ℕ) = j := by
  simp [frontPerm]

theorem frontPerm_kept (k s : ℕ) (j : Fin k) :
    ((finSumFinEquiv (frontPerm k s (.inl j)) : Fin (k+s)) : ℕ) = s+j := by
  simp [frontPerm, Nat.add_comm]

/-- One shared, hardwired list of word codes per depth; the mixer acts on
rows, followed by a public relabelling of the tested rows. The code itself
is the payload served to the quantum interpreter. -/
structure Bank (C : Config) where
  codes : ℕ → List (Code C)
  rows : (i : ℕ) → Code C →
    List (Fin (dim C (i+1)) → WordNumerics.Row (dim C (i+1)))
  perm : (i : ℕ) → Equiv.Perm (Split C i)

variable {C : Config}

def mixed (b : Bank C) (i : ℕ) (X : ArrayAt C (i+1)) (w : Code C) : ArrayAt C (i+1) :=
  WordNumerics.finish (C.mixBits i)
    (WordNumerics.run (b.rows i w) (X, QArr.ofMat 0))

def pre {i : ℕ} (A : ArrayAt C (i+1)) : Matrix (Split C i) (Split C i) QC :=
  A.get.submatrix finSumFinEquiv finSumFinEquiv

def working (b : Bank C) (i : ℕ) (A : ArrayAt C (i+1)) : Matrix (Split C i) (Split C i) QC :=
  permRowsQ (b.perm i) (pre (C := C) (i := i) A)

def coarse (b : Bank C) (i : ℕ) (A : ArrayAt C (i+1)) : QArr (C.drop (i+1)) (C.drop (i+1)) :=
  QArr.ofMat (rndM (C.testBits i) (working b i A).toBlocks₂₂)

/-- The screen copy is made by rounding the internal block of the
actual working array. Its comparison error follows from the full array
error and an explicit mesh term. It is not an independent input. -/
theorem coarse_error (b : Bank C) (i : ℕ) (A : ArrayAt C (i+1))
    (V : Matrix (Split C i) (Split C i) ℂ) :
    ‖cm (coarse b i A).get - blkD V‖ ≤
      (2*(C.drop (i+1):ℝ))*(1/2:ℝ)^(C.testBits i) + ‖cm (working b i A) - V‖ := by
  let W := working b i A
  have h₁ : ‖cm (coarse b i A).get - blkD (cm W)‖ ≤
      (2*(C.drop (i+1):ℝ))*(1/2:ℝ)^(C.testBits i) := by
    have hh : blkD (cm W) = cm W.toBlocks₂₂ := by ext a j; rfl
    rw [hh]
    simpa only [coarse, QArr.get_ofMat, Fintype.card_fin, two_mul] using
      rndM_err (C.testBits i) W.toBlocks₂₂
  have h₂ : ‖blkD (cm W) - blkD V‖ ≤ ‖cm W - V‖ := by
    have he : blkD (cm W) - blkD V = (cm W - V).toBlocks₂₂ := by ext a j; rfl
    rw [he]
    exact norm_toBlocks₂₂_le _
  have hh := norm_add_le (cm (coarse b i A).get - blkD (cm W)) (blkD (cm W) - blkD V)
  rw [sub_add_sub_cancel] at hh
  exact hh.trans (add_le_add h₁ h₂)

def power (C : Config) (i : ℕ) := 4 * Nat.clog 2 (C.drop (i+1)+1)

def passed (b : Bank C) (i : ℕ) (A : ArrayAt C (i+1)) : Bool :=
  TraceQC.accepts (coarse b i A) (power C i)

/-- Keep the full transformed candidate (not the coarse block). The
reference loop terminates on failure and never looks past the first pass. -/
def chooseList (b : Bank C) (i : ℕ) (X : ArrayAt C (i+1)) :
    List (Code C) → Option (Code C × ArrayAt C (i+1))
  | [] => none
  | w::ws =>
    let A := mixed b i X w
    if passed b i A then some (w,A) else chooseList b i X ws

def choose (b : Bank C) (i : ℕ) (X : ArrayAt C (i+1)) := chooseList b i X (b.codes i)

/-- The loop that retains arrays selects precisely the word of the existing
first-passing probability analysis. This holds for every seed list, even if
there is no hit. -/
theorem chooseList_eq (b : Bank C) (i : ℕ) (X : ArrayAt C (i+1)) (ws : List (Code C)) :
    chooseList b i X ws =
      (Pipeline.firstPass (fun w => !(passed b i (mixed b i X w))) ws).map
        (fun w => (w, mixed b i X w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases h : passed b i (mixed b i X w) <;>
      simp [chooseList, Pipeline.firstPass, h, ih]

theorem chosen_sound {b : Bank C} {i : ℕ} {X A : ArrayAt C (i+1)} {w : Code C}
    (h : choose b i X = some (w,A)) :
    w ∈ b.codes i ∧ A = mixed b i X w ∧ passed b i A = true := by
  unfold choose at h
  rw [chooseList_eq] at h
  cases hh : Pipeline.firstPass (fun u => !(passed b i (mixed b i X u))) (b.codes i) with
  | none => simp [hh] at h
  | some v =>
    rw [hh] at h
    have e : (v,mixed b i X v) = (w,A) := Option.some.inj h
    have ev := congrArg Prod.fst e
    have ea := congrArg Prod.snd e
    change v = w at ev
    change mixed b i X v = A at ea
    subst w
    subst A
    have hs := Pipeline.firstPass_sound _ _ hh
    exact ⟨hs.1, rfl, by simpa using hs.2⟩

private theorem firstPass_map {α β : Type} (f : α → β) (reject : β → Bool) (xs : List α) :
    Pipeline.firstPass reject (xs.map f) =
      (Pipeline.firstPass (fun a => reject (f a)) xs).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : reject (f a) <;> simp [Pipeline.firstPass, h, ih]

/-- One depth of an actual good seed tape: the selector serving the
record evaluator returns the word certified by the simultaneous history
theorem, and retains its matching working matrix. The wiring hypotheses
are about the shared list and the numerical test, not a probability bound. -/
theorem choose_good_tape {Y : Type} (D : Certified.Data (Code C) Y)
    (b : Bank C) (i : ℕ) (X : ArrayAt C (i+1)) (p : Pipeline.SeedPrefix)
    (draw : List ℕ) (y : Y) (hy : y ∈ D.hist p) (hg : Certified.Good D (draw::p))
    (lists : b.codes i = draw.map (Certified.actual D p))
    (tests : (fun a => !(passed b i (mixed b i X (Certified.actual D p a)))) =
      Certified.rejectSeed D p y) :
    ∃ a ∈ draw, choose b i X =
      some (Certified.actual D p a, mixed b i X (Certified.actual D p a)) ∧
      ‖D.exactBlock p y (Certified.actual D p a)‖ < 1/2 := by
  obtain ⟨a,ha,hp,hd⟩ := hg.2 y hy
  refine ⟨a,ha,?_,hd⟩
  unfold choose
  rw [chooseList_eq, lists, firstPass_map, tests, hp]
  rfl

/-- Entry cap enforced at each stage input, including the terminal. This is
a real branch of the total program, not a promise about unsuccessful tapes. -/
def fits {d : ℕ} (A : QArr d d) : Bool :=
  decide (∀ i j, |(A.get i j).re| ≤ 2 ∧ |(A.get i j).im| ≤ 2)

theorem fits_of_norm {d : ℕ} (A : QArr d d) (h : ‖cm A.get‖ ≤ 2) : fits A = true := by
  apply decide_eq_true
  intro i j
  have hv : ‖QC.toC (A.get i j)‖ ≤ 2 := (norm_apply_le_norm (cm A.get) i j).trans h
  have hr := (Complex.abs_re_le_norm _).trans hv
  have hi := (Complex.abs_im_le_norm _).trans hv
  change |((A.get i j).re : ℝ)| ≤ 2 at hr
  change |((A.get i j).im : ℝ)| ≤ 2 at hi
  constructor
  · exact_mod_cast hr
  · exact_mod_cast hi

theorem fits_near_unitary {d : ℕ} (A : QArr d d) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (he : ‖cm A.get - U‖ ≤ 1) : fits A = true := by
  apply fits_of_norm
  have h₁ := norm_le_one_of_mem_unitaryGroup hU
  have h₂ := norm_sub_norm_le (cm A.get) U
  linarith

def child (b : Bank C) (i : ℕ) (A : ArrayAt C (i+1)) (z : Grid (2^C.K) C.L) : ArrayAt C i :=
  let t := C.tolerance i + 1
  (FeedbackM10b.eval (stepBits (dim C i) (C.drop (i+1)) t) (stepIters t)
    (working b i A) (phaseQ (phaseBits (C.drop (i+1)) C.K t) C.K C.prime z)).1

/-- The recursive argument of the address reader is an actual rounded
Horner output computed from the *same* passing word as the undo record. -/
theorem chosen_child {b : Bank C} {i : ℕ} {X A : ArrayAt C (i+1)} {w : Code C}
    (pick : choose b i X = some (w,A)) {R V V' : Matrix (Split C i) (Split C i) ℂ}
    (hR : R ∈ unitaryGroup _ ℂ) (hV : V ∈ unitaryGroup _ ℂ) {e δ : ℝ}
    (hin : ‖V' - V‖ ≤ e) (hword : ‖cm (working b i A) - R * V'‖ ≤ δ)
    (hsafe : e+δ ≤ 1/16) (hu : power C i ≠ 0)
    (hc : ‖cm (coarse b i A).get - blkD (R*V)‖ ≤ 1/64)
    (hδ : δ ≤ (1/2:ℝ)^(C.tolerance i)/32) (z : Grid (2^C.K) C.L) :
    ‖blkD (R*V)‖ ≤ 1/2 ∧
      ‖cm (child b i A z).get - feedback (R*V) (gridPhase C.prime z)‖ ≤
        16*e + (1/2)^C.tolerance i :=
  TraceQC.screened_feedback (working b i A) hR hV hin hword hsafe (coarse b i A)
    hu (chosen_sound pick).2.2 hc C.K C.prime (C.tolerance i) z hδ

def recordTag (C : Config) (level : ℕ) (k : Fin 8) : Tag C :=
  (Fin.ofNat _ (2*level), k)

def undoTag (C : Config) (level : ℕ) : Tag C :=
  (Fin.ofNat _ (2*level+1), 0)

theorem tags_disjoint {a b : ℕ} (ha : a ≤ C.J) (hb : b ≤ C.J) (k : Fin 8) :
    recordTag C a k ≠ undoTag C b := by
  intro h
  have hv := congrArg (fun t : Tag C => t.1.val) h
  simp only [recordTag, undoTag, Fin.val_ofNat,
    Nat.mod_eq_of_lt (show 2*a < 2*C.J+1+1 by omega),
    Nat.mod_eq_of_lt (show 2*b+1 < 2*C.J+1+1 by omega)] at hv
  omega

def card (C : Config) (i : ℕ) := cRB (2^C.K) C.L C.K₁ C.K₂ C.Q C.d₀ C.drop i

/-- The only two matrix-product-intensive pieces of the addressed reader. -/
structure Engine (C : Config) where
  select : (i : ℕ) → ArrayAt C (i+1) → Option (Code C × ArrayAt C (i+1))
  next : (i : ℕ) → ArrayAt C (i+1) → Grid (2^C.K) C.L → ArrayAt C i

def reference (b : Bank C) : Engine C := ⟨choose b, child b⟩

def powerK (E : Feedback.Kernel QArr) {s : ℕ} (A : QArr s s) : ℕ → QArr s s
  | 0 => QArr.ofMat 1
  | u+1 => E.mul (powerK E A u) A

theorem powerK_ref {s : ℕ} (A : QArr s s) (u : ℕ) :
    powerK FeedbackM10b.qExact A u = TraceQC.power A u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change QArr.ofMat ((powerK FeedbackM10b.qExact A u).get * A.get) = _
    rw [ih]
    rfl

/-- Strict rational comparator, formed entirely with the chosen multiplier;
one Gram product and `u` power products. -/
def acceptsK (E : Feedback.Kernel QArr) {s : ℕ} (D : QArr s s) (u : ℕ) : Bool :=
  let gram := E.mul (QArr.ofMat D.getᴴ) D
  let powM := powerK E gram u
  let v : ℚ := ∑ j : Fin s, (powM.get j j).re
  Screen.accepts (2*u) v.num.toNat v.den

theorem acceptsK_ref {s : ℕ} (D : QArr s s) (u : ℕ) :
    acceptsK FeedbackM10b.qExact D u = TraceQC.accepts D u := by
  unfold acceptsK
  simp only [powerK_ref]
  simp only [FeedbackM10b.qExact, QArr.get_ofMat,
    TraceQC.accepts, TraceQC.fraction, TraceQC.traceRat, TraceQC.gram]

def chooseK (E : Feedback.Kernel QArr) (b : Bank C) (i : ℕ) (X : ArrayAt C (i+1)) :
    List (Code C) → Option (Code C × ArrayAt C (i+1))
  | [] => none
  | w::ws =>
    let A := mixed b i X w
    if acceptsK E (coarse b i A) (power C i) then some (w,A) else chooseK E b i X ws

theorem chooseK_ref (b : Bank C) (i : ℕ) (X : ArrayAt C (i+1)) (ws : List (Code C)) :
    chooseK FeedbackM10b.qExact b i X ws = chooseList b i X ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases hh : TraceQC.accepts (coarse b i (mixed b i X w)) (power C i) <;>
      simp only [chooseK, chooseList, acceptsK_ref, passed, ih, hh, ite_true, ite_false, Bool.false_eq_true]

def childK (E : Feedback.Kernel QArr) (b : Bank C) (i : ℕ) (A : ArrayAt C (i+1))
    (z : Grid (2^C.K) C.L) : ArrayAt C i :=
  let t := C.tolerance i + 1
  let W := working b i A
  let Z := phaseQ (s := C.drop (i+1)) (phaseBits (C.drop (i+1)) C.K t) C.K C.prime z
  let out := Feedback.run E (QArr.ofMat W.toBlocks₁₁) (QArr.ofMat W.toBlocks₁₂)
    (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat W.toBlocks₂₂) Z (stepIters t)
  QArr.ofMat (rndM (stepBits (dim C i) (C.drop (i+1)) t) out.1.get)

def engine (b : Bank C) (E : Feedback.Kernel QArr) : Engine C :=
  ⟨fun i X => chooseK E b i X (b.codes i), childK E b⟩

theorem engine_ref (b : Bank C) : engine b FeedbackM10b.qExact = reference b := by
  unfold engine reference
  have h : (fun i X => chooseK FeedbackM10b.qExact b i X (b.codes i)) = choose b :=
    funext fun i => funext fun X => chooseK_ref b i X (b.codes i)
  rw [h]
  rfl

/-- Numbered-register word reader. On an addressed child the callback
receives one phase point extracted by the baseline equal-register decoder.
No complete history tree is generated. -/
def readWord (b : Bank C) (E : Engine C) [NeZero C.Q] :
    (i : ℕ) → ArrayAt C i → Tag C → ℕ → Code C
  | 0, X, t, v =>
    haveI : NeZero C.d₀ := ⟨Nat.ne_of_gt C.positive⟩
    if fits X then
      termWordN C.d₀ C.L C.K₁ C.K₂ C.Q (2^C.Bbits)
        (recordTag C 0 0) (recordTag C 0 1)
        (termRecsQ C.Q C.prec C.Bbits X.get) t v
    else 0
  | i+1, X, t, v =>
    haveI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    if fits X then
      match E.select i X with
      | none => 0
      | some (w,A) =>
        if t = undoTag C (i+1) then w else
          stageWordN C.prime (2^C.K) C.L (C.drop (i+1)) C.K₁ C.K₂ C.Q (2^C.Bbits)
            (d := dim C i) (recordTag C (i+1)) (readWord b E i) (card C i)
            (qOut C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime (pre (C := C) (i := i) A) (b.perm i),
              fun z => E.next i A z) t v
    else 0

def word (b : Bank C) [NeZero C.Q] := readWord b (reference b)

theorem failed_word (b : Bank C) [NeZero C.Q] {i : ℕ} (X : ArrayAt C (i+1))
    (h : choose b i X = none) (t : Tag C) (v : ℕ) : word b (i+1) X t v = 0 := by
  cases hh : fits X <;> simp [word, readWord, reference, hh, h]

theorem overflow_word (b : Bank C) [NeZero C.Q] (i : ℕ) (X : ArrayAt C i)
    (h : fits X = false) (t : Tag C) (v : ℕ) : word b i X t v = 0 := by
  cases i with
  | zero => simp [word, readWord, h]
  | succ i => simp [word, readWord, h]

theorem word_undo (b : Bank C) [NeZero C.Q] {i : ℕ} (X A : ArrayAt C (i+1)) (w : Code C)
    (hf : fits X = true) (h : choose b i X = some (w,A)) (v : ℕ) :
    word b (i+1) X (undoTag C (i+1)) v = w := by
  simp [word, readWord, reference, hf, h]

/-- The same threshold/rounding choices serve all raw binary addresses of
the compiled tape. Idle and out-of-range tag numbers are zero. -/
def bit (b : Bank C) [NeZero C.Q] (X : ArrayAt C C.J) :=
  oracleN (2*C.J+1) (C.K₁+C.K₂) (dim C C.J) (card C C.J) (word b C.J X)

theorem bit_addrMap (b : Bank C) [NeZero C.Q] (X : ArrayAt C C.J) {S : Type}
    (enc : S ≃ Fin (card C C.J))
    (a : CAddr (Tag C) (C.K₁+C.K₂) (Fin (dim C C.J) × S)) :
    bit b X (addrMap enc a) = tagOracle (fun t y => word b C.J X t (enc y.2)) a :=
  oracleN_addrMap (word b C.J X) enc a

/-- Every unused raw code above the last tag is zero, whether it is the
ordinary idle address or a padding bit pattern. -/
theorem bit_idle (b : Bank C) [NeZero C.Q] (X : ArrayAt C C.J)
    (a : Fin ((C.K₁+C.K₂)+addrW (2*C.J+1) (dim C C.J) (card C C.J)) → ZMod 2)
    (h : ((2*C.J+1)+1)*8 ≤
      (bitsNat (fun j : Fin (addrW (2*C.J+1) (dim C C.J) (card C C.J)) =>
        a (Fin.natAdd (C.K₁+C.K₂) j))) / ((dim C C.J)*(card C C.J))) :
    bit b X a = 0 := by
  simp only [bit, oracleN, dite_eq_right (Nat.not_lt.mpr h)]

/-- Both the Gram-power screen and the feedback loop now use the rank
formula. This replacement preserves the binary bit, even on bad inputs,
failed draws, duplicate words, strict-boundary tests, and idle addresses.
This theorem concerns semantics; it does not charge the enclosing emitter. -/
def fastBit {k r : ℕ} (S : Bilinear.Scheme k r) (hk : 1 < k) (b : Bank C)
    [NeZero C.Q] (X : ArrayAt C C.J) :=
  oracleN (2*C.J+1) (C.K₁+C.K₂) (dim C C.J) (card C C.J)
    (readWord b (engine b (ExactQArr.fastKernel S hk)) C.J X)

theorem fastBit_eq {k r : ℕ} (S : Bilinear.Scheme k r) (hS : Bilinear.BaseIdentity S)
    (hk : 1 < k) (b : Bank C) [NeZero C.Q] (X : ArrayAt C C.J) :
    fastBit S hk b X = bit b X := by
  unfold fastBit bit word
  rw [ExactQArr.kernel_eq S hS hk, engine_ref]

end LinearQuerySynthesis.RandomSubcubic.OracleRecords
