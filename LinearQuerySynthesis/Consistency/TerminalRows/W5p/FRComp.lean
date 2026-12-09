import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aLib
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Basic
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRLib
set_option autoImplicit false

/-!
* `encQP` writes the TwinLX encoding of the division let-entry `divExpr d X 0` (its constants
  `2^d X`, `⌈2^(5d)/X⌉`, `5d`, `2^d`, with `2^d` computed by doubling on the heap); `encRP` the encoding
  of the remainder program `AddressKernel.program d M M 1`.
* `rzP` writes a heap-held wire list resized to `V` (`WiredScreen.resize`), optionally renumbered by
  `WiredProduct.port pb N` first.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FR

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-! ## The encoded division entry -/

/-- The TwinLX encoding of `divExpr d X 0`. -/
def encQ (d X : ℕ) : List ℤ :=
  [1, ((2 ^ d * X : ℕ) : ℤ), 0, 0, 2, 0, -1, 0, 1, (((2 ^ (5 * d) + X - 1) / X : ℕ) : ℤ), 0, 0, 4, -2, -1, 0,
      5, -1, ((5 * d : ℕ) : ℤ), 0, 1, ((2 ^ d : ℕ) : ℤ), 0, 0, 3, -2, -1, 0, 6, -1, 0, 0]

theorem encQ_eq (d X : ℕ) : TwinLX.encLEs ([SignedDivision.divExpr d X 0].map Refined.LX.LE.e) = encQ d X :=
  rfl

theorem encQ_length (d X : ℕ) : (encQ d X).length = 32 := rfl

/-- The tail of the encoded remainder program. -/
def encRtail (d M : ℕ) : List ℤ :=
  [1, (M : ℤ), 0, 0, 4, 2, -1, 0, 3, 0, -1, 0, 6, -1, 0, 0,
      1, 1, 0, 0, 1, 0, 0, 0, 3, -1, 1, 0, 5, -1, ((11 * d : ℕ) : ℤ), 0, 2, -4, -1, 0, 6, -1, 0, 0]

/-- The TwinLX encoding of `AddressKernel.program d M M 1`. -/
def encR (d M : ℕ) : List ℤ := encQ d M ++ (encQ d M ++ encRtail d M)

theorem encR_eq (d M : ℕ) : TwinLX.encLEs ((AddressKernel.program d M M 1).map Refined.LX.LE.e) = encR d M :=
  rfl

theorem encR_length (d M : ℕ) : (encR d M).length = 104 := rfl

/-- Steps of the doubling loop at `[d, X, j, i]`: heap cell `j + i` doubled and pushed. -/
def dblB : LProg :=
  .bind .add (.var 2) (.var 3) <| .hget (.var 4) <| .bind .mul (.var 5) (.lit 2) <| .push (.var 6)

/-- The atoms of `encQ` at the level-12 environment of `encQR`. -/
def encQAtoms : List Atom :=
  [.lit 1, .var 8, .lit 0, .lit 0, .lit 2, .lit 0, .lit (-1), .lit 0, .lit 1, .var 11, .lit 0, .lit 0,
    .lit 4, .lit (-2), .lit (-1), .lit 0, .lit 5, .lit (-1), .var 12, .lit 0, .lit 1, .var 4, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- After the doubling, at `[d, X, j]`: read `2^d`, compute the constants, write `encQ d X`. -/
def encQR : LProg :=
  .bind .add (.var 2) (.var 0) <| .hget (.var 3) <|
  .bind .mul (.var 4) (.var 4) <| .bind .mul (.var 5) (.var 5) <| .bind .mul (.var 6) (.var 4) <|
  .bind .mul (.var 4) (.var 1) <| .bind .add (.var 7) (.var 1) <| .bind .sub (.var 9) (.lit 1) <|
  .bind .div (.var 10) (.var 1) <| .bind .mul (.var 0) (.lit 5) <| outs encQAtoms

/-- **The encoded division entry**, parameters `[d, X]`. -/
def encQP : LProg := .hlen <| .seq (.push (.lit 1)) <| .seq (.loop (.var 0) dblB) encQR

/-- The heap after `i` doublings started at heap length `j`. -/
def pInv (j i : ℕ) (m : Mem) : Prop := m.heap.length = j + 1 + i ∧ m.heap.getD (j + i) 0 = ((2 ^ i : ℕ) : ℤ)

/-- The fit width of `encQP`. -/
def BQ (d X : ℕ) : ℕ := 5 * d + X.size + 8

theorem bq_bounds {d X Z : ℕ} (h : BQ d X ≤ Z) :
    2 ^ (5 * d) + X < 2 ^ Z ∧ 2 ^ d * X < 2 ^ Z ∧ 5 * d < 2 ^ Z ∧ d < Z ∧ 5 * d < Z := by
  unfold BQ at h
  have hX := Nat.lt_size_self X
  have e1 : 2 ^ (5 * d) ≤ 2 ^ (5 * d + X.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ X.size ≤ 2 ^ (5 * d + X.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 2 ^ (5 * d + X.size + 1) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : 2 ^ (d + X.size) ≤ 2 ^ (5 * d + X.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e5 : 2 ^ d * X ≤ 2 ^ (d + X.size) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ hX.le
  have e6 : 5 * d < 2 ^ (5 * d) := Nat.lt_two_pow_self
  rw [pow_succ] at e3
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem dblB_pt (d X j i : ℕ) (hi : i < d) :
    PT dblB ([(d : ℤ), (X : ℤ), (j : ℤ)] ++ [(i : ℤ)]) (pInv j i) [] 6 (BQ d X) := by
  refine pt_mono (W := 1 + (2 + (1 + 2))) ?_ (by norm_num) le_rfl
  refine pt_bind .add (.var 2) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j + i : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hq _ => ?_)
  · refine pt_hget (.var 4) (by simp [Atom.WS]) (x := ((2 ^ i : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
    · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hm.2
    · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      have := hm.1; omega
    · refine pt_bind .mul (.var 5) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 ^ (i + 1) : ℕ) : ℤ))
        (by simp [Atom.ev, Op.app, pow_succ]) (pt_mono (pt_push (.var 6) (by simp [Atom.WS])) le_rfl
          (Nat.zero_le _)) (fun Z m hB _ _ _ _ => ?_)
      obtain ⟨-, -, -, h4, -⟩ := bq_bounds hB
      simp only [Int.natAbs_natCast]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have := hq.1; have := hM.2.2.2
    simp only [Int.natAbs_natCast]; omega

theorem dblB_post (d X j i : ℕ) (m : Mem) (hm : pInv j i m) :
    pInv j (i + 1) (dblB.run ([(d : ℤ), (X : ℤ), (j : ℤ)] ++ [(i : ℤ)]) m) := by
  obtain ⟨h1, h2⟩ := hm
  have hrun : (dblB.run ([(d : ℤ), (X : ℤ), (j : ℤ)] ++ [(i : ℤ)]) m).heap =
      m.heap ++ [((2 ^ (i + 1) : ℕ) : ℤ)] := by
    simp only [dblB, LProg.run, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Op.app, toNat_cast_add, h2]
    rw [pow_succ]; push_cast; rfl
  refine ⟨by rw [hrun]; simp [h1]; omega, ?_⟩
  rw [hrun, show j + (i + 1) = m.heap.length by omega]
  exact getD_snoc_eq _ _

theorem dblLoop_pt (d X j : ℕ) :
    PT (.loop (.var 0) dblB) [(d : ℤ), (X : ℤ), (j : ℤ)] (pInv j 0) [] (2 + 8 * d) (BQ d X) := by
  have h := pt_loopS (L := [(d : ℤ), (X : ℤ), (j : ℤ)]) (.var 0) (by simp [Atom.WS]) rfl (C := d)
    (by simp [Atom.ev]) (body := dblB) (by simp [dblB, LProg.WS, Atom.WS]) (pInv j) (fun _ => [])
    (fun _ => 6) (BQ d X) (fun i hi => dblB_pt d X j i hi) (fun i _ m hm => dblB_post d X j i m hm)
  refine pt_mono (pt_eq h (by simp)) (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) le_rfl

theorem argsLmax_encQAtoms : argsLmax encQAtoms = 6 := rfl

theorem encQR_pt (d X j : ℕ) :
    PT encQR [(d : ℤ), (X : ℤ), (j : ℤ)] (pInv j d) (encQ d X) 75 (BQ d X) := by
  refine pt_mono (W := 1 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2 * encQAtoms.length)))))))))) ?_
    (by simp [encQAtoms]) le_rfl
  refine pt_bind .add (.var 2) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j + d : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hq _ => ?_)
  swap
  · have := hq.1; have := hM.2.2.2
    simp only [Int.natAbs_natCast]; omega
  refine pt_hget (.var 3) (by simp [Atom.WS]) (x := ((2 ^ d : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
      Int.toNat_natCast]
    exact hm.2
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
      Int.toNat_natCast]
    have := hm.1; omega
  refine pt_bind .mul (.var 4) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 ^ (2 * d) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; ring) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · obtain ⟨-, -, -, -, h5⟩ := bq_bounds hB
    simp only [Int.natAbs_natCast]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine pt_bind .mul (.var 5) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 ^ (4 * d) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; ring) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · obtain ⟨-, -, -, -, h5⟩ := bq_bounds hB
    simp only [Int.natAbs_natCast]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine pt_bind .mul (.var 6) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 ^ (5 * d) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; ring) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · obtain ⟨h1, -, -, -, -⟩ := bq_bounds hB
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .mul (.var 4) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 ^ d * X : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · obtain ⟨-, h2, -, -, -⟩ := bq_bounds hB
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .add (.var 7) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 ^ (5 * d) + X : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · obtain ⟨h1, -, -, -, -⟩ := bq_bounds hB
    simp only [Int.natAbs_natCast]; omega
  have hp1 : 1 ≤ 2 ^ (5 * d) + X := by have := Nat.one_le_two_pow (n := 5 * d); omega
  refine pt_bind .sub (.var 9) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((2 ^ (5 * d) + X - 1 : ℕ) : ℤ)) ?_ ?_ (fun Z m hB _ _ _ _ => ?_)
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Op.app]
    omega
  swap
  · obtain ⟨h1, -, -, -, -⟩ := bq_bounds hB
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .div (.var 10) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((2 ^ (5 * d) + X - 1) / X : ℕ) : ℤ)) ?_ ?_ (fun Z m hB _ _ _ _ => ?_)
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Op.app]
    norm_cast
  swap
  · obtain ⟨h1, -, -, -, -⟩ := bq_bounds hB
    have := Nat.div_le_self (2 ^ (5 * d) + X - 1) X
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .mul (.var 0) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((5 * d : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; ring) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · obtain ⟨-, -, h3, -, -⟩ := bq_bounds hB
    simp only [Int.natAbs_natCast]; omega
  refine pt_mono (pt_eq (pt_outs encQAtoms (by simp [encQAtoms, Atom.WS])) rfl) le_rfl ?_
  rw [argsLmax_encQAtoms]; unfold BQ; omega

/-- **The encoded division entry is written**, at any memory fact. -/
theorem encQP_pt (d X : ℕ) (Q : Mem → Prop) :
    PT encQP [(d : ℤ), (X : ℤ)] Q (encQ d X) (9 * d + 100) (BQ d X) := by
  refine pt_exists (R := fun j m => m.heap.length = j) 0 (fun j => ?_) (fun m _ => ⟨m.heap.length, rfl⟩)
  refine pt_mono (W := 1 + (2 + ((2 + 8 * d) + 75)))
    (pt_hlen (x := (j : ℤ)) (fun m hm => by rw [hm.2]) ?_) (by omega) le_rfl
  · refine pt_seq2 (Q2 := pInv j 0)
      (pt_mono (pt_push (.lit 1) (by simp [Atom.WS])) le_rfl (by simp [Atom.lmax, BQ])) ?_ ?_
    · exact pt_seq2 (dblLoop_pt d X j) (encQR_pt d X j)
        (fun m hm => loop_inv (.var 0) dblB (C := d) (by simp [Atom.ev]) (pInv j)
          (fun i _ m' hm' => dblB_post d X j i m' hm') m hm)
    · intro m hm
      refine ⟨by simp [LProg.run, hm.2], ?_⟩
      show (m.heap ++ [(Atom.lit 1).ev _]).getD (j + 0) 0 = _
      rw [Nat.add_zero, ← hm.2]; exact getD_snoc_eq _ _

/-! ## The encoded remainder program -/

/-- The atoms of `encRtail` at `[d, M, 11 d]`. -/
def encRAtoms : List Atom :=
  [.lit 1, .var 1, .lit 0, .lit 0, .lit 4, .lit 2, .lit (-1), .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit (-1), .lit 1, .lit 0, .lit 5, .lit (-1), .var 2, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0]

theorem argsLmax_encRAtoms : argsLmax encRAtoms = 6 := rfl

/-- **The encoded remainder program**, parameters `[d, M]`. -/
def encRP : LProg := .seq encQP <| .seq encQP <| .bind .mul (.var 0) (.lit 11) <| outs encRAtoms

/-- The fit width of `encRP`. -/
def BR (d M : ℕ) : ℕ := 11 * d + M.size + 8

theorem encRP_pt (d M : ℕ) (Q : Mem → Prop) (hQ : StableM Q) :
    PT encRP [(d : ℤ), (M : ℤ)] Q (encR d M) (19 * d + 300) (BR d M) := by
  have hq : BQ d M ≤ BR d M := by unfold BQ BR; omega
  have h3 : PT (.bind .mul (.var 0) (.lit 11) (outs encRAtoms)) [(d : ℤ), (M : ℤ)] Q (encRtail d M) 81 (BR d M) := by
    refine pt_mono (W := 1 + 2 * encRAtoms.length) ?_ (by simp [encRAtoms]) le_rfl
    refine pt_bind .mul (.var 0) (.lit 11) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((11 * d : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; ring) ?_ (fun Z m hB _ _ _ _ => ?_)
    · refine pt_mono (pt_eq (pt_outs encRAtoms (by simp [encRAtoms, Atom.WS])) rfl) le_rfl ?_
      rw [argsLmax_encRAtoms]; unfold BR; omega
    · unfold BR at hB
      have := lt_pow_of_lt (x := 11 * d) (Z := Z) (by omega)
      simp only [Int.natAbs_natCast]; omega
  have := pt_seqB hQ (pt_mono (encQP_pt d M Q) le_rfl hq) (pt_seqB hQ (pt_mono (encQP_pt d M Q) le_rfl hq) h3)
  exact pt_mono this (by omega) le_rfl

/-! ## Resizing (and renumbering) a heap-held wire list -/

/-- The map applied before resizing: the identity, or `port pb N`. -/
def rzG (flag pb N : ℕ) : ℕ → ℕ := if flag = 0 then id else WiredProduct.port pb N

/-- Entry `t` of the resized list. -/
def rzV (len flag pb N : ℕ) (l : List ℕ) (t : ℕ) : ℕ :=
  if len = 0 then 0 else rzG flag pb N (l.getD (min t (len - 1)) 0)

/-- Body at `[a, len, V, flag, pb, N, t]`. -/
def rzB : LProg :=
  .ite (.var 1)
    (.bind .monus (.var 1) (.lit 1) <| .bind .monus (.var 6) (.var 7) <| .bind .sub (.var 6) (.var 8) <|
      .bind .add (.var 0) (.var 9) <| .hget (.var 10) <|
        .ite (.var 3)
          (.bind .monus (.var 11) (.var 5) <| .bind .sub (.var 11) (.var 12) <|
            .bind .add (.var 4) (.var 13) <| .out (.var 14))
          (.out (.var 11)))
    (.out (.lit 0))

/-- **Resize a heap-held list**, parameters `[a, len, V, flag, pb, N]`. -/
def rzP : LProg := .loop (.var 2) rzB

theorem rzB_pt (a len V flag pb N t : ℕ) (l : List ℕ) (hl : l.length = len) :
    PT rzB ([(a : ℤ), (len : ℤ), (V : ℤ), (flag : ℤ), (pb : ℤ), (N : ℤ)] ++ [(t : ℤ)])
      (fun m => HeapAt m a (encL l)) [((rzV len flag pb N l t : ℕ) : ℤ)] 13 ((pb + N).size + 1) := by
  by_cases h0 : len = 0
  · exact pt_mono (pt_iteF (.var 1) (by simp [Atom.WS]) (by simp [Atom.ev, h0])
      (pt_out (.lit 0) trivial (by simp [Atom.ev, rzV, h0]))
      (by simp [LProg.WS, Atom.WS])) (by norm_num) (Nat.zero_le _)
  set j := min t (len - 1) with hj
  have hjl : j < l.length := by omega
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (2 + (1 + (1 + (1 + (1 + 2)))))))))) ?_ (by norm_num) le_rfl
  refine pt_iteT (.var 1) (by simp [Atom.WS]) (by simp [Atom.ev]; omega) ?_ (by simp [LProg.WS, Atom.WS])
  refine pt_bind .monus (.var 1) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((len - 1 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ hE _ _ _ => ?_)
  swap
  · have := envB_get hE (x := len) (by simp)
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .monus (.var 6) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((t - (len - 1) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ hE _ _ _ => ?_)
  swap
  · have := envB_get hE (x := t) (by simp)
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .sub (.var 6) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; omega) ?_ (fun Z m _ hE _ _ _ => ?_)
  swap
  · have := envB_get hE (x := t) (by simp)
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .add (.var 0) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((a + j : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hq _ => ?_)
  swap
  · have := heapAt_encL_lt hq hjl; have := hM.2.2.2
    simp only [Int.natAbs_natCast]; omega
  refine pt_hget (.var 10) (by simp [Atom.WS]) (x := ((l.getD j 0 : ℕ) : ℤ))
    (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
      Int.toNat_natCast]
    exact heapAt_encL hm hjl
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
      Int.toNat_natCast]
    exact heapAt_encL_lt hm hjl
  have hxb : ∀ (Z : ℕ) (m : Mem), MemB Z m → HeapAt m a (encL l) → l.getD j 0 < 2 ^ Z := by
    intro Z m hM hm
    have := getD_lt_of hM.2.1 (a + j)
    rw [heapAt_encL hm hjl] at this
    simpa using this
  by_cases hf : flag = 0
  · exact pt_mono (pt_iteF (.var 3) (by simp [Atom.WS]) (by simp [Atom.ev, hf])
      (pt_out (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev, rzV, rzG, h0, hf, hj]))
      (by simp [LProg.WS, Atom.WS])) (by norm_num) (Nat.zero_le _)
  refine pt_iteT (.var 3) (by simp [Atom.WS]) (by simp [Atom.ev]; omega) ?_ (by simp [LProg.WS, Atom.WS])
  set x := l.getD j 0 with hx
  refine pt_bind .monus (.var 11) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((x - N : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hq _ => ?_)
  swap
  · have := hxb Z m hM hq
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .sub (.var 11) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((min x N : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; omega) ?_ (fun Z m _ _ hM hq _ => ?_)
  swap
  · have := hxb Z m hM hq
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .add (.var 4) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((pb + min x N : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · have := lt_pow_of_size_le (x := pb + N) (C := 1) hB
    simp only [Int.natAbs_natCast]; omega
  exact pt_mono (pt_out (.var 14) (by simp [Atom.WS])
    (by simp [Atom.ev, rzV, rzG, h0, hf, WiredProduct.port, hx, hj])) le_rfl (Nat.zero_le _)

theorem eq_map_getD' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.eq_map_getD :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.eq_map_getD

theorem resize_getD' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.resize_getD :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.resize_getD

theorem resize_eq' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.resize_eq :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.resize_eq

theorem map_getD_lt {f : ℕ → ℕ} {l : List ℕ} {i : ℕ} (h : i < l.length) : (l.map f).getD i 0 = f (l.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem flatMap_single' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.flatMap_single :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.flatMap_single

theorem rz_out (len V flag pb N : ℕ) (l : List ℕ) (hl : l.length = len) :
    (List.range V).flatMap (fun t => [((rzV len flag pb N l t : ℕ) : ℤ)]) =
      encL (WiredScreen.resize (l.map (rzG flag pb N)) V) := by
  rw [flatMap_single' (fun t => ((rzV len flag pb N l t : ℕ) : ℤ)), resize_eq', List.length_map, hl]
  simp only [encL, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, rzV]
  by_cases h0 : len = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [map_getD_lt (by omega)]

/-- **A heap-held wire list resized** (after the optional renumbering). -/
theorem rz_pt (a len V flag pb N : ℕ) (l : List ℕ) (hl : l.length = len) :
    PT rzP [(a : ℤ), (len : ℤ), (V : ℤ), (flag : ℤ), (pb : ℤ), (N : ℤ)] (fun m => HeapAt m a (encL l))
      (encL (WiredScreen.resize (l.map (rzG flag pb N)) V)) (15 * V + 2) ((pb + N).size + 1) := by
  have h := pt_loop (L := [(a : ℤ), (len : ℤ), (V : ℤ), (flag : ℤ), (pb : ℤ), (N : ℤ)]) (.var 2)
    (by simp [Atom.WS]) rfl (C := V) (by simp [Atom.ev]) (hmono_heapAt a (encL l)).stable
    (body := rzB) (by simp [rzB, LProg.WS, Atom.WS]) (fun t => [((rzV len flag pb N l t : ℕ) : ℤ)])
    (fun _ => 13) ((pb + N).size + 1) (fun t _ => rzB_pt a len V flag pb N t l hl)
  exact pt_mono (pt_eq h (rz_out len V flag pb N l hl))
    (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) le_rfl

end FR

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
