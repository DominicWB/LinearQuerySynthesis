import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G4Val

set_option autoImplicit false

/-! Supporting definitions and lemmas (`topH`, `gd_snoc`, `gd_lt`, `bitP_run`, `bitP_work`, `bitP_fits`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.RootTwin

open IBC IBC.LP IBC.LP.TW5

/-- The last heap cell. -/
def topH (m : Mem) : ℤ := m.heap.getD (m.heap.length - 1) 0

theorem gd_snoc {l : List ℤ} {x : ℤ} {i : ℕ} (h : l.length = i) : (l ++ [x]).getD i 0 = x := by
  subst h; simp

theorem gd_lt {l : List ℤ} {x : ℤ} {i : ℕ} (h : i < l.length) : (l ++ [x]).getD i 0 = l.getD i 0 :=
  getD_append_lt h

theorem bitP_run (ys : List ℤ) (hys : ys.length = 11) (m : Mem) :
    bitP.run ys m = ⟨m.buf ++ [topH m % 2, 0], m.heap ++ [topH m / 2]⟩ := by
  have h1 : ((m.heap.length : ℤ) - 1).toNat = m.heap.length - 1 := by omega
  simp [bitP, LProg.run, outsP, Atom.ev, Op.app, List.getD_eq_getElem?_getD, hys, h1, topH]

theorem bitP_work (ys : List ℤ) (m : Mem) : bitP.work ys m = 12 := by
  simp [bitP, LProg.work, outsP]

theorem bitP_fits (ys : List ℤ) (hys : ys.length = 11) (m : Mem) (Z : ℕ) (hL : 1 ≤ m.heap.length)
    (hM : MemB Z m) (h1 : m.buf.length + 2 < 2 ^ Z) (h2 : m.heap.length + 1 < 2 ^ Z) :
    bitP.Fits Z ys m := by
  have hu := getD_lt_of hM.2.1 (m.heap.length - 1)
  have hh := hM.2.2.2
  have hl1 : ((m.heap.length : ℤ) - 1).toNat = m.heap.length - 1 := by omega
  simp only [List.getD_eq_getElem?_getD] at hu
  simp [bitP, LProg.Fits, LProg.run, outsP, Atom.ev, Op.app, List.getD_eq_getElem?_getD, hys, hl1]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- **One bit**: from a heap whose last cell is `⌊y / 2^l⌋` (`y`, `l` at levels `9`, `10`). -/
theorem bit_twin : IsTwin bitP 11
    (fun ys m => 1 ≤ m.heap.length ∧ topH m = ys.getD 9 0 / 2 ^ (ys.getD 10 0).toNat)
    (fun ys _ => [ys.getD 9 0 / 2 ^ (ys.getD 10 0).toNat % 2, 0]) (fun _ => 12) (fun _ => 2) := by
  refine ofFits ?_ ?_ ?_ ?_ ?_
  · simp [bitP, LProg.WS, Atom.WS, outsP]
  · intro ys m hl hp
    rw [bitP_run ys hl, hp.2]
  · intro ys m _ _
    rw [bitP_work]
  · intro Z ys m hl hp _ _ hM h1 h2
    exact bitP_fits ys hl m Z hp.1 hM (by omega) (by omega)
  · intro _
    simp [bitP, LProg.lmax, Atom.lmax, outsP]

/-- **The bits of one word**: the heap's last cell is `y` (level `9`); `N` (level `4`) bits. -/
theorem bits_twin : IsTwin (.loop (av 4) bitP) 10
    (fun xs m => 1 ≤ m.heap.length ∧ topH m = xs.getD 9 0)
    (fun xs _ => bitsOf (xs.getD 4 0).toNat (xs.getD 9 0))
    (fun xs => 2 + 14 * (xs.getD 4 0).toNat) (fun _ => 2) := by
  refine TW5.loop (av 4) (by show 4 < 10; omega) bit_twin
    (fun xs _ i m' => 1 ≤ m'.heap.length ∧ topH m' = xs.getD 9 0 / 2 ^ i)
    (fun xs i => [xs.getD 9 0 / 2 ^ i % 2, 0]) ?_ ?_ ?_ ?_ ?_ rfl
  · intro xs m _ hp
    simpa using hp
  · intro xs m i m' hk _ _ hI
    have e9 : (xs ++ [(i : ℤ)]).getD 9 0 = xs.getD 9 0 := gd_lt (by omega)
    have e10 : (xs ++ [(i : ℤ)]).getD 10 0 = (i : ℤ) := gd_snoc hk
    refine ⟨⟨hI.1, by rw [e9, e10, Int.toNat_natCast]; exact hI.2⟩, by rw [e9, e10, Int.toNat_natCast], ?_⟩
    rw [bitP_run _ (by simp [hk])]
    refine ⟨by simp, ?_⟩
    simp only [topH, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have := hI.2
    simp only [topH] at this
    rw [this, Int.ediv_ediv_of_nonneg (by positivity), pow_succ]
  · intro xs m _ _
    rfl
  · intro xs m _ _
    simp [Finset.sum_const, Atom.ev]
    omega
  · intro _ _ _ _ _ _
    exact le_refl _

end LinearQuerySynthesis.RandomSubcubic.RootTwin
