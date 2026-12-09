import LinearQuerySynthesis.Consistency.UniformQGen.TW16.Vals
import LinearQuerySynthesis.Consistency.UniformQGen.TW4.Util
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Cards

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `runP k s l`: a loop writing the run `s, s + 1, …, s + l - 1`; **`run_twin`** (work `2 + 5 l`).
* `twin_bind_val`: a binding whose value is a known number below `2^Bc` fills a `.val` slot.
* The cards of the terminal (`cTP_eq`: the parts of the pool) and the linear bounds of the chain's
  parameters (`rCh_le`, **`cTW_le`**: `cTW ≤ 5000 (n + p + 1)`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW16

open Exec Gen TW4

/-- The body of a run: `out (s + i)`. -/
def runB (k : ℕ) (sA : Atom) : LProg := .bind .add sA (.var k) (.out (.var (k + 1)))

/-- **A run** `s, s + 1, …, s + l - 1` (`s`, `l` the values of the atoms). -/
def runP (k : ℕ) (sA lA : Atom) : LProg := .loop lA (runB k sA)

theorem getD_snoc_eq {l : List ℤ} {x : ℤ} {i : ℕ} (h : i = l.length) : (l ++ [x]).getD i 0 = x := by
  subst h; simp

theorem flatMap_run (s l : ℕ) :
    (List.range l).flatMap (fun i : ℕ => [((s + i : ℕ) : ℤ)]) = encL (List.range' s l) := by
  rw [List.range'_eq_map_range]
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.map_append]
    simp [encL]

/-- **A run is a twin**: work `2 + 5 l`, at every width `Bc` with `s + l ≤ 2^Bc`. -/
theorem run_twin {k : ℕ} {pre : List ℤ → Mem → Prop} {sA lA : Atom} (hs : sA.WS k) (hl : lA.WS k)
    {s l Bc : ℕ} (hev : ∀ xs m, xs.length = k → pre xs m → sA.ev xs = (s : ℤ) ∧ lA.ev xs = (l : ℤ))
    (hkeep : ∀ xs m (i : ℕ), xs.length = k → pre xs m → pre xs ((runB k sA).run (xs ++ [(i : ℤ)]) m))
    (hfit : s + l ≤ 2 ^ Bc) :
    IsTwin (runP k sA lA) k pre (fun _ _ => encL (List.range' s l)) (fun _ => 2 + l * (3 + 2))
      (fun _ => Bc) := by
  have hb0 : IsTwin (LProg.out (.var (k + 1))) (k + 1 + 1) (fun _ _ => True)
      (fun ys _ => [(Atom.var (k + 1)).ev ys]) (fun _ => 2) (fun _ => Bc) :=
    isTwin_out (show k + 1 < k + 1 + 1 by omega) (fun _ _ _ => trivial)
  have hb : IsTwin (runB k sA) (k + 1)
      (fun ys m => ∃ xs : List ℤ, ∃ i : ℕ, ys = xs ++ [(i : ℤ)] ∧ xs.length = k ∧ pre xs m ∧ i < l)
      (fun ys _ => [(Atom.var (k + 1)).ev (ys ++ [Op.app .add (sA.ev ys) ((Atom.var k).ev ys)])])
      (fun _ => 3) (fun _ => Bc) :=
    hb0.bind .add (a := sA) (b := .var k) (atom_ws_mono (by omega) hs) (show k < k + 1 by omega) (fun _ _ _ _ => trivial) _ _
      (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ hp hBZ _ _ _ _ => by
        obtain ⟨xs, i, rfl, hk, hpx, hi⟩ := hp
        refine ⟨?_, hBZ⟩
        have e1 : sA.ev (xs ++ [(i : ℤ)]) = s := by
          rw [atom_ev_append hk hs]; exact (hev xs m hk hpx).1
        have e2 : (Atom.var k).ev (xs ++ [(i : ℤ)]) = i := getD_snoc_eq hk.symm
        rw [e1, e2]
        have h1 : s + i < 2 ^ Z :=
          lt_of_lt_of_le (by omega) (hfit.trans (Nat.pow_le_pow_right (by norm_num) hBZ))
        show ((s : ℤ) + (i : ℤ)).natAbs < 2 ^ Z
        rw [show ((s : ℤ) + (i : ℤ)) = ((s + i : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        exact h1)
  refine (IsTwin.loop hb lA hl (fun _ => l) (fun _ => 3)
    (fun xs m hk hp => by rw [(hev xs m hk hp).2]; simp)
    (fun xs m i hk hp hi => ⟨xs, i, rfl, hk, hp, hi⟩) (fun xs m i hk hp _ => hkeep xs m i hk hp)
    (fun _ _ _ _ _ _ => le_rfl) (fun _ => Bc) (fun _ _ _ _ _ _ => le_rfl)).mono
    (fun _ _ _ h => h) (fun xs m hk hp => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  rw [← flatMap_run]
  apply List.flatMap_congr
  intro i _
  have e1 : sA.ev (xs ++ [(i : ℤ)]) = s := by
    rw [atom_ev_append hk hs]; exact (hev xs m hk hp).1
  have e2 : (Atom.var k).ev (xs ++ [(i : ℤ)]) = i := getD_snoc_eq hk.symm
  show [((xs ++ [(i : ℤ)]) ++ [Op.app .add (sA.ev (xs ++ [(i : ℤ)])) ((Atom.var k).ev (xs ++ [(i : ℤ)]))]).getD
    (k + 1) 0] = _
  rw [getD_snoc_eq (by simp [hk]), e1, e2]
  push_cast
  rfl

/-- **A binding of a known number** below `2^Bc` fills a `.val` slot. -/
theorem twin_bind_val {k : ℕ} {Q : Prop} {S : List Slot} {out : List ℤ → Mem → List ℤ} {W Bc : ℕ}
    {body : LProg} (o : Op) {a b : Atom} {v : ℤ} (ha : a.WS k) (hb : b.WS k)
    (h : IsTwin body (k + 1) (fun ys m => Q ∧ SlotsOK (S ++ [.val v]) ys m) out (fun _ => W) (fun _ => Bc))
    (hv : ∀ ys m, ys.length = k → Q → SlotsOK S ys m → o.app (a.ev ys) (b.ev ys) = v)
    (hvb : v.natAbs < 2 ^ Bc) :
    IsTwin (.bind o a b body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ [o.app (a.ev ys) (b.ev ys)]) m) (fun _ => 1 + W) (fun _ => Bc) :=
  twin_bind_slot o ha hb h (fun ys m hl hq hs => hv ys m hl hq hs)
    (fun Z ys m hl hq hs hZ _ => by
      rw [hv ys m hl hq hs]; exact lt_of_lt_of_le hvb (Nat.pow_le_pow_right (by norm_num) hZ))

theorem natAbs_cast_lt {x B : ℕ} (h : x < 2 ^ B) : ((x : ℕ) : ℤ).natAbs < 2 ^ B := by
  rw [Int.natAbs_natCast]; exact h

/-- Two named values fix a two-slot environment. -/
theorem slotsOK_two {a b : ℤ} {ys : List ℤ} {m : Mem} :
    SlotsOK [.val a, .val b] ys m ↔ ys = [a, b] := by
  constructor
  · intro h
    match ys, h with
    | [x, y], ⟨h1, h2, _⟩ => rw [show x = a from h1, show y = b from h2]
  · rintro rfl; exact ⟨rfl, rfl, trivial⟩

theorem slotsOK_three {a b c : ℤ} {ys : List ℤ} {m : Mem} :
    SlotsOK [.val a, .val b, .val c] ys m ↔ ys = [a, b, c] := by
  constructor
  · intro h
    match ys, h with
    | [x, y, z], ⟨h1, h2, h3, _⟩ => rw [show x = a from h1, show y = b from h2, show z = c from h3]
  · rintro rfl; exact ⟨rfl, rfl, rfl, trivial⟩

end TW16

end LP

end IBC

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL NatW TwinLX TW11 PrepGW

noncomputable section

variable (n p : ℕ)

/-- The terminal pool. -/
def cTP : ℕ := Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

/-- **The parts of the terminal pool**: the preparation, the tag exchange, the binary exchange, the
port test, the rest. -/
theorem cTP_eq : cTP n p = cPrep n p + (cMix n p + (cBs n p + (cPt n p +
    (Enum.card (AtP (rCh n p)) + Enum.card (GvP (Prm.K₁ n p) (rCh n p)))))) := rfl

theorem rCh_le : rCh n p ≤ 3 * (n + p) + 127 := by
  have h : Nat.clog 2 (16384 * (n + p + 1)) ≤ n + p + 15 := by
    refine Nat.clog_le_of_le_pow ?_
    have h1 : n + p + 1 ≤ 2 ^ (n + p + 1) := Nat.lt_two_pow_self.le
    have e : 2 ^ (n + p + 15) = 16384 * 2 ^ (n + p + 1) := by
      rw [show n + p + 15 = 14 + (n + p + 1) by omega, pow_add]; norm_num
    rw [e]; exact Nat.mul_le_mul_left _ h1
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ _
  omega

/-- **The terminal wires are linear in `n + p`.** -/
theorem cTW_le : cTW n p ≤ 5000 * (n + p + 1) := by
  have hK := Elem.K₁_le_lin n p
  have hL := Elem.L_le_lin n p
  have hD := Elem.D_le_lin n p
  have hq : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  have hKh : Prm.Kh n p ≤ Prm.qQ n p + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hr := rCh_le n p
  rw [cTW, TNC.card_TWrX]
  simp only [TNC.twrxF, TNC.swxF, TNC.kwF]
  omega

theorem K_le_cTW : Prm.K₁ n p ≤ cTW n p := by rw [cTW_eq]; omega

theorem nW_le_cTW : nW n p ≤ cTW n p := by rw [cTW_eq]; omega

theorem cBs_eq : cBs n p = 22 * Prm.K₁ n p + 46 := by
  rw [cBs, TNC.card_LBsA]; rfl

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
