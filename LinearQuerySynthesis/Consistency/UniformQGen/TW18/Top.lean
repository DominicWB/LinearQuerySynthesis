import LinearQuerySynthesis.Consistency.UniformQGen.TW18.One

set_option autoImplicit false

/-!
* `prefBTw`: after the scalar vector `prmV n p` is copied to the heap (address `h`), `prefB` reads
 `r = rCh n p` (cell `h + 6`) and `e_* = estar (Prm.L n p)` (cell `h + 10`) and runs `oneP` for
 `j < e_*`: the output is `encC (prefN r L ab (fun q => o + num q))` (`encC_prefN`).
* `prefTw`: `prefP TP` for any twin `TP` of `prmV` (work `CP (n + p + 1)^jP`).
* `rCh_succ_le`, `estar_le`, `Wone_le`: the polynomial bounds (`N = n + p + o + 1`).
* **`pref_twin_strong`**: the row with work `C (n + p + o + 1)^j` (no per-entry term), from the target `prmV_twin`.
-/

namespace LinearQuerySynthesis

namespace TW18

open IBC IBC.LP TwinRC Elem Elem.GenQ
open Refined Refined.RS Refined.RS.GenA2

theorem prmV_length' (n p : ℕ) : (prmV n p).length = 28 := rfl

theorem prmV_r (n p : ℕ) : (prmV n p).getD 6 0 = (rCh n p : ℤ) := rfl

theorem prmV_E (n p : ℕ) : (prmV n p).getD 10 0 = (estar (Prm.L n p) : ℤ) := rfl

/-- The environment of `prefB` after its binders (level `9`). -/
def env9 (n p o a h : ℕ) : List ℤ :=
  [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ), 28, ((h + 28 : ℕ) : ℤ), (h : ℤ), (h : ℤ) + 6, (h : ℤ) + 10]

/-- The work bound of `prefB`. -/
def Wpref (n p o : ℕ) : ℕ :=
  2 + (2 + (2 + (2 + estar (Prm.L n p) * (Wone o (rCh n p) (estar (Prm.L n p)) + 2))))

section Top

variable (n p o a : ℕ)

/-- **The loop over the reference qubits**, after `prmV n p` is on the heap at `h`. -/
theorem prefBTw : IsTwin prefB 7
    (fun ys m => ∃ h : ℕ, ys = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ), 28, ((h + 28 : ℕ) : ℤ), (h : ℤ)] ∧
      HeapAt m h (prmV n p) ∧ HeapAt m a (encAB (abE (rCh n p) (estar (Prm.L n p)))))
    (fun _ _ => encC (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)))
    (fun _ => Wpref n p o) (fun _ => 16) := by
  set r := rCh n p with hr
  set L := Prm.L n p with hL
  set ab := abE r (estar L) with hab
  have hBody := (oneTw o a r L ab).callT (d := 12) (args := [V 2, V 3, V 9, V 10, V 11]) rfl
    (by simp [Atom.WS])
    (fun ys m => ∃ (i h : ℕ), i < estar L ∧ ys = env9 n p o a h ++ [(r : ℤ), (estar L : ℤ), (i : ℤ)] ∧
      HeapAt m a (encAB ab))
    (by rintro ys m - ⟨i, h, hi, rfl, hH⟩; exact ⟨⟨i, hi⟩, rfl, hH⟩)
    (fun _ => Wone o r (estar L)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have hLoop := IsTwin.loop
    (pre := fun ys m => ∃ h : ℕ, ys = env9 n p o a h ++ [(r : ℤ), (estar L : ℤ)] ∧ HeapAt m a (encAB ab))
    hBody (V 10) (show 10 < 11 by omega) (fun _ => estar L) (fun _ => Wone o r (estar L))
    (by rintro xs m - ⟨h, rfl, -⟩; simp [env9])
    (by rintro xs m i - ⟨h, rfl, hH⟩ hi; exact ⟨i, h, hi, by simp [env9], hH⟩)
    (by rintro xs m i - ⟨h, rfl, hH⟩ -; exact ⟨h, rfl, TW5.heapAt_run hH _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 16) (fun _ _ _ _ _ _ => le_refl _)
  have h10 := hLoop.hget (k := 10) (a := V 8) (by simp [Atom.WS])
    (pre := fun ys m => ∃ h : ℕ, ys = env9 n p o a h ++ [(r : ℤ)] ∧ HeapAt m h (prmV n p) ∧
      HeapAt m a (encAB ab))
    (by
      rintro ys m - ⟨h, rfl, hP, hH⟩
      refine ⟨h, ?_, hH⟩
      have hv : ((V 8).ev (env9 n p o a h ++ [(r : ℤ)])).toNat = h + 10 := by simp [env9]; omega
      rw [hv, hP.2 10 (by rw [prmV_length']; norm_num), prmV_E]
      rfl)
    (fun _ => 2 + (2 + estar L * (Wone o r (estar L) + 2))) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨h, rfl, hP, -⟩ hB - - - -
      refine ⟨?_, hB⟩
      have hv : ((V 8).ev (env9 n p o a h ++ [(r : ℤ)])).toNat = h + 10 := by simp [env9]; omega
      rw [hv]
      have := hP.1
      rw [prmV_length'] at this
      omega)
  have h9 := h10.hget (k := 9) (a := V 7) (by simp [Atom.WS])
    (pre := fun ys m => ∃ h : ℕ, ys = env9 n p o a h ∧ HeapAt m h (prmV n p) ∧ HeapAt m a (encAB ab))
    (by
      rintro ys m - ⟨h, rfl, hP, hH⟩
      refine ⟨h, ?_, hP, hH⟩
      have hv : ((V 7).ev (env9 n p o a h)).toNat = h + 6 := by simp [env9]; omega
      rw [hv, hP.2 6 (by rw [prmV_length']; norm_num), prmV_r])
    (fun _ => 2 + (2 + (2 + estar L * (Wone o r (estar L) + 2)))) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨h, rfl, hP, -⟩ hB - - - -
      refine ⟨?_, hB⟩
      have hv : ((V 7).ev (env9 n p o a h)).toNat = h + 6 := by simp [env9]; omega
      rw [hv]
      have := hP.1
      rw [prmV_length'] at this
      omega)
  have hLet := IsTwin.lets prefL (k := 7) h9
    (pre := fun ys m => ∃ h : ℕ, ys = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ), 28, ((h + 28 : ℕ) : ℤ), (h : ℤ)] ∧
      HeapAt m h (prmV n p) ∧ HeapAt m a (encAB ab))
    (by simp [prefL, LetsWS, Atom.WS]) (by rintro xs m - ⟨h, rfl, hP, hH⟩; exact ⟨h, rfl, hP, hH⟩)
    (fun _ => Wpref n p o) (fun _ => 16) (by intro _ _ _ _; exact le_of_eq rfl)
    (by
      rintro Z xs m - ⟨h, rfl, hP, -⟩ hB - hM - -
      refine ⟨?_, hB⟩
      have := hP.1
      rw [prmV_length'] at this
      have hM' := hM.2.2.2
      show ∀ w ∈ [(h : ℤ) + 6, (h : ℤ) + 10], w.natAbs < 2 ^ Z
      intro w hw
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl <;> omega)
  refine hLet.mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - ⟨h, rfl, -, -⟩
  rw [encC_prefN]
  rfl

/-- **The row, from any twin `TP` of `prmV`.** -/
theorem prefTw {TP : LProg} {CP jP : ℕ}
    (hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))) :
    IsTwin (prefP TP) 4
      (fun xs m => xs = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAB (abE (rCh n p) (estar (Prm.L n p)))))
      (fun _ _ => encC (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)))
      (fun _ => CP * (n + p + 1) ^ jP + 7 * 28 + Wpref n p o + 10) (fun _ => max (CP * (n + p + 1)) 16) := by
  have hT := (hP n p).callT (d := 4) (args := [V 0, V 1]) rfl (by simp [Atom.WS])
    (fun xs m => xs = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ)] ∧
      HeapAt m a (encAB (abE (rCh n p) (estar (Prm.L n p)))))
    (by rintro xs m - ⟨rfl, -⟩; rfl) (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  exact IsTwin.mat hT (prefBTw n p o a)
    (by
      rintro xs m - ⟨rfl, hH⟩
      exact ⟨((TP.call 2 4 [V 0, V 1]).run [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ)] m).heap.length, rfl,
        heapAt_matNew _ _ _, heapAt_matOld hH _⟩)
    _ _ (by rintro xs m - -; simp only [prmV_length']; omega) (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)

end Top

/-! ### Polynomial bounds -/

theorem clog_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem rCh_succ_le (n p : ℕ) : rCh n p + 1 ≤ 128 * (n + p + 1) := by
  have h : Nat.clog 2 (16384 * (n + p + 1)) ≤ 14 + (n + p + 1) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := (Nat.lt_two_pow_self (n := n + p + 1)).le
    have e : (2 : ℕ) ^ 14 = 16384 := by norm_num
    rw [e]
    omega
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) + 1 ≤ _
  omega

theorem estar_le (n p : ℕ) : estar (Prm.L n p) ≤ 400 * (n + p + 1) := by
  have hJ := Prm.J_le n
  have hc : Prm.cJ n ≤ Prm.J n + 1 := clog_le_self _
  have hL : Prm.L n p ≤ p + 10 + Prm.cJ n := by unfold Prm.L; omega
  have hE : estar (Prm.L n p) ≤ 2 * Prm.L n p + 1 := clog_le_self _
  omega

theorem Wone_le {o r E N : ℕ} (hN : 1 ≤ N) (ho : o ≤ N) (hr : r + 1 ≤ 128 * N) (hE : E ≤ 400 * N) :
    Wone o r E ≤ 33554432 * N ^ 2 := by
  have p1 : (r + 1) * (o + (9 * E + 1) + 2 * r + 52) ≤ (128 * N) * (3910 * N) := Nat.mul_le_mul hr (by omega)
  have p2 : (2 * r + 4) * (o + (9 * E + 1) + 2 * r + 9) ≤ (260 * N) * (3867 * N) :=
    Nat.mul_le_mul (by omega) (by omega)
  have p3 : (10 * r + 13) * (o + (9 * E + 1) + 12 * r + 22) ≤ (1293 * N) * (5160 * N) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : (128 * N) * (3910 * N) = 500480 * N ^ 2 := by ring
  have e2 : (260 * N) * (3867 * N) = 1005420 * N ^ 2 := by ring
  have e3 : (1293 * N) * (5160 * N) = 6671880 * N ^ 2 := by ring
  have hNN : N ≤ N ^ 2 := by nlinarith
  simp only [Wone, WoneS, Wset, Wtab]
  omega

/-- **The row with work `C (n + p + o + 1)^j`** (no per-entry term), for every twin of `prmV`. -/
theorem prefTw_poly {TP : LProg} {CP jP : ℕ}
    (hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))) (n p o a : ℕ) :
    IsTwin (prefP TP) 4
      (fun xs m => xs = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAB (abE (rCh n p) (estar (Prm.L n p)))))
      (fun _ _ => encC (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)))
      (fun _ => (CP + 274877906944) * (n + p + o + 1) ^ (jP + 3)) (fun _ => (CP + 274877906944) * (n + p + 1)) := by
  refine (prefTw n p o a hP).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_)
  · set N := n + p + o + 1 with hN
    have hN1 : 1 ≤ N := by omega
    have hW := Wone_le (o := o) (r := rCh n p) (E := estar (Prm.L n p)) hN1 (by omega)
      ((rCh_succ_le n p).trans (by omega)) ((estar_le n p).trans (by omega))
    have hE := (estar_le n p).trans (show 400 * (n + p + 1) ≤ 400 * N by omega)
    have hEW : estar (Prm.L n p) * (Wone o (rCh n p) (estar (Prm.L n p)) + 2) ≤
        (400 * N) * (33554432 * N ^ 2 + 2) := Nat.mul_le_mul hE (by omega)
    have e : (400 * N) * (33554432 * N ^ 2 + 2) = 13421772800 * N ^ 3 + 800 * N := by ring
    have hN3 : N ≤ N ^ 3 := by nlinarith [Nat.one_le_pow 2 N hN1]
    have hN3' : N ^ 3 ≤ N ^ (jP + 3) := Nat.pow_le_pow_right hN1 (by omega)
    have hP1 : CP * (n + p + 1) ^ jP ≤ CP * N ^ (jP + 3) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) jP).trans (Nat.pow_le_pow_right hN1 (by omega)))
    have e2 : (CP + 274877906944) * N ^ (jP + 3) = CP * N ^ (jP + 3) + 274877906944 * N ^ (jP + 3) := by ring
    simp only [Wpref]
    omega
  · exact max_le (Nat.mul_le_mul_right _ (by omega)) (by nlinarith)

end TW18

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP
open Elem Elem.GenQ

/--  **Row T-pref, stronger form**: work `C (n + p + o + 1)^j` without the per-entry term. -/
theorem pref_twin_strong : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (o a : ℕ),
    IsTwin T 4 (fun xs m => xs = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAB (abE (rCh n p) (estar (Prm.L n p)))))
      (fun _ _ => encC (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)))
      (fun _ => C * (n + p + o + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨TP, CP, jP, hP⟩ := prmV_twin
  exact ⟨TW18.prefP TP, CP + 274877906944, jP + 3, fun n p o a => TW18.prefTw_poly hP n p o a⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis
