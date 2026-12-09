import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcWrap3
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP2
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.PmPoly

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
The program: the twin of `prmV` (TwinNum, called on `[n, p]`), copied to the heap (`IsTwin.mat`); the
body `ecBody` reads ten of its entries, computes the numbers of the chain, builds the table of full
rows (`buildP`) and runs `ecCore` over the entries.

Used: `prmV_twin` (TwinNum `IfaceP`, proved), `J_polyP`, `locW_polyP` (`PmPoly`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP
open Elem Elem.GenQ
open IBC.LP.TW5 Bin

theorem poly_lt_pow (C j x : ℕ) (hx : 1 ≤ x) : C * x ^ j < 2 ^ ((C + j + 1) * x) := by
  have h1 : C < 2 ^ (C * x) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right C hx))
  have h2 : x ^ j ≤ 2 ^ (x * j) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le j
  have h3 : 1 ≤ x ^ j := Nat.one_le_pow _ _ hx
  calc C * x ^ j < 2 ^ (C * x) * x ^ j := Nat.mul_lt_mul_of_pos_right h1 h3
    _ ≤ 2 ^ (C * x) * 2 ^ (x * j) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (C * x + x * j) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((C + j + 1) * x) := Nat.pow_le_pow_right two_pos (by nlinarith)

theorem isTwin_ex {P : LProg} {k : ℕ} {ι : Type} {L : ι → List ℤ} {Q : ι → Mem → Prop} {o : List ℤ}
    {W B : ℕ} (hL : ∀ i, (L i).length = k) (h : ∀ i, PT P (L i) (Q i) o W B) (i₀ : ι) :
    IsTwin P k (fun xs m => ∃ i, xs = L i ∧ Q i m) (fun _ _ => o) (fun _ => W) (fun _ => B) where
  ws := by have := (h i₀).ws; rwa [hL] at this
  run xs m _ := by rintro ⟨i, rfl, hq⟩; exact (h i).run _ m rfl ⟨rfl, hq⟩
  work xs m _ := by rintro ⟨i, rfl, hq⟩; exact (h i).work _ m rfl ⟨rfl, hq⟩
  fits Z xs m _ := by rintro ⟨i, rfl, hq⟩; exact (h i).fits Z _ m rfl ⟨rfl, hq⟩

theorem wBuild_eq (jW A nT : ℕ) : wBuild jW A nT = 30 + 8 * jW + 38 * nT + 24 * (nT * A) := by
  unfold wBuild wRow; ring

theorem sum_wEnt_le (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) :
    ((os.map (EOp.num num)).map (wEnt tgN (KE n p) (rowsE n p))).sum ≤
      64 * wszT ((ecompile (convE n p) os).map (EOp.num num)) + 124 * (AE n p * (os.map (EOp.num num)).length) := by
  rw [ec_num, ecompN_eq, wszT_flatMap]
  generalize os.map (EOp.num num) = nos
  induction nos with
  | nil => simp
  | cons o l ih =>
    have := wEnt_le tgN (KE n p) (cWE n p) (respE n p) (AE n p) (rowsE n p) (length_rowsE n p) o
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **T-ec, conditional on the three TwinNum interfaces it uses** (cited results as hypotheses):
the twin of `prmV`, and the polynomial bounds of `J` and of `locW`. -/
theorem ec_twin_of (hprm : NPTwin prmV)
    (hJpoly : ∃ C j : ℕ, ∀ n p : ℕ, Prm.J n ≤ C * (n + p + 1) ^ j)
    (hLpoly : ∃ C j : ℕ, ∀ n p : ℕ, OW.locW n p ≤ C * (n + p + 1) ^ j) :
    ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) (a : ℕ),
    IsTwin T 4 (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ), ((encNLU tgP (os.map (EOp.num num))).length : ℤ)] ∧ (HeapAt m a (encNLU tgP (os.map (EOp.num num)))))
      (fun _ _ => encNL (fun _ => 0) 1 ((ecompile (convE n p) os).map (EOp.num num)))
      (fun _ => 64 * wszT ((ecompile (convE n p) os).map (EOp.num num)) + C * (n + p + (encNLU tgP (os.map (EOp.num num))).length + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨T₀, C₀, j₀, hT₀⟩ := hprm
  obtain ⟨CJ, jJ, hJp⟩ := hJpoly
  obtain ⟨CL, jL, hLp⟩ := hLpoly
  set D := jJ + jL + j₀ + 1 with hD
  set M := CJ + CL + C₀ + 1 with hM
  refine ⟨matP 4 (shiftP (T₀.call 2 4 [v 0, v 1]) 4 1) ecBody, 4000 * (M * M) + 2 * (C₀ + j₀ + 1) + 11,
    2 * D + 1, fun n p os a => ?_⟩
  set Lin := (encNLU tgP (os.map (EOp.num num))).length with hLin
  set P := n + p + 1 with hP
  set Z₀ := (C₀ + j₀ + 1) * P with hZ₀
  have hP1 : 1 ≤ P := by omega
  -- the entries of `prmV` are below `2^Z₀`
  have hX : ∀ x ∈ prmV n p, x.natAbs < 2 ^ Z₀ := by
    have hW0 := poly_lt_pow C₀ j₀ P hP1
    have hfit := (hT₀ n p).fits Z₀ [(n : ℤ), (p : ℤ)] ⟨[], []⟩ rfl rfl
      (by rw [hZ₀]; nlinarith)
      (by
        intro x hx
        have hn : n < 2 ^ Z₀ := lt_of_lt_of_le (Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right two_pos (by rw [hZ₀]; nlinarith))
        have hp : p < 2 ^ Z₀ := lt_of_lt_of_le (Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right two_pos (by rw [hZ₀]; nlinarith))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simpa)
      ⟨by simp, by simp, by simp, by simp⟩ (by simpa using hW0) (by simpa using hW0)
    have hrun := (hT₀ n p).run [(n : ℤ), (p : ℤ)] ⟨[], []⟩ rfl rfl
    intro x hx
    have := hfit.2.1 x (by rw [hrun]; simpa using hx)
    exact this
  -- the twin of `prmV` called over `[n, p]`
  have hT₁ := call (hT₀ n p) [v 0, v 1] rfl (allWS_spec (d := 4) (as := [v 0, v 1]) (by decide))
    (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ), (Lin : ℤ)] ∧ HeapAt m a (encNLU tgP (os.map (EOp.num num))))
    (fun xs m _ hp => by rw [hp.1]; rfl)
  -- the body
  have hb := isTwin_ex (k := 7) (P := ecBody)
    (L := fun hl : ℕ => [(n : ℤ), (p : ℤ), (a : ℤ), ((encNLU (encT tgN) (os.map (EOp.num num))).length : ℤ), 28, ((hl + 28 : ℕ) : ℤ),
      (hl : ℤ)])
    (Q := fun hl m => HeapAt m a (encNLU (encT tgN) (os.map (EOp.num num))) ∧ HeapAt m hl (prmV n p)) (fun _ => rfl)
    (fun hl => ecBody_pt n p os a hl Z₀ hX) 0
  simp only [encT_tgN] at hb
  have hmat := IsTwin.mat hT₁ hb (fun xs m _ hp => by
      obtain ⟨rfl, hin⟩ := hp
      refine ⟨(T₀.call 2 4 [v 0, v 1]).run [(n : ℤ), (p : ℤ), (a : ℤ), (Lin : ℤ)] m |>.heap.length, ?_, ?_, ?_⟩
      · simp [matEnv, length_prmV, hLin]
      · exact heapAt_ext rfl (heapAt_run hin _ _)
      · exact heapAt_of_eq rfl rfl)
    (fun _ => 64 * wszT ((ecompile (convE n p) os).map (EOp.num num)) +
      (4000 * (M * M) + 2 * (C₀ + j₀ + 1) + 11) * (n + p + Lin + 1) ^ (2 * D + 1))
    (fun _ => (4000 * (M * M) + 2 * (C₀ + j₀ + 1) + 11) * (n + p + 1)) ?hW ?hB
  · exact hmat
  case hB =>
    intro xs m _ _
    constructor
    · rw [show argsLmax [v 0, v 1] = 0 from rfl, Nat.max_zero]; nlinarith
    · nlinarith
  case hW =>
    intro xs m _ _
    rw [length_prmV]
    set X := n + p + Lin + 1 with hX'
    set Y := X ^ D with hY
    have hX1 : 1 ≤ X := by omega
    have hPX : P ≤ X := by omega
    have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ hX1
    have hM1 : 1 ≤ M := by omega
    have pw : ∀ k, k ≤ D → P ^ k ≤ Y := fun k hk =>
      (Nat.pow_le_pow_left hPX k).trans (Nat.pow_le_pow_right hX1 hk)
    have f1 : Prm.J n ≤ M * Y := (hJp n p).trans (Nat.mul_le_mul (by omega) (pw jJ (by omega)))
    have f2 : OW.locW n p ≤ M * Y := (hLp n p).trans (Nat.mul_le_mul (by omega) (pw jL (by omega)))
    have f3 : C₀ * (n + p + 1) ^ j₀ ≤ M * Y := Nat.mul_le_mul (by omega) (pw j₀ (by omega))
    have f4 : OW.jW n ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
    have f6 : 1 ≤ M * Y := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hAE : AE n p = OW.jW n + 3 + OW.locW n p := rfl
    have hA5 : AE n p ≤ 5 * (M * Y) := by omega
    have hnT : 8 * (Prm.J n + 1) ≤ 16 * (M * Y) := by omega
    set Z := M * M * (Y * Y * X) with hZ
    have hMYZ : (M * Y) * (M * Y) ≤ Z :=
      calc (M * Y) * (M * Y) = (M * M * (Y * Y)) * 1 := by ring
        _ ≤ (M * M * (Y * Y)) * X := Nat.mul_le_mul_left _ hX1
        _ = Z := by rw [hZ]; ring
    have hMY1 : M * Y ≤ (M * Y) * (M * Y) := Nat.le_mul_self _
    have hXZ : X ≤ Z := by
      have h1 : 1 ≤ M * M * (Y * Y) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc X = 1 * X := (one_mul X).symm
        _ ≤ (M * M * (Y * Y)) * X := Nat.mul_le_mul_right X h1
        _ = Z := by rw [hZ]; ring
    have hMYX : (M * Y) * X ≤ Z := by
      rw [hZ]
      have h1 : M ≤ M * M := Nat.le_mul_self M
      have h2 : Y ≤ Y * Y := Nat.le_mul_self Y
      calc M * Y * X ≤ (M * M) * ((Y * Y) * X) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right X h2)
        _ = _ := by ring
    have f9 : 8 * (Prm.J n + 1) * AE n p ≤ 80 * Z := by
      have := Nat.mul_le_mul hnT hA5
      calc 8 * (Prm.J n + 1) * AE n p ≤ 16 * (M * Y) * (5 * (M * Y)) := this
        _ = 80 * ((M * Y) * (M * Y)) := by ring
        _ ≤ 80 * Z := Nat.mul_le_mul_left 80 hMYZ
    have f11 : (os.map (EOp.num num)).length ≤ Lin := by
      have := length_encNLU_ge tgP (os.map (EOp.num num)); omega
    have f10 : AE n p * (os.map (EOp.num num)).length ≤ 5 * Z := by
      have := Nat.mul_le_mul hA5 (f11.trans (by omega : Lin ≤ X))
      calc AE n p * (os.map (EOp.num num)).length ≤ 5 * (M * Y) * X := this
        _ = 5 * ((M * Y) * X) := by ring
        _ ≤ 5 * Z := Nat.mul_le_mul_left 5 hMYX
    have hsum := sum_wEnt_le n p os
    have hLin' : (encNLU (encT tgN) (os.map (EOp.num num))).length = Lin := by rw [encT_tgN]
    have hpow : 4000 * Z ≤ (4000 * (M * M) + 2 * (C₀ + j₀ + 1) + 11) * X ^ (2 * D + 1) := by
      have e : X ^ (2 * D + 1) = Y * Y * X := by rw [hY, ← pow_add, ← pow_succ]; ring_nf
      rw [e, hZ]
      calc 4000 * (M * M * (Y * Y * X)) = 4000 * (M * M) * (Y * Y * X) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    unfold wBody ecW
    rw [wBuild_eq, hLin']
    omega

/-- **Encoded-circuit twin (`ec_twin`)** assembled via `ec_twin_of` from `prmV_twin`, `J_poly_pf`, and `locW_poly_pf`. -/
theorem ec_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) (a : ℕ),
    IsTwin T 4 (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ), ((encNLU tgP (os.map (EOp.num num))).length : ℤ)] ∧ (HeapAt m a (encNLU tgP (os.map (EOp.num num)))))
      (fun _ _ => encNL (fun _ => 0) 1 ((ecompile (convE n p) os).map (EOp.num num)))
      (fun _ => 64 * wszT ((ecompile (convE n p) os).map (EOp.num num)) + C * (n + p + (encNLU tgP (os.map (EOp.num num))).length + 1) ^ j) (fun _ => C * (n + p + 1)) :=
  ec_twin_of prmV_twin J_poly_pf locW_poly_pf

end GenA2

end RS

end Refined

end LinearQuerySynthesis

