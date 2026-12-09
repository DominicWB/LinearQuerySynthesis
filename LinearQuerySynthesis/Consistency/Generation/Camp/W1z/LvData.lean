import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Cells

set_option autoImplicit false

/-!
For `i < J n` the level's seven environments and eight offsets are read off three objects:

* `Vl n p i`: the 58 numbers `lvRE` at the atoms `aMr n p i`;
* `wR n p i`, `wI n p i`: the phase root at `qB n p i` bits after `K = e_*(L)` half-angle steps;
* `cfT n p i`: the coefficient table of `s_{i+1}` rows of `1 + L m` entries.

**`lvEnv_eq`**: environment `κ` is `envLZ` of the numbers at `enIx κ`, the integers at `ezIx κ` (of `Wv`, the
numbers followed by `wR - 2^q` and `wI`) and the table `tzF κ`. **`lvNum_eq`**: offset `j` is number `offIx j`.
**`Vl_lt`**: every number is below `2 ^ Zae n p`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- The 58 numbers of level `i`. -/
def Vl (n p i : ℕ) : List ℕ := PrmC.lvRE.map (AE.eval (PrmC.aMr n p i))

/-- The bits of the phase root of level `i`. -/
def qB (n p i : ℕ) : ℕ := Exec.phaseBits (Prm.s n (i + 1)) (estar (Prm.L n p)) (Prm.Dτ n p + 5 * (i + 1))

/-- The phase root of level `i`. -/
def wR (n p i : ℕ) : ℤ := PhaseC.rootRe (qB n p i) (estar (Prm.L n p))
def wI (n p i : ℕ) : ℤ := PhaseC.rootIm (qB n p i) (estar (Prm.L n p))

/-- The coefficient table of level `i`. -/
def cfT (n p i : ℕ) : List ℕ :=
  (GenS.FieldC.coefTabC (modulus n) (modulus n).size (2 ^ ((modulus n).size - 1)) (Prm.L n p) (fieldDeg n)
    (estar (Prm.L n p)) (Prm.s n (i + 1)) (1 + Prm.L n p * fieldDeg n)).val

/-- The width of the numbers. -/
def Zae (n p : ℕ) : ℕ := 400 * Prm.Tb n p + 2

/-- The values of level `i`: the numbers, then `wR - 2^q` and `wI`. -/
def Wv (n p i k : ℕ) : ℤ :=
  if k < 58 then (((Vl n p i).getD k 0 : ℕ) : ℤ)
  else if k = 58 then wR n p i - (((Vl n p i).getD 52 0 : ℕ) : ℤ) else wI n p i

/-- The numbers of each environment. -/
def enIx : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | 1 => [12, 13, 14]
  | 2 => [15, 16, 17, 18]
  | 3 => [19, 20, 21, 22, 23]
  | 4 => [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
  | 5 => [36, 37, 38, 39, 40]
  | _ => [43, 44, 42, 41, 33]

/-- The integers of each environment (indices of `Wv`). -/
def ezIx : ℕ → List ℕ
  | 0 => [46, 47, 48, 49, 50]
  | 2 => [51, 52, 58, 59]
  | 4 => [53, 54, 55]
  | 5 => [53]
  | _ => []

/-- The integer tables of each environment. -/
def tzF : ℕ → List ℕ → ℕ → ℕ → ℤ
  | 2, cf => fun t j => if t = 0 then ((cf.getD j 0 : ℕ) : ℤ) else 0
  | _, _ => fun _ _ => 0

/-- The numbers of the eight offsets. -/
def offIx : ℕ → ℕ
  | 0 => 44
  | 1 => 45
  | 2 => 57
  | 3 => 13
  | 4 => 42
  | 5 => 12
  | 6 => 41
  | _ => 31

theorem ds_eq {n p i : ℕ} (hi : i < Prm.J n) :
    (PrmC.lvDs n p).getD i ([], (0, 0), []) = (Vl n p i, (wR n p i, wI n p i), cfT n p i) :=
  PrmC.lvDs_get n p hi

theorem lv_eq {n p i : ℕ} (hi : i < Prm.J n) :
    (PrmC.chEnvsOf (PrmC.lvDs n p)).lv i = PrmC.lvEnvsOf (Vl n p i) (wR n p i) (wI n p i) (cfT n p i) := by
  unfold PrmC.chEnvsOf; dsimp only; rw [ds_eq hi]

theorem ead_eq {n p i : ℕ} (hi : i < Prm.J n) :
    (PrmC.chEnvsOf (PrmC.lvDs n p)).Ead i = GenS.envLZ [(Vl n p i).getD 43 0, (Vl n p i).getD 44 0,
      (Vl n p i).getD 42 0, (Vl n p i).getD 41 0, (Vl n p i).getD 33 0] [] fun _ _ => 0 := by
  unfold PrmC.chEnvsOf; dsimp only; rw [ds_eq hi]

/-- **The seven environments of a level, explicitly.** -/
theorem lvEnv_eq {n p i : ℕ} (hi : i < Prm.J n) {κ : ℕ} (hκ : κ < 7) :
    W1k.lvEnv n p i κ = GenS.envLZ ((enIx κ).map fun k => (Vl n p i).getD k 0) ((ezIx κ).map (Wv n p i))
      (tzF κ (cfT n p i)) := by
  interval_cases κ
  · simp only [W1k.lvEnv, lv_eq hi]; rfl
  · simp only [W1k.lvEnv, lv_eq hi]; rfl
  · simp only [W1k.lvEnv, lv_eq hi]; rfl
  · simp only [W1k.lvEnv, lv_eq hi]; rfl
  · simp only [W1k.lvEnv, lv_eq hi]; rfl
  · simp only [W1k.lvEnv, lv_eq hi]; rfl
  · simp only [W1k.lvEnv, ead_eq hi]; rfl

/-- **The eight offsets of a level, explicitly.** -/
theorem lvNum_eq {n p i : ℕ} (hi : i < Prm.J n) {j : ℕ} (hj : j < 8) :
    W1k.lvNum n p i j = (Vl n p i).getD (offIx j) 0 := by
  have hinC : (PrmC.chEnvsOf (PrmC.lvDs n p)).inC (i + 1) = (Vl n p i).getD 45 0 := by
    unfold PrmC.chEnvsOf; dsimp only; rw [Nat.add_sub_cancel, ds_eq hi]
  interval_cases j
  · simp only [W1k.lvNum]; unfold PrmC.chEnvsOf; dsimp only; rw [ds_eq hi]; rfl
  · simp only [W1k.lvNum]; rw [hinC]; rfl
  · simp only [W1k.lvNum]; unfold PrmC.chEnvsOf; dsimp only; rw [ds_eq hi]; rfl
  · simp only [W1k.lvNum, lv_eq hi]; rfl
  · simp only [W1k.lvNum, lv_eq hi]; rfl
  · simp only [W1k.lvNum, lv_eq hi]; rfl
  · simp only [W1k.lvNum, lv_eq hi]; rfl
  · simp only [W1k.lvNum, lv_eq hi]; rfl

theorem le_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr Max.max 0
  | [], _, h => by simp at h
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; exact le_max_left _ _
    · exact (le_foldr_max l x h).trans (le_max_right _ _)

/-- **Every number of a level is below `2 ^ Zae`.** -/
theorem Vl_lt {n p i : ℕ} (hi : i ≤ Prm.J n) (k : ℕ) : (Vl n p i).getD k 0 < 2 ^ Zae n p := by
  have hZ : 2 ≤ Zae n p := by unfold Zae; omega
  by_cases hk : k < PrmC.lvRE.length
  · unfold Vl
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    have hm : PrmC.lvRE[k] ∈ PrmC.lvRE := List.getElem_mem _
    have hwf : PrmC.lvRE[k].wf 1 PrmC.caM = true := List.all_eq_true.1 PrmC.lvRE_wf _ hm
    have hmx : PrmC.lvRE[k].mx PrmC.caM ≤ 400 :=
      (le_foldr_max _ _ (List.mem_map_of_mem hm)).trans PrmC.lvRE_mx
    have hT : 1 ≤ Prm.Tb n p := by unfold Prm.Tb; omega
    have hL := AE.lt_of_static hT (PrmC.atomsMr n p hi) (by decide : (1 : ℕ) < AE.dInf) _ hwf hmx
    rw [pow_one] at hL
    exact AE.lt_of_Lt hZ _ hL
  · rw [List.getD_eq_default _ _ (by unfold Vl; simp; omega)]
    exact Nat.two_pow_pos _

end W1z

end IBC

end LinearQuerySynthesis

