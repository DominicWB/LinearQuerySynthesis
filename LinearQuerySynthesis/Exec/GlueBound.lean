/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.Exec.WordCount

/-!
# Bounds of the counted glue

Every operation of the counted glue is a comparison, a sum, a product, a division with remainder or
a floor of natural numbers or rationals; one such operation on numbers of at most `Z` bits costs at
most `uN Z = 4 (2Z + 1)²` (`cN_le_uN`, `cQ_le_uN`). This file bounds the counted sums, interval
searches, lengths, codes and record words by their numbers of operations times `uN Z`, for any `Z`
bounding the sizes of the numbers that occur.
-/

namespace LinearQuerySynthesis

namespace Exec

theorem Cnt.val_mk {α : Type*} (a : α) (c : ℕ) : (Cnt.mk a c).val = a := rfl

theorem Cnt.cost_mk {α : Type*} (a : α) (c : ℕ) : (Cnt.mk a c).cost = c := rfl

theorem Zof_mono {M M' D D' : ℕ} (hM : M ≤ M') (hD : D ≤ D') : Zof M D ≤ Zof M' D' := by
  unfold Zof
  have h1 := Nat.size_le_size (Nat.mul_le_mul hM hD)
  have h2 := Nat.size_le_size hD
  omega

/-- The bound of one operation on numbers and rationals of at most `Z` bits. -/
def uN (Z : ℕ) : ℕ := 4 * (2 * Z + 1) ^ 2

theorem uN_mono {Z Z' : ℕ} (h : Z ≤ Z') : uN Z ≤ uN Z' := by unfold uN; gcongr

theorem cN_le_uN {a b Z : ℕ} (ha : a.size ≤ Z) (hb : b.size ≤ Z) : cN a b ≤ uN Z := by
  unfold cN uN; gcongr; omega

theorem cN_le_of {a b X Z : ℕ} (ha : a ≤ X) (hb : b ≤ X) (hX : X.size ≤ Z) : cN a b ≤ uN Z :=
  cN_le_uN ((Nat.size_le_size ha).trans hX) ((Nat.size_le_size hb).trans hX)

theorem cQ_le_uN {x y : ℚ} {Z : ℕ} (hx : szQ x ≤ Z) (hy : szQ y ≤ Z) : cQ x y ≤ uN Z := by
  unfold cQ uN; gcongr; omega

theorem cIdx_le_uN {d Z : ℕ} (h : d.size ≤ Z) : cIdx d ≤ uN Z := by
  unfold cIdx uN
  have : d.size + 1 ≤ (2 * Z + 1) ^ 2 := by nlinarith
  omega

theorem szQ_le_of {q : ℚ} {Dm Mm : ℕ} (hD : q.den ∣ Dm) (hDm : 0 < Dm) (hM : |q| ≤ Mm) :
    szQ q ≤ Zof Mm Dm :=
  szQ_le_Z hD dvd_rfl hDm (by rw [← Rat.cast_abs]; exact_mod_cast hM)

theorem dcost_le_uN (α : Type*) [Enum α] [CEnum α] {x Z : ℕ} (hx : x < Enum.card α)
    (hc : (Enum.card α).size ≤ Z) : CEnum.dcost α x ≤ CEnum.dsteps α * uN Z :=
  (CEnum.dcost_le (α := α) x hx).trans (Nat.mul_le_mul_left _ (cN_le_uN hc hc))

theorem ecost_le_uN {α : Type*} [Enum α] [CEnum α] (a : α) {Z : ℕ}
    (hc : (Enum.card α).size ≤ Z) : CEnum.ecost a ≤ CEnum.dsteps α * uN Z :=
  (CEnum.ecost_le a).trans (Nat.mul_le_mul_left _ (cN_le_uN hc hc))

/-! ### Codes -/

section Codes

variable (α : Type*) [Enum α] [CEnum α]

theorem enumCodeCost_le (K : ℕ) (a : α) {Z : ℕ} (hc : (Enum.card α).size ≤ Z) (hZ : 2 ≤ Z) :
    enumCodeCost α K a ≤ (CEnum.dsteps α + 2 * K) * uN Z := by
  unfold enumCodeCost natBitsCost
  have h1 := ecost_le_uN a hc
  have h2 : cN (Enum.card α) 2 ≤ uN Z := cN_le_uN hc (by rw [show (2 : ℕ).size = 2 from rfl]; omega)
  have h3 := Nat.mul_le_mul_left (2 * K) h2
  rw [add_mul]
  omega

theorem cN_one_le {Z : ℕ} (hZ : 2 ≤ Z) : cN 1 1 ≤ uN Z :=
  cN_le_uN (by rw [show (1 : ℕ).size = 1 from rfl]; omega)
    (by rw [show (1 : ℕ).size = 1 from rfl]; omega)

theorem zcodeCost_le (K : ℕ) (a₀ a : α) {Z : ℕ} (hc : (Enum.card α).size ≤ Z) (hZ : 2 ≤ Z) :
    zcodeCost α K a₀ a ≤ (2 * CEnum.dsteps α + 5 * K) * uN Z := by
  unfold zcodeCost
  have h1 := enumCodeCost_le α K a hc hZ
  have h2 := enumCodeCost_le α K a₀ hc hZ
  have h3 := Nat.mul_le_mul_left K (cN_one_le hZ)
  have e : (2 * CEnum.dsteps α + 5 * K) * uN Z =
      (CEnum.dsteps α + 2 * K) * uN Z + (CEnum.dsteps α + 2 * K) * uN Z + K * uN Z := by ring
  omega

theorem zdecCost_le (K : ℕ) (a₀ : α) (w : Fin K → ZMod 2) {Z : ℕ} (hc : (Enum.card α).size ≤ Z)
    (hK : K + 1 ≤ Z) (hZ : 2 ≤ Z) :
    zdecCost α K a₀ w ≤ (2 * CEnum.dsteps α + 5 * K + 1) * uN Z := by
  unfold zdecCost bitsNatCost
  have h1 := enumCodeCost_le α K a₀ hc hZ
  have h3 := Nat.mul_le_mul_left K (cN_one_le hZ)
  have hs : (2 ^ K).size ≤ Z := by rw [Nat.size_pow]; omega
  have h4 : cN (2 ^ K) 2 ≤ uN Z := cN_le_uN hs (by rw [show (2 : ℕ).size = 2 from rfl]; omega)
  have h5 := Nat.mul_le_mul_left (2 * K) h4
  have h6 : cN (2 ^ K) (Enum.card α) ≤ uN Z := cN_le_uN hs hc
  have h7 : (if bitsNat (w + enumCode α K a₀) < Enum.card α then
      CEnum.dcost α (bitsNat (w + enumCode α K a₀)) else 0) ≤ CEnum.dsteps α * uN Z := by
    split_ifs with h
    · exact dcost_le_uN α h hc
    · exact Nat.zero_le _
  have e : (2 * CEnum.dsteps α + 5 * K + 1) * uN Z =
      (CEnum.dsteps α + 2 * K) * uN Z + K * uN Z + 2 * K * uN Z + uN Z + CEnum.dsteps α * uN Z := by
    ring
  omega

end Codes

/-! ### Sums, searches and lengths -/

section Lengths

theorem sumNC_cost_le {X Z : ℕ} (hX : X.size ≤ Z) :
    ∀ (ls : List ℕ) (acc : ℕ), acc + ls.sum ≤ X → (sumNC ls acc).cost ≤ ls.length * uN Z
  | [], _, _ => by simp [sumNC]
  | l :: ls, acc, h => by
    simp only [sumNC, List.length_cons, List.sum_cons] at h ⊢
    have h1 := sumNC_cost_le hX ls (acc + l) (by omega)
    have h2 : cN acc l ≤ uN Z := cN_le_of (by omega) (by omega) hX
    rw [Nat.add_one_mul]
    omega

theorem scanC_snd_le (t : ℕ) : ∀ (ls : List ℕ) (j S : ℕ), (scanC t ls j S).val.2 ≤ S + ls.sum
  | [], j, S => by simp [scanC]
  | l :: ls, j, S => by
    simp only [scanC]
    split_ifs
    · simp
    · have := scanC_snd_le t ls (j + 1) (S + l)
      simp only [List.sum_cons]; omega

theorem scanC_cost_le {X Z : ℕ} (hX : X.size ≤ Z) (t : ℕ) (htX : t ≤ X) (h1 : 1 ≤ X) :
    ∀ (ls : List ℕ) (j S : ℕ), S + ls.sum ≤ X → j + ls.length ≤ X →
      (scanC t ls j S).cost ≤ ls.length * (3 * uN Z)
  | [], _, _, _, _ => by simp [scanC]
  | l :: ls, j, S, hS, hj => by
    simp only [List.length_cons, List.sum_cons] at hS hj
    have c1 : cN S l ≤ uN Z := cN_le_of (by omega) (by omega) hX
    have c2 : cN t (S + l) ≤ uN Z := cN_le_of htX (by omega) hX
    have c3 : cN j 1 ≤ uN Z := cN_le_of (by omega) h1 hX
    have ih := scanC_cost_le hX t htX h1 ls (j + 1) (S + l) (by omega) (by omega)
    simp only [scanC, List.length_cons]
    rw [Nat.add_one_mul]
    split_ifs <;> simp only <;> omega

theorem lensC_length (Q : ℕ) : ∀ (ms : List ℚ) (acc : ℚ), (lensC Q ms acc).val.length = ms.length
  | [], _ => rfl
  | m :: ms, acc => by simp [lensC, lensC_length Q ms (acc + m)]

theorem floor_mul_le {Q Mm : ℕ} {x : ℚ} (h : |x| ≤ Mm) : ⌊(Q : ℚ) * x⌋₊ ≤ Q * Mm := by
  apply Nat.floor_le_of_le
  have hx : x ≤ Mm := (le_abs_self x).trans h
  push_cast
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg Q)

theorem abs_sum_map_nonneg (ms : List ℚ) : 0 ≤ (ms.map fun m => |m|).sum :=
  List.sum_nonneg fun _ h => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 h
    exact abs_nonneg m

theorem lensC_le (Q Mm : ℕ) : ∀ (ms : List ℚ) (acc : ℚ),
    |acc| + (ms.map fun m => |m|).sum ≤ Mm → ∀ l ∈ (lensC Q ms acc).val, l ≤ Q * Mm
  | [], _, _ => by simp [lensC]
  | m :: ms, acc, h => by
    intro l hl
    simp only [lensC, List.mem_cons] at hl
    simp only [List.map_cons, List.sum_cons] at h
    have hr := abs_sum_map_nonneg ms
    have hm : |acc + m| ≤ Mm := by
      have := abs_add_le acc m; linarith [abs_nonneg m]
    rcases hl with rfl | hl
    · exact (Nat.sub_le _ _).trans (floor_mul_le hm)
    · exact lensC_le Q Mm ms (acc + m) (by have := abs_add_le acc m; linarith) l hl

theorem lensC_sum_le (Q Mm : ℕ) (ms : List ℚ) (acc : ℚ)
    (h : |acc| + (ms.map fun m => |m|).sum ≤ Mm) :
    (lensC Q ms acc).val.sum ≤ ms.length * (Q * Mm) := by
  rw [← lensC_length Q ms acc]
  exact List.sum_le_length_nsmul _ _ (lensC_le Q Mm ms acc h)

/-- **The cost of the lengths**: four operations per mass. -/
theorem lensC_cost_le (Q Dm Mm : ℕ) (hDm : 0 < Dm) (hMm : 1 ≤ Mm) :
    ∀ (ms : List ℚ) (acc : ℚ), acc.den ∣ Dm → (∀ m ∈ ms, m.den ∣ Dm) →
      |acc| + (ms.map fun m => |m|).sum ≤ Mm →
      (lensC Q ms acc).cost ≤ ms.length * (4 * uN (Zof ((Q + 1) * Mm) Dm))
  | [], _, _, _, _ => by simp [lensC]
  | m :: ms, acc, hacc, hms, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have hr := abs_sum_map_nonneg ms
    have hZm : Zof Mm Dm ≤ Zof ((Q + 1) * Mm) Dm := Zof_mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
    have hmd : m.den ∣ Dm := hms m (List.mem_cons_self ..)
    have hsd : (acc + m).den ∣ Dm := (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hacc hmd)
    have ha : |acc| ≤ Mm := by linarith [abs_nonneg m]
    have hm : |m| ≤ Mm := by linarith [abs_nonneg acc]
    have hs : |acc + m| ≤ Mm := by have := abs_add_le acc m; linarith
    have za := (szQ_le_of hacc hDm ha).trans hZm
    have zm := (szQ_le_of hmd hDm hm).trans hZm
    have zs := (szQ_le_of hsd hDm hs).trans hZm
    have hD1 : 1 ≤ Dm.size := Nat.size_pos.2 hDm
    have hQs : (Q : ℕ).size + 1 ≤ Zof ((Q + 1) * Mm) Dm := by
      have h1 : Q ≤ (Q + 1) * Mm * Dm :=
        ((Nat.le_succ Q).trans (Nat.le_mul_of_pos_right _ hMm)).trans (Nat.le_mul_of_pos_right _ hDm)
      have h2 := Nat.size_le_size h1
      unfold Zof; omega
    have zQ : szQ (Q : ℚ) ≤ Zof ((Q + 1) * Mm) Dm := by
      unfold szQ
      simp only [Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
      rw [show (1 : ℕ).size = 1 from rfl]; omega
    have hfl : ∀ x : ℚ, |x| ≤ Mm → (⌊(Q : ℚ) * x⌋₊).size ≤ Zof ((Q + 1) * Mm) Dm := fun x hx => by
      have h1 := Nat.size_le_size (floor_mul_le (Q := Q) hx)
      have h2 : Q * Mm ≤ (Q + 1) * Mm * Dm :=
        (Nat.mul_le_mul_right _ (Nat.le_succ Q)).trans (Nat.le_mul_of_pos_right _ hDm)
      have h3 := Nat.size_le_size h2
      unfold Zof; omega
    have c1 : cQ acc m ≤ uN (Zof ((Q + 1) * Mm) Dm) := cQ_le_uN za zm
    have c2 : cQ (Q : ℚ) (acc + m) ≤ uN (Zof ((Q + 1) * Mm) Dm) := cQ_le_uN zQ zs
    have c3 : cN ⌊(Q : ℚ) * (acc + m)⌋₊ ⌊(Q : ℚ) * acc⌋₊ ≤ uN (Zof ((Q + 1) * Mm) Dm) :=
      cN_le_uN (hfl _ hs) (hfl _ ha)
    have ih := lensC_cost_le Q Dm Mm hDm hMm ms (acc + m) hsd
      (fun x hx => hms x (List.mem_cons_of_mem _ hx)) (by have := abs_add_le acc m; linarith)
    simp only [lensC, List.length_cons]
    rw [Nat.add_one_mul ms.length]
    omega

end Lengths

/-! ### Record words -/

section Words

variable {X Tg : Type*} [Fintype X] [DecidableEq X] [Enum X] [CEnum X]

theorem getD_le_sum (ls : List ℕ) (j : ℕ) : ls.getD j 0 ≤ ls.sum := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ls[j]? with
  | none => simp
  | some a => simpa using List.le_sum_of_mem (List.mem_of_getElem? h)

theorem sum_take_le (ls : List ℕ) (j : ℕ) : (ls.take j).sum ≤ ls.sum := by
  have := List.sum_take_add_sum_drop ls j; omega

/-- **The cost of the counted first word**: `4` operations per length, a constant number of further
operations, the decoding of the label number and the code of the record, plus the phase residue
and the code of the label. -/
theorem wordR₁C_cost_le (K₁ K₂ Q B : ℕ) [NeZero B] {codeC : Tg → Cnt (Fin K₁ → ZMod 2)}
    {ls : List ℕ} {phC : X → Cnt ℕ} (lg : X → Tg) (t : Fin Q) {X0 Z Aph Acd : ℕ}
    (hX : X0.size ≤ Z) (hsum : ls.sum + Q + B + ls.length + 2 ≤ X0)
    (hcX : (Enum.card X).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z) (hZ : 2 ≤ Z)
    (hph : ∀ x, (phC x).cost ≤ Aph) (hphv : ∀ x, (phC x).val < B)
    (hcd : ∀ g, (codeC g).cost ≤ Acd) :
    (wordR₁C K₁ K₂ Q B codeC ls phC lg t).cost ≤
      (4 * ls.length + 4 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z +
        Aph + Acd := by
  have c0 := sumNC_cost_le hX ls 0 (by omega)
  have c1 : cN (sumNC ls 0).val Q ≤ uN Z := cN_le_of (by rw [sumNC_val]; omega) (by omega) hX
  have ht : (t : ℕ) ≤ X0 := by have := t.2; omega
  have c2 := scanC_cost_le hX (t : ℕ) ht (by omega) ls 0 0 (by omega) (by omega)
  have hS := scanC_snd_le (t : ℕ) ls 0 0
  have hg := getD_le_sum ls (scanC (t : ℕ) ls 0 0).val.1
  have c3 : cN (scanC (t : ℕ) ls 0 0).val.2 (Q + 1) ≤ uN Z := cN_le_of (by omega) (by omega) hX
  have c4 : cN (ls.getD (scanC (t : ℕ) ls 0 0).val.1 0) (Q + 1) ≤ uN Z :=
    cN_le_of (by omega) (by omega) hX
  have e : (4 * ls.length + 4 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z =
      ls.length * uN Z + uN Z + ls.length * (3 * uN Z) + CEnum.dsteps X * uN Z + uN Z + uN Z +
        uN Z + (CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z := by ring
  unfold wordR₁C
  dsimp only
  split_ifs with h1 h2
  · have c5 := dcost_le_uN X h2 hcX
    have c6 : cN (phC (Enum.equiv.symm ⟨_, h2⟩)).val B ≤ uN Z := by
      have := hphv (Enum.equiv.symm ⟨_, h2⟩)
      exact cN_le_of (X := X0) (by omega) (by omega) hX
    have c7 := enumCodeCost_le (RecT Q B) K₂ (Fin.ofNat (Q + 1) (scanC (t : ℕ) ls 0 0).val.2,
      Fin.ofNat (Q + 1) (ls.getD (scanC (t : ℕ) ls 0 0).val.1 0),
      Fin.ofNat B (phC (Enum.equiv.symm ⟨_, h2⟩)).val) hcR hZ
    have c8 := hph (Enum.equiv.symm ⟨_, h2⟩)
    have c9 := hcd (lg (Enum.equiv.symm ⟨_, h2⟩))
    rw [Cnt.cost_mk]
    omega
  · rw [Cnt.cost_mk]; omega
  · rw [Cnt.cost_mk]; omega

/-- **The cost of the counted second word.** -/
theorem wordR₂C_cost_le (K₁ K₂ Q B : ℕ) [NeZero B] {decC : (Fin K₁ → ZMod 2) → Cnt X}
    {ls : List ℕ} {phC : X → Cnt ℕ} (lb : Fin K₁ → ZMod 2) {X0 Z Aph Adec : ℕ}
    (hX : X0.size ≤ Z) (hsum : ls.sum + Q + B + 2 ≤ X0)
    (hcX : (Enum.card X).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z) (hZ : 2 ≤ Z)
    (hph : ∀ x, (phC x).cost ≤ Aph) (hphv : ∀ x, (phC x).val < B)
    (hdec : ∀ w, (decC w).cost ≤ Adec) :
    (wordR₂C K₁ K₂ Q B decC ls phC lb).cost ≤
      (ls.length + 3 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z +
        Aph + Adec := by
  unfold wordR₂C
  dsimp only
  rw [Cnt.cost_mk]
  have key : ∀ (x : Cnt X) (j : ℕ), x = decC lb →
      x.cost + CEnum.ecost x.val + (sumNC (ls.take j) 0).cost + (phC x.val).cost +
        cN (sumNC (ls.take j) 0).val (Q + 1) + cN (ls.getD j 0) (Q + 1) + cN (phC x.val).val B +
        enumCodeCost (RecT Q B) K₂ (Fin.ofNat (Q + 1) (sumNC (ls.take j) 0).val,
          Fin.ofNat (Q + 1) (ls.getD j 0), Fin.ofNat B (phC x.val).val) ≤
      (ls.length + 3 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z + Aph + Adec := by
    intro x j hx
    have hl : (ls.take j).length ≤ ls.length := List.length_take_le' _ _
    have hts := sum_take_le ls j
    have c0 := sumNC_cost_le hX (ls.take j) 0 (by omega)
    have c0' := Nat.mul_le_mul_right (uN Z) hl
    have c1 := ecost_le_uN x.val hcX
    have hS : (sumNC (ls.take j) 0).val ≤ X0 := by rw [sumNC_val]; omega
    have c2 : cN (sumNC (ls.take j) 0).val (Q + 1) ≤ uN Z := cN_le_of hS (by omega) hX
    have hg := getD_le_sum ls j
    have c3 : cN (ls.getD j 0) (Q + 1) ≤ uN Z := cN_le_of (X := X0) (by omega) (by omega) hX
    have c4 : cN (phC x.val).val B ≤ uN Z := by
      have := hphv x.val
      exact cN_le_of (X := X0) (by omega) (by omega) hX
    have c5 := enumCodeCost_le (RecT Q B) K₂ (Fin.ofNat (Q + 1) (sumNC (ls.take j) 0).val,
      Fin.ofNat (Q + 1) (ls.getD j 0), Fin.ofNat B (phC x.val).val) hcR hZ
    have c6 := hph x.val
    have c7 := hdec lb
    rw [← hx] at c7
    have e : (ls.length + 3 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z =
        ls.length * uN Z + CEnum.dsteps X * uN Z + uN Z + uN Z + uN Z +
          (CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z := by ring
    omega
  exact key _ _ rfl

end Words


/-! ### Words of mass records -/

section MassWords

theorem labels_length (α : Type*) [Enum α] : (Enum.labels α).length = Enum.card α := by
  simp [Enum.labels]

theorem abs_sum_le' : ∀ (l : List ℚ), |l.sum| ≤ (l.map fun x => |x|).sum
  | [] => by simp
  | x :: l => by
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le _ _).trans (by linarith [abs_sum_le' l])

theorem den_sum_dvd {Dm : ℕ} : ∀ (l : List ℚ), (∀ x ∈ l, x.den ∣ Dm) → l.sum.den ∣ Dm
  | [], _ => by simp
  | x :: l, h => by
    rw [List.sum_cons]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h x (List.mem_cons_self ..))
      (den_sum_dvd l fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumQC_cost_le {Dm Mm Z : ℕ} (hDm : 0 < Dm) (hZ : Zof Mm Dm ≤ Z) :
    ∀ (l : List ℚ) (acc : ℚ), acc.den ∣ Dm → (∀ x ∈ l, x.den ∣ Dm) →
      |acc| + (l.map fun x => |x|).sum ≤ Mm → (sumQC l acc).cost ≤ l.length * uN Z
  | [], _, _, _, _ => by simp [sumQC]
  | x :: l, acc, hacc, hl, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have hr := abs_sum_map_nonneg l
    have hxd : x.den ∣ Dm := hl x (List.mem_cons_self ..)
    have hsd : (acc + x).den ∣ Dm := (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hacc hxd)
    have ha : |acc| ≤ Mm := by linarith [abs_nonneg x]
    have hx : |x| ≤ Mm := by linarith [abs_nonneg acc]
    have c1 : cQ acc x ≤ uN Z :=
      cQ_le_uN ((szQ_le_of hacc hDm ha).trans hZ) ((szQ_le_of hxd hDm hx).trans hZ)
    have ih := sumQC_cost_le hDm hZ l (acc + x) hsd (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (by have := abs_add_le acc x; linarith)
    simp only [sumQC, List.length_cons]
    rw [Nat.add_one_mul l.length]
    omega

variable {ι X Tg : Type*} [Fintype ι] [DecidableEq ι] [Enum ι] [CEnum ι]
  [Fintype X] [DecidableEq X] [Enum X] [CEnum X]

theorem map_labels_facts {massC : X → Cnt ℚ} {Dm A : ℕ}
    (hmd : ∀ i, ((massC i).val).den ∣ Dm) (hma : ∀ i, |(massC i).val| ≤ A) :
    (∀ x ∈ (Enum.labels X).map (fun i => (massC i).val), x.den ∣ Dm) ∧
      (((Enum.labels X).map (fun i => (massC i).val)).map fun x => |x|).sum ≤ Enum.card X * A := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hmd i
  · have := List.sum_le_length_nsmul (((Enum.labels X).map (fun i => (massC i).val)).map fun x => |x|)
      (A : ℚ) (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact hma i)
    simpa [labels_length] using this

/-- The facts on the masses of `ampMassC` used by the bounds. -/
theorem ampMassC_facts {massC : ι → Cnt ℚ} {Dm A : ℕ}
    (hmd : ∀ i, ((massC i).val).den ∣ Dm) (hma : ∀ i, |(massC i).val| ≤ A) :
    (∀ x ∈ (ampMassC massC).val, x.den ∣ Dm) ∧
      ((ampMassC massC).val.map fun x => |x|).sum ≤ 2 * Enum.card ι * A + 1 ∧
      (ampMassC massC).val.length = Enum.card ι + 1 ∧
      (sumQC ((Enum.labels ι).map fun i => (massC i).val) 0).val.den ∣ Dm ∧
      |(sumQC ((Enum.labels ι).map fun i => (massC i).val) 0).val| ≤ Enum.card ι * A := by
  obtain ⟨hld, hls⟩ := map_labels_facts (X := ι) hmd hma
  have hS : (sumQC ((Enum.labels ι).map fun i => (massC i).val) 0).val =
      ((Enum.labels ι).map fun i => (massC i).val).sum := by rw [sumQC_val, zero_add]
  have hSd : (sumQC ((Enum.labels ι).map fun i => (massC i).val) 0).val.den ∣ Dm := by
    rw [hS]; exact den_sum_dvd _ hld
  have hSa : |(sumQC ((Enum.labels ι).map fun i => (massC i).val) 0).val| ≤ Enum.card ι * A := by
    rw [hS]; exact (abs_sum_le' _).trans hls
  refine ⟨?_, ?_, ?_, hSd, hSa⟩
  · intro x hx
    simp only [ampMassC, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hld x hx
    · rw [sub_eq_add_neg]
      exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (by simp) (by rw [Rat.neg_den]; exact hSd))
  · simp only [ampMassC, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have h1 := abs_add_le (1 : ℚ) (-(sumQC ((Enum.labels ι).map fun i => (massC i).val) 0).val)
    rw [abs_neg, abs_one, ← sub_eq_add_neg] at h1
    linarith
  · simp [ampMassC, labels_length]

/-- **The cost of the counted first word of the records `ampRecs`.** -/
theorem ampWord₁C_cost_le (K₁ K₂ Q B : ℕ) [NeZero B] {massC : ι → Cnt ℚ} {phC : ι → Cnt ℕ}
    {codeC : Tg → Cnt (Fin K₁ → ZMod 2)} (lg : ι ⊕ Unit → Tg) (t : Fin Q)
    {Dm A Am Aph Acd Z : ℕ} (hDm : 0 < Dm)
    (hmd : ∀ i, ((massC i).val).den ∣ Dm) (hma : ∀ i, |(massC i).val| ≤ A)
    (hmc : ∀ i, (massC i).cost ≤ Am) (hph : ∀ i, (phC i).cost ≤ Aph)
    (hphv : ∀ i, (phC i).val < B) (hcd : ∀ g, (codeC g).cost ≤ Acd)
    (hZ1 : Zof ((Q + 1) * (2 * Enum.card ι * A + 2)) Dm ≤ Z)
    (hZ2 : ((Enum.card ι + 1) * (Q * (2 * Enum.card ι * A + 2)) + Q + B + Enum.card ι + 3).size ≤ Z)
    (hcX : (Enum.card (ι ⊕ Unit)).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z) (h2 : 2 ≤ Z) :
    (ampWord₁C K₁ K₂ Q B massC phC codeC lg t).cost ≤
      Enum.card ι * Am + (9 * Enum.card ι + 18 + CEnum.dsteps (ι ⊕ Unit) +
        CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z + Aph + Acd := by
  obtain ⟨hd, hs, hlen, hSd, hSa⟩ := ampMassC_facts (ι := ι) hmd hma
  obtain ⟨hld, hls⟩ := map_labels_facts (X := ι) hmd hma
  have hMm : 1 ≤ 2 * Enum.card ι * A + 2 := by omega
  have hZ0 : Zof (2 * Enum.card ι * A + 2) Dm ≤ Z :=
    (Zof_mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl).trans hZ1
  have hA0 : (0 : ℚ) ≤ A := Nat.cast_nonneg A
  have hcA : (Enum.card ι : ℚ) * A ≤ ((2 * Enum.card ι * A + 2 : ℕ) : ℚ) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℚ) (Enum.card ι)]
  -- the masses
  have c1 := list_sum_map_le (Enum.labels ι) (fun i => (massC i).cost) Am (fun i _ => hmc i)
  rw [labels_length] at c1
  have c2 := sumQC_cost_le hDm hZ0 ((Enum.labels ι).map fun i => (massC i).val) 0 (by simp) hld
    (by simp only [abs_zero, zero_add]; exact hls.trans hcA)
  rw [List.length_map, labels_length] at c2
  have c3 : cQ 1 (sumQC ((Enum.labels ι).map fun i => (massC i).val) 0).val ≤ uN Z :=
    cQ_le_uN (by rw [szQ_one]; omega) ((szQ_le_of hSd hDm (hSa.trans hcA)).trans hZ0)
  -- the lengths
  have c4 := lensC_cost_le Q Dm (2 * Enum.card ι * A + 2) hDm hMm (ampMassC massC).val 0 (by simp)
    hd (by simp only [abs_zero, zero_add]; push_cast; linarith)
  rw [hlen] at c4
  have c4' := Nat.mul_le_mul_left ((Enum.card ι + 1) * 4) (uN_mono hZ1)
  -- the word
  have hlsum := lensC_sum_le Q (2 * Enum.card ι * A + 2) (ampMassC massC).val 0
    (by simp only [abs_zero, zero_add]; push_cast; linarith)
  rw [hlen] at hlsum
  have hll := lensC_length Q (ampMassC massC).val 0
  rw [hlen] at hll
  have c5 := wordR₁C_cost_le K₁ K₂ Q B (codeC := codeC) (ls := (lensC Q (ampMassC massC).val 0).val)
    (phC := Sum.elim phC fun _ => ⟨0, 0⟩) lg t
    (X0 := (Enum.card ι + 1) * (Q * (2 * Enum.card ι * A + 2)) + Q + B + Enum.card ι + 3)
    (Aph := Aph) (Acd := Acd) hZ2 (by omega) hcX hcR h2
    (fun x => by rcases x with i | u; exacts [hph i, Nat.zero_le _])
    (fun x => by rcases x with i | u; exacts [hphv i, NeZero.pos B]) hcd
  rw [hll] at c5
  simp only [ampWord₁C, ampMassC] at c1 c2 c3 c4 c5 ⊢
  have e : (9 * Enum.card ι + 18 + CEnum.dsteps (ι ⊕ Unit) + CEnum.dsteps (RecT Q B) + 2 * K₂) *
      uN Z = Enum.card ι * uN Z + uN Z + (Enum.card ι + 1) * (4 * uN Z) +
        (4 * (Enum.card ι + 1) + 4 + CEnum.dsteps (ι ⊕ Unit) + CEnum.dsteps (RecT Q B) + 2 * K₂) *
          uN Z + 5 * uN Z := by ring
  have e2 : (Enum.card ι + 1) * 4 * uN (Zof ((Q + 1) * (2 * Enum.card ι * A + 2)) Dm) =
      (Enum.card ι + 1) * (4 * uN (Zof ((Q + 1) * (2 * Enum.card ι * A + 2)) Dm)) := by ring
  have e3 : (Enum.card ι + 1) * 4 * uN Z = (Enum.card ι + 1) * (4 * uN Z) := by ring
  omega

/-- **The cost of the counted second word of the records `ampRecs`.** -/
theorem ampWord₂C_cost_le (K₁ K₂ Q B : ℕ) [NeZero B] {massC : ι → Cnt ℚ} {phC : ι → Cnt ℕ}
    {decC : (Fin K₁ → ZMod 2) → Cnt (ι ⊕ Unit)} (lb : Fin K₁ → ZMod 2)
    {Dm A Am Aph Adec Z : ℕ} (hDm : 0 < Dm)
    (hmd : ∀ i, ((massC i).val).den ∣ Dm) (hma : ∀ i, |(massC i).val| ≤ A)
    (hmc : ∀ i, (massC i).cost ≤ Am) (hph : ∀ i, (phC i).cost ≤ Aph)
    (hphv : ∀ i, (phC i).val < B) (hdec : ∀ w, (decC w).cost ≤ Adec)
    (hZ1 : Zof ((Q + 1) * (2 * Enum.card ι * A + 2)) Dm ≤ Z)
    (hZ2 : ((Enum.card ι + 1) * (Q * (2 * Enum.card ι * A + 2)) + Q + B + Enum.card ι + 3).size ≤ Z)
    (hcX : (Enum.card (ι ⊕ Unit)).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z) (h2 : 2 ≤ Z) :
    (ampWord₂C K₁ K₂ Q B massC phC decC lb).cost ≤
      Enum.card ι * Am + (9 * Enum.card ι + 18 + CEnum.dsteps (ι ⊕ Unit) +
        CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z + Aph + Adec := by
  obtain ⟨hd, hs, hlen, hSd, hSa⟩ := ampMassC_facts (ι := ι) hmd hma
  obtain ⟨hld, hls⟩ := map_labels_facts (X := ι) hmd hma
  have hMm : 1 ≤ 2 * Enum.card ι * A + 2 := by omega
  have hZ0 : Zof (2 * Enum.card ι * A + 2) Dm ≤ Z :=
    (Zof_mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl).trans hZ1
  have hA0 : (0 : ℚ) ≤ A := Nat.cast_nonneg A
  have hcA : (Enum.card ι : ℚ) * A ≤ ((2 * Enum.card ι * A + 2 : ℕ) : ℚ) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℚ) (Enum.card ι)]
  have c1 := list_sum_map_le (Enum.labels ι) (fun i => (massC i).cost) Am (fun i _ => hmc i)
  rw [labels_length] at c1
  have c2 := sumQC_cost_le hDm hZ0 ((Enum.labels ι).map fun i => (massC i).val) 0 (by simp) hld
    (by simp only [abs_zero, zero_add]; exact hls.trans hcA)
  rw [List.length_map, labels_length] at c2
  have c3 : cQ 1 (sumQC ((Enum.labels ι).map fun i => (massC i).val) 0).val ≤ uN Z :=
    cQ_le_uN (by rw [szQ_one]; omega) ((szQ_le_of hSd hDm (hSa.trans hcA)).trans hZ0)
  have c4 := lensC_cost_le Q Dm (2 * Enum.card ι * A + 2) hDm hMm (ampMassC massC).val 0 (by simp)
    hd (by simp only [abs_zero, zero_add]; push_cast; linarith)
  rw [hlen] at c4
  have c4' := Nat.mul_le_mul_left ((Enum.card ι + 1) * 4) (uN_mono hZ1)
  have hlsum := lensC_sum_le Q (2 * Enum.card ι * A + 2) (ampMassC massC).val 0
    (by simp only [abs_zero, zero_add]; push_cast; linarith)
  rw [hlen] at hlsum
  have hll := lensC_length Q (ampMassC massC).val 0
  rw [hlen] at hll
  have c5 := wordR₂C_cost_le K₁ K₂ Q B (decC := decC) (ls := (lensC Q (ampMassC massC).val 0).val)
    (phC := Sum.elim phC fun _ => ⟨0, 0⟩) lb
    (X0 := (Enum.card ι + 1) * (Q * (2 * Enum.card ι * A + 2)) + Q + B + Enum.card ι + 3)
    (Aph := Aph) (Adec := Adec) hZ2 (by omega) hcX hcR h2
    (fun x => by rcases x with i | u; exacts [hph i, Nat.zero_le _])
    (fun x => by rcases x with i | u; exacts [hphv i, NeZero.pos B]) hdec
  rw [hll] at c5
  simp only [ampWord₂C, ampMassC] at c1 c2 c3 c4 c5 ⊢
  have e : (9 * Enum.card ι + 18 + CEnum.dsteps (ι ⊕ Unit) + CEnum.dsteps (RecT Q B) + 2 * K₂) *
      uN Z = Enum.card ι * uN Z + uN Z + (Enum.card ι + 1) * (4 * uN Z) +
        (Enum.card ι + 1 + 3 + CEnum.dsteps (ι ⊕ Unit) + CEnum.dsteps (RecT Q B) + 2 * K₂) *
          uN Z + (3 * Enum.card ι + 9) * uN Z := by ring
  have e2 : (Enum.card ι + 1) * 4 * uN (Zof ((Q + 1) * (2 * Enum.card ι * A + 2)) Dm) =
      (Enum.card ι + 1) * (4 * uN (Zof ((Q + 1) * (2 * Enum.card ι * A + 2)) Dm)) := by ring
  have e3 : (Enum.card ι + 1) * 4 * uN Z = (Enum.card ι + 1) * (4 * uN Z) := by ring
  omega

/-- **The cost of the counted first word of records with masses on all labels.** -/
theorem recWord₁C_cost_le (K₁ K₂ Q B : ℕ) [NeZero B] {massC : X → Cnt ℚ} {phC : X → Cnt ℕ}
    {codeC : Tg → Cnt (Fin K₁ → ZMod 2)} (lg : X → Tg) (t : Fin Q)
    {Dm A Am Aph Acd Z : ℕ} (hDm : 0 < Dm)
    (hmd : ∀ i, ((massC i).val).den ∣ Dm) (hma : ∀ i, |(massC i).val| ≤ A)
    (hmc : ∀ i, (massC i).cost ≤ Am) (hph : ∀ i, (phC i).cost ≤ Aph)
    (hphv : ∀ i, (phC i).val < B) (hcd : ∀ g, (codeC g).cost ≤ Acd)
    (hZ1 : Zof ((Q + 1) * (Enum.card X * A + 1)) Dm ≤ Z)
    (hZ2 : (Enum.card X * (Q * (Enum.card X * A + 1)) + Q + B + Enum.card X + 2).size ≤ Z)
    (hcX : (Enum.card X).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z) (h2 : 2 ≤ Z) :
    (recWord₁C K₁ K₂ Q B massC phC codeC lg t).cost ≤
      Enum.card X * Am + (8 * Enum.card X + 4 + CEnum.dsteps X +
        CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z + Aph + Acd := by
  obtain ⟨hld, hls⟩ := map_labels_facts (X := X) hmd hma
  have hMm : 1 ≤ Enum.card X * A + 1 := by omega
  have hlen : ((Enum.labels X).map fun x => (massC x).val).length = Enum.card X := by
    rw [List.length_map, labels_length]
  have hb : |(0 : ℚ)| + (((Enum.labels X).map fun x => (massC x).val).map fun x => |x|).sum ≤
      ((Enum.card X * A + 1 : ℕ) : ℚ) := by
    simp only [abs_zero, zero_add]; push_cast; linarith
  have c1 := list_sum_map_le (Enum.labels X) (fun i => (massC i).cost) Am (fun i _ => hmc i)
  rw [labels_length] at c1
  have c4 := lensC_cost_le Q Dm (Enum.card X * A + 1) hDm hMm _ 0 (by simp) hld hb
  rw [hlen] at c4
  have c4' := Nat.mul_le_mul_left (Enum.card X * 4) (uN_mono hZ1)
  have hlsum := lensC_sum_le Q (Enum.card X * A + 1) _ 0 hb
  rw [hlen] at hlsum
  have hll := lensC_length Q ((Enum.labels X).map fun x => (massC x).val) 0
  rw [hlen] at hll
  have c5 := wordR₁C_cost_le K₁ K₂ Q B (codeC := codeC)
    (ls := (lensC Q ((Enum.labels X).map fun x => (massC x).val) 0).val) (phC := phC) lg t
    (X0 := Enum.card X * (Q * (Enum.card X * A + 1)) + Q + B + Enum.card X + 2)
    (Aph := Aph) (Acd := Acd) hZ2 (by omega) hcX hcR h2 hph hphv hcd
  rw [hll] at c5
  simp only [recWord₁C] at c1 c4 c5 ⊢
  have e : (8 * Enum.card X + 4 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z =
      Enum.card X * (4 * uN Z) +
        (4 * Enum.card X + 4 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z := by ring
  have e2 : Enum.card X * 4 * uN (Zof ((Q + 1) * (Enum.card X * A + 1)) Dm) =
      Enum.card X * (4 * uN (Zof ((Q + 1) * (Enum.card X * A + 1)) Dm)) := by ring
  have e3 : Enum.card X * 4 * uN Z = Enum.card X * (4 * uN Z) := by ring
  omega

/-- **The cost of the counted second word of records with masses on all labels.** -/
theorem recWord₂C_cost_le (K₁ K₂ Q B : ℕ) [NeZero B] {massC : X → Cnt ℚ} {phC : X → Cnt ℕ}
    {decC : (Fin K₁ → ZMod 2) → Cnt X} (lb : Fin K₁ → ZMod 2)
    {Dm A Am Aph Adec Z : ℕ} (hDm : 0 < Dm)
    (hmd : ∀ i, ((massC i).val).den ∣ Dm) (hma : ∀ i, |(massC i).val| ≤ A)
    (hmc : ∀ i, (massC i).cost ≤ Am) (hph : ∀ i, (phC i).cost ≤ Aph)
    (hphv : ∀ i, (phC i).val < B) (hdec : ∀ w, (decC w).cost ≤ Adec)
    (hZ1 : Zof ((Q + 1) * (Enum.card X * A + 1)) Dm ≤ Z)
    (hZ2 : (Enum.card X * (Q * (Enum.card X * A + 1)) + Q + B + Enum.card X + 2).size ≤ Z)
    (hcX : (Enum.card X).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z) (h2 : 2 ≤ Z) :
    (recWord₂C K₁ K₂ Q B massC phC decC lb).cost ≤
      Enum.card X * Am + (8 * Enum.card X + 4 + CEnum.dsteps X +
        CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z + Aph + Adec := by
  obtain ⟨hld, hls⟩ := map_labels_facts (X := X) hmd hma
  have hMm : 1 ≤ Enum.card X * A + 1 := by omega
  have hlen : ((Enum.labels X).map fun x => (massC x).val).length = Enum.card X := by
    rw [List.length_map, labels_length]
  have hb : |(0 : ℚ)| + (((Enum.labels X).map fun x => (massC x).val).map fun x => |x|).sum ≤
      ((Enum.card X * A + 1 : ℕ) : ℚ) := by
    simp only [abs_zero, zero_add]; push_cast; linarith
  have c1 := list_sum_map_le (Enum.labels X) (fun i => (massC i).cost) Am (fun i _ => hmc i)
  rw [labels_length] at c1
  have c4 := lensC_cost_le Q Dm (Enum.card X * A + 1) hDm hMm _ 0 (by simp) hld hb
  rw [hlen] at c4
  have c4' := Nat.mul_le_mul_left (Enum.card X * 4) (uN_mono hZ1)
  have hlsum := lensC_sum_le Q (Enum.card X * A + 1) _ 0 hb
  rw [hlen] at hlsum
  have hll := lensC_length Q ((Enum.labels X).map fun x => (massC x).val) 0
  rw [hlen] at hll
  have c5 := wordR₂C_cost_le K₁ K₂ Q B (decC := decC)
    (ls := (lensC Q ((Enum.labels X).map fun x => (massC x).val) 0).val) (phC := phC) lb
    (X0 := Enum.card X * (Q * (Enum.card X * A + 1)) + Q + B + Enum.card X + 2)
    (Aph := Aph) (Adec := Adec) hZ2 (by omega) hcX hcR h2 hph hphv hdec
  rw [hll] at c5
  simp only [recWord₂C] at c1 c4 c5 ⊢
  have e : (8 * Enum.card X + 4 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z =
      Enum.card X * (4 * uN Z) +
        (Enum.card X + 3 + CEnum.dsteps X + CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z +
          (3 * Enum.card X + 1) * uN Z := by ring
  have e2 : Enum.card X * 4 * uN (Zof ((Q + 1) * (Enum.card X * A + 1)) Dm) =
      Enum.card X * (4 * uN (Zof ((Q + 1) * (Enum.card X * A + 1)) Dm)) := by ring
  have e3 : Enum.card X * 4 * uN Z = Enum.card X * (4 * uN Z) := by ring
  omega

end MassWords

end Exec

end LinearQuerySynthesis
