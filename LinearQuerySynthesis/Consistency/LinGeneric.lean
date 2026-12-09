import LinearQuerySynthesis.Refined.LinAct
import LinearQuerySynthesis.Refined.LinW

/-! # Corollary D.2: multiplication-free let-programs compile with a linear number of wires -/

/-! ## Section definitions (`WExp.MulFree`, `wcostE_le_of_mulFree`, `LE.MulFree`, `LE.cost_le_of_mulFree`, `lletsCost_le_of_mulFree`, ...) -/

namespace LinearQuerySynthesis

namespace SLC

/-- **An expression without multiplications.** -/
def WExp.MulFree : WExp → Prop
  | .var _ => True
  | .cst _ => True
  | .add a b => a.MulFree ∧ b.MulFree
  | .sub a b => a.MulFree ∧ b.MulFree
  | .mul _ _ => False
  | .sar a _ => a.MulFree

end SLC

namespace Refined

namespace LX

open SLC

/-- The gates of an expression without multiplications: at most `6 W` per instruction. -/
theorem wcostE_le_of_mulFree (W : ℕ) : ∀ e : WExp, e.MulFree → wcostE W e ≤ 6 * W * e.size
  | .var _, _ => by simp [wcostE]
  | .cst _, _ => by simp only [wcostE, WExp.size]; omega
  | .add a b, h => by
    have ha := wcostE_le_of_mulFree W a h.1
    have hb := wcostE_le_of_mulFree W b h.2
    simp only [wcostE, WExp.size]
    have e : 6 * W * (a.size + b.size + 1) = 6 * W * a.size + 6 * W * b.size + 6 * W := by ring
    rw [e]; omega
  | .sub a b, h => by
    have ha := wcostE_le_of_mulFree W a h.1
    have hb := wcostE_le_of_mulFree W b h.2
    simp only [wcostE, WExp.size]
    have e : 6 * W * (a.size + b.size + 1) = 6 * W * a.size + 6 * W * b.size + 6 * W := by ring
    rw [e]; omega
  | .mul _ _, h => absurd h (by simp [WExp.MulFree])
  | .sar a _, h => by
    have ha := wcostE_le_of_mulFree W a h
    simp only [wcostE, WExp.size]
    have e : 6 * W * (a.size + 1) = 6 * W * a.size + 6 * W := by ring
    rw [e]; omega

/-- **An entry without multiplications**: selections and shifts always are. -/
def LE.MulFree : LE → Prop
  | .e x => x.MulFree
  | .sel _ _ _ => True
  | .shl _ _ => True

theorem LE.cost_le_of_mulFree (W : ℕ) : ∀ x : LE, x.MulFree → x.cost W ≤ 6 * W * x.size
  | .e x, h => wcostE_le_of_mulFree W x h
  | .sel _ _ _, _ => by simp only [LE.cost, LE.size]; omega
  | .shl _ _, _ => by simp [LE.cost]

/-- **A let-program without multiplications costs at most `6 W` gates per instruction.** -/
theorem lletsCost_le_of_mulFree (W : ℕ) : ∀ xs : List LE, (∀ x ∈ xs, x.MulFree) →
    lletsCost W xs ≤ 6 * W * lletsSize xs
  | [], _ => by simp [lletsCost, lletsSize]
  | x :: xs, h => by
    have h1 := LE.cost_le_of_mulFree W x (h x List.mem_cons_self)
    have h2 := lletsCost_le_of_mulFree W xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [lletsCost, lletsSize, List.map_cons, List.sum_cons] at h2 ⊢
    have e : 6 * W * (x.size + (xs.map LE.size).sum) =
        6 * W * x.size + 6 * W * (xs.map LE.size).sum := by ring
    rw [e]; omega

/-- **The ancillas of a gadget compiled from a let-program with word inputs**: the copy wires of
the `n K` data bits, the `Wd - K` padding wires of each input word, the `G` work wires. -/
abbrev LPool (Wd K n G : ℕ) := Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G)

theorem card_LPool {Wd K : ℕ} (hK : K ≤ Wd) (n G : ℕ) :
    Fintype.card (LPool Wd K n G) = n * Wd + G := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have : n * K + n * (Wd - K) = n * Wd := by rw [← Nat.mul_add]; congr 1; omega
  omega

/-- **The generic width theorem.** A gadget compiled by `lwordPermRC`, `lwordActC` or
`lwordPhaseC` from a let-program without multiplications, with `n` input words of `K ≤ Wd` data
bits and `s = lletsSize xs` instructions, has at most `n Wd + 2 + 6 Wd s` ancillas: linear in the
word length `Wd` for a fixed number of live words `n + s`. -/
theorem lin_gadget_width {Wd K : ℕ} (hK : K ≤ Wd) (n : ℕ) (xs : List LE)
    (h : ∀ x ∈ xs, x.MulFree) :
    Fintype.card (LPool Wd K n (2 + lletsCost Wd xs)) ≤ n * Wd + 2 + 6 * Wd * lletsSize xs := by
  rw [card_LPool hK]
  have := lletsCost_le_of_mulFree Wd xs h
  omega

/-!  ### Programs with multiplications: a polynomial width -/

/-- The gates of any expression: at most `6 W²` per instruction, multiplications included. -/
theorem wcostE_le_sq (W : ℕ) : ∀ e : WExp, wcostE W e ≤ 6 * W ^ 2 * e.size
  | .var _ => by simp [wcostE]
  | .cst _ => by
    have := Nat.le_self_pow two_ne_zero W
    simp only [wcostE, WExp.size]; omega
  | .add a b => by
    have ha := wcostE_le_sq W a
    have hb := wcostE_le_sq W b
    have := Nat.le_self_pow two_ne_zero W
    simp only [wcostE, WExp.size]
    have e : 6 * W ^ 2 * (a.size + b.size + 1) =
        6 * W ^ 2 * a.size + 6 * W ^ 2 * b.size + 6 * W ^ 2 := by ring
    rw [e]; omega
  | .sub a b => by
    have ha := wcostE_le_sq W a
    have hb := wcostE_le_sq W b
    have := Nat.le_self_pow two_ne_zero W
    simp only [wcostE, WExp.size]
    have e : 6 * W ^ 2 * (a.size + b.size + 1) =
        6 * W ^ 2 * a.size + 6 * W ^ 2 * b.size + 6 * W ^ 2 := by ring
    rw [e]; omega
  | .mul a b => by
    have ha := wcostE_le_sq W a
    have hb := wcostE_le_sq W b
    simp only [wcostE, WExp.size]
    have e : 6 * W ^ 2 * (a.size + b.size + 1) =
        6 * W ^ 2 * a.size + 6 * W ^ 2 * b.size + 6 * W ^ 2 := by ring
    rw [e]; omega
  | .sar a _ => by
    have ha := wcostE_le_sq W a
    simp only [wcostE, WExp.size]
    have e : 6 * W ^ 2 * (a.size + 1) = 6 * W ^ 2 * a.size + 6 * W ^ 2 := by ring
    rw [e]; omega

theorem LE.cost_le_sq (W : ℕ) : ∀ x : LE, x.cost W ≤ 6 * W ^ 2 * x.size
  | .e x => wcostE_le_sq W x
  | .sel _ _ _ => by
    have := Nat.le_self_pow two_ne_zero W
    simp only [LE.cost, LE.size]; omega
  | .shl _ _ => by simp [LE.cost]

/-- **Any let-program costs at most `6 W²` gates per instruction.** -/
theorem lletsCost_le_sq (W : ℕ) : ∀ xs : List LE, lletsCost W xs ≤ 6 * W ^ 2 * lletsSize xs
  | [] => by simp [lletsCost, lletsSize]
  | x :: xs => by
    have h1 := LE.cost_le_sq W x
    have h2 := lletsCost_le_sq W xs
    simp only [lletsCost, lletsSize, List.map_cons, List.sum_cons] at h2 ⊢
    have e : 6 * W ^ 2 * (x.size + (xs.map LE.size).sum) =
        6 * W ^ 2 * x.size + 6 * W ^ 2 * (xs.map LE.size).sum := by ring
    rw [e]; omega

/--
 **The width of any compiled gadget** (multiplications allowed): at most `n Wd + 2 + 6 Wd² s`
ancillas, polynomial in the word length and the number of instructions. This is the qubit
interface of (the elementary randomised circuit needs only polynomially many qubits).
-/
theorem gadget_width {Wd K : ℕ} (hK : K ≤ Wd) (n : ℕ) (xs : List LE) :
    Fintype.card (LPool Wd K n (2 + lletsCost Wd xs)) ≤ n * Wd + 2 + 6 * Wd ^ 2 * lletsSize xs := by
  rw [card_LPool hK]
  have := lletsCost_le_sq Wd xs
  omega

end LX

end Refined

/-- **Division by `2^q + 1` without a divider.** For `x < (2^q + 1)²`, with `a = ⌊x / 2^q⌋` and
`c = x mod 2^q`: `⌊x / (2^q + 1)⌋ = a - [c < a] - [c + 2^q + 1 < a]`. -/
theorem div_two_pow_succ (q x : ℕ) (hx : x < (2 ^ q + 1) ^ 2) :
    x / (2 ^ q + 1) = x / 2 ^ q - (if x % 2 ^ q < x / 2 ^ q then 1 else 0) -
      (if x % 2 ^ q + 2 ^ q + 1 < x / 2 ^ q then 1 else 0) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ q = Q := ⟨_, rfl⟩
  rw [hQ] at hx ⊢
  have hQ0 : 0 < Q := hQ ▸ Nat.two_pow_pos q
  obtain ⟨a, ha⟩ : ∃ a, x / Q = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, x % Q = c := ⟨_, rfl⟩
  have hcQ : c < Q := hc ▸ Nat.mod_lt x hQ0
  have hxe : x = Q * a + c := by rw [← ha, ← hc]; exact (Nat.div_add_mod x Q).symm
  rw [ha, hc]
  have haQ : a ≤ Q + 2 := by
    by_contra hcon
    have h3 : Q + 3 ≤ a := by omega
    have : Q * (Q + 3) ≤ Q * a := Nat.mul_le_mul_left Q h3
    nlinarith
  by_cases h1 : c < a
  · by_cases h2 : c + Q + 1 < a
    · rw [ite_eq_left h1, ite_eq_left h2]
      apply Nat.div_eq_of_lt_le
      · have : (a - 1 - 1) * (Q + 1) + (c + 2 * Q + 2 - a) = Q * a + c := by
          obtain ⟨d, rfl⟩ : ∃ d, a = d + 2 := ⟨a - 2, by omega⟩
          have e1 : d + 2 - 1 - 1 = d := by omega
          have e2 : c + 2 * Q + 2 - (d + 2) = c + 2 * Q - d := by omega
          rw [e1, e2]
          have hd : d ≤ c + 2 * Q := by omega
          zify [hd]; ring
        omega
      · have : (a - 1 - 1 + 1) * (Q + 1) = Q * a + a - Q - 1 := by
          obtain ⟨d, rfl⟩ : ∃ d, a = d + 2 := ⟨a - 2, by omega⟩
          have e1 : d + 2 - 1 - 1 + 1 = d + 1 := by omega
          rw [e1]
          have : (d + 1) * (Q + 1) = Q * (d + 2) + (d + 2) - Q - 1 := by
            have : Q * (d + 2) + (d + 2) = (d + 1) * (Q + 1) + Q + 1 := by ring
            omega
          exact this
        have h3 : Q + 1 ≤ Q * a + a := by nlinarith
        omega
    · rw [ite_eq_left h1, ite_eq_right h2]
      apply Nat.div_eq_of_lt_le
      · have : (a - 1 - 0) * (Q + 1) + (c + Q + 1 - a) = Q * a + c := by
          obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
          have e1 : d + 1 - 1 - 0 = d := by omega
          have e2 : c + Q + 1 - (d + 1) = c + Q - d := by omega
          rw [e1, e2]
          have hd : d ≤ c + Q := by omega
          zify [hd]; ring
        omega
      · have : (a - 1 - 0 + 1) * (Q + 1) = Q * a + a := by
          obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
          have e1 : d + 1 - 1 - 0 + 1 = d + 1 := by omega
          rw [e1]; ring
        omega
  · have h2 : ¬ c + Q + 1 < a := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    apply Nat.div_eq_of_lt_le
    · have : (a - 0 - 0) * (Q + 1) = Q * a + a := by rw [Nat.sub_zero, Nat.sub_zero]; ring
      omega
    · have : (a - 0 - 0 + 1) * (Q + 1) = Q * a + a + Q + 1 := by
        rw [Nat.sub_zero, Nat.sub_zero]; ring
      omega

/-- **The width of the refined elementary circuit is within the qubit bound of Theorem A.1**:
the bound `2^32 (J + 1)((n + 1) L + n + p + 1)` of `Refined.RS.refined_wire_sharp_channel` is at
most `2^45 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)`, `ℓ = 1 + p + ⌈log₂(n + 1)⌉`. -/
theorem refined_width_le_A1 (n p : ℕ) :
    2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ≤
      2 ^ 45 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) := by
  have hJ := Prm.J_le n
  have hcJ : Prm.cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold Prm.cJ
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add]
    omega
  have hL : Prm.L n p ≤ 18 * ellN n p := by
    unfold Prm.L ellN
    have : (p + 10 + Prm.cJ n) / 2 ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
    omega
  have hl1 : 1 ≤ ellN n p := by unfold ellN; omega
  have hlam : 1 ≤ Nat.clog 2 (ellN n p + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨l, hl⟩ : ∃ l, ellN n p = l := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 (ellN n p + 1) = m := ⟨_, rfl⟩
  have hp : n + p + 1 ≤ (n + 1) * l := by
    have : p + 1 ≤ l := by rw [← hl]; unfold ellN; omega
    nlinarith
  rw [hm] at hlam ⊢
  rw [hl] at hL hl1 ⊢
  have h1 : (n + 1) * Prm.L n p + (n + p + 1) ≤ 19 * ((n + 1) * l) := by
    have := Nat.mul_le_mul_left (n + 1) hL
    nlinarith
  have h2 : (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤
      180 * (n + 1) * (19 * ((n + 1) * l)) := Nat.mul_le_mul (by omega) h1
  have h3 : n + 1 ≤ 2 * (n + m) := by omega
  have h4 : 180 * (n + 1) * (19 * ((n + 1) * l)) ≤ 6840 * ((n + 1) * l * (n + m)) := by
    have := Nat.mul_le_mul_left ((n + 1) * l) h3
    nlinarith
  have h5 := Nat.mul_le_mul_left (2 ^ 32) (h2.trans h4)
  refine h5.trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by norm_num)

end LinearQuerySynthesis
