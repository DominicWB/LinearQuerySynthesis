/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.Digits

set_option autoImplicit false

/-!
# The fields of the refined registers as digits

The registers of the refined oracle are enumerated by products, sums and `enumPiEquiv`. This file
writes them as little-endian digits in short radices:

* `scrD`: the scratch `((f₁, (f₂, f₃)), (q, b))` has the digits `[b, q, f₃, f₂, f₁]` (a word as
  one digit, its `enumPiEquiv` index).
* `gridD`: a point `(z₀, z')` of the binary grid has the digits `z'_{u,h}` for `u = L-1, …, 0`
  and `h = m-1, …, 0`, then `z₀`.
* `encD`: an encoder register `(x, (((z, (m, a)), (b₀, scr_c)), (scr_r, b_f)))` has the digits
  `[b_f] ++ scr_r ++ scr_c ++ [b₀, a, m] ++ grid ++ [x]`; `termD`: a terminal register
  `(x, (((a, b₁), b₂), scr))` has the digits `scr ++ [b₂, b₁, a, x]`.
* The digits read by the stage words: `encD_x`, `encD_grid`, `encD_z0`, … give their positions.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace Dig

open DigE

section Regs

variable (L m K₁ KW Q : ℕ)

/-- The digits of the scratch: `[b, q, f₃, f₂, f₁]`. -/
def scrD : DigE (ScrF K₁ KW Q) :=
  pair (pair (atom (Fin K₁ → ZMod 2)) (pair (atom (Fin KW → ZMod 2)) (atom (Fin K₁ → ZMod 2))))
    (pair (atom (Fin Q)) (atom Bool))

theorem scrD_digs (x : ScrF K₁ KW Q) : (scrD K₁ KW Q).digs x =
    [(Enum.equiv x.2.2 : ℕ), (x.2.1 : ℕ), (Enum.equiv x.1.2.2 : ℕ), (Enum.equiv x.1.2.1 : ℕ),
      (Enum.equiv x.1.1 : ℕ)] := rfl

theorem scrD_len : (scrD K₁ KW Q).rads.length = 5 := rfl

/-- The digits of a point of the binary grid. -/
def gridD : DigE (BGrid L m) :=
  pair (atom (ZMod (2 ^ estar L)))
    (piDep L (fun u => Fin m → ZMod (2 ^ eu L (u + 1)))
      (fun u => piDep m (fun _ => ZMod (2 ^ eu L (u + 1))) (fun _ => atom _)))

theorem piDep_len {L : ℕ} {β : Fin L → Type*} [∀ u, Enum (β u)] (D : ∀ u, DigE (β u)) {c : ℕ}
    (hc : ∀ u, (D u).rads.length = c) : (piDep L β D).rads.length = L * c := by
  induction L with
  | zero => simp [piDep]
  | succ L ih =>
    show ((piDep L (fun u => β u.succ) (fun u => D u.succ)).rads ++ (D 0).rads).length = _
    rw [List.length_append, ih (fun u => D u.succ) (fun u => hc u.succ), hc 0]
    ring

/-- **The digit of a component**: in the digits of `f`, the digits of `f u` start at
`(L - 1 - u) c`. -/
theorem piDep_get {L : ℕ} {β : Fin L → Type*} [∀ u, Enum (β u)] (D : ∀ u, DigE (β u)) {c : ℕ}
    (hc : ∀ u, (D u).rads.length = c) (f : (u : Fin L) → β u) (u : Fin L) {j : ℕ} (hj : j < c) :
    ((piDep L β D).digs f).getD ((L - 1 - u) * c + j) 0 = ((D u).digs (f u)).getD j 0 := by
  induction L with
  | zero => exact u.elim0
  | succ L ih =>
    have hlt : ((piDep L (fun u => β u.succ) (fun u => D u.succ)).digs fun u => f u.succ).length =
        L * c := by
      rw [DigE.len, piDep_len _ (fun u => hc u.succ)]
    show ((piDep L (fun u => β u.succ) (fun u => D u.succ)).digs (fun u => f u.succ) ++
      (D 0).digs (f 0)).getD ((L + 1 - 1 - u) * c + j) 0 = _
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
    · have e : (L + 1 - 1 - ((0 : Fin (L + 1)) : ℕ)) * c + j = L * c + j := by simp
      rw [e, List.getD_append_right _ _ _ _ (by omega), hlt, Nat.add_sub_cancel_left]
    · have hu := u'.2
      have e : (L + 1 - 1 - ((u'.succ : Fin (L + 1)) : ℕ)) * c + j = (L - 1 - u') * c + j := by
        rw [Fin.val_succ, show L + 1 - 1 - (↑u' + 1) = L - 1 - u' by omega]
      have hlt2 : (L - 1 - u') * c + j < L * c := by
        have : (L - 1 - u') * c + c ≤ L * c := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      rw [e, List.getD_append _ _ _ _ (by omega)]
      exact ih (fun u => D u.succ) (fun u => hc u.succ) (fun u => f u.succ) u'

theorem atom_len (α : Type*) [Enum α] : (atom α).rads.length = 1 := rfl

theorem atom_getD (α : Type*) [Enum α] (x : α) : ((atom α).digs x).getD 0 0 = Enum.equiv x := rfl

theorem gridD_len : (gridD L m).rads.length = L * m + 1 := by
  show ((piDep L _ _).rads ++ [_]).length = _
  rw [List.length_append, piDep_len (c := m) _ (fun u => by
    rw [piDep_len (c := 1) _ (fun _ => atom_len _)]; ring)]
  rfl

theorem gridD_inner (u : Fin L) :
    (piDep m (fun _ => ZMod (2 ^ eu L (u + 1))) (fun _ => atom _)).rads.length = m := by
  rw [piDep_len (c := 1) _ (fun _ => atom_len _)]; ring

/-- **The grid digits**: `z'_{u,h}` is digit `(L-1-u) m + (m-1-h)`. -/
theorem gridD_get (z : BGrid L m) (u : Fin L) (h : Fin m) :
    ((gridD L m).digs z).getD ((L - 1 - u) * m + (m - 1 - h)) 0 = (z.2 u h).val := by
  have hlen : ((piDep L _ (fun u => piDep m (fun _ => ZMod (2 ^ eu L (u + 1)))
      (fun _ => atom _))).digs z.2).length = L * m := by
    rw [DigE.len, piDep_len _ (gridD_inner L m)]
  have hh := h.2
  have hu := u.2
  have hlt : (L - 1 - u) * m + (m - 1 - h) < L * m := by
    have : (L - 1 - u) * m + m ≤ L * m := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  show ((piDep L _ _).digs z.2 ++ [_]).getD ((L - 1 - u) * m + (m - 1 - h)) 0 = _
  rw [List.getD_append _ _ _ _ (by omega), piDep_get _ (gridD_inner L m) z.2 u (by omega)]
  have e := piDep_get (L := m) (fun _ => atom (ZMod (2 ^ eu L (u + 1)))) (c := 1)
    (fun _ => atom_len _) (z.2 u) h (j := 0) (by norm_num)
  simp only [mul_one, add_zero] at e
  rw [e, atom_getD]
  exact equiv_zmod _

/-- The digit `z₀` is the last digit of a grid point. -/
theorem gridD_get_z0 (z : BGrid L m) : ((gridD L m).digs z).getD (L * m) 0 = z.1.val := by
  have hlen : ((piDep L _ (fun u => piDep m (fun _ => ZMod (2 ^ eu L (u + 1)))
      (fun _ => atom _))).digs z.2).length = L * m := by
    rw [DigE.len, piDep_len _ (gridD_inner L m)]
  show ((piDep L _ _).digs z.2 ++ [_]).getD (L * m) 0 = _
  rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero]
  exact equiv_zmod _

theorem gridD_digs_len (z : BGrid L m) : ((gridD L m).digs z).length = L * m + 1 := by
  rw [DigE.len, gridD_len]

variable (k s : ℕ)

/-- **The digits of an encoder register** `(x, (((z, (m, a)), (b₀, scr_c)), (scr_r, b_f)))`:
`[b_f] ++ scr_r ++ scr_c ++ [b₀, a, m] ++ grid ++ [x]`. -/
def encD : DigE (Bin.EncReg L m s (Fin k) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) :=
  pair (atom (TgR L s (Fin k)))
    (pair (pair (pair (gridD L m) (pair (atom (Fin (L + 1))) (atom (Fin k))))
      (pair (atom Bool) (scrD K₁ KW Q))) (pair (scrD K₁ KW Q) (atom Bool)))

variable {L m K₁ KW Q k s}

theorem encD_digs (y : Bin.EncReg L m s (Fin k) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) :
    (encD L m K₁ KW Q k s).digs y =
      [(Enum.equiv y.2.2.2 : ℕ), (Enum.equiv y.2.2.1.2.2 : ℕ), (y.2.2.1.2.1 : ℕ),
        (Enum.equiv y.2.2.1.1.2.2 : ℕ), (Enum.equiv y.2.2.1.1.2.1 : ℕ),
        (Enum.equiv y.2.2.1.1.1 : ℕ),
        (Enum.equiv y.2.1.2.2.2.2 : ℕ), (y.2.1.2.2.2.1 : ℕ), (Enum.equiv y.2.1.2.2.1.2.2 : ℕ),
        (Enum.equiv y.2.1.2.2.1.2.1 : ℕ), (Enum.equiv y.2.1.2.2.1.1 : ℕ),
        (Enum.equiv y.2.1.2.1 : ℕ), (y.2.1.1.2.2 : ℕ), (y.2.1.1.2.1 : ℕ)] ++
      ((gridD L m).digs y.2.1.1.1 ++ [(Enum.equiv y.1 : ℕ)]) := rfl

theorem encD_len : (encD L m K₁ KW Q k s).rads.length = L * m + 16 := by
  have : (encD L m K₁ KW Q k s).rads.length =
      (1 + 5) + ((5 + 1) + ((1 + 1) + (gridD L m).rads.length)) + 1 := by
    simp only [encD, DigE.pair, DigE.atom, List.length_append, List.length_cons, List.length_nil]
    rfl
  rw [this, gridD_len]; ring

theorem encD_getD_grid (y : Bin.EncReg L m s (Fin k) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) (i : ℕ) :
    ((encD L m K₁ KW Q k s).digs y).getD (14 + i) 0 =
      (((gridD L m).digs y.2.1.1.1) ++ [(Enum.equiv y.1 : ℕ)]).getD i 0 := by
  rw [encD_digs, List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- The index `x` is digit `L m + 15`. -/
theorem encD_x (y : Bin.EncReg L m s (Fin k) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) :
    ((encD L m K₁ KW Q k s).digs y).getD (L * m + 15) 0 = (Enum.equiv y.1 : ℕ) := by
  rw [show L * m + 15 = 14 + (L * m + 1) by ring, encD_getD_grid,
    List.getD_append_right _ _ _ _ (by rw [gridD_digs_len]), gridD_digs_len, Nat.sub_self,
    List.getD_cons_zero]

/-- The digit `z_{u,h}` of the grid point is digit `14 + (L-1-u) m + (m-1-h)`. -/
theorem encD_grid (y : Bin.EncReg L m s (Fin k) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) (u : Fin L)
    (h : Fin m) :
    ((encD L m K₁ KW Q k s).digs y).getD (14 + ((L - 1 - u) * m + (m - 1 - h))) 0 =
      (y.2.1.1.1.2 u h).val := by
  have hu := u.2; have hh := h.2
  have hlt : (L - 1 - u) * m + (m - 1 - h) < L * m := by
    have : (L - 1 - u) * m + m ≤ L * m := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  rw [encD_getD_grid, List.getD_append _ _ _ _ (by rw [gridD_digs_len]; omega), gridD_get]

/-- The digit `z₀` of the grid point is digit `14 + L m`. -/
theorem encD_z0 (y : Bin.EncReg L m s (Fin k) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) :
    ((encD L m K₁ KW Q k s).digs y).getD (14 + L * m) 0 = y.2.1.1.1.1.val := by
  rw [encD_getD_grid, List.getD_append _ _ _ _ (by rw [gridD_digs_len]; omega), gridD_get_z0]

theorem encD_small (y : Bin.EncReg L m s (Fin k) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) :
    ((encD L m K₁ KW Q k s).digs y).getD 2 0 = (y.2.2.1.2.1 : ℕ) ∧
    ((encD L m K₁ KW Q k s).digs y).getD 5 0 = (Enum.equiv y.2.2.1.1.1 : ℕ) ∧
    ((encD L m K₁ KW Q k s).digs y).getD 7 0 = (y.2.1.2.2.2.1 : ℕ) ∧
    ((encD L m K₁ KW Q k s).digs y).getD 10 0 = (Enum.equiv y.2.1.2.2.1.1 : ℕ) ∧
    ((encD L m K₁ KW Q k s).digs y).getD 12 0 = (y.2.1.1.2.2 : ℕ) ∧
    ((encD L m K₁ KW Q k s).digs y).getD 13 0 = (y.2.1.1.2.1 : ℕ) := by
  rw [encD_digs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

variable (d : ℕ)

/-- **The digits of a terminal register** `(x, (((a, b₁), b₂), scr))`: `scr ++ [b₂, b₁, a, x]`. -/
def termD : DigE (TRegF d L K₁ KW Q) :=
  pair (atom (Fin d ⊕ Fin L))
    (pair (pair (pair (atom (Fin d)) (atom Bool)) (atom Bool)) (scrD K₁ KW Q))

theorem termD_digs (y : TRegF d L K₁ KW Q) :
    (termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d).digs y =
      [(Enum.equiv y.2.2.2.2 : ℕ), (y.2.2.2.1 : ℕ), (Enum.equiv y.2.2.1.2.2 : ℕ),
        (Enum.equiv y.2.2.1.2.1 : ℕ), (Enum.equiv y.2.2.1.1 : ℕ), (Enum.equiv y.2.1.2 : ℕ),
        (Enum.equiv y.2.1.1.2 : ℕ), (y.2.1.1.1 : ℕ), (Enum.equiv y.1 : ℕ)] := rfl

theorem termD_len : (termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d).rads.length = 9 := rfl

end Regs


/-! ### Digits of a number in a list of radices -/

section Arith

/-- The little-endian digits of `x` in the radices `rs`. -/
def digitsOf : List ℕ → ℕ → List ℕ
  | [], _ => []
  | R :: rs, x => x % R :: digitsOf rs (x / R)

theorem digitsOf_length : ∀ (rs : List ℕ) (x : ℕ), (digitsOf rs x).length = rs.length
  | [], _ => rfl
  | R :: rs, x => by simp [digitsOf, digitsOf_length rs]

/-- **The digits of a mixed-radix number** are its digits. -/
theorem digitsOf_mixVal : ∀ {ds rs : List ℕ}, List.Forall₂ (· < ·) ds rs → ∀ t,
    digitsOf rs (mixVal ds rs t) = ds
  | [], [], _, _ => rfl
  | d :: ds, R :: rs, h, t => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    have hR : 0 < R := by omega
    simp only [digitsOf, mixVal]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ hR,
      Nat.div_eq_of_lt h1, zero_add, digitsOf_mixVal h2]

theorem digitsOf_append : ∀ (rs ss : List ℕ) (x : ℕ),
    digitsOf (rs ++ ss) x = digitsOf rs x ++ digitsOf ss (x / rs.prod)
  | [], ss, x => by simp [digitsOf]
  | R :: rs, ss, x => by
    rw [List.cons_append, digitsOf, digitsOf, digitsOf_append rs ss (x / R), List.prod_cons,
      Nat.div_div_eq_div_mul, List.cons_append]

theorem digitsOf_mod : ∀ (rs : List ℕ) (x : ℕ), digitsOf rs x = digitsOf rs (x % rs.prod)
  | [], _ => rfl
  | R :: rs, x => by
    rw [digitsOf, digitsOf, List.prod_cons, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
      ← digitsOf_mod rs (x / R)]

theorem Nf_succ (Rs : ℕ → ℕ) (N : ℕ) : ∀ f,
    DivC.Nf Rs N (f + 1) = DivC.Nf (fun i => Rs (i + 1)) (N / Rs 0) f
  | 0 => rfl
  | f + 1 => by
    show DivC.Nf Rs N (f + 1) / Rs (f + 1) = DivC.Nf (fun i => Rs (i + 1)) (N / Rs 0) f / Rs (f + 1)
    rw [Nf_succ Rs N f]

/-- **The decoder's digits are the digits**: digit `f` of the divisions by the radices is digit
`f` of `x`. -/
theorem getD_digitsOf : ∀ (rs : List ℕ) (x f : ℕ), f < rs.length →
    (digitsOf rs x).getD f 0 = DivC.Nf (radF rs) x f % radF rs f
  | [], _, _, h => absurd h (by simp)
  | R :: rs, x, 0, _ => rfl
  | R :: rs, x, f + 1, h => by
    have hf : f < rs.length := by simpa using h
    rw [digitsOf, List.getD_cons_succ, getD_digitsOf rs (x / R) f hf, Nf_succ]
    rfl

theorem Nf_prod : ∀ (rs : List ℕ) (x : ℕ), DivC.Nf (radF rs) x rs.length = x / rs.prod
  | [], x => by simp [DivC.Nf]
  | R :: rs, x => by
    rw [List.length_cons, Nf_succ, List.prod_cons, ← Nat.div_div_eq_div_mul]
    exact Nf_prod rs (x / R)

end Arith

/-! ### The registers of all levels -/

section Levels

variable (L m K₁ KW Q d₀ : ℕ) (s : ℕ → ℕ)

/-- The radices of the register number of level `i`: the terminal register, then the encoder
registers of the levels `1, …, i`. -/
def regRads : ℕ → List ℕ
  | 0 => (termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d₀).rads
  | i + 1 => regRads i ++ (encD L m K₁ KW Q (dimR d₀ s i) (s (i + 1))).rads

theorem regRads_prod : ∀ i, (regRads L m K₁ KW Q d₀ s i).prod = Bin.cRB L m K₁ KW Q d₀ s i
  | 0 => (termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d₀).prod
  | i + 1 => by
    rw [regRads, List.prod_append, regRads_prod i, (encD L m K₁ KW Q (dimR d₀ s i) (s (i + 1))).prod,
      Bin.cRB, Nat.mul_comm]

theorem regRads_length : ∀ i, (regRads L m K₁ KW Q d₀ s i).length = 9 + i * (L * m + 16)
  | 0 => by
    show (termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d₀).rads.length = _
    rw [termD_len]; ring
  | i + 1 => by
    rw [regRads, List.length_append, regRads_length i, encD_len]; ring

theorem regRads_prefix : ∀ {i j : ℕ}, i ≤ j →
    ∃ rest, regRads L m K₁ KW Q d₀ s j = regRads L m K₁ KW Q d₀ s i ++ rest
  | i, 0, h => ⟨[], by rw [show i = 0 by omega, List.append_nil]⟩
  | i, j + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · obtain ⟨rest, hr⟩ := regRads_prefix (Nat.lt_succ_iff.1 h')
      exact ⟨rest ++ (encD L m K₁ KW Q (dimR d₀ s j) (s (j + 1))).rads, by
        rw [regRads, hr, List.append_assoc]⟩
    · exact ⟨[], by rw [h', List.append_nil]⟩

variable {L m K₁ KW Q d₀ s}

/-- **The digits of the encoder register of level `i + 1`** in the digits of the register number:
from position `9 + i (L m + 16)` on, the digits of `equiv.symm ((v mod c_{i+1}) / c_i)`. -/
theorem digits_enc (i : ℕ) (v : ℕ)
    (h : v % Bin.cRB L m K₁ KW Q d₀ s (i + 1) / Bin.cRB L m K₁ KW Q d₀ s i <
      Enum.card (Bin.EncReg L m (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q)))
    (j : ℕ) :
    (digitsOf (regRads L m K₁ KW Q d₀ s (i + 1)) v).getD
        ((regRads L m K₁ KW Q d₀ s i).length + j) 0 =
      ((encD L m K₁ KW Q (dimR d₀ s i) (s (i + 1))).digs
        (Enum.equiv.symm ⟨v % Bin.cRB L m K₁ KW Q d₀ s (i + 1) / Bin.cRB L m K₁ KW Q d₀ s i, h⟩)).getD
        j 0 := by
  set E := encD L m K₁ KW Q (dimR d₀ s i) (s (i + 1)) with hE
  set y := (Enum.equiv.symm ⟨v % Bin.cRB L m K₁ KW Q d₀ s (i + 1) / Bin.cRB L m K₁ KW Q d₀ s i, h⟩ :
    Bin.EncReg L m (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) with hy
  have hval : ((Enum.equiv y : Fin _) : ℕ) =
      v % Bin.cRB L m K₁ KW Q d₀ s (i + 1) / Bin.cRB L m K₁ KW Q d₀ s i := by
    rw [hy, Equiv.apply_symm_apply]
  have hd : digitsOf E.rads (v / Bin.cRB L m K₁ KW Q d₀ s i) = E.digs y := by
    rw [digitsOf_mod, E.prod]
    have e1 : v / Bin.cRB L m K₁ KW Q d₀ s i %
        Enum.card (Bin.EncReg L m (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) =
        v % Bin.cRB L m K₁ KW Q d₀ s (i + 1) / Bin.cRB L m K₁ KW Q d₀ s i := by
      rw [Bin.cRB, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [e1, ← hval, E.val y]
    exact digitsOf_mixVal (E.ok y) 0
  rw [regRads, digitsOf_append, regRads_prod, List.getD_append_right _ _ _ _
    (by rw [digitsOf_length]; omega), digitsOf_length, Nat.add_sub_cancel_left, ← hE, hd]

/-- The digits of the terminal register: the first `9` digits, those of `equiv.symm (v mod c_0)`. -/
theorem digits_term (v : ℕ) (h : v % Bin.cRB L m K₁ KW Q d₀ s 0 < Enum.card (TRegF d₀ L K₁ KW Q))
    (j : ℕ) :
    (digitsOf (regRads L m K₁ KW Q d₀ s 0) v).getD j 0 =
      ((termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d₀).digs
        (Enum.equiv.symm ⟨v % Bin.cRB L m K₁ KW Q d₀ s 0, h⟩)).getD j 0 := by
  set E := termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d₀ with hE
  have hd : digitsOf E.rads v = E.digs (Enum.equiv.symm ⟨v % Bin.cRB L m K₁ KW Q d₀ s 0, h⟩) := by
    rw [digitsOf_mod, E.prod]
    have e1 : v % Enum.card (TRegF d₀ L K₁ KW Q) =
        ((Enum.equiv (Enum.equiv.symm ⟨v % Bin.cRB L m K₁ KW Q d₀ s 0, h⟩ : TRegF d₀ L K₁ KW Q) :
          Fin _) : ℕ) := by
      rw [Equiv.apply_symm_apply]; rfl
    rw [e1, E.val]
    exact digitsOf_mixVal (E.ok _) 0
  rw [show regRads L m K₁ KW Q d₀ s 0 = E.rads from rfl, hd]

/-- The digits of a lower level are a prefix. -/
theorem digits_prefix {i j : ℕ} (hij : i ≤ j) (v : ℕ) {f : ℕ}
    (hf : f < (regRads L m K₁ KW Q d₀ s i).length) :
    (digitsOf (regRads L m K₁ KW Q d₀ s j) v).getD f 0 =
      (digitsOf (regRads L m K₁ KW Q d₀ s i) v).getD f 0 := by
  obtain ⟨rest, hr⟩ := regRads_prefix L m K₁ KW Q d₀ s hij
  rw [hr, digitsOf_append, List.getD_append _ _ _ _ (by rw [digitsOf_length]; exact hf)]

end Levels

end Dig

end Refined

end LinearQuerySynthesis
