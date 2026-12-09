import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib3
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPTP
set_option autoImplicit false

/-!
`decode_twin`: `g` rounds; round `i` divides `N / R^i` by the radix `R` bit by bit (`stp`, the remainder
threaded through the heap: the last pushed cell) and emits the gate of the digit `N / R^i % R` (`emitG`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## Arithmetic of the operations on naturals -/

theorem app_le_nat (p q : ℕ) : Op.app .le (p : ℤ) (q : ℤ) = ((if p ≤ q then 1 else 0 : ℕ) : ℤ) := by
  unfold Op.app; by_cases h : p ≤ q <;> simp [h]

theorem app_lt_nat (p q : ℕ) : Op.app .lt (p : ℤ) (q : ℤ) = ((if p < q then 1 else 0 : ℕ) : ℤ) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.ConnTwin.op_lt, *]


theorem dB_le {m Z : ℕ} (h : (m + 1).size + 5 ≤ Z) : 32 * (m + 1) ≤ 2 ^ Z := by
  have h1 : m + 1 < 2 ^ (m + 1).size := Nat.lt_size_self (m + 1)
  have h2 : 2 ^ ((m + 1).size + 5) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_add] at h2
  norm_num at h2
  omega

theorem radix_eq' (m : ℕ) : GateFields.radix m = (m - 1) * 9 + (if m ≤ 1 then 1 else 0) := by
  unfold GateFields.radix; split_ifs <;> omega

theorem encBits_length {K : ℕ} (w : Fin K → ZMod 2) : (encBits w).length = K := List.length_ofFn

theorem encBits_getD {K : ℕ} (w : Fin K → ZMod 2) (t : ℕ) (ht : t < K) :
    (encBits w).getD t 0 = ((w ⟨t, ht⟩).val : ℤ) := by
  simp [encBits, ht]

/-! ## The program -/

/-- One bit of the division: the bit at level `bl`, the remainder before it at level 13; levels from `D`:
`2 rp`, `v`, the quotient bit `q`, `q R`, the remainder. -/
def sBody (bl D : ℕ) : LProg :=
  .bind .mul (.var 13) (.lit 2) (.bind .add (.var D) (.var bl) (.bind .le (.var 7) (.var (D + 1))
    (.bind .mul (.var (D + 2)) (.var 7) (.bind .sub (.var (D + 1)) (.var (D + 3))
      (.seq (.push (.var (D + 2))) (.push (.var (D + 4))))))))

/-- Step `s` (level 10) of round `i` (level 9): bit `t = K - 1 - s` (level 15). -/
def stp : LProg :=
  .hlen (.bind .monus (.var 11) (.lit 1) (.hget (.var 12) (.bind .monus (.var 2) (.lit 1)
    (.bind .monus (.var 14) (.var 10)
      (.ite (.var 9)
        (.bind .mul (.var 2) (.lit 2) (.bind .add (.var 16) (.lit 1) (.bind .monus (.var 11) (.var 17)
          (.hget (.var 18) (sBody 19 20)))))
        (.bind .add (.var 3) (.var 15) (.hget (.var 16) (sBody 17 18))))))))

/-- The gate of digit `d` (level 12): `l = d / 9` (13), `k = d % 9` (14), `l + 1` (15). -/
def gk : LProg :=
  .bind .lt (.var 14) (.lit 6) (.ite (.var 17)
    (.bind .div (.var 14) (.lit 2) (.bind .mod (.var 14) (.lit 2) (.bind .add (.var 13) (.var 19)
      (TW5.outs [.var 18, .var 20, .lit 0]))))
    (.bind .eq (.var 14) (.lit 6) (.ite (.var 18) (TW5.outs [.lit 3, .var 13, .var 15])
      (.bind .eq (.var 14) (.lit 7) (.ite (.var 19) (TW5.outs [.lit 3, .var 15, .var 13]) .skip)))))

/-- Read the digit (the last pushed cell) and emit its gate. -/
def emitG : LProg :=
  .hlen (.bind .monus (.var 10) (.lit 1) (.hget (.var 11) (.bind .div (.var 12) (.lit 9)
    (.bind .mod (.var 12) (.lit 9) (.bind .add (.var 13) (.lit 1) (.bind .lt (.var 15) (.var 0)
      (.ite (.var 16) gk .skip)))))))

/-- Round `i` (level 9). -/
def rnd : LProg := .seq (.push (.lit 0)) (.seq (.loop (.var 2) stp) emitG)

/-- Parameters `[m, g, K, a]`; `m - 1`, `9 (m - 1)`, `[m ≤ 1]`, the radix, the start of the stream. -/
def decP : LProg :=
  .bind .monus (.var 0) (.lit 1) (.bind .mul (.var 4) (.lit 9) (.bind .le (.var 0) (.lit 1)
    (.bind .add (.var 5) (.var 6) (.hlen (.loop (.var 1) rnd)))))

/-- The parameters and the four computed numbers. -/
abbrev dL (m g K a : ℕ) : List ℤ :=
  [(m : ℤ), (g : ℤ), (K : ℤ), (a : ℤ)] ++ [((m - 1 : ℕ) : ℤ)] ++ [(((m - 1) * 9 : ℕ) : ℤ)] ++
    [((if m ≤ 1 then 1 else 0 : ℕ) : ℤ)] ++ [((GateFields.radix m : ℕ) : ℤ)]

theorem ptp_push' {L : List ℤ} {Q Q' : Mem → Prop} (a : Atom) (ha : a.WS L.length) {v : ℤ} (hv : a.ev L = v)
    (hpost : ∀ m : Mem, Q m → Q' ⟨m.buf, m.heap ++ [v]⟩) : PTP (.push a) L Q [] 2 a.lmax Q' :=
  ptp_push a ha (fun m hm => hv ▸ hpost m hm)

section Dec

variable {m g K a h0 : ℕ} {w : Fin K → ZMod 2}

theorem sBody_ptp (i s : ℕ) (hs : s < K) (bl D : ℕ) (L : List ℤ) (hL : L.length = D)
    (hpre : L.take 11 = dL m g K a ++ [(h0 : ℤ)] ++ [(i : ℤ)] ++ [(s : ℤ)]) (hbl : bl < D) (h13 : 13 < D)
    (e13 : L.getD 13 0 = ((rv (GateFields.radix m) (bitsNatFast w / GateFields.radix m ^ i) (K - s) : ℕ) : ℤ))
    (ebl : L.getD bl 0 = ((bitsNatFast w / GateFields.radix m ^ i / 2 ^ (K - 1 - s) % 2 : ℕ) : ℤ)) :
    PTP (sBody bl D) L (HS a (encBits w) h0 (strS (GateFields.radix m) (bitsNatFast w) K i s)) []
      (1 + (1 + (1 + (1 + (1 + (2 + 2)))))) ((m + 1).size + 5)
      (HS a (encBits w) h0 (strS (GateFields.radix m) (bitsNatFast w) K i (s + 1))) := by
  set R := GateFields.radix m with hRdef
  set N := bitsNatFast w with hN
  set x := N / R ^ i with hx
  have hR : 0 < R := radix_pos m
  have hRle : R ≤ 9 * m + 1 := radix_le m
  set rp := rv R x (K - s) with hrp
  have hrpR : rp < R := Nat.mod_lt _ hR
  set b := x / 2 ^ (K - 1 - s) % 2 with hb
  have hb2 : b < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hq, hr⟩ := step_div R x (K - 1 - s) hR
  rw [show K - 1 - s + 1 = K - s by omega] at hq hr
  have hq' : qv R x (K - 1 - s) = if R ≤ rp * 2 + b then 1 else 0 := by rw [hq, Nat.mul_comm]
  have hq1 : qv R x (K - 1 - s) ≤ 1 := by rw [hq']; split_ifs <;> omega
  have hqR : qv R x (K - 1 - s) * R ≤ rp * 2 + b := by rw [hq']; split_ifs <;> omega
  have hr' : rv R x (K - 1 - s) = rp * 2 + b - qv R x (K - 1 - s) * R := by rw [hr, ← hq, Nat.mul_comm 2 rp]
  have hrR : rv R x (K - 1 - s) < R := Nat.mod_lt _ hR
  have e7 : L.getD 7 0 = ((R : ℕ) : ℤ) := by
    rw [← List.take_append_drop 11 L, List.getD_append _ _ _ _ (by rw [List.length_take]; omega), hpre]
    simp [hRdef]
  subst hL
  unfold sBody
  refine ptp_bind .mul (.var 13) (.lit 2) (by simp [Atom.WS]; omega) (by simp [Atom.WS])
    (x := ((rp * 2 : ℕ) : ℤ)) (by simp only [Atom.ev]; rw [e13]; simp [Op.app]) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .add (.var L.length) (.var bl) (by simp [Atom.WS]) (by simp [Atom.WS]; omega)
    (x := ((rp * 2 + b : ℕ) : ℤ))
    (by simp only [Atom.ev, getD_app_len0]; rw [List.getD_append _ _ _ _ hbl, ebl]; push_cast; rfl) ?_
    (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .le (.var 7) (.var (L.length + 1)) (by simp [Atom.WS]; omega) (by simp [Atom.WS])
    (x := ((qv R x (K - 1 - s) : ℕ) : ℤ)) ?_ ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  · have ev7 : Atom.ev (L ++ [((rp * 2 : ℕ) : ℤ)] ++ [((rp * 2 + b : ℕ) : ℤ)]) (.var 7) = ((R : ℕ) : ℤ) := by
      simp only [Atom.ev, List.append_assoc]; rw [List.getD_append _ _ _ _ (by omega), e7]
    have evv : Atom.ev (L ++ [((rp * 2 : ℕ) : ℤ)] ++ [((rp * 2 + b : ℕ) : ℤ)]) (.var (L.length + 1)) =
        ((rp * 2 + b : ℕ) : ℤ) := by
      simp only [Atom.ev, List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by omega), show L.length + 1 - L.length = 1 by omega]
      rfl
    rw [ev7, evv, app_le_nat, hq']
  refine ptp_bind .mul (.var (L.length + 2)) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS]; omega)
    (x := ((qv R x (K - 1 - s) * R : ℕ) : ℤ)) ?_ ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  · simp only [Atom.ev, List.append_assoc]
    rw [List.getD_append _ _ _ _ (show 7 < L.length by omega), e7,
      List.getD_append_right _ _ _ _ (by omega), show L.length + 2 - L.length = 2 by omega]
    simp [Op.app]
  refine ptp_bind .sub (.var (L.length + 1)) (.var (L.length + 3)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((rv R x (K - 1 - s) : ℕ) : ℤ)) ?_ ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  · simp only [Atom.ev, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (show L.length ≤ L.length + 1 by omega),
      List.getD_append_right _ _ _ _ (show L.length ≤ L.length + 3 by omega),
      show L.length + 1 - L.length = 1 by omega, show L.length + 3 - L.length = 3 by omega]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Op.app]
    rw [hr', Nat.cast_sub hqR]
  refine ptp_eq (o := [] ++ []) (ptp_mono (B' := (m + 1).size + 5)
    (ptp_seq (B₁ := 0) (B₂ := 0) (Q₁ := HS a (encBits w) h0 (strS R N K i s ++ [((qv R x (K - 1 - s) : ℕ) : ℤ)])) ?_ ?_) le_rfl
    (by simp)) rfl
  · refine ptp_push' (.var (L.length + 2)) (by simp [Atom.WS]) ?_ (fun mm hm => hs_push hm _)
    simp only [Atom.ev, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (show L.length ≤ L.length + 2 by omega),
      show L.length + 2 - L.length = 2 by omega]
    rfl
  · refine ptp_push' (.var (L.length + 4)) (by simp [Atom.WS]) (v := ((rv R x (K - 1 - s) : ℕ) : ℤ)) ?_
      (fun mm hm => ?_)
    · simp only [Atom.ev, List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (show L.length ≤ L.length + 4 by omega),
        show L.length + 4 - L.length = 4 by omega]
      rfl
    · have := hs_push hm ((rv R x (K - 1 - s) : ℕ) : ℤ)
      rw [strS_succ, show pr R N K i s = [((qv R x (K - 1 - s) : ℕ) : ℤ)] ++ [((rv R x (K - 1 - s) : ℕ) : ℤ)]
        from rfl, ← List.append_assoc]
      exact this

end Dec

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
