import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Read
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Clamp
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Gadgets
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Gadgets
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Gadgets

set_option autoImplicit false

/-!
# Common prefix for the five column-prefix twins

From the 27 parameters `partArgs C₀ n p i b`, `preP` computes (memory free, TwinNum's gadgets)
`2^K₁`, `2^K₂`, the divisors and moduli of the three reads (`target = card (i+1) / (dim (i+1) + L)`,
`wct`, the label divisor), `selM` (a size), `selM + 2` and `W + 2`; copies the register word to the
heap (`affine_twin`); counts the phase block (A1's `phase_twin`) and the three reads (`frP`), so
that `pos₁, …, pos₄` are bound; then runs the body. `pre_pt` is its twin at one argument list, for any
body twin at the final environment `E62`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5akP

open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds ColTwin W5akF W5akR W5akC
open OracleRecords RecursiveSchedule BodyTwin RecordRoot

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-! ## The program -/

/-- The binders at level 31: the divisors and moduli of the three reads, the argument of `selM`. -/
def binds1 (X : LProg) : LProg :=
  .bind .add (av 16) (av 3) (.bind .div (av 23) (av 31) (.bind .mul (av 29) (av 27) (.bind .mul (av 27) (av 33)
  (.bind .mul (av 34) (av 7) (.bind .mul (av 35) (al 2) (.bind .mul (av 22) (av 36) (.bind .mul (av 37) (av 7)
  (.bind .mul (av 38) (av 33) (.bind .add (av 31) (av 7) (.bind .add (av 40) (av 27) (.bind .add (av 20) (al 2)
  X)))))))))))

/-- The binders at level 45: `selM + 2` and `W + 2`. -/
def binds2 (X : LProg) : LProg := .bind .add (av 44) (al 2) (.bind .add (av 19) (al 2) X)

/-- The counts of the phase block and of the three reads (level 50), then `body` at level 62. -/
def restP (TA Tq Tr Tm : LProg) (body : LProg) : LProg :=
    .count (shiftP (TA.call 27 50 (idArgs 27)) 50 1)
    (.bind .div (av 50) (al 3) (.bind .add (av 26) (av 51)
    (.count (shiftP ((frP Tq Tr Tm).call 5 53 [av 52, av 19, av 32, av 31, av 49]) 53 1)
    (.bind .div (av 53) (al 3) (.bind .add (av 52) (av 54)
    (.count (shiftP ((frP Tq Tr Tm).call 5 56 [av 55, av 19, av 37, av 7, av 49]) 56 1)
    (.bind .div (av 56) (al 3) (.bind .add (av 55) (av 57)
    (.count (shiftP ((frP Tq Tr Tm).call 5 59 [av 58, av 19, av 39, av 27, av 49]) 59 1)
    (.bind .div (av 59) (al 3) (.bind .add (av 58) (av 60)
    body)))))))))))

/-- **The prefix** (27 parameters), then `body` at level 62. -/
def preP (TA Taf Tq Tr Tm : LProg) (body : LProg) : LProg :=
  TN.powG 27 (av 5) (TN.powG 29 (av 6) (binds1 (TN.sizeG 43 (av 41) (av 42) (binds2
    (matP 47 (shiftP (Taf.call 3 47 [av 46, al 1, av 19]) 47 1) (restP TA Tq Tr Tm body))))))

/-! ## The environments -/

section Env

variable (C₀ n p i b : ℕ)

/-- The argument of `selM`. -/
noncomputable def xS : ℕ :=
  dim (final C₀ n p) (i + 1) + (final C₀ n p).L + (final C₀ n p).Q + 2 ^ (final C₀ n p).K₁

/-- `Enum.card (Scr K₁ K₂ Q)` at the scheduled configuration. -/
noncomputable def cSf : ℕ :=
  2 ^ (final C₀ n p).K₁ * (2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁) * (final C₀ n p).Q

/-- **The numbers computed by the prefix** (levels 27-46): the powers, the divisors and moduli of the
three reads, the argument of `selM` and its bound, `selM`, `selM + 2`, `W + 2`. -/
noncomputable def tN : List ℤ :=
  [((2 ^ (final C₀ n p).K₁ : ℕ) : ℤ), 0, ((2 ^ (final C₀ n p).K₂ : ℕ) : ℤ), 0,
    ((dim (final C₀ n p) (i + 1) + (final C₀ n p).L : ℕ) : ℤ),
    ((card (final C₀ n p) (i + 1) / (dim (final C₀ n p) (i + 1) + (final C₀ n p).L) : ℕ) : ℤ),
    ((2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁ : ℕ) : ℤ),
    ((2 ^ (final C₀ n p).K₁ * (2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁) : ℕ) : ℤ),
    ((cSf C₀ n p : ℕ) : ℤ), ((cSf C₀ n p * 2 : ℕ) : ℤ),
    ((card (final C₀ n p) i * (cSf C₀ n p * 2) : ℕ) : ℤ),
    ((card (final C₀ n p) i * (cSf C₀ n p * 2) * (final C₀ n p).Q : ℕ) : ℤ),
    ((card (final C₀ n p) i * (cSf C₀ n p * 2) * (final C₀ n p).Q *
        (2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁) : ℕ) : ℤ),
    ((dim (final C₀ n p) (i + 1) + (final C₀ n p).L + (final C₀ n p).Q : ℕ) : ℤ),
    ((xS C₀ n p i : ℕ) : ℤ), ((AssembledBit.D (final C₀ n p) + 2 : ℕ) : ℤ),
    0, ((xS C₀ n p i).size : ℤ), (((xS C₀ n p i).size + 2 : ℕ) : ℤ),
    ((AssembledBit.W (final C₀ n p) + 2 : ℕ) : ℤ)]

/-- The register word. -/
noncomputable def regW : List ℕ := cRegP (final C₀ n p) (exponent C₀ n p) i

/-- The copy of the register word to `aR` (levels 47-49). -/
noncomputable def memA (aR : ℕ) : List ℤ :=
  [((encL (regW C₀ n p i)).length : ℤ), ((aR + (encL (regW C₀ n p i)).length : ℕ) : ℤ), (aR : ℤ)]

/-- The three reads at the scheduled configuration. -/
noncomputable def rT : List Gt := rdT (final C₀ n p) (exponent C₀ n p) i b
noncomputable def rO : List Gt := rdO (final C₀ n p) (exponent C₀ n p) i b
noncomputable def rL : List Gt := rdL (final C₀ n p) (exponent C₀ n p) i b
noncomputable def fullA : List Gt := (phS (final C₀ n p) (exponent C₀ n p) i b).full

/-- The counts and the positions (levels 50-61): `pos₁, …, pos₄` at 52, 55, 58, 61. -/
noncomputable def cnt : List ℤ :=
  [((encGtL (fullA C₀ n p i b)).length : ℤ), ((fullA C₀ n p i b).length : ℤ),
    ((pos₁ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ),
    ((encGtL (rT C₀ n p i b)).length : ℤ), ((rT C₀ n p i b).length : ℤ),
    ((pos₂ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ),
    ((encGtL (rO C₀ n p i b)).length : ℤ), ((rO C₀ n p i b).length : ℤ),
    ((pos₃ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ),
    ((encGtL (rL C₀ n p i b)).length : ℤ), ((rL C₀ n p i b).length : ℤ),
    ((pos₄ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ)]

/-- The environment after `k` numbers of the prefix. -/
noncomputable def Ln (k : ℕ) : List ℤ := partArgs C₀ n p i b ++ (tN C₀ n p i).take k

/-- The environment after `k` counts. -/
noncomputable def Lc (aR k : ℕ) : List ℤ := partArgs C₀ n p i b ++ (tN C₀ n p i ++ (memA C₀ n p i aR ++ (cnt C₀ n p i b).take k))

/-- **The final environment** (62 entries). -/
noncomputable def E62 (aR : ℕ) : List ℤ := partArgs C₀ n p i b ++ (tN C₀ n p i ++ (memA C₀ n p i aR ++ cnt C₀ n p i b))

/-- The heap fact of the body. -/
def QR (aR : ℕ) (rg : List ℕ) : Mem → Prop := fun m => True ∧ HeapAt m aR (encL rg)

theorem partArgs_len : (partArgs C₀ n p i b).length = 27 := rfl

theorem Ln_length (k : ℕ) (hk : k ≤ 20) : (Ln C₀ n p i b k).length = 27 + k := by
  rw [Ln, List.length_append, partArgs_len, List.length_take]
  have : (tN C₀ n p i).length = 20 := rfl
  omega

theorem Lc_length (aR k : ℕ) (hk : k ≤ 12) : (Lc C₀ n p i b aR k).length = 50 + k := by
  rw [Lc, List.length_append, partArgs_len, List.length_append, List.length_append, List.length_take]
  have h1 : (tN C₀ n p i).length = 20 := rfl
  have h2 : (memA C₀ n p i aR).length = 3 := rfl
  have h3 : (cnt C₀ n p i b).length = 12 := rfl
  omega

/-- One more number of the prefix. -/
theorem Ln_snoc (k : ℕ) (x : ℤ) (hx : (tN C₀ n p i).getD k 0 = x) (hk : k < 20) :
    Ln C₀ n p i b k ++ [x] = Ln C₀ n p i b (k + 1) := by
  rw [Ln, Ln, List.append_assoc, ← hx]
  congr 1
  have h : k < (tN C₀ n p i).length := hk
  rw [List.take_add_one, List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]
  rfl

/-- One more count. -/
theorem Lc_snoc (aR k : ℕ) (x : ℤ) (hx : (cnt C₀ n p i b).getD k 0 = x) (hk : k < 12) :
    Lc C₀ n p i b aR k ++ [x] = Lc C₀ n p i b aR (k + 1) := by
  rw [Lc, Lc, List.append_assoc, List.append_assoc, List.append_assoc, ← hx]
  congr 3
  have h : k < (cnt C₀ n p i b).length := hk
  rw [List.take_add_one, List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]
  rfl

theorem E62_eq (aR : ℕ) : E62 C₀ n p i b aR = Lc C₀ n p i b aR 12 := by
  rw [E62, Lc, List.take_of_length_le (by rfl)]

theorem PT_env {P : LProg} {L L' : List ℤ} {Q : Mem → Prop} {o : List ℤ} {W B : ℕ} (h : L = L')
    (hT : PT P L' Q o W B) : PT P L Q o W B := h ▸ hT

end Env

/-! ## The counts -/

/-- The body of A1's `phase_twin`. -/
def PhT (T : LProg) (c j : ℕ) : Prop := ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

theorem phT_ex : ∃ T c j, PhT T c j := A1.phase_twin

/-- Below the top level, the working width of each read is `W`. -/
theorem bits_reads (C : Config) [NeZero C.Q] (i : ℕ) (hi : i + 1 ≤ C.J) :
    FieldRead.bits (AssembledBit.W C) (FieldRead.Div.target C i) (Enum.card (TgtT C i)) = AssembledBit.W C ∧
      FieldRead.bits (AssembledBit.W C) (FieldRead.Div.wct C i) C.Q = AssembledBit.W C ∧
      FieldRead.bits (AssembledBit.W C) (lDiv C i) (2 ^ C.K₁) = AssembledBit.W C := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := reads_le C i
  have e : Enum.card (TgtT C i) = dim C (i + 1) + C.L := tgt_eq C i
  exact ⟨bits_W (lt_W C hi h1) (by rw [e]; exact lt_W C hi h2), bits_W (lt_W C hi h3) (lt_W C hi h4),
    bits_W (lt_W C hi h5) (lt_W C hi h6)⟩

section Rest

variable {TA Tq Tr Tm : LProg} {cA jA Cq Cr Cm : ℕ}

theorem natAbs_lt {x B Z : ℕ} (hx : x < 2 ^ B) (hZ : B ≤ Z) : ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hZ)

/-- **The counts** of the phase block and of the three reads, then the body. -/
theorem rest_pt (hA : PhT TA cA jA) (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm)
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) (aR : ℕ) (body : LProg) (o : List ℤ) (Wb Bb B : ℕ)
    (hb : PT body (E62 C₀ n p i b aR) (QR aR (regW C₀ n p i)) o Wb Bb) (hBb : Bb ≤ B)
    (hpos : pos₄ (final C₀ n p) (exponent C₀ n p) i b < 2 ^ B)
    (hfA : (b + tailWork C₀ n p i cA jA).size + cA * (tailSmall C₀ n p i + 1) ≤ B)
    (hfT : frB Cq Cr Cm (pos₁ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
      (FieldRead.Div.target (final C₀ n p) i) (Enum.card (TgtT (final C₀ n p) i)) ≤ B)
    (hfO : frB Cq Cr Cm (pos₂ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
      (FieldRead.Div.wct (final C₀ n p) i) (final C₀ n p).Q ≤ B)
    (hfL : frB Cq Cr Cm (pos₃ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
      (lDiv (final C₀ n p) i) (2 ^ (final C₀ n p).K₁) ≤ B) :
    PT (restP TA Tq Tr Tm body) (Lc C₀ n p i b aR 0) (QR aR (regW C₀ n p i)) o
      (tailWork C₀ n p i cA jA + 3 * (KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3) + 24 + Wb) B := by
  obtain ⟨hbT, hbO, hbL⟩ := bits_reads (final C₀ n p) i hi
  have hreg : (regW C₀ n p i).length = AssembledBit.W (final C₀ n p) := cRegP_length _ _ _
  have hQ : W5ak.HMono (QR aR (regW C₀ n p i)) := W5ak.hmono_and W5ak.hmono_true (W5ak.hmono_heapAt _ _)
  set Q := QR aR (regW C₀ n p i) with hQdef
  set Wf := KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3 with hWf
  have hp1 : pos₁ (final C₀ n p) (exponent C₀ n p) i b = b + (fullA C₀ n p i b).length := rfl
  have hp2 : pos₂ (final C₀ n p) (exponent C₀ n p) i b =
      pos₁ (final C₀ n p) (exponent C₀ n p) i b + (rT C₀ n p i b).length := rfl
  have hp3 : pos₃ (final C₀ n p) (exponent C₀ n p) i b =
      pos₂ (final C₀ n p) (exponent C₀ n p) i b + (rO C₀ n p i b).length := rfl
  have hp4 : pos₄ (final C₀ n p) (exponent C₀ n p) i b =
      pos₃ (final C₀ n p) (exponent C₀ n p) i b + (rL C₀ n p i b).length := rfl
  have hval : ∀ Z x, B ≤ Z → x ≤ pos₄ (final C₀ n p) (exponent C₀ n p) i b → ((x : ℕ) : ℤ).natAbs < 2 ^ Z :=
    fun Z x hZ hx => natAbs_lt (lt_of_le_of_lt hx hpos) hZ
  have hl : ∀ k, k ≤ 12 → (Lc C₀ n p i b aR k).length = 50 + k := fun k hk => Lc_length C₀ n p i b aR k hk
  have hb' : PT body (Lc C₀ n p i b aR 12) Q o Wb B := by
    rw [← E62_eq]; exact pt_mono hb le_rfl hBb
  -- the read of the label (`pos₃ → pos₄`)
  have aL := pt_bind (L := Lc C₀ n p i b aR 11) (Q := Q) .add (av 58) (av 60) (ws_av (hl 11 (by norm_num)) (by norm_num))
    (ws_av (hl 11 (by norm_num)) (by norm_num)) (x := ((pos₄ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ))
    (by show ((pos₃ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ) + ((rL C₀ n p i b).length : ℤ) = _
        rw [hp4, Nat.cast_add])
    (PT_env (Lc_snoc C₀ n p i b aR 11 _ rfl (by norm_num)) hb')
    (fun Z m hZ _ _ _ _ => hval Z _ hZ le_rfl)
  have dL := pt_bind (L := Lc C₀ n p i b aR 10) (Q := Q) .div (av 59) (al 3) (ws_av (hl 10 (by norm_num)) (by norm_num))
    trivial (x := ((rL C₀ n p i b).length : ℤ))
    (by show ((encGtL (rL C₀ n p i b)).length : ℤ) / 3 = _; rw [W5ak.encGtL_length]; exact W5ak.div3 _)
    (PT_env (Lc_snoc C₀ n p i b aR 10 _ rfl (by norm_num)) aL)
    (fun Z m hZ _ _ _ _ => hval Z _ hZ (by rw [hp4]; omega))
  have frL : PT ((frP Tq Tr Tm).call 5 59 [av 58, av 19, av 39, av 27, av 49]) (Lc C₀ n p i b aR 9) Q
      (encGtL (rL C₀ n p i b)) Wf B := by
    have h := W5ak.pt_call (L := Lc C₀ n p i b aR 9) (Q := Q)
      (fr_pt hq hr hm (pos₃ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
        (lDiv (final C₀ n p) i) (2 ^ (final C₀ n p).K₁) aR (regW C₀ n p i) hreg)
      [av 58, av 19, av 39, av 27, av 49] rfl (ws_of_len (hl 9 (by norm_num)) (by simp [Atom.WS]))
      (fun m hm => ⟨rfl, hm.2⟩) (fun _ _ => rfl)
    refine pt_eq (pt_mono h le_rfl (max_le hfL (by simp [argsLmax, Atom.lmax]))) ?_
    show encGtL (frV _ _ _ _ _) = encGtL (FieldRead.gates _ _ _ _ _)
    rw [fr_gates hbL]; rfl
  have cL := W5ak.pt_count (L := Lc C₀ n p i b aR 9) (Q := Q) hQ frL (PT_env (Lc_snoc C₀ n p i b aR 9 _ rfl (by norm_num)) dL)
  -- the read of the offset (`pos₂ → pos₃`)
  have aO := pt_bind (L := Lc C₀ n p i b aR 8) (Q := Q) .add (av 55) (av 57) (ws_av (hl 8 (by norm_num)) (by norm_num))
    (ws_av (hl 8 (by norm_num)) (by norm_num)) (x := ((pos₃ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ))
    (by show ((pos₂ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ) + ((rO C₀ n p i b).length : ℤ) = _
        rw [hp3, Nat.cast_add])
    (PT_env (Lc_snoc C₀ n p i b aR 8 _ rfl (by norm_num)) cL)
    (fun Z m hZ _ _ _ _ => hval Z _ (le_trans (by simp) hZ) (by rw [hp4]; omega))
  have dO := pt_bind (L := Lc C₀ n p i b aR 7) (Q := Q) .div (av 56) (al 3) (ws_av (hl 7 (by norm_num)) (by norm_num))
    trivial (x := ((rO C₀ n p i b).length : ℤ))
    (by show ((encGtL (rO C₀ n p i b)).length : ℤ) / 3 = _; rw [W5ak.encGtL_length]; exact W5ak.div3 _)
    (PT_env (Lc_snoc C₀ n p i b aR 7 _ rfl (by norm_num)) aO)
    (fun Z m hZ _ _ _ _ => hval Z _ (le_trans (by simp) hZ) (by rw [hp4, hp3]; omega))
  have frO : PT ((frP Tq Tr Tm).call 5 56 [av 55, av 19, av 37, av 7, av 49]) (Lc C₀ n p i b aR 6) Q
      (encGtL (rO C₀ n p i b)) Wf B := by
    have h := W5ak.pt_call (L := Lc C₀ n p i b aR 6) (Q := Q)
      (fr_pt hq hr hm (pos₂ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
        (FieldRead.Div.wct (final C₀ n p) i) (final C₀ n p).Q aR (regW C₀ n p i) hreg)
      [av 55, av 19, av 37, av 7, av 49] rfl (ws_of_len (hl 6 (by norm_num)) (by simp [Atom.WS]))
      (fun m hm => ⟨rfl, hm.2⟩) (fun _ _ => rfl)
    refine pt_eq (pt_mono h le_rfl (max_le hfO (by simp [argsLmax, Atom.lmax]))) ?_
    show encGtL (frV _ _ _ _ _) = encGtL (FieldRead.gates _ _ _ _ _)
    rw [fr_gates hbO]; rfl
  have cO := W5ak.pt_count (L := Lc C₀ n p i b aR 6) (Q := Q) hQ frO (PT_env (Lc_snoc C₀ n p i b aR 6 _ rfl (by norm_num)) dO)
  -- the read of the target (`pos₁ → pos₂`)
  have aT := pt_bind (L := Lc C₀ n p i b aR 5) (Q := Q) .add (av 52) (av 54) (ws_av (hl 5 (by norm_num)) (by norm_num))
    (ws_av (hl 5 (by norm_num)) (by norm_num)) (x := ((pos₂ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ))
    (by show ((pos₁ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ) + ((rT C₀ n p i b).length : ℤ) = _
        rw [hp2, Nat.cast_add])
    (PT_env (Lc_snoc C₀ n p i b aR 5 _ rfl (by norm_num)) cO)
    (fun Z m hZ _ _ _ _ => hval Z _ (le_trans (by simp) hZ) (by rw [hp4, hp3]; omega))
  have dT := pt_bind (L := Lc C₀ n p i b aR 4) (Q := Q) .div (av 53) (al 3) (ws_av (hl 4 (by norm_num)) (by norm_num))
    trivial (x := ((rT C₀ n p i b).length : ℤ))
    (by show ((encGtL (rT C₀ n p i b)).length : ℤ) / 3 = _; rw [W5ak.encGtL_length]; exact W5ak.div3 _)
    (PT_env (Lc_snoc C₀ n p i b aR 4 _ rfl (by norm_num)) aT)
    (fun Z m hZ _ _ _ _ => hval Z _ (le_trans (by simp) hZ) (by rw [hp4, hp3, hp2]; omega))
  have frT : PT ((frP Tq Tr Tm).call 5 53 [av 52, av 19, av 32, av 31, av 49]) (Lc C₀ n p i b aR 3) Q
      (encGtL (rT C₀ n p i b)) Wf B := by
    have hv : argVals (Lc C₀ n p i b aR 3) [av 52, av 19, av 32, av 31, av 49] =
        [((pos₁ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ), ((AssembledBit.W (final C₀ n p) : ℕ) : ℤ),
          ((FieldRead.Div.target (final C₀ n p) i : ℕ) : ℤ), ((Enum.card (TgtT (final C₀ n p) i) : ℕ) : ℤ),
          (aR : ℤ)] := by
      rw [target_div]; rfl
    have h := W5ak.pt_call (L := Lc C₀ n p i b aR 3) (Q := Q)
      (fr_pt hq hr hm (pos₁ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
        (FieldRead.Div.target (final C₀ n p) i) (Enum.card (TgtT (final C₀ n p) i)) aR (regW C₀ n p i) hreg)
      [av 52, av 19, av 32, av 31, av 49] rfl (ws_of_len (hl 3 (by norm_num)) (by simp [Atom.WS]))
      (fun m hm => ⟨hv, hm.2⟩) (fun _ _ => rfl)
    refine pt_eq (pt_mono h le_rfl (max_le hfT (by simp [argsLmax, Atom.lmax]))) ?_
    show encGtL (frV _ _ _ _ _) = encGtL (FieldRead.gates _ _ _ _ _)
    rw [fr_gates hbT]; rfl
  have cT := W5ak.pt_count (L := Lc C₀ n p i b aR 3) (Q := Q) hQ frT (PT_env (Lc_snoc C₀ n p i b aR 3 _ rfl (by norm_num)) dT)
  -- the phase block (`b → pos₁`)
  have aA := pt_bind (L := Lc C₀ n p i b aR 2) (Q := Q) .add (av 26) (av 51) (ws_av (hl 2 (by norm_num)) (by norm_num))
    (ws_av (hl 2 (by norm_num)) (by norm_num)) (x := ((pos₁ (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ))
    (by show ((b : ℕ) : ℤ) + ((fullA C₀ n p i b).length : ℤ) = _
        rw [hp1, Nat.cast_add])
    (PT_env (Lc_snoc C₀ n p i b aR 2 _ rfl (by norm_num)) cT)
    (fun Z m hZ _ _ _ _ => hval Z _ (le_trans (by simp) hZ) (by rw [hp4, hp3, hp2]; omega))
  have dA := pt_bind (L := Lc C₀ n p i b aR 1) (Q := Q) .div (av 50) (al 3) (ws_av (hl 1 (by norm_num)) (by norm_num))
    trivial (x := ((fullA C₀ n p i b).length : ℤ))
    (by show ((encGtL (fullA C₀ n p i b)).length : ℤ) / 3 = _; rw [W5ak.encGtL_length]; exact W5ak.div3 _)
    (PT_env (Lc_snoc C₀ n p i b aR 1 _ rfl (by norm_num)) aA)
    (fun Z m hZ _ _ _ _ => hval Z _ (le_trans (by simp) hZ) (by rw [hp4, hp3, hp2, hp1]; omega))
  have phA : PT (TA.call 27 50 (idArgs 27)) (Lc C₀ n p i b aR 0) Q (encGtL (fullA C₀ n p i b))
      (tailWork C₀ n p i cA jA) B := by
    have h := W5ak.pt_call (L := Lc C₀ n p i b aR 0) (Q := Q) (hA C₀ n p i b hi) (idArgs 27) (idArgs_length 27)
      (ws_of_len (hl 0 (by norm_num)) (fun a ha => by
        simp only [idArgs, List.mem_map, List.mem_range] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        show j < 50 + 0; omega))
      (fun m _ => argVals_idArgs (partArgs_len C₀ n p i b)) (fun _ _ => rfl)
    refine pt_mono h le_rfl (max_le hfA ?_)
    have : argsLmax (idArgs 27) = 0 := by
      apply Nat.le_zero.mp
      apply argsLmax_le
      intro a ha
      simp only [idArgs, List.mem_map, List.mem_range] at ha
      obtain ⟨j, _, rfl⟩ := ha
      exact le_refl _
    omega
  have cA' := W5ak.pt_count (L := Lc C₀ n p i b aR 0) (Q := Q) hQ phA (PT_env (Lc_snoc C₀ n p i b aR 0 _ rfl (by norm_num)) dA)
  refine pt_mono cA' ?_ (by simp only [max_le_iff, le_refl, and_self])
  omega

end Rest

/-! ## The numbers -/

/-- The numbers of the prefix are at most `card (i+1)` (a few at most `3 card (i+1)`). -/
theorem nums_le (C : Config) [NeZero C.Q] (i : ℕ) :
    2 ^ C.K₂ * 2 ^ C.K₁ ≤ cS C ∧ 2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) ≤ cS C ∧ cS C * 2 ≤ card C (i + 1) ∧
      card C i * (cS C * 2) * C.Q ≤ lDiv C i := by
  have h1 := cS_pos C
  have h2 := gR_pos C i
  have h3 : 1 ≤ card C i := AssembledBit.card_pos C i
  have h4 : 1 ≤ dim C (i + 1) + C.L := by have := dim_pos C (i + 1); omega
  have hQ : 1 ≤ C.Q := NeZero.pos C.Q
  have hcd : cS C = 2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcd]
    calc 2 ^ C.K₂ * 2 ^ C.K₁ = 1 * (2 ^ C.K₂ * 2 ^ C.K₁) * 1 := by ring
      _ ≤ 2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.one_le_two_pow) hQ
  · rw [hcd]; exact Nat.le_mul_of_pos_right _ hQ
  · rw [card_succ_eq, rest_eq]
    calc cS C * 2 = 1 * (1 * (1 * 1) * (cS C * 2)) * 1 := by ring
      _ ≤ (dim C (i + 1) + C.L) * (gR C i * (2 * cS C) * (cS C * 2)) * card C i :=
        Nat.mul_le_mul (Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 (by omega)))) h3
  · rw [lDiv_eq]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))

/-- TwinNum's power gadget with its work as stated. -/
theorem powG' {k : ℕ} {c : Atom} {T : LProg} (V : List ℤ) (hV : V.length = k) (K : ℕ)
    (hcv : c.ev V = K) (hc : c.WS k) (hcl : c.lmax = 0) {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + 2) (fun ys _ => ys = V ++ [((2 ^ K : ℕ) : ℤ), 0]) (fun _ _ => O)
      (fun _ => WT) (fun _ => BT)) (B : ℕ) (hB : BT ≤ B) (hKB : K < B) (hB2 : 2 ≤ B) :
    IsTwin (TN.powG k c T) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => 13 + 14 * K + WT) (fun _ => B) :=
  TN.powG_twin V hV K hcv hc hcl hT _ B le_rfl hB hKB hB2

/-- TwinNum's size gadget with its work as stated. -/
theorem sizeG' {k : ℕ} {x0 c : Atom} {T : LProg} (V : List ℤ) (hV : V.length = k) (x K : ℕ)
    (hxv : x0.ev V = x) (hcv : c.ev V = K) (hxK : x < 2 ^ K) (hx0 : x0.WS k) (hx0l : x0.lmax = 0)
    (hc : c.WS k) (hcl : c.lmax = 0) {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + 2) (fun ys _ => ys = V ++ [0, (Nat.size x : ℤ)]) (fun _ _ => O)
      (fun _ => WT) (fun _ => BT)) (B : ℕ) (hB : BT ≤ B) (hxB : x < 2 ^ B) (hB2 : 2 ≤ B) :
    IsTwin (TN.sizeG k x0 c T) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => 13 + 16 * K + WT) (fun _ => B) :=
  TN.sizeG_twin V hV x K hxv hcv hxK hx0 hx0l hc hcl hT _ B le_rfl hB hxB hB2

section Pre

variable {TA Taf Tq Tr Tm : LProg} {cA jA Ca Cq Cr Cm : ℕ}

theorem Ln20_mem (C₀ n p i b aR : ℕ) :
    Ln C₀ n p i b 20 ++ [((encL (regW C₀ n p i)).length : ℤ), ((aR + (encL (regW C₀ n p i)).length : ℕ) : ℤ),
      (aR : ℤ)] = Lc C₀ n p i b aR 0 := by
  rw [Ln, Lc, List.append_assoc, List.take_of_length_le (by rfl)]
  rfl

/-- The work of the prefix. -/
noncomputable def preW (C₀ n p i cA jA Ca Cq Cr Cm : ℕ) : ℕ :=
  200 + 14 * (final C₀ n p).K₁ + 14 * (final C₀ n p).K₂ + 16 * AssembledBit.D (final C₀ n p) +
    Ca * (AssembledBit.W (final C₀ n p) + 1) + 7 * AssembledBit.W (final C₀ n p) + tailWork C₀ n p i cA jA +
    3 * (KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3)


/-- The work of the prefix, as a pure inequality. -/
theorem preW_bound (a1 a2 d w t kf ca wb : ℕ) :
    13 + 14 * a1 + (13 + 14 * a2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (13 + 16 * (d + 2) + (1 + (1 + (ca + 7 * w + (t + 3 * kf + 24 + wb) + 10))))))))))))))))) ≤
      200 + 14 * a1 + 14 * a2 + 16 * d + ca + 7 * w + t + 3 * kf + wb := by
  omega

/-- **The prefix**, at the argument list `partArgs`. -/
theorem pre_pt (hA : PhT TA cA jA) (haf : AfT Taf Ca) (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm)
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) (body : LProg) (o : List ℤ) (Wb Bb B : ℕ)
    (hb : ∀ aR, PT body (E62 C₀ n p i b aR) (QR aR (regW C₀ n p i)) o Wb Bb) (hBb : Bb ≤ B)
    (hK₁ : (final C₀ n p).K₁ < B) (hK₂ : (final C₀ n p).K₂ < B) (hB2 : 2 ≤ B)
    (hnum : 4 * card (final C₀ n p) (i + 1) + AssembledBit.W (final C₀ n p) + AssembledBit.D (final C₀ n p) + 8 <
      2 ^ B)
    (hpos : pos₄ (final C₀ n p) (exponent C₀ n p) i b < 2 ^ B)
    (hfA : (b + tailWork C₀ n p i cA jA).size + cA * (tailSmall C₀ n p i + 1) ≤ B)
    (hfAf : (AssembledBit.W (final C₀ n p) + 2 + 1 * AssembledBit.W (final C₀ n p)).size + Ca ≤ B)
    (hfT : frB Cq Cr Cm (pos₁ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
      (FieldRead.Div.target (final C₀ n p) i) (Enum.card (TgtT (final C₀ n p) i)) ≤ B)
    (hfO : frB Cq Cr Cm (pos₂ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
      (FieldRead.Div.wct (final C₀ n p) i) (final C₀ n p).Q ≤ B)
    (hfL : frB Cq Cr Cm (pos₃ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
      (lDiv (final C₀ n p) i) (2 ^ (final C₀ n p).K₁) ≤ B) :
    PT (preP TA Taf Tq Tr Tm body) (partArgs C₀ n p i b) (fun _ => True) o
      (preW C₀ n p i cA jA Ca Cq Cr Cm + Wb) B := by
  have hi1 : i + 1 ≤ (final C₀ n p).J := hi
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := reads_le (final C₀ n p) i
  obtain ⟨u1, u2, u3, u4⟩ := nums_le (final C₀ n p) i
  have hcD := card_le_D (final C₀ n p) hi1
  have hcd : cS (final C₀ n p) = cSf C₀ n p := rfl
  have hwct : FieldRead.Div.wct (final C₀ n p) i = card (final C₀ n p) i * (cSf C₀ n p * 2) := rfl
  have hlD : lDiv (final C₀ n p) i =
      card (final C₀ n p) i * (cSf C₀ n p * 2) * (final C₀ n p).Q * (2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁) :=
    rfl
  rw [hcd] at u1 u2 u3 u4
  rw [hwct] at r3
  rw [hlD] at r5 u4
  set cc := card (final C₀ n p) (i + 1) with hcc
  have hx3 : xS C₀ n p i ≤ 3 * cc := by unfold xS; omega
  have hlt : ∀ x : ℕ, x ≤ 4 * cc + AssembledBit.W (final C₀ n p) + AssembledBit.D (final C₀ n p) + 8 →
      ∀ Z, B ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z :=
    fun x hx Z hZ => natAbs_lt (lt_of_le_of_lt hx hnum) hZ
  have hl : ∀ k, k ≤ 20 → (Ln C₀ n p i b k).length = 27 + k := fun k hk => Ln_length C₀ n p i b k hk
  -- the copy of the register word, then the counts
  have hrest : ∀ aR, PT (restP TA Tq Tr Tm body) (Ln C₀ n p i b 20 ++ [((encL (regW C₀ n p i)).length : ℤ),
      ((aR + (encL (regW C₀ n p i)).length : ℕ) : ℤ), (aR : ℤ)]) (fun m => True ∧ HeapAt m aR (encL (regW C₀ n p i))) o
      (tailWork C₀ n p i cA jA + 3 * (KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3) + 24 + Wb) B :=
    fun aR => PT_env (Ln20_mem C₀ n p i b aR)
      (rest_pt hA hq hr hm C₀ n p i b hi aR body o Wb Bb B (hb aR) hBb hpos hfA hfT hfO hfL)
  have affPT : PT (Taf.call 3 47 [av 46, al 1, av 19]) (Ln C₀ n p i b 20) (fun _ => True) (encL (regW C₀ n p i))
      (Ca * (AssembledBit.W (final C₀ n p) + 1)) B := by
    have h := W5ak.pt_call (L := Ln C₀ n p i b 20) (Q := fun _ => True)
      (haf (AssembledBit.W (final C₀ n p) + 2) 1 (AssembledBit.W (final C₀ n p))) [av 46, al 1, av 19] rfl
      (ws_of_len (hl 20 le_rfl) (by simp [Atom.WS])) (fun _ _ => rfl) (fun _ _ => rfl)
    refine pt_eq (pt_mono h le_rfl (max_le hfAf (le_trans (by simp [argsLmax, Atom.lmax]) hB2))) ?_
    rw [regW, cRegP_eq]
    exact congrArg encL (List.map_congr_left (fun t _ => by ring))
  have matPT := W5ak.pt_mat (L := Ln C₀ n p i b 20) (Q := fun _ => True) W5ak.hmono_true affPT hrest
  -- `selM + 2`, `W + 2`
  have b46 := pt_bind (L := Ln C₀ n p i b 19) (Q := fun _ => True) .add (av 19) (al 2)
    (ws_av (hl 19 (by norm_num)) (by norm_num)) trivial (x := ((AssembledBit.W (final C₀ n p) + 2 : ℕ) : ℤ))
    (by show ((AssembledBit.W (final C₀ n p) : ℕ) : ℤ) + 2 = _; rw [Nat.cast_add, Nat.cast_ofNat])
    (PT_env (Ln_snoc C₀ n p i b 19 _ rfl (by norm_num)) matPT)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have b45 := pt_bind (L := Ln C₀ n p i b 18) (Q := fun _ => True) .add (av 44) (al 2)
    (ws_av (hl 18 (by norm_num)) (by norm_num)) trivial (x := (((xS C₀ n p i).size + 2 : ℕ) : ℤ))
    (by show (((xS C₀ n p i).size : ℕ) : ℤ) + 2 = _; rw [Nat.cast_add, Nat.cast_ofNat])
    (PT_env (Ln_snoc C₀ n p i b 18 _ rfl (by norm_num)) b46)
    (fun Z m hZ _ _ _ _ => hlt _ (by
      have : (xS C₀ n p i).size ≤ xS C₀ n p i := Nat.size_le.mpr Nat.lt_two_pow_self
      omega) Z (le_trans (by simp) hZ))
  -- `selM`: TwinNum's size gadget
  have hxK : xS C₀ n p i < 2 ^ (AssembledBit.D (final C₀ n p) + 2) := by
    have : 2 ^ (AssembledBit.D (final C₀ n p) + 2) = 4 * 2 ^ AssembledBit.D (final C₀ n p) := by
      rw [pow_add]; ring
    rw [this]
    have := Nat.two_pow_pos (AssembledBit.D (final C₀ n p))
    omega
  have hT45 : IsTwin (binds2 (matP 47 (shiftP (Taf.call 3 47 [av 46, al 1, av 19]) 47 1) (restP TA Tq Tr Tm body)))
      (43 + 2) (fun ys _ => ys = Ln C₀ n p i b 16 ++ [0, ((xS C₀ n p i).size : ℤ)]) (fun _ _ => o)
      (fun _ => 1 + (1 + (Ca * (AssembledBit.W (final C₀ n p) + 1) + 7 * (encL (regW C₀ n p i)).length +
        (tailWork C₀ n p i cA jA + 3 * (KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3) + 24 + Wb) + 10)))
      (fun _ => max B B) := by
    have e : Ln C₀ n p i b 16 ++ [0, ((xS C₀ n p i).size : ℤ)] = Ln C₀ n p i b 18 := by
      rw [show ([0, ((xS C₀ n p i).size : ℤ)] : List ℤ) = [0] ++ [((xS C₀ n p i).size : ℤ)] from rfl,
        ← List.append_assoc, Ln_snoc C₀ n p i b 16 0 rfl (by norm_num),
        Ln_snoc C₀ n p i b 17 ((xS C₀ n p i).size : ℤ) rfl (by norm_num)]
    have h := W5ak.of_pt_true b45 le_rfl le_rfl
    rw [hl 18 (by norm_num), ← e] at h
    exact h
  have hS := sizeG' (k := 43) (x0 := av 41) (c := av 42) (Ln C₀ n p i b 16) (hl 16 (by norm_num))
    (xS C₀ n p i) (AssembledBit.D (final C₀ n p) + 2) rfl rfl hxK (show 41 < 43 by omega) rfl
    (show 42 < 43 by omega) rfl hT45 B (by simp) (lt_of_le_of_lt (by omega) hnum) hB2
  have hS16 : PT (TN.sizeG 43 (av 41) (av 42) (binds2 (matP 47 (shiftP (Taf.call 3 47 [av 46, al 1, av 19]) 47 1)
      (restP TA Tq Tr Tm body)))) (Ln C₀ n p i b 16) (fun _ => True) o
      (13 + 16 * (AssembledBit.D (final C₀ n p) + 2) + (1 + (1 + (Ca * (AssembledBit.W (final C₀ n p) + 1) + 7 * (encL (regW C₀ n p i)).length + (tailWork C₀ n p i cA jA + 3 * (KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3) + 24 + Wb) + 10)))) B := by
    refine W5ak.pt_of_free ?_
    rw [hl 16 (by norm_num)]
    exact hS
  have c15 := pt_bind (L := Ln C₀ n p i b 15) (Q := fun _ => True) .add (av 20) (al 2)
    (ws_av (hl 15 (by norm_num)) (by norm_num)) trivial
    (x := ((AssembledBit.D (final C₀ n p) + 2 : ℕ) : ℤ))
    (by show ((AssembledBit.D (final C₀ n p) : ℕ) : ℤ) + 2 = _; rw [Nat.cast_add, Nat.cast_ofNat])
    (PT_env (Ln_snoc C₀ n p i b 15 _ rfl (by norm_num)) hS16)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c14 := pt_bind (L := Ln C₀ n p i b 14) (Q := fun _ => True) .add (av 40) (av 27)
    (ws_av (hl 14 (by norm_num)) (by norm_num)) (ws_av (hl 14 (by norm_num)) (by norm_num))
    (x := ((xS C₀ n p i : ℕ) : ℤ))
    (by show ((dim (final C₀ n p) (i + 1) + (final C₀ n p).L + (final C₀ n p).Q : ℕ) : ℤ) + ((2 ^ (final C₀ n p).K₁ : ℕ) : ℤ) = _; exact (Nat.cast_add _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 14 _ rfl (by norm_num)) c15)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c13 := pt_bind (L := Ln C₀ n p i b 13) (Q := fun _ => True) .add (av 31) (av 7)
    (ws_av (hl 13 (by norm_num)) (by norm_num)) (ws_av (hl 13 (by norm_num)) (by norm_num))
    (x := ((dim (final C₀ n p) (i + 1) + (final C₀ n p).L + (final C₀ n p).Q : ℕ) : ℤ))
    (by show ((dim (final C₀ n p) (i + 1) + (final C₀ n p).L : ℕ) : ℤ) + ((final C₀ n p).Q : ℤ) = _; exact (Nat.cast_add _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 13 _ rfl (by norm_num)) c14)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c12 := pt_bind (L := Ln C₀ n p i b 12) (Q := fun _ => True) .mul (av 38) (av 33)
    (ws_av (hl 12 (by norm_num)) (by norm_num)) (ws_av (hl 12 (by norm_num)) (by norm_num))
    (x := ((card (final C₀ n p) i * (cSf C₀ n p * 2) * (final C₀ n p).Q * (2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁) : ℕ) : ℤ))
    (by show ((card (final C₀ n p) i * (cSf C₀ n p * 2) * (final C₀ n p).Q : ℕ) : ℤ) * ((2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁ : ℕ) : ℤ) = _; exact (Nat.cast_mul _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 12 _ rfl (by norm_num)) c13)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c11 := pt_bind (L := Ln C₀ n p i b 11) (Q := fun _ => True) .mul (av 37) (av 7)
    (ws_av (hl 11 (by norm_num)) (by norm_num)) (ws_av (hl 11 (by norm_num)) (by norm_num))
    (x := ((card (final C₀ n p) i * (cSf C₀ n p * 2) * (final C₀ n p).Q : ℕ) : ℤ))
    (by show ((card (final C₀ n p) i * (cSf C₀ n p * 2) : ℕ) : ℤ) * ((final C₀ n p).Q : ℤ) = _; exact (Nat.cast_mul _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 11 _ rfl (by norm_num)) c12)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c10 := pt_bind (L := Ln C₀ n p i b 10) (Q := fun _ => True) .mul (av 22) (av 36)
    (ws_av (hl 10 (by norm_num)) (by norm_num)) (ws_av (hl 10 (by norm_num)) (by norm_num))
    (x := ((card (final C₀ n p) i * (cSf C₀ n p * 2) : ℕ) : ℤ))
    (by show ((card (final C₀ n p) i : ℕ) : ℤ) * ((cSf C₀ n p * 2 : ℕ) : ℤ) = _; exact (Nat.cast_mul _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 10 _ rfl (by norm_num)) c11)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c9 := pt_bind (L := Ln C₀ n p i b 9) (Q := fun _ => True) .mul (av 35) (al 2)
    (ws_av (hl 9 (by norm_num)) (by norm_num)) trivial
    (x := ((cSf C₀ n p * 2 : ℕ) : ℤ))
    (by show ((cSf C₀ n p : ℕ) : ℤ) * 2 = _; rw [Nat.cast_mul, Nat.cast_ofNat])
    (PT_env (Ln_snoc C₀ n p i b 9 _ rfl (by norm_num)) c10)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c8 := pt_bind (L := Ln C₀ n p i b 8) (Q := fun _ => True) .mul (av 34) (av 7)
    (ws_av (hl 8 (by norm_num)) (by norm_num)) (ws_av (hl 8 (by norm_num)) (by norm_num))
    (x := ((cSf C₀ n p : ℕ) : ℤ))
    (by show ((2 ^ (final C₀ n p).K₁ * (2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁) : ℕ) : ℤ) * ((final C₀ n p).Q : ℤ) = _; exact (Nat.cast_mul _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 8 _ rfl (by norm_num)) c9)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c7 := pt_bind (L := Ln C₀ n p i b 7) (Q := fun _ => True) .mul (av 27) (av 33)
    (ws_av (hl 7 (by norm_num)) (by norm_num)) (ws_av (hl 7 (by norm_num)) (by norm_num))
    (x := ((2 ^ (final C₀ n p).K₁ * (2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁) : ℕ) : ℤ))
    (by show ((2 ^ (final C₀ n p).K₁ : ℕ) : ℤ) * ((2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁ : ℕ) : ℤ) = _; exact (Nat.cast_mul _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 7 _ rfl (by norm_num)) c8)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c6 := pt_bind (L := Ln C₀ n p i b 6) (Q := fun _ => True) .mul (av 29) (av 27)
    (ws_av (hl 6 (by norm_num)) (by norm_num)) (ws_av (hl 6 (by norm_num)) (by norm_num))
    (x := ((2 ^ (final C₀ n p).K₂ * 2 ^ (final C₀ n p).K₁ : ℕ) : ℤ))
    (by show ((2 ^ (final C₀ n p).K₂ : ℕ) : ℤ) * ((2 ^ (final C₀ n p).K₁ : ℕ) : ℤ) = _; exact (Nat.cast_mul _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 6 _ rfl (by norm_num)) c7)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  have c5 := pt_bind (L := Ln C₀ n p i b 5) (Q := fun _ => True) .div (av 23) (av 31)
    (ws_av (hl 5 (by norm_num)) (by norm_num)) (ws_av (hl 5 (by norm_num)) (by norm_num))
    (x := ((card (final C₀ n p) (i + 1) / (dim (final C₀ n p) (i + 1) + (final C₀ n p).L) : ℕ) : ℤ))
    (by show ((card (final C₀ n p) (i + 1) : ℕ) : ℤ) / ((dim (final C₀ n p) (i + 1) + (final C₀ n p).L : ℕ) : ℤ) = _; exact (Int.natCast_div _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 5 _ rfl (by norm_num)) c6)
    (fun Z m hZ _ _ _ _ => hlt _ (by have := Nat.div_le_self (card (final C₀ n p) (i + 1)) (dim (final C₀ n p) (i + 1) + (final C₀ n p).L); omega) Z (le_trans (by simp) hZ))
  have c4 := pt_bind (L := Ln C₀ n p i b 4) (Q := fun _ => True) .add (av 16) (av 3)
    (ws_av (hl 4 (by norm_num)) (by norm_num)) (ws_av (hl 4 (by norm_num)) (by norm_num))
    (x := ((dim (final C₀ n p) (i + 1) + (final C₀ n p).L : ℕ) : ℤ))
    (by show ((dim (final C₀ n p) (i + 1) : ℕ) : ℤ) + ((final C₀ n p).L : ℤ) = _; exact (Nat.cast_add _ _).symm)
    (PT_env (Ln_snoc C₀ n p i b 4 _ rfl (by norm_num)) c5)
    (fun Z m hZ _ _ _ _ => hlt _ (by omega) Z (le_trans (by simp) hZ))
  -- the powers: TwinNum's power gadget
  have e4 : Ln C₀ n p i b 2 ++ [((2 ^ (final C₀ n p).K₂ : ℕ) : ℤ), 0] = Ln C₀ n p i b 4 := by
    rw [show ([((2 ^ (final C₀ n p).K₂ : ℕ) : ℤ), 0] : List ℤ) = [((2 ^ (final C₀ n p).K₂ : ℕ) : ℤ)] ++ [0] from rfl,
      ← List.append_assoc, Ln_snoc C₀ n p i b 2 ((2 ^ (final C₀ n p).K₂ : ℕ) : ℤ) rfl (by norm_num),
      Ln_snoc C₀ n p i b 3 0 rfl (by norm_num)]
  have h4 := W5ak.of_pt_true c4 le_rfl le_rfl
  rw [hl 4 (by norm_num), ← e4] at h4
  have hP29 := powG' (k := 29) (c := av 6) (Ln C₀ n p i b 2) (hl 2 (by norm_num)) (final C₀ n p).K₂ rfl
    (show 6 < 29 by omega) rfl h4 B le_rfl hK₂ hB2
  have hP27 := powG' (k := 27) (c := av 5) (partArgs C₀ n p i b) (partArgs_len C₀ n p i b) (final C₀ n p).K₁ rfl
    (show 5 < 27 by omega) rfl hP29 B le_rfl hK₁ hB2
  refine pt_mono (W5ak.pt_of_free (Q := fun _ => True) hP27) ?_ le_rfl
  have hrl : (encL (regW C₀ n p i)).length = AssembledBit.W (final C₀ n p) := by
    rw [← cRegP_length (final C₀ n p) (exponent C₀ n p) i]; simp [encL, regW]
  rw [hrl]
  unfold preW
  exact preW_bound _ _ _ _ _ _ _ _

end Pre

end W5akP

end RandomSubcubic

end LinearQuerySynthesis
