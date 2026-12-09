import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Tbl
set_option autoImplicit false

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Prm` (`tbS1`, `tbS2`, `tbS3`, `tbS4`, `tbS5`, `W0`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

def tbS1 : List Stp :=
  [(.add, .var 11, .lit 1),
    (.mul, .var 12, .var 2),
    (.mul, .lit 2, .var 13),
    (.add, .var 1, .lit 8),
    (.add, .var 15, .var 8),
    (.div, .var 16, .lit 2),
    (.add, .var 14, .var 17),
    (.add, .var 0, .var 11),
    (.add, .var 19, .lit 2)]

def tbS2 : List Stp :=
  [(.add, .var 10, .lit 84),
    (.mul, .lit 2, .var 23),
    (.add, .var 22, .var 24),
    (.add, .var 25, .lit 3)]

def tbS3 : List Stp :=
  [(.add, .var 0, .var 1),
    (.mul, .lit 16384, .var 29),
    (.add, .var 30, .lit 16383),
    (.add, .var 29, .lit 15)]

def tbS4 : List Stp :=
  [(.mul, .lit 2, .var 34),
    (.add, .var 1, .var 35),
    (.add, .var 36, .lit 97),
    (.add, .var 23, .lit 3),
    (.add, .var 26, .lit 1),
    (.add, .var 39, .var 39),
    (.add, .var 40, .var 38),
    (.add, .var 37, .lit 2),
    (.mul, .lit 4, .var 42),
    (.add, .var 28, .var 43),
    (.add, .var 41, .var 44),
    (.add, .var 22, .var 45),
    (.eq, .var 0, .lit 0),
    (.add, .var 0, .var 47),
    (.mul, .lit 2, .var 11)]

def tbS5 : List Stp :=
  [(.mul, .var 48, .var 53),
    (.add, .var 51, .var 58),
    (.mul, .lit 2, .var 22),
    (.add, .var 60, .var 45),
    (.add, .var 61, .var 26),
    (.add, .var 62, .var 37),
    (.add, .var 63, .lit 3),
    (.mul, .lit 3, .var 22),
    (.add, .var 65, .var 59),
    (.mul, .lit 2, .var 64),
    (.add, .var 66, .var 67),
    (.add, .var 68, .lit 2),
    (.add, .var 60, .var 64),
    (.add, .var 70, .lit 2),
    (.add, .var 22, .var 64),
    (.add, .var 72, .lit 2),
    (.mul, .lit 9, .var 51),
    (.mul, .lit 12, .var 37),
    (.add, .var 74, .var 75),
    (.add, .var 76, .lit 18),
    (.mul, .lit 292, .var 37),
    (.mul, .lit 308, .var 26),
    (.mul, .lit 3, .var 28),
    (.mul, .lit 48, .var 56),
    (.add, .var 78, .var 79),
    (.add, .var 82, .var 80),
    (.add, .var 83, .var 81),
    (.add, .var 84, .lit 1140),
    (.monus, .var 22, .lit 8),
    (.monus, .var 22, .var 86),
    (.mul, .lit 42, .var 87),
    (.add, .var 88, .lit 55),
    (.add, .var 60, .lit 4),
    (.mul, .var 89, .var 90),
    (.add, .var 90, .var 91),
    (.add, .var 92, .lit 2),
    (.mul, .lit 22, .var 22),
    (.add, .var 94, .lit 46),
    (.add, .var 73, .var 22),
    (.mul, .lit 46, .var 96),
    (.add, .var 97, .lit 144),
    (.mul, .lit 16, .var 37),
    (.add, .var 99, .lit 36),
    (.mul, .lit 179, .var 22),
    (.mul, .lit 191, .var 37),
    (.add, .var 101, .var 102),
    (.add, .var 103, .lit 742),
    (.add, .var 85, .var 93),
    (.add, .var 105, .var 95),
    (.add, .var 106, .var 98),
    (.add, .var 107, .var 100),
    (.add, .var 108, .var 104),
    (.add, .var 51, .var 22),
    (.mul, .lit 118, .var 110),
    (.add, .var 111, .lit 474),
    (.add, .var 65, .lit 4),
    (.mul, .lit 42, .var 55),
    (.add, .var 114, .lit 55),
    (.mul, .var 115, .var 113),
    (.add, .var 113, .var 116),
    (.add, .var 117, .lit 2),
    (.add, .var 60, .var 67),
    (.add, .var 119, .lit 2),
    (.add, .var 120, .var 59),
    (.mul, .lit 46, .var 120),
    (.add, .var 122, .lit 144),
    (.add, .var 121, .var 22),
    (.mul, .lit 46, .var 124),
    (.add, .var 125, .lit 144),
    (.add, .var 112, .var 85),
    (.add, .var 127, .var 118),
    (.add, .var 128, .var 95),
    (.add, .var 129, .var 95),
    (.add, .var 130, .var 123),
    (.add, .var 131, .var 126),
    (.add, .var 109, .var 132),
    (.add, .var 71, .var 133),
    (.mul, .var 6, .var 69),
    (.add, .var 135, .var 134),
    (.add, .var 136, .var 77),
    (.add, .var 8, .lit 3),
    (.mul, .lit 4, .var 22),
    (.add, .var 138, .var 139),
    (.add, .var 140, .var 26),
    (.add, .var 137, .var 46),
    (.add, .var 142, .var 141),
    (.add, .var 143, .lit 1),
    (.monus, .var 144, .var 0),
    (.mul, .lit 2, .var 145),
    (.add, .var 146, .lit 9),
    (.add, .var 144, .var 147),
    (.mul, .var 6, .var 59),
    (.add, .var 46, .var 141),
    (.add, .var 150, .var 149)]

/-- The base values. -/
def W0 (n p : ℕ) : List ℕ :=
  [n, p, 2 ^ n, 0, 180 * n, Prm.d₀ n, Prm.J n, 0, Nat.size (Prm.J n), p + 10, p + 10 + Nat.size (Prm.J n),
    Prm.L n p]

def W1 (n p : ℕ) : List ℕ := nLets tbS1 (W0 n p)
def W2 (n p : ℕ) : List ℕ := W1 n p ++ [0, Nat.size ((W1 n p).getD 18 0)]
def W3 (n p : ℕ) : List ℕ := nLets tbS2 (W2 n p)
def W4 (n p : ℕ) : List ℕ := W3 n p ++ [0, Nat.size ((W3 n p).getD 26 0)]
def W5 (n p : ℕ) : List ℕ := nLets tbS3 (W4 n p)
def W6 (n p : ℕ) : List ℕ := W5 n p ++ [0, Nat.size ((W5 n p).getD 31 0)]
def W7 (n p : ℕ) : List ℕ := nLets tbS4 (W6 n p)
def W8 (n p : ℕ) : List ℕ := W7 n p ++ [0, Nat.size ((W7 n p).getD 49 0)]
def W9 (n p : ℕ) : List ℕ := W8 n p ++ [(W8 n p).getD 11 0 / 2 ^ (W8 n p).getD 11 0,
  ∑ j ∈ Finset.range ((W8 n p).getD 11 0), (W8 n p).getD 11 0 / 2 ^ j]
def W10 (n p : ℕ) : List ℕ := W9 n p ++ [0, Nat.size ((W9 n p).getD 11 0)]
def W11 (n p : ℕ) : List ℕ := W10 n p ++ [2 ^ (W10 n p).getD 28 0, 0]
def W12 (n p : ℕ) : List ℕ := nLets tbS5 (W11 n p)

/-- **The program of the table**, then `T`. -/
def prmP (T : LProg) : LProg :=
  baseP (letsP tbS1 (sizeG 21 (.var 18) (.var 20) (letsP tbS2 (sizeG 27 (.var 26) (.var 26)
    (letsP tbS3 (sizeG 33 (.var 31) (.var 32) (letsP tbS4 (sizeG 50 (.var 49) (.var 49)
      (hsumG 52 (.var 11) (.var 11) (sizeG 54 (.var 11) (.var 11) (powG 56 (.var 28)
        (letsP tbS5 T))))))))))))

/-- Entry `j` of the table. -/
def gv (n p j : ℕ) : ℕ := (W12 n p).getD j 0

section Vals

variable (n p : ℕ)

/-- An atom of the table. -/
def aNg (n p : ℕ) : Atom → ℕ
  | .lit k => k.toNat
  | .var i => gv n p i

theorem W1_len : (W1 n p).length = 21 := by simp [W1, W0, nLets_length, tbS1]
theorem W2_len : (W2 n p).length = 23 := by simp [W2, W1_len]
theorem W3_len : (W3 n p).length = 27 := by simp [W3, W2_len, nLets_length, tbS2]
theorem W4_len : (W4 n p).length = 29 := by simp [W4, W3_len]
theorem W5_len : (W5 n p).length = 33 := by simp [W5, W4_len, nLets_length, tbS3]
theorem W6_len : (W6 n p).length = 35 := by simp [W6, W5_len]
theorem W7_len : (W7 n p).length = 50 := by simp [W7, W6_len, nLets_length, tbS4]
theorem W8_len : (W8 n p).length = 52 := by simp [W8, W7_len]
theorem W9_len : (W9 n p).length = 54 := by simp [W9, W8_len]
theorem W10_len : (W10 n p).length = 56 := by simp [W10, W9_len]
theorem W11_len : (W11 n p).length = 58 := by simp [W11, W10_len]
theorem W12_len : (W12 n p).length = 152 := by simp [W12, W11_len, nLets_length, tbS5]

theorem pre_nLets (L : List Stp) (V : List ℕ) : V <+: nLets L V := by
  obtain ⟨t, ht⟩ := nLets_prefix L V
  exact ⟨t, ht.symm⟩

theorem W11_pre : W11 n p <+: W12 n p := pre_nLets _ _
theorem W10_pre : W10 n p <+: W12 n p := (List.prefix_append _ _).trans (W11_pre n p)
theorem W9_pre : W9 n p <+: W12 n p := (List.prefix_append _ _).trans (W10_pre n p)
theorem W8_pre : W8 n p <+: W12 n p := (List.prefix_append _ _).trans (W9_pre n p)
theorem W7_pre : W7 n p <+: W12 n p := (List.prefix_append _ _).trans (W8_pre n p)
theorem W6_pre : W6 n p <+: W12 n p := (pre_nLets _ _).trans (W7_pre n p)
theorem W5_pre : W5 n p <+: W12 n p := (List.prefix_append _ _).trans (W6_pre n p)
theorem W4_pre : W4 n p <+: W12 n p := (pre_nLets _ _).trans (W5_pre n p)
theorem W3_pre : W3 n p <+: W12 n p := (List.prefix_append _ _).trans (W4_pre n p)
theorem W2_pre : W2 n p <+: W12 n p := (pre_nLets _ _).trans (W3_pre n p)
theorem W1_pre : W1 n p <+: W12 n p := (List.prefix_append _ _).trans (W2_pre n p)
theorem W0_pre : W0 n p <+: W12 n p := (pre_nLets _ _).trans (W1_pre n p)

theorem gv_of {V : List ℕ} (h : V <+: W12 n p) {j : ℕ} (hj : j < V.length) : gv n p j = V.getD j 0 :=
  getD_of_prefix h hj

theorem aNg_of {V : List ℕ} (h : V <+: W12 n p) {a : Atom} (ha : a.WS V.length) :
    aNg n p a = aN V a := by
  cases a with
  | lit k => rfl
  | var i => exact gv_of n p h ha

/-- **One step of a table**, read in `gv`. -/
theorem seg_step {V : List ℕ} (L : List Stp) (h : nLets L V <+: W12 n p) (hws : LetsWS V.length L)
    (i : ℕ) (hi : i < L.length) :
    gv n p (V.length + i) = nOp L[i].1 (aNg n p L[i].2.1) (aNg n p L[i].2.2) := by
  have hl : V.length + i < (nLets L V).length := by rw [nLets_length]; omega
  rw [gv_of n p h hl, nLets_getD_step L V hws i hi]
  have hw := letsWS_get L V.length hws i hi
  have e : ∀ a : Atom, a.WS (V.length + L.length) → aN (nLets L V) a = aNg n p a := fun a ha =>
    (aNg_of n p h (by rw [nLets_length]; exact ha)).symm
  rw [e _ hw.1, e _ hw.2]

theorem ws1 : LetsWS 12 tbS1 := by simp [LetsWS, tbS1, Atom.WS]
theorem ws2 : LetsWS 23 tbS2 := by simp [LetsWS, tbS2, Atom.WS]
theorem ws3 : LetsWS 29 tbS3 := by simp [LetsWS, tbS3, Atom.WS]
theorem ws4 : LetsWS 35 tbS4 := by simp [LetsWS, tbS4, Atom.WS]
theorem ws5 : LetsWS 58 tbS5 := by simp [LetsWS, tbS5, Atom.WS]

theorem seg1 (i : ℕ) (hi : i < tbS1.length) :
    gv n p (12 + i) = nOp tbS1[i].1 (aNg n p tbS1[i].2.1) (aNg n p tbS1[i].2.2) := by
  have := seg_step n p tbS1 (W1_pre n p) (by rw [show (W0 n p).length = 12 from rfl]; exact ws1) i hi
  simpa only [show (W0 n p).length = 12 from rfl] using this
theorem seg2 (i : ℕ) (hi : i < tbS2.length) :
    gv n p (23 + i) = nOp tbS2[i].1 (aNg n p tbS2[i].2.1) (aNg n p tbS2[i].2.2) := by
  have := seg_step n p tbS2 (W3_pre n p) (by rw [W2_len]; exact ws2) i hi
  simpa only [W2_len] using this
theorem seg3 (i : ℕ) (hi : i < tbS3.length) :
    gv n p (29 + i) = nOp tbS3[i].1 (aNg n p tbS3[i].2.1) (aNg n p tbS3[i].2.2) := by
  have := seg_step n p tbS3 (W5_pre n p) (by rw [W4_len]; exact ws3) i hi
  simpa only [W4_len] using this
theorem seg4 (i : ℕ) (hi : i < tbS4.length) :
    gv n p (35 + i) = nOp tbS4[i].1 (aNg n p tbS4[i].2.1) (aNg n p tbS4[i].2.2) := by
  have := seg_step n p tbS4 (W7_pre n p) (by rw [W6_len]; exact ws4) i hi
  simpa only [W6_len] using this
theorem seg5 (i : ℕ) (hi : i < tbS5.length) :
    gv n p (58 + i) = nOp tbS5[i].1 (aNg n p tbS5[i].2.1) (aNg n p tbS5[i].2.2) := by
  have := seg_step n p tbS5 (List.prefix_refl _) (by rw [W11_len]; exact ws5) i hi
  simpa only [W11_len] using this

theorem gadget2 {V : List ℕ} (x y : ℕ) (h : V ++ [x, y] <+: W12 n p) :
    gv n p V.length = x ∧ gv n p (V.length + 1) = y := by
  constructor
  · rw [gv_of n p h (by simp)]; simp
  · rw [gv_of n p h (by simp)]; simp

theorem gv_0 : gv n p 0 = n := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_1 : gv n p 1 = p := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_2 : gv n p 2 = 2 ^ n := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_5 : gv n p 5 = Prm.d₀ n := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_6 : gv n p 6 = Prm.J n := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_8 : gv n p 8 = Nat.size (Prm.J n) := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_10 : gv n p 10 = p + 10 + Nat.size (Prm.J n) := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_11 : gv n p 11 = Prm.L n p := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_12 : gv n p 12 = gv n p 11 + 1 := seg1 n p 0 (by decide)
theorem gv_13 : gv n p 13 = gv n p 12 * gv n p 2 := seg1 n p 1 (by decide)
theorem gv_14 : gv n p 14 = 2 * gv n p 13 := seg1 n p 2 (by decide)
theorem gv_15 : gv n p 15 = gv n p 1 + 8 := seg1 n p 3 (by decide)
theorem gv_16 : gv n p 16 = gv n p 15 + gv n p 8 := seg1 n p 4 (by decide)
theorem gv_17 : gv n p 17 = gv n p 16 / 2 := seg1 n p 5 (by decide)
theorem gv_18 : gv n p 18 = gv n p 14 + gv n p 17 := seg1 n p 6 (by decide)
theorem gv_19 : gv n p 19 = gv n p 0 + gv n p 11 := seg1 n p 7 (by decide)
theorem gv_20 : gv n p 20 = gv n p 19 + 2 := seg1 n p 8 (by decide)
theorem gv_22 : gv n p 22 = Nat.size (gv n p 18) := by
  have h := (gadget2 n p _ _ (V := W1 n p) (W2_pre n p)).2
  rw [W1_len] at h
  simp only [Nat.reduceAdd] at h
  rw [h, ← gv_of n p (W1_pre n p) (j := 18) (by rw [W1_len]; omega)]
theorem gv_23 : gv n p 23 = gv n p 10 + 84 := seg2 n p 0 (by decide)
theorem gv_24 : gv n p 24 = 2 * gv n p 23 := seg2 n p 1 (by decide)
theorem gv_25 : gv n p 25 = gv n p 22 + gv n p 24 := seg2 n p 2 (by decide)
theorem gv_26 : gv n p 26 = gv n p 25 + 3 := seg2 n p 3 (by decide)
theorem gv_28 : gv n p 28 = Nat.size (gv n p 26) := by
  have h := (gadget2 n p _ _ (V := W3 n p) (W4_pre n p)).2
  rw [W3_len] at h
  simp only [Nat.reduceAdd] at h
  rw [h, ← gv_of n p (W3_pre n p) (j := 26) (by rw [W3_len]; omega)]
theorem gv_29 : gv n p 29 = gv n p 0 + gv n p 1 := seg3 n p 0 (by decide)
theorem gv_30 : gv n p 30 = 16384 * gv n p 29 := seg3 n p 1 (by decide)
theorem gv_31 : gv n p 31 = gv n p 30 + 16383 := seg3 n p 2 (by decide)
theorem gv_32 : gv n p 32 = gv n p 29 + 15 := seg3 n p 3 (by decide)
theorem gv_34 : gv n p 34 = Nat.size (gv n p 31) := by
  have h := (gadget2 n p _ _ (V := W5 n p) (W6_pre n p)).2
  rw [W5_len] at h
  simp only [Nat.reduceAdd] at h
  rw [h, ← gv_of n p (W5_pre n p) (j := 31) (by rw [W5_len]; omega)]
theorem gv_35 : gv n p 35 = 2 * gv n p 34 := seg4 n p 0 (by decide)
theorem gv_36 : gv n p 36 = gv n p 1 + gv n p 35 := seg4 n p 1 (by decide)
theorem gv_37 : gv n p 37 = gv n p 36 + 97 := seg4 n p 2 (by decide)
theorem gv_38 : gv n p 38 = gv n p 23 + 3 := seg4 n p 3 (by decide)
theorem gv_39 : gv n p 39 = gv n p 26 + 1 := seg4 n p 4 (by decide)
theorem gv_40 : gv n p 40 = gv n p 39 + gv n p 39 := seg4 n p 5 (by decide)
theorem gv_41 : gv n p 41 = gv n p 40 + gv n p 38 := seg4 n p 6 (by decide)
theorem gv_42 : gv n p 42 = gv n p 37 + 2 := seg4 n p 7 (by decide)
theorem gv_43 : gv n p 43 = 4 * gv n p 42 := seg4 n p 8 (by decide)
theorem gv_44 : gv n p 44 = gv n p 28 + gv n p 43 := seg4 n p 9 (by decide)
theorem gv_45 : gv n p 45 = gv n p 41 + gv n p 44 := seg4 n p 10 (by decide)
theorem gv_46 : gv n p 46 = gv n p 22 + gv n p 45 := seg4 n p 11 (by decide)
theorem gv_47 : gv n p 47 = if gv n p 0 = 0 then 1 else 0 := seg4 n p 12 (by decide)
theorem gv_48 : gv n p 48 = gv n p 0 + gv n p 47 := seg4 n p 13 (by decide)
theorem gv_49 : gv n p 49 = 2 * gv n p 11 := seg4 n p 14 (by decide)
theorem gv_51 : gv n p 51 = Nat.size (gv n p 49) := by
  have h := (gadget2 n p _ _ (V := W7 n p) (W8_pre n p)).2
  rw [W7_len] at h
  simp only [Nat.reduceAdd] at h
  rw [h, ← gv_of n p (W7_pre n p) (j := 49) (by rw [W7_len]; omega)]
theorem gv_53 : gv n p 53 = ∑ j ∈ Finset.range (gv n p 11), gv n p 11 / 2 ^ j := by
  have h := (gadget2 n p _ _ (V := W8 n p) (W9_pre n p)).2
  rw [W8_len] at h
  simp only [Nat.reduceAdd] at h
  rw [h, ← gv_of n p (W8_pre n p) (j := 11) (by rw [W8_len]; omega)]
theorem gv_55 : gv n p 55 = Nat.size (gv n p 11) := by
  have h := (gadget2 n p _ _ (V := W9 n p) (W10_pre n p)).2
  rw [W9_len] at h
  simp only [Nat.reduceAdd] at h
  rw [h, ← gv_of n p (W9_pre n p) (j := 11) (by rw [W9_len]; omega)]
theorem gv_56 : gv n p 56 = 2 ^ gv n p 28 := by
  have h := (gadget2 n p _ _ (V := W10 n p) (W11_pre n p)).1
  rw [W10_len] at h
  rw [h, ← gv_of n p (W10_pre n p) (j := 28) (by rw [W10_len]; omega)]
theorem gv_58 : gv n p 58 = gv n p 48 * gv n p 53 := seg5 n p 0 (by decide)
theorem gv_59 : gv n p 59 = gv n p 51 + gv n p 58 := seg5 n p 1 (by decide)
theorem gv_60 : gv n p 60 = 2 * gv n p 22 := seg5 n p 2 (by decide)
theorem gv_61 : gv n p 61 = gv n p 60 + gv n p 45 := seg5 n p 3 (by decide)
theorem gv_62 : gv n p 62 = gv n p 61 + gv n p 26 := seg5 n p 4 (by decide)
theorem gv_63 : gv n p 63 = gv n p 62 + gv n p 37 := seg5 n p 5 (by decide)
theorem gv_64 : gv n p 64 = gv n p 63 + 3 := seg5 n p 6 (by decide)
theorem gv_65 : gv n p 65 = 3 * gv n p 22 := seg5 n p 7 (by decide)
theorem gv_66 : gv n p 66 = gv n p 65 + gv n p 59 := seg5 n p 8 (by decide)
theorem gv_67 : gv n p 67 = 2 * gv n p 64 := seg5 n p 9 (by decide)
theorem gv_68 : gv n p 68 = gv n p 66 + gv n p 67 := seg5 n p 10 (by decide)
theorem gv_69 : gv n p 69 = gv n p 68 + 2 := seg5 n p 11 (by decide)
theorem gv_70 : gv n p 70 = gv n p 60 + gv n p 64 := seg5 n p 12 (by decide)
theorem gv_71 : gv n p 71 = gv n p 70 + 2 := seg5 n p 13 (by decide)
theorem gv_72 : gv n p 72 = gv n p 22 + gv n p 64 := seg5 n p 14 (by decide)
theorem gv_73 : gv n p 73 = gv n p 72 + 2 := seg5 n p 15 (by decide)
theorem gv_74 : gv n p 74 = 9 * gv n p 51 := seg5 n p 16 (by decide)
theorem gv_75 : gv n p 75 = 12 * gv n p 37 := seg5 n p 17 (by decide)
theorem gv_76 : gv n p 76 = gv n p 74 + gv n p 75 := seg5 n p 18 (by decide)
theorem gv_77 : gv n p 77 = gv n p 76 + 18 := seg5 n p 19 (by decide)
theorem gv_78 : gv n p 78 = 292 * gv n p 37 := seg5 n p 20 (by decide)
theorem gv_79 : gv n p 79 = 308 * gv n p 26 := seg5 n p 21 (by decide)
theorem gv_80 : gv n p 80 = 3 * gv n p 28 := seg5 n p 22 (by decide)
theorem gv_81 : gv n p 81 = 48 * gv n p 56 := seg5 n p 23 (by decide)
theorem gv_82 : gv n p 82 = gv n p 78 + gv n p 79 := seg5 n p 24 (by decide)
theorem gv_83 : gv n p 83 = gv n p 82 + gv n p 80 := seg5 n p 25 (by decide)
theorem gv_84 : gv n p 84 = gv n p 83 + gv n p 81 := seg5 n p 26 (by decide)
theorem gv_85 : gv n p 85 = gv n p 84 + 1140 := seg5 n p 27 (by decide)
theorem gv_86 : gv n p 86 = gv n p 22 - 8 := seg5 n p 28 (by decide)
theorem gv_87 : gv n p 87 = gv n p 22 - gv n p 86 := seg5 n p 29 (by decide)
theorem gv_88 : gv n p 88 = 42 * gv n p 87 := seg5 n p 30 (by decide)
theorem gv_89 : gv n p 89 = gv n p 88 + 55 := seg5 n p 31 (by decide)
theorem gv_90 : gv n p 90 = gv n p 60 + 4 := seg5 n p 32 (by decide)
theorem gv_91 : gv n p 91 = gv n p 89 * gv n p 90 := seg5 n p 33 (by decide)
theorem gv_92 : gv n p 92 = gv n p 90 + gv n p 91 := seg5 n p 34 (by decide)
theorem gv_93 : gv n p 93 = gv n p 92 + 2 := seg5 n p 35 (by decide)
theorem gv_94 : gv n p 94 = 22 * gv n p 22 := seg5 n p 36 (by decide)
theorem gv_95 : gv n p 95 = gv n p 94 + 46 := seg5 n p 37 (by decide)
theorem gv_96 : gv n p 96 = gv n p 73 + gv n p 22 := seg5 n p 38 (by decide)
theorem gv_97 : gv n p 97 = 46 * gv n p 96 := seg5 n p 39 (by decide)
theorem gv_98 : gv n p 98 = gv n p 97 + 144 := seg5 n p 40 (by decide)
theorem gv_99 : gv n p 99 = 16 * gv n p 37 := seg5 n p 41 (by decide)
theorem gv_100 : gv n p 100 = gv n p 99 + 36 := seg5 n p 42 (by decide)
theorem gv_101 : gv n p 101 = 179 * gv n p 22 := seg5 n p 43 (by decide)
theorem gv_102 : gv n p 102 = 191 * gv n p 37 := seg5 n p 44 (by decide)
theorem gv_103 : gv n p 103 = gv n p 101 + gv n p 102 := seg5 n p 45 (by decide)
theorem gv_104 : gv n p 104 = gv n p 103 + 742 := seg5 n p 46 (by decide)
theorem gv_105 : gv n p 105 = gv n p 85 + gv n p 93 := seg5 n p 47 (by decide)
theorem gv_106 : gv n p 106 = gv n p 105 + gv n p 95 := seg5 n p 48 (by decide)
theorem gv_107 : gv n p 107 = gv n p 106 + gv n p 98 := seg5 n p 49 (by decide)
theorem gv_108 : gv n p 108 = gv n p 107 + gv n p 100 := seg5 n p 50 (by decide)
theorem gv_109 : gv n p 109 = gv n p 108 + gv n p 104 := seg5 n p 51 (by decide)
theorem gv_110 : gv n p 110 = gv n p 51 + gv n p 22 := seg5 n p 52 (by decide)
theorem gv_111 : gv n p 111 = 118 * gv n p 110 := seg5 n p 53 (by decide)
theorem gv_112 : gv n p 112 = gv n p 111 + 474 := seg5 n p 54 (by decide)
theorem gv_113 : gv n p 113 = gv n p 65 + 4 := seg5 n p 55 (by decide)
theorem gv_114 : gv n p 114 = 42 * gv n p 55 := seg5 n p 56 (by decide)
theorem gv_115 : gv n p 115 = gv n p 114 + 55 := seg5 n p 57 (by decide)
theorem gv_116 : gv n p 116 = gv n p 115 * gv n p 113 := seg5 n p 58 (by decide)
theorem gv_117 : gv n p 117 = gv n p 113 + gv n p 116 := seg5 n p 59 (by decide)
theorem gv_118 : gv n p 118 = gv n p 117 + 2 := seg5 n p 60 (by decide)
theorem gv_119 : gv n p 119 = gv n p 60 + gv n p 67 := seg5 n p 61 (by decide)
theorem gv_120 : gv n p 120 = gv n p 119 + 2 := seg5 n p 62 (by decide)
theorem gv_121 : gv n p 121 = gv n p 120 + gv n p 59 := seg5 n p 63 (by decide)
theorem gv_122 : gv n p 122 = 46 * gv n p 120 := seg5 n p 64 (by decide)
theorem gv_123 : gv n p 123 = gv n p 122 + 144 := seg5 n p 65 (by decide)
theorem gv_124 : gv n p 124 = gv n p 121 + gv n p 22 := seg5 n p 66 (by decide)
theorem gv_125 : gv n p 125 = 46 * gv n p 124 := seg5 n p 67 (by decide)
theorem gv_126 : gv n p 126 = gv n p 125 + 144 := seg5 n p 68 (by decide)
theorem gv_127 : gv n p 127 = gv n p 112 + gv n p 85 := seg5 n p 69 (by decide)
theorem gv_128 : gv n p 128 = gv n p 127 + gv n p 118 := seg5 n p 70 (by decide)
theorem gv_129 : gv n p 129 = gv n p 128 + gv n p 95 := seg5 n p 71 (by decide)
theorem gv_130 : gv n p 130 = gv n p 129 + gv n p 95 := seg5 n p 72 (by decide)
theorem gv_131 : gv n p 131 = gv n p 130 + gv n p 123 := seg5 n p 73 (by decide)
theorem gv_132 : gv n p 132 = gv n p 131 + gv n p 126 := seg5 n p 74 (by decide)
theorem gv_133 : gv n p 133 = gv n p 109 + gv n p 132 := seg5 n p 75 (by decide)

end Vals

end TN

end LP

end IBC

end LinearQuerySynthesis
