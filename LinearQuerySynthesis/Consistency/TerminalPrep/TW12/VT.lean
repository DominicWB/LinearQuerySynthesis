import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.LayT
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`vT n p = nLets Ltr (V0 n p)`: from `V0 = [K₁, D, qQ, Kh, rCh, |TWrX|, |PrepA|]` (read off TwinNum's `prmV`),
71 binders compute every start and length of the runs of the terminal's preparation tables (`ps*`:
index pairs into `vT`). `vT_eq`: its explicit value; `vT_i`: the entries used.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW12

open IBC IBC.LP IBC.LP.TW12K Elem Elem.GenQ PrepGW

/-- The base values, in the order of their binding levels. -/
def V0 (n p : ℕ) : List ℕ :=
  [Prm.K₁ n p,
    Prm.D n p,
    Prm.qQ n p,
    Prm.Kh n p,
    rCh n p,
    Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)),
    Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))]

/-- **The binders of the table.** -/
def Ltr : List TN.Stp :=
  [(.add, (.var 1), (.lit 3)),
    (.add, (.var 2), (.var 2)),
    (.add, (.var 8), (.var 7)),
    (.add, (.var 9), (.lit 2)),
    (.mul, (.lit 4), (.var 4)),
    (.add, (.var 11), (.lit 8)),
    (.add, (.var 3), (.var 12)),
    (.add, (.var 10), (.var 13)),
    (.add, (.var 0), (.var 0)),
    (.add, (.var 15), (.lit 2)),
    (.add, (.var 16), (.var 0)),
    (.add, (.var 17), (.var 14)),
    (.add, (.var 18), (.var 0)),
    (.add, (.var 19), (.var 2)),
    (.add, (.var 20), (.var 4)),
    (.add, (.var 21), (.lit 2)),
    (.add, (.var 0), (.var 14)),
    (.add, (.var 10), (.var 3)),
    (.add, (.var 17), (.var 10)),
    (.add, (.var 2), (.lit 1)),
    (.add, (.var 17), (.var 26)),
    (.add, (.var 17), (.var 24)),
    (.add, (.var 4), (.var 4)),
    (.add, (.var 29), (.lit 4)),
    (.mul, (.lit 9), (.var 4)),
    (.add, (.var 5), (.var 31)),
    (.add, (.var 32), (.lit 11)),
    (.add, (.var 28), (.var 30)),
    (.mul, (.lit 48), (.var 4)),
    (.add, (.var 35), (.lit 194)),
    (.add, (.var 33), (.var 30)),
    (.add, (.var 37), (.lit 4)),
    (.add, (.var 38), (.var 36)),
    (.add, (.var 39), (.lit 2)),
    (.mul, (.lit 200), (.var 2)),
    (.mul, (.lit 200), (.var 4)),
    (.add, (.var 41), (.var 42)),
    (.add, (.var 43), (.lit 702)),
    (.add, (.var 40), (.var 44)),
    (.add, (.var 45), (.lit 2)),
    (.mul, (.lit 13), (.var 2)),
    (.mul, (.lit 13), (.var 4)),
    (.add, (.var 47), (.var 48)),
    (.add, (.var 49), (.lit 67)),
    (.add, (.var 46), (.var 50)),
    (.add, (.var 51), (.lit 2)),
    (.mul, (.lit 20), (.var 4)),
    (.add, (.var 53), (.lit 102)),
    (.add, (.var 52), (.var 54)),
    (.add, (.var 55), (.lit 1)),
    (.mul, (.lit 14), (.var 2)),
    (.add, (.var 57), (.lit 44)),
    (.add, (.var 5), (.var 6)),
    (.monus, (.var 59), (.var 58)),
    (.monus, (.var 60), (.var 56)),
    (.add, (.var 4), (.lit 3)),
    (.add, (.var 2), (.var 62)),
    (.add, (.var 4), (.lit 2)),
    (.add, (.var 0), (.lit 1)),
    (.monus, (.var 0), (.lit 8)),
    (.monus, (.var 0), (.var 66)),
    (.mul, (.lit 42), (.var 67)),
    (.add, (.var 68), (.lit 55)),
    (.add, (.var 15), (.lit 4)),
    (.mul, (.var 69), (.var 70)),
    (.add, (.var 71), (.lit 2)),
    (.add, (.var 70), (.var 72)),
    (.add, (.lit 0), (.lit 1)),
    (.add, (.lit 0), (.lit 2)),
    (.add, (.var 31), (.lit 11)),
    (.add, (.lit 0), (.lit 4))]

/-- **The table of run starts and lengths.** -/
def vT (n p : ℕ) : List ℕ := nLets Ltr (V0 n p)

/-- The table, explicitly (the computed shape). -/
def vTc (n p : ℕ) : List ℕ :=
  [Prm.K₁ n p,
    Prm.D n p,
    Prm.qQ n p,
    Prm.Kh n p,
    rCh n p,
    Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)),
    Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)),
    (Prm.D n p) + 3,
    (Prm.qQ n p) + (Prm.qQ n p),
    ((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3),
    (((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2,
    4 * (rCh n p),
    (4 * (rCh n p)) + 8,
    (Prm.Kh n p) + ((4 * (rCh n p)) + 8),
    ((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)),
    (Prm.K₁ n p) + (Prm.K₁ n p),
    ((Prm.K₁ n p) + (Prm.K₁ n p)) + 2,
    (((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p),
    ((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8))),
    (((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)))) + (Prm.K₁ n p),
    ((((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)))) + (Prm.K₁ n p)) + (Prm.qQ n p),
    (((((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)))) + (Prm.K₁ n p)) + (Prm.qQ n p)) + (rCh n p),
    ((((((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)))) + (Prm.K₁ n p)) + (Prm.qQ n p)) + (rCh n p)) + 2,
    (Prm.K₁ n p) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8))),
    ((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + (Prm.Kh n p),
    ((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + ((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2),
    (Prm.qQ n p) + 1,
    ((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + ((Prm.qQ n p) + 1),
    ((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + (Prm.Kh n p)),
    (rCh n p) + (rCh n p),
    ((rCh n p) + (rCh n p)) + 4,
    9 * (rCh n p),
    (Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p)),
    ((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11,
    (((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + (Prm.Kh n p))) + (((rCh n p) + (rCh n p)) + 4),
    48 * (rCh n p),
    (48 * (rCh n p)) + 194,
    (((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4),
    ((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4,
    (((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194),
    ((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2,
    200 * (Prm.qQ n p),
    200 * (rCh n p),
    (200 * (Prm.qQ n p)) + (200 * (rCh n p)),
    ((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702,
    (((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702),
    ((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2,
    13 * (Prm.qQ n p),
    13 * (rCh n p),
    (13 * (Prm.qQ n p)) + (13 * (rCh n p)),
    ((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67,
    (((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67),
    ((((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67)) + 2,
    20 * (rCh n p),
    (20 * (rCh n p)) + 102,
    (((((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67)) + 2) + ((20 * (rCh n p)) + 102),
    ((((((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67)) + 2) + ((20 * (rCh n p)) + 102)) + 1,
    14 * (Prm.qQ n p),
    (14 * (Prm.qQ n p)) + 44,
    (Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))),
    ((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))) - ((14 * (Prm.qQ n p)) + 44),
    (((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))) - ((14 * (Prm.qQ n p)) + 44)) - (((((((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67)) + 2) + ((20 * (rCh n p)) + 102)) + 1),
    (rCh n p) + 3,
    (Prm.qQ n p) + ((rCh n p) + 3),
    (rCh n p) + 2,
    (Prm.K₁ n p) + 1,
    (Prm.K₁ n p) - 8,
    (Prm.K₁ n p) - ((Prm.K₁ n p) - 8),
    42 * ((Prm.K₁ n p) - ((Prm.K₁ n p) - 8)),
    (42 * ((Prm.K₁ n p) - ((Prm.K₁ n p) - 8))) + 55,
    ((Prm.K₁ n p) + (Prm.K₁ n p)) + 4,
    ((42 * ((Prm.K₁ n p) - ((Prm.K₁ n p) - 8))) + 55) * (((Prm.K₁ n p) + (Prm.K₁ n p)) + 4),
    (((42 * ((Prm.K₁ n p) - ((Prm.K₁ n p) - 8))) + 55) * (((Prm.K₁ n p) + (Prm.K₁ n p)) + 4)) + 2,
    (((Prm.K₁ n p) + (Prm.K₁ n p)) + 4) + ((((42 * ((Prm.K₁ n p) - ((Prm.K₁ n p) - 8))) + 55) * (((Prm.K₁ n p) + (Prm.K₁ n p)) + 4)) + 2),
    0 + 1,
    0 + 2,
    (9 * (rCh n p)) + 11,
    0 + 4]

set_option maxRecDepth 20000 in
theorem vT_eq (n p : ℕ) : vT n p = vTc n p := by
  simp only [vT, Ltr, V0, vTc, nLets, nOp, aN, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero]
  rfl

theorem vT_length (n p : ℕ) : (vT n p).length = 78 := by rw [vT_eq]; rfl

theorem vT_0 (n p : ℕ) : (vT n p).getD 0 0 = Prm.K₁ n p := by rw [vT_eq]; rfl
theorem vT_2 (n p : ℕ) : (vT n p).getD 2 0 = Prm.qQ n p := by rw [vT_eq]; rfl
theorem vT_3 (n p : ℕ) : (vT n p).getD 3 0 = Prm.Kh n p := by rw [vT_eq]; rfl
theorem vT_5 (n p : ℕ) : (vT n p).getD 5 0 = Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) := by rw [vT_eq]; rfl
theorem vT_14 (n p : ℕ) : (vT n p).getD 14 0 = ((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)) := by rw [vT_eq]; rfl
theorem vT_16 (n p : ℕ) : (vT n p).getD 16 0 = ((Prm.K₁ n p) + (Prm.K₁ n p)) + 2 := by rw [vT_eq]; rfl
theorem vT_17 (n p : ℕ) : (vT n p).getD 17 0 = (((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p) := by rw [vT_eq]; rfl
theorem vT_18 (n p : ℕ) : (vT n p).getD 18 0 = ((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8))) := by rw [vT_eq]; rfl
theorem vT_19 (n p : ℕ) : (vT n p).getD 19 0 = (((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)))) + (Prm.K₁ n p) := by rw [vT_eq]; rfl
theorem vT_20 (n p : ℕ) : (vT n p).getD 20 0 = ((((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)))) + (Prm.K₁ n p)) + (Prm.qQ n p) := by rw [vT_eq]; rfl
theorem vT_22 (n p : ℕ) : (vT n p).getD 22 0 = ((((((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8)))) + (Prm.K₁ n p)) + (Prm.qQ n p)) + (rCh n p)) + 2 := by rw [vT_eq]; rfl
theorem vT_23 (n p : ℕ) : (vT n p).getD 23 0 = (Prm.K₁ n p) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + ((Prm.Kh n p) + ((4 * (rCh n p)) + 8))) := by rw [vT_eq]; rfl
theorem vT_25 (n p : ℕ) : (vT n p).getD 25 0 = ((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + ((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) := by rw [vT_eq]; rfl
theorem vT_26 (n p : ℕ) : (vT n p).getD 26 0 = (Prm.qQ n p) + 1 := by rw [vT_eq]; rfl
theorem vT_27 (n p : ℕ) : (vT n p).getD 27 0 = ((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + ((Prm.qQ n p) + 1) := by rw [vT_eq]; rfl
theorem vT_28 (n p : ℕ) : (vT n p).getD 28 0 = ((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + (Prm.Kh n p)) := by rw [vT_eq]; rfl
theorem vT_30 (n p : ℕ) : (vT n p).getD 30 0 = ((rCh n p) + (rCh n p)) + 4 := by rw [vT_eq]; rfl
theorem vT_33 (n p : ℕ) : (vT n p).getD 33 0 = ((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11 := by rw [vT_eq]; rfl
theorem vT_34 (n p : ℕ) : (vT n p).getD 34 0 = (((((Prm.K₁ n p) + (Prm.K₁ n p)) + 2) + (Prm.K₁ n p)) + (((((Prm.qQ n p) + (Prm.qQ n p)) + ((Prm.D n p) + 3)) + 2) + (Prm.Kh n p))) + (((rCh n p) + (rCh n p)) + 4) := by rw [vT_eq]; rfl
theorem vT_36 (n p : ℕ) : (vT n p).getD 36 0 = (48 * (rCh n p)) + 194 := by rw [vT_eq]; rfl
theorem vT_37 (n p : ℕ) : (vT n p).getD 37 0 = (((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4) := by rw [vT_eq]; rfl
theorem vT_38 (n p : ℕ) : (vT n p).getD 38 0 = ((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4 := by rw [vT_eq]; rfl
theorem vT_39 (n p : ℕ) : (vT n p).getD 39 0 = (((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194) := by rw [vT_eq]; rfl
theorem vT_40 (n p : ℕ) : (vT n p).getD 40 0 = ((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2 := by rw [vT_eq]; rfl
theorem vT_44 (n p : ℕ) : (vT n p).getD 44 0 = ((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702 := by rw [vT_eq]; rfl
theorem vT_45 (n p : ℕ) : (vT n p).getD 45 0 = (((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702) := by rw [vT_eq]; rfl
theorem vT_46 (n p : ℕ) : (vT n p).getD 46 0 = ((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2 := by rw [vT_eq]; rfl
theorem vT_50 (n p : ℕ) : (vT n p).getD 50 0 = ((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67 := by rw [vT_eq]; rfl
theorem vT_51 (n p : ℕ) : (vT n p).getD 51 0 = (((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67) := by rw [vT_eq]; rfl
theorem vT_52 (n p : ℕ) : (vT n p).getD 52 0 = ((((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67)) + 2 := by rw [vT_eq]; rfl
theorem vT_54 (n p : ℕ) : (vT n p).getD 54 0 = (20 * (rCh n p)) + 102 := by rw [vT_eq]; rfl
theorem vT_55 (n p : ℕ) : (vT n p).getD 55 0 = (((((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67)) + 2) + ((20 * (rCh n p)) + 102) := by rw [vT_eq]; rfl
theorem vT_56 (n p : ℕ) : (vT n p).getD 56 0 = ((((((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67)) + 2) + ((20 * (rCh n p)) + 102)) + 1 := by rw [vT_eq]; rfl
theorem vT_58 (n p : ℕ) : (vT n p).getD 58 0 = (14 * (Prm.qQ n p)) + 44 := by rw [vT_eq]; rfl
theorem vT_59 (n p : ℕ) : (vT n p).getD 59 0 = (Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) := by rw [vT_eq]; rfl
theorem vT_60 (n p : ℕ) : (vT n p).getD 60 0 = ((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))) - ((14 * (Prm.qQ n p)) + 44) := by rw [vT_eq]; rfl
theorem vT_61 (n p : ℕ) : (vT n p).getD 61 0 = (((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))) - ((14 * (Prm.qQ n p)) + 44)) - (((((((((((((Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) + (9 * (rCh n p))) + 11) + (((rCh n p) + (rCh n p)) + 4)) + 4) + ((48 * (rCh n p)) + 194)) + 2) + (((200 * (Prm.qQ n p)) + (200 * (rCh n p))) + 702)) + 2) + (((13 * (Prm.qQ n p)) + (13 * (rCh n p))) + 67)) + 2) + ((20 * (rCh n p)) + 102)) + 1) := by rw [vT_eq]; rfl
theorem vT_62 (n p : ℕ) : (vT n p).getD 62 0 = (rCh n p) + 3 := by rw [vT_eq]; rfl
theorem vT_63 (n p : ℕ) : (vT n p).getD 63 0 = (Prm.qQ n p) + ((rCh n p) + 3) := by rw [vT_eq]; rfl
theorem vT_64 (n p : ℕ) : (vT n p).getD 64 0 = (rCh n p) + 2 := by rw [vT_eq]; rfl
theorem vT_65 (n p : ℕ) : (vT n p).getD 65 0 = (Prm.K₁ n p) + 1 := by rw [vT_eq]; rfl
theorem vT_73 (n p : ℕ) : (vT n p).getD 73 0 = (((Prm.K₁ n p) + (Prm.K₁ n p)) + 4) + ((((42 * ((Prm.K₁ n p) - ((Prm.K₁ n p) - 8))) + 55) * (((Prm.K₁ n p) + (Prm.K₁ n p)) + 4)) + 2) := by rw [vT_eq]; rfl
theorem vT_74 (n p : ℕ) : (vT n p).getD 74 0 = 0 + 1 := by rw [vT_eq]; rfl
theorem vT_75 (n p : ℕ) : (vT n p).getD 75 0 = 0 + 2 := by rw [vT_eq]; rfl
theorem vT_76 (n p : ℕ) : (vT n p).getD 76 0 = (9 * (rCh n p)) + 11 := by rw [vT_eq]; rfl
theorem vT_77 (n p : ℕ) : (vT n p).getD 77 0 = 0 + 4 := by rw [vT_eq]; rfl

/-! ### The index pairs of the tables -/

def psOff : List (ℕ × ℕ) := [(19, 2)]
def psTgL : List (ℕ × ℕ) := [(16, 23)]
def psTgP : List (ℕ × ℕ) := [(18, 0), (17, 14)]
def psSub : List (ℕ × ℕ) := [(17, 2), (19, 2), (60, 58)]
def psXor : List (ℕ × ℕ) := [(25, 3), (19, 2), (56, 61)]
def psCrD : List (ℕ × ℕ) := [(27, 26), (19, 2), (28, 30)]
def psCrP : List (ℕ × ℕ) := [(39, 75)]
def psCrW : List (ℕ × ℕ) := [(40, 44)]
def psPo : List (ℕ × ℕ) := [(33, 30)]
def psPhD : List (ℕ × ℕ) := [(34, 30)]
def psPhP : List (ℕ × ℕ) := [(37, 77)]
def psPhW : List (ℕ × ℕ) := [(38, 36)]
def psRwC : List (ℕ × ℕ) := [(33, 30), (22, 74)]
def psRwG : List (ℕ × ℕ) := [(20, 64), (5, 76)]
def psNiD : List (ℕ × ℕ) := [(19, 63)]
def psNiP : List (ℕ × ℕ) := [(45, 75)]
def psNiW : List (ℕ × ℕ) := [(46, 50)]
def psRuD : List (ℕ × ℕ) := [(20, 62)]
def psRuP : List (ℕ × ℕ) := [(51, 75)]
def psRuW : List (ℕ × ℕ) := [(52, 54)]
def psScal : List (ℕ × ℕ) := [(22, 74), (55, 74), (22, 74)]
def psMix : List (ℕ × ℕ) := [(0, 65), (16, 0), (59, 73)]

end TW12

end GenA2

end RS

end Refined

end LinearQuerySynthesis
