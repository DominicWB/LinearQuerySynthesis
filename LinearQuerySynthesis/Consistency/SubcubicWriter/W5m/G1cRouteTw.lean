import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cRouteBr

set_option autoImplicit false

/-! Supporting definitions and lemmas (`L14`, `x0N`, `uN`, `RV`, `G26`, `rowRSt`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute

section RouteTw

variable (d s W e z o aA aB aC aD aZ : ℕ)

def L14 : List ℤ := [(d : ℤ), (s : ℤ), (W : ℤ), (e : ℤ), (z : ℤ), (o : ℤ), (aA : ℤ), (aB : ℤ), (aC : ℤ), (aD : ℤ),
  (aZ : ℤ)] ++ encL [d + s, d + s + d, d + s + d + (d + s + d)]

/-- Class indicators of a coordinate. -/
def x0N (I : ℕ) : ℕ := if i0N d s I < d then 1 else 0
def uN (I : ℕ) : ℕ := if i0N d s I < d + s then 1 else 0

/-- The values bound for a coordinate (levels `15 … 25` for a row, `27 … 37` for a column). -/
def RV (I : ℕ) : List ℕ :=
  [rN d s I, rN d s I * (d + s + d), i0N d s I, x0N d s I, uN d s I, uN d s I - x0N d s I, 1 - uN d s I,
    (uN d s I - x0N d s I) * d, (1 - uN d s I) * (d + s), i0N d s I - (uN d s I - x0N d s I) * d,
    iiN d s (i0N d s I)]

def G26 (I : ℕ) : List ℤ := L14 d s W e z o aA aB aC aD aZ ++ [(I : ℤ)] ++ encL (RV d s I)

def rowRSt : List Step :=
  [.b .le (av 12) (av 14), .b .mul (av 15) (av 12), .b .sub (av 14) (av 16), .b .lt (av 17) (av 0),
    .b .lt (av 17) (av 11), .b .sub (av 19) (av 18), .b .sub (al 1) (av 19), .b .mul (av 20) (av 0),
    .b .mul (av 21) (av 11), .b .sub (av 17) (av 22), .b .sub (av 24) (av 23)]

theorem sched_rowR (I : ℕ) (mm : Mem) :
    sched mm (L14 d s W e z o aA aB aC aD aZ ++ [(I : ℤ)]) rowRSt = G26 d s W e z o aA aB aC aD aZ I := by
  simp only [sched, Step.val, rowRSt, L14, G26, RV, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  unfold x0N uN iiN rN
  unfold i0N
  have zS : ((d : ℤ) + s + d ≤ I) ↔ (d + s + d ≤ I) := by omega
  by_cases h1 : d + s + d ≤ I
  · have z2 : ((I : ℤ) - (d + s + d) < d) ↔ (I - (d + s + d) < d) := by omega
    have z3 : ((I : ℤ) - (d + s + d) < d + s) ↔ (I - (d + s + d) < d + s) := by omega
    by_cases h2 : I - (d + s + d) < d <;> by_cases h3 : I - (d + s + d) < d + s
    all_goals simp [h1, h2, h3, zS, z2, z3]
    all_goals omega
  · have z2 : ((I : ℤ) < d) ↔ (I < d) := by omega
    have z3 : ((I : ℤ) < d + s) ↔ (I < d + s) := by omega
    by_cases h2 : I < d <;> by_cases h3 : I < d + s
    all_goals simp [h1, h2, h3, zS, z2, z3]
    all_goals omega

def G38 (I J : ℕ) : List ℤ := G26 d s W e z o aA aB aC aD aZ I ++ [(J : ℤ)] ++ encL (RV d s J)

def colRSt : List Step :=
  [.b .le (av 12) (av 26), .b .mul (av 27) (av 12), .b .sub (av 26) (av 28), .b .lt (av 29) (av 0),
    .b .lt (av 29) (av 11), .b .sub (av 31) (av 30), .b .sub (al 1) (av 31), .b .mul (av 32) (av 0),
    .b .mul (av 33) (av 11), .b .sub (av 29) (av 34), .b .sub (av 36) (av 35)]

theorem sched_colR (I J : ℕ) (mm : Mem) :
    sched mm (G26 d s W e z o aA aB aC aD aZ I ++ [(J : ℤ)]) colRSt = G38 d s W e z o aA aB aC aD aZ I J := by
  simp only [sched, Step.val, colRSt, L14, G26, G38, RV, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  unfold x0N uN iiN rN
  unfold i0N
  have zS : ((d : ℤ) + s + d ≤ J) ↔ (d + s + d ≤ J) := by omega
  by_cases h1 : d + s + d ≤ J
  · have z2 : ((J : ℤ) - (d + s + d) < d) ↔ (J - (d + s + d) < d) := by omega
    have z3 : ((J : ℤ) - (d + s + d) < d + s) ↔ (J - (d + s + d) < d + s) := by omega
    by_cases h2 : J - (d + s + d) < d <;> by_cases h3 : J - (d + s + d) < d + s
    all_goals simp [h1, h2, h3, zS, z2, z3]
    all_goals omega
  · have z2 : ((J : ℤ) < d) ↔ (J < d) := by omega
    have z3 : ((J : ℤ) < d + s) ↔ (J < d + s) := by omega
    by_cases h2 : J < d <;> by_cases h3 : J < d + s
    all_goals simp [h1, h2, h3, zS, z2, z3]
    all_goals omega

/-- Equality indicator. -/
def eqN (a b : ℕ) : ℕ := if a = b then 1 else 0

/-- The site values of `route … gSite` (levels `38 … 46`). -/
def SVG (I J : ℕ) : List ℕ :=
  [x0N d s I * (1 - uN d s J), x0N d s I * (uN d s J - x0N d s J), (uN d s I - x0N d s I) * (1 - uN d s J),
    (uN d s I - x0N d s I) * (uN d s J - x0N d s J), (1 - uN d s I) * (1 - uN d s J),
    eqN (iiN d s (i0N d s I)) (iiN d s (i0N d s J)), eqN (rN d s I) (rN d s J),
    (1 - uN d s I) * (1 - uN d s J) * eqN (iiN d s (i0N d s I)) (iiN d s (i0N d s J)),
    (1 - uN d s I) * (1 - uN d s J) * eqN (iiN d s (i0N d s I)) (iiN d s (i0N d s J)) * eqN (rN d s I) (rN d s J)]

/-- The site values of `route … pSite` (levels `38 … 46`). -/
def SVP (I J : ℕ) : List ℕ :=
  [(uN d s I - x0N d s I) * (uN d s J - x0N d s J), x0N d s I * x0N d s J, (1 - uN d s I) * (1 - uN d s J),
    x0N d s I * x0N d s J + (1 - uN d s I) * (1 - uN d s J), eqN (iiN d s (i0N d s I)) (iiN d s (i0N d s J)),
    eqN (rN d s I) (rN d s J),
    (x0N d s I * x0N d s J + (1 - uN d s I) * (1 - uN d s J)) * eqN (iiN d s (i0N d s I)) (iiN d s (i0N d s J)),
    (x0N d s I * x0N d s J + (1 - uN d s I) * (1 - uN d s J)) * eqN (iiN d s (i0N d s I)) (iiN d s (i0N d s J)) *
      eqN (rN d s I) (rN d s J),
    (x0N d s I * x0N d s J + (1 - uN d s I) * (1 - uN d s J)) * eqN (iiN d s (i0N d s I)) (iiN d s (i0N d s J)) *
      eqN (rN d s I) (rN d s J)]

def siteGSt : List Step :=
  [.b .mul (av 18) (av 33), .b .mul (av 18) (av 32), .b .mul (av 20) (av 33), .b .mul (av 20) (av 32),
    .b .mul (av 21) (av 33), .b .eq (av 25) (av 37), .b .eq (av 15) (av 27), .b .mul (av 42) (av 43),
    .b .mul (av 45) (av 44)]

def sitePSt : List Step :=
  [.b .mul (av 20) (av 32), .b .mul (av 18) (av 30), .b .mul (av 21) (av 33), .b .add (av 39) (av 40),
    .b .eq (av 25) (av 37), .b .eq (av 15) (av 27), .b .mul (av 41) (av 42), .b .mul (av 44) (av 43),
    .b .add (av 45) (al 0)]

theorem sched_siteG (I J : ℕ) (mm : Mem) :
    sched mm (G38 d s W e z o aA aB aC aD aZ I J) siteGSt =
      G38 d s W e z o aA aB aC aD aZ I J ++ encL (SVG d s I J) := by
  simp only [sched, Step.val, siteGSt, L14, G26, G38, RV, SVG, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  simp [eqN, Nat.cast_ite]

theorem sched_siteP (I J : ℕ) (mm : Mem) :
    sched mm (G38 d s W e z o aA aB aC aD aZ I J) sitePSt =
      G38 d s W e z o aA aB aC aD aZ I J ++ encL (SVP d s I J) := by
  simp only [sched, Step.val, sitePSt, L14, G26, G38, RV, SVP, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  simp [eqN, Nat.cast_ite]

end RouteTw

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
