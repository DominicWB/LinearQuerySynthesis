import LinearQuerySynthesis.RandomSubcubic.Pipeline
import LinearQuerySynthesis.RandomSubcubic.TraceQC

/-! Whole-tape theorem for the numerical screen. The event reads the
actual first-passing words and requires their *exact* blocks to contract at
every history; the comparison uses (possibly different) rounded matrices.
Inputs are only required on already-certified prefixes. -/
namespace LinearQuerySynthesis.RandomSubcubic.Certified
open History Pipeline ScreenMatrix Exec
open scoped Matrix Matrix.Norms.L2Operator
universe u v
variable {W : Type u} {Y : Type v}

/-- Data for a specified target. The two word-dependent arrays contain the exact comparison block and the
rounded Gaussian-rational copy tested by the compiler. -/
structure Data (W : Type u) (Y : Type v) where
  bits : Nat
  hist : SeedPrefix → List Y
  ws : SeedPrefix → List W
  dflt : W
  s : SeedPrefix → Nat
  k : SeedPrefix → Nat
  exactBlock : (p : SeedPrefix) → Y → W → Matrix (Fin (s p)) (Fin (s p)) ℂ
  coarseBlock : (p : SeedPrefix) → Y → W → QArr (s p) (s p)

variable (D : Data W Y)
def actual (p : SeedPrefix) (i : Nat) := readWord (2^D.bits) (D.ws p) D.dflt i
def rejectWord (p : SeedPrefix) (y : Y) (w : W) :=
  !(TraceQC.accepts (D.coarseBlock p y w) (4*D.k p))
def rejectSeed (p : SeedPrefix) (y : Y) (i : Nat) := rejectWord D p y (actual D p i)

/-- This tests the exact chosen block, not an independently chosen ideal word. -/
def Good : SeedPrefix → Prop
  | [] => True
  | w::p => Good p ∧ ∀ y ∈ D.hist p, ∃ i ∈ w,
      firstPass (rejectSeed D p y) w = some i ∧ ‖D.exactBlock p y (actual D p i)‖ < 1/2

structure Hyp (D : Data W Y) (H : Nat) : Prop where
  sizes : ∀ p, Good D p → 0 < D.s p ∧ D.s p ≤ 2^(D.k p) ∧ 0 < D.k p ∧
    0 < (D.ws p).length ∧ 4*(D.ws p).length ≤ 2^D.bits ∧ (D.hist p).length ≤ 2^H
  accuracy : ∀ p, Good D p → ∀ y ∈ D.hist p, ∀ w ∈ D.ws p,
    ‖cm (D.coarseBlock p y w).get - D.exactBlock p y w‖ ≤ 1/64
  meanMoment : ∀ p, Good D p → ∀ y ∈ D.hist p,
    (64:ℝ)^(3*D.k p) * ((D.ws p).map fun w => moment (D.exactBlock p y w) (3*D.k p)).sum
      ≤ (2*(D.s p : ℝ)+1)*(D.ws p).length

private theorem bc_mono (l : List W) (f g : W → Bool)
    (h : ∀ x ∈ l, f x = true → g x = true) : Screen.badCount f l ≤ Screen.badCount g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    cases h1 : f x <;> cases h2 : g x <;> simp_all [Screen.badCount]; omega

private theorem chosen_mem (p : SeedPrefix) (i : Nat) (hw : 0 < (D.ws p).length) :
    actual D p i ∈ D.ws p := by
  have hj := Screen.seedIndex_lt (2^D.bits) _ i hw
  simp only [actual, readWord, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem _

private theorem next_good {H : Nat} (hyp : Hyp D H) (p : SeedPrefix) (w : List Nat)
    (hp : Good D p) (hn : anyMiss (rejectSeed D p) w (D.hist p) = false) : Good D (w::p) := by
  refine ⟨hp,?_⟩
  obtain ⟨_,_,hk,hw,_,_⟩ := hyp.sizes p hp
  intro y hy
  obtain ⟨i,hi,hfirst,hgood⟩ := firstPass_some_of_covered _ _ _ hn y hy
  have hmem := chosen_mem D p i hw
  have hc : TraceQC.accepts (D.coarseBlock p y (actual D p i)) (4*D.k p) = true := by
    simpa only [rejectSeed, rejectWord, Bool.not_eq_false'] using hgood
  exact ⟨i,hi,hfirst,TraceQC.pass_certifies _ _ (by omega) (hyp.accuracy p hp y hy _ hmem) hc⟩

private theorem half {H : Nat} (hyp : Hyp D H) (p : SeedPrefix) (hp : Good D p)
    (y : Y) (hy : y ∈ D.hist p) :
    2 * mass (List.range (2^D.bits)) (fun i => bit (rejectSeed D p y i)) ≤
      (List.range (2^D.bits)).length := by
  classical
  obtain ⟨_,hs,hk,hw,hb,_⟩ := hyp.sizes p hp
  let bad := fun w => decide (1/4 < ‖D.exactBlock p y w‖)
  have hq : 4*Screen.badCount bad (D.ws p) ≤ (D.ws p).length :=
    word_bad_quarter _ _ _ hk (by simpa using hs) (by simpa using hyp.meanMoment p hp y hy)
  have sub : Screen.badCount (rejectWord D p y) (D.ws p) ≤ Screen.badCount bad (D.ws p) := by
    apply bc_mono
    intro w hmem hw'
    apply decide_eq_true
    by_contra! hn
    have pass := TraceQC.good_passes _ _ hk hs hn (hyp.accuracy p hp y hy w hmem)
    simp [rejectWord, pass] at hw'
  change 2 * mass _ (fun i => bit (rejectWord D p y (readWord _ _ _ i))) ≤ _
  rw [mass_map _ _ (fun x => bit (rejectWord D p y x)), range_readWord _ _ _ hw, mass_bad,
      List.length_range]
  exact Screen.dyadic_bad_half _ _ _ _ hw hb ((Nat.mul_le_mul_left 4 sub).trans hq)

/-- The fraction of complete fair seed tapes with *any uncontracting or
missing actual selection anywhere* is ≤ 2^-r, assuming the displayed
one-word mean-moment and numerical accuracy bounds on good prefixes.
The finite sums describe the law; the compiler never enumerates them. -/
theorem all_selected_contract {H : Nat} (hyp : Hyp D H) (e r J : Nat) (hj : J ≤ 2^e) :
    let seeds := List.range (2^D.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (¬Good D p) (Classical.propDecidable _)
    2^r * paths seeds R (fun p => bit (bad p)) J [] ≤ (seeds.length^R)^J := by
  classical
  dsimp only
  apply Nat.le_trans (Nat.mul_le_mul_left _ (paths_bad_le_failed _ _ (D.hist) (rejectSeed D)
    (Good D) _ (fun p hp => by simpa using hp) (next_good D hyp) J [] True.intro))
  apply appendix_confidence _ _ _ _ _ hj _ _ (Good D) True.intro
  · intro p hp; exact (hyp.sizes p hp).2.2.2.2.2
  · exact half D hyp
  · exact next_good D hyp

end LinearQuerySynthesis.RandomSubcubic.Certified
