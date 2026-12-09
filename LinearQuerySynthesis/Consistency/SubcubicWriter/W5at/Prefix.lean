import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.PhPure

set_option autoImplicit false

/-!
# The common prefix of the two phase-residue twins

`phPre TF TL TAg body`: from the 33 plan arguments, the widths `e`, `w`, `Wp` and `D` by binds, `G.floorsG`
copied to the heap (`floorsG_twin`, for its length, so `base₁`), `negE`'s encoding and its canonical
circuit at width `Wp` (`wcircLets_twin`, for its length, so `mid`), the angle block's encoding
(`angEnc_twin`) and its canonical circuit (`wcircLets_twin`, so the phase job size), then `body`
at depth 84 with the environment `X84` and the heap `P84`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords RecordColumn RecordColumn.Arrays

section Defs

variable {P : Shape} {d : ℕ} (G : Plan P d)

def eN : ℕ := P.b + (G.ez - P.b) + (G.ea - (P.b + (G.ez - P.b)))
def mmN : ℕ := 17 * (G.n + G.e + G.va + G.vz + 1 + G.n + G.e + 1)
def pwN : ℕ := Wp G.w G.prec G.bB
def ncodeN : List Gt := wcirc (pwN G) 1 (letsProg 1 negE)
def angN : List ℤ := TwinLX.encLEs ((AngC.Ang (pwN G) G.prec G.bB 0 1 2).map Refined.LX.LE.e)
def pcodeN : List Gt := WiredTerminalPhase.code G.w G.prec G.bB
def nsizeN : ℕ := pwN G + (ncodeN G).length + 1
def psizeN : ℕ := 2 * pwN G + (pcodeN G).length + 1

variable (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ)

def X58 : List ℤ := planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ++
  [((G.ez - P.b : ℕ) : ℤ), ((P.b + (G.ez - P.b) : ℕ) : ℤ), ((G.ea - (P.b + (G.ez - P.b)) : ℕ) : ℤ), (G.e : ℤ),
    ((G.n + G.e : ℕ) : ℤ), ((G.n + G.e + G.va : ℕ) : ℤ), ((G.n + G.e + G.va + G.vz : ℕ) : ℤ),
    ((G.n + G.e + G.va + G.vz + 1 : ℕ) : ℤ), ((G.n + G.e + G.va + G.vz + 1 + G.n : ℕ) : ℤ),
    ((G.n + G.e + G.va + G.vz + 1 + G.n + G.e : ℕ) : ℤ), ((G.n + G.e + G.va + G.vz + 1 + G.n + G.e + 1 : ℕ) : ℤ),
    (mmN G : ℤ), ((G.n + mmN G : ℕ) : ℤ), ((G.n + mmN G + 2 : ℕ) : ℤ), ((G.L * (G.n + mmN G + 2) : ℕ) : ℤ),
    ((mmN G + G.L * (G.n + mmN G + 2) : ℕ) : ℤ), (G.w : ℤ), ((2 * G.w : ℕ) : ℤ), ((G.prec + 3 : ℕ) : ℤ),
    ((G.bB + 1 : ℕ) : ℤ), (((G.prec + 3) * (G.bB + 1) : ℕ) : ℤ),
    ((2 * G.w + (G.prec + 3) * (G.bB + 1) : ℕ) : ℤ), (pwN G : ℤ), ((G.L + 1 : ℕ) : ℤ), (G.D : ℤ)]

def X63 (hF aF : ℕ) : List ℤ := X58 G wa wz aA aZ aR aT aL aRR aDR aCR ++
  [((encGtL G.floorsG).length : ℤ), (hF : ℤ), (aF : ℤ)] ++ [(G.floorsG.length : ℤ), (G.base₁ : ℤ)]

def X69 (hF aF h1 a1 h2 a2 : ℕ) : List ℤ := X63 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF ++
  [((TwinLX.encLEs (negE.map Refined.LX.LE.e)).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
  [((encGtL (ncodeN G)).length : ℤ), (h2 : ℤ), (a2 : ℤ)]

def X74 (hF aF h1 a1 h2 a2 : ℕ) : List ℤ := X69 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 ++
  [((ncodeN G).length : ℤ), ((pwN G + (ncodeN G).length : ℕ) : ℤ), (nsizeN G : ℤ), ((G.D * nsizeN G : ℕ) : ℤ),
    (ColumnWords.mid G.L P.k G.w G.prec G.bB G.base₁ : ℤ)]

def X80 (hF aF h1 a1 h2 a2 h3 a3 h4 a4 : ℕ) : List ℤ :=
  X74 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 ++ [((angN G).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
    [((encGtL (pcodeN G)).length : ℤ), (h4 : ℤ), (a4 : ℤ)]

/-- **The environment after the prefix** (84 levels). -/
def X84 (hF aF h1 a1 h2 a2 h3 a3 h4 a4 : ℕ) : List ℤ :=
  X80 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4 ++
    [((pcodeN G).length : ℤ), ((2 * pwN G : ℕ) : ℤ), ((2 * pwN G + (pcodeN G).length : ℕ) : ℤ), (psizeN G : ℤ)]

/-- **The heap after the prefix.** -/
def P84 (aF a1 a2 a3 a4 : ℕ) (m : Mem) : Prop :=
  ((((PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF (encGtL G.floorsG)) ∧
    HeapAt m a1 (TwinLX.encLEs (negE.map Refined.LX.LE.e))) ∧ HeapAt m a2 (encGtL (ncodeN G))) ∧
    HeapAt m a3 (angN G)) ∧ HeapAt m a4 (encGtL (pcodeN G))

end Defs

theorem eN_eq {P : Shape} {d : ℕ} (G : Plan P d) : G.e = eN G := by
  rw [plan_e, eN]; omega

theorem P84_hmp {P : Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR aF a1 a2 a3 a4 : ℕ) :
    HMP (P84 G wa wz aA aZ aR aT aL aRR aDR aCR aF a1 a2 a3 a4) :=
  hmp_and (hmp_and (hmp_and (hmp_and (hmp_and (planHeap_hmp G _ _ _ _ _ _ _ _ _ _) (hmp_heapAt _ _))
    (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)

theorem X84_length {P : Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4 : ℕ) :
    (X84 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4).length = 84 := by
  simp [X84, X80, X74, X69, X63, X58, planArgs]

/-! ## The program -/

def ppSS1 : List Stp :=
  [.bd .monus (.var 10) (.var 3), .bd .add (.var 3) (.var 33), .bd .monus (.var 9) (.var 34),
    .bd .add (.var 34) (.var 35), .bd .add (.var 5) (.var 36), .bd .add (.var 37) (.var 11),
    .bd .add (.var 38) (.var 12), .bd .add (.var 39) (.lit 1), .bd .add (.var 40) (.var 5),
    .bd .add (.var 41) (.var 36), .bd .add (.var 42) (.lit 1), .bd .mul (.lit 17) (.var 43),
    .bd .add (.var 5) (.var 44), .bd .add (.var 45) (.lit 2), .bd .mul (.var 6) (.var 46),
    .bd .add (.var 44) (.var 47), .bd .add (.var 48) (.lit 3), .bd .mul (.lit 2) (.var 49),
    .bd .add (.var 13) (.lit 3), .bd .add (.var 14) (.lit 1), .bd .mul (.var 51) (.var 52),
    .bd .add (.var 50) (.var 53), .bd .add (.var 54) (.lit 10), .bd .add (.var 6) (.lit 1),
    .bd .mul (.var 56) (.var 1)]

def ppSS2 : List Stp := [.bd .div (.var 58) (.lit 3), .bd .add (.var 17) (.var 61)]

def ppSS3 : List Stp := [.bd .div (.var 66) (.lit 3), .bd .add (.var 55) (.var 69), .bd .add (.var 70) (.lit 1),
  .bd .mul (.var 57) (.var 71), .bd .add (.var 62) (.var 72)]

def ppSS4 : List Stp := [.bd .div (.var 77) (.lit 3), .bd .mul (.lit 2) (.var 55), .bd .add (.var 81) (.var 80),
  .bd .add (.var 82) (.lit 1)]

/-- **The prefix** of the two phase-residue twins. -/
def phPre (TF TL TAg body : LProg) : LProg :=
  chain ppSS1 (matP 58 (shiftP (TF.call 33 58 (idArgs 33)) 58 1)
    (chain ppSS2 (matP 63 (shiftP (outsP negEncA) 63 1)
      (matP 66 (shiftP (TL.call 4 66 [.var 55, .lit 1, .var 65, .var 63]) 66 1)
        (chain ppSS3 (matP 74 (shiftP (TAg.call 3 74 [.var 55, .var 13, .var 14]) 74 1)
          (matP 77 (shiftP (TL.call 4 77 [.var 55, .lit 2, .var 76, .var 74]) 77 1)
            (chain ppSS4 body))))))))

theorem argsLmax_idArgs (k : ℕ) : TW5.argsLmax (idArgs k) = 0 := by
  simp only [TW5.argsLmax, idArgs, List.map_map]
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.foldr_append]; simpa [Atom.lmax] using ih

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

namespace LinearQuerySynthesis.RandomSubcubic.PlanTwin.W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords RecordColumn RecordColumn.Arrays

/-! ## Straight-line chains: environments and fit -/

theorem cEnv_append (m : Mem) : ∀ (ss : List Stp) (env : List ℤ), ∃ r, cEnv m ss env = env ++ r
  | [], env => ⟨[], by simp [cEnv]⟩
  | s :: ss, env => by
    obtain ⟨r, hr⟩ := cEnv_append m ss (env ++ [s.val m env])
    exact ⟨[s.val m env] ++ r, by simp [cEnv, hr]⟩

/-- A chain of binds fits when every value it binds is below `2^Z`. -/
theorem cOK_of_env {Z : ℕ} {m : Mem} : ∀ (ss : List Stp) (env : List ℤ), (∀ s ∈ ss, ∃ o a b, s = Stp.bd o a b) →
    (∀ x ∈ (cEnv m ss env).drop env.length, x.natAbs < 2 ^ Z) → cOK Z m ss env
  | [], _, _, _ => trivial
  | s :: ss, env, hs, h => by
    obtain ⟨o, a, b, rfl⟩ := hs s (by simp)
    set v := Stp.val m env (.bd o a b) with hv
    obtain ⟨r, hr⟩ := cEnv_append m ss (env ++ [v])
    have e : cEnv m (Stp.bd o a b :: ss) env = cEnv m ss (env ++ [v]) := rfl
    rw [e, hr, List.append_assoc, List.drop_left] at h
    refine ⟨h v (by simp), cOK_of_env ss _ (fun s hs' => hs s (by simp [hs'])) (fun x hx => h x ?_)⟩
    rw [hr, List.drop_left] at hx
    simp [hx]

theorem natAbs_encL {Z B : ℕ} (l : List ℕ) (hl : ∀ v ∈ l, v ≤ B) (hB : B < 2 ^ Z) :
    ∀ x ∈ encL l, x.natAbs < 2 ^ Z := by
  intro x hx
  simp only [encL, List.mem_map] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (hl v hv) hB

theorem planArgs_length {P : Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) :
    (planArgs G wa wz aA aZ aR aT aL aRR aDR aCR).length = 33 := rfl

/-! ## The environments of the four chains -/

section Envs

variable {P : Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) (m : Mem)

theorem env58 : cEnv m ppSS1 (planArgs G wa wz aA aZ aR aT aL aRR aDR aCR) = X58 G wa wz aA aZ aR aT aL aRR aDR aCR := by
  have he : (G.e : ℤ) = ((eN G : ℕ) : ℤ) := by rw [← eN_eq]
  simp only [cEnv, ppSS1, Stp.val, Atom.ev, Op.app, X58, planArgs, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, mmN, pwN, plan_Wp, plan_w, plan_D, he, eN, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, monus_cast']

theorem X58_drop : (X58 G wa wz aA aZ aR aT aL aRR aDR aCR).drop 33 =
    encL [G.ez - P.b, P.b + (G.ez - P.b), G.ea - (P.b + (G.ez - P.b)), G.e, G.n + G.e, G.n + G.e + G.va,
      G.n + G.e + G.va + G.vz, G.n + G.e + G.va + G.vz + 1, G.n + G.e + G.va + G.vz + 1 + G.n,
      G.n + G.e + G.va + G.vz + 1 + G.n + G.e, G.n + G.e + G.va + G.vz + 1 + G.n + G.e + 1, mmN G, G.n + mmN G,
      G.n + mmN G + 2, G.L * (G.n + mmN G + 2), mmN G + G.L * (G.n + mmN G + 2), G.w, 2 * G.w, G.prec + 3,
      G.bB + 1, (G.prec + 3) * (G.bB + 1), 2 * G.w + (G.prec + 3) * (G.bB + 1), pwN G, G.L + 1, G.D] := by
  rw [X58, List.drop_left' (planArgs_length G _ _ _ _ _ _ _ _ _ _)]
  rfl

theorem env63 (hF aF : ℕ) : cEnv m ppSS2 (X58 G wa wz aA aZ aR aT aL aRR aDR aCR ++
    [((encGtL G.floorsG).length : ℤ), (hF : ℤ), (aF : ℤ)]) = X63 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF := by
  have hfl : ((encGtL G.floorsG).length : ℤ) / 3 = (G.floorsG.length : ℤ) := by
    rw [encGtL_length]; push_cast; omega
  simp only [cEnv, ppSS2, Stp.val, Atom.ev, Op.app, X63, X58, planArgs, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, hfl, Plan.base₁, Nat.cast_add]

theorem env74 (hF aF h1 a1 h2 a2 : ℕ) : cEnv m ppSS3 (X69 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2) =
    X74 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 := by
  have hnc : ((encGtL (wcirc (Wp G.w G.prec G.bB) 1 (letsProg 1 negE))).length : ℤ) / 3 =
      ((wcirc (Wp G.w G.prec G.bB) 1 (letsProg 1 negE)).length : ℤ) := by
    rw [encGtL_length]; push_cast; omega
  simp only [cEnv, ppSS3, Stp.val, Atom.ev, Op.app, X74, X69, X63, X58, planArgs, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, hnc, nsizeN, ColumnWords.mid,
    negOp_size, Plan.D, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ncodeN, pwN]

theorem env84 (hF aF h1 a1 h2 a2 h3 a3 h4 a4 : ℕ) :
    cEnv m ppSS4 (X80 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4) =
    X84 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4 := by
  have hpc : ((encGtL (pcodeN G)).length : ℤ) / 3 = ((pcodeN G).length : ℤ) := by
    rw [encGtL_length]; push_cast; omega
  simp only [cEnv, ppSS4, Stp.val, Atom.ev, Op.app, X84, X80, X74, X69, X63, X58, planArgs, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, hpc, psizeN, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]

end Envs

end LinearQuerySynthesis.RandomSubcubic.PlanTwin.W5at
