import LinearQuerySynthesis.Consistency.TerminalRows.W5r.AngParts
set_option autoImplicit false

/-!
`rest_PT`: after the two copies, the program writes the bisection steps, the floor entry and the
residue entry.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC

theorem mul_pow_lt {c b Z : ℕ} (hc : c ≤ 4) (hZ : b + 3 ≤ Z) : ((c : ℤ) * 2 ^ (b - 1)).natAbs < 2 ^ Z := by
  have h1 : ((c : ℤ) * 2 ^ (b - 1)).natAbs = c * 2 ^ (b - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; simp
  rw [h1]
  calc c * 2 ^ (b - 1) ≤ 4 * 2 ^ (b - 1) := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (b - 1 + 2) := by rw [pow_add]; ring
    _ < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem outsP_ws {d : ℕ} : ∀ {as : List Atom}, (∀ a ∈ as, a.WS d) → (outsP as).WS d
  | [], _ => trivial
  | a :: as, h => ⟨h a (by simp), outsP_ws fun b hb => h b (by simp [hb])⟩

/-! ## The floor entry -/

def c1SS : List Stp :=
  [.bd .monus (.var 4) (.lit 1), .bd .monus (.var 20) (.var 19), .bd .add (.var 13) (.var 21), .hg (.var 22),
    .bd .mul (.lit 3) (.var 19), .bd .add (.var 24) (.lit 8)]

def c1BodyP : LProg := chain c1SS (outsP [.lit 1, .var 23, .lit 0, .lit 0, .lit 4, .var 25, .lit (-1), .lit 0])

def c2BodyP : LProg :=
  chain [.bd .mul (.lit 3) (.var 19), .bd .sub (.lit (-2)) (.var 20)] (outsP [.lit 2, .var 21, .lit (-1), .lit 0])

def c3P : LProg :=
  chain [.bd .mul (.lit 3) (.var 4), .bd .sub (.lit (-2)) (.var 19)]
    (outsP [.lit 2, .var 20, .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0])

def cSS : List Stp :=
  [.bd .monus (.var 2) (.lit 1), .bd .add (.var 13) (.var 14), .hg (.var 15), .bd .mul (.lit 2) (.var 16),
    .bd .mul (.lit 3) (.var 16)]

def cP : LProg :=
  chain cSS (.seq (outsP (tX (.var 16) (.var 17) (.var 18)).tok) (.seq (.loop (.var 4) c1BodyP)
    (.seq (outsP [.lit 1, .lit 0, .lit 0, .lit 0]) (.seq (.loop (.var 4) c2BodyP) c3P))))

/-- The environment after the floor entry's steps. -/
def X19 (W prec b h a h' a' : ℕ) : List ℤ :=
  X14 W prec b h a h' a' ++ [((b - 1 : ℕ) : ℤ), ((a' + (b - 1) : ℕ) : ℤ), 2 ^ (b - 1), 2 * 2 ^ (b - 1),
    3 * 2 ^ (b - 1)]

set_option maxRecDepth 10000 in
theorem c1Body_PT (W prec b h a h' a' s : ℕ) (hs : s < AngC.nS b) :
    PT c1BodyP 20 (X19 W prec b h a h' a' ++ [(s : ℤ)]) (P14 prec b a a') (cTerm (AngC.nS b) s) 23
      (angB0 prec b) := by
  have hs' : s < b - 1 := hs
  have hpl := pows_length (prec + b + 1)
  have hout := PT.outs (k := 20 + 6) (P := P14 prec b a a')
    (X := X19 W prec b h a h' a' ++ [(s : ℤ)] ++ [((b - 1 - 1 : ℕ) : ℤ), ((b - 1 - 1 - s : ℕ) : ℤ),
      ((a' + (b - 1 - 1 - s) : ℕ) : ℤ), 2 ^ (b - 1 - 1 - s), 3 * (s : ℤ), 3 * (s : ℤ) + 8])
    [.lit 1, .var 23, .lit 0, .lit 0, .lit 4, .var 25, .lit (-1), .lit 0] (atomsWS_spec (by decide))
    (angB0 prec b) (atoms_lmax (c := 4) (by decide) (by unfold angB0; omega)) (cTerm (AngC.nS b) s)
    (by simp [Atom.ev, X19, X14, cTerm])
  refine PT.chain (ss := c1SS) hout (by simp [c1SS, cWS, Stp.WS, Atom.WS]) (fun m hm => ?_)
    (fun Z m hm hB hE hM => ?_)
  · obtain ⟨-, hP⟩ := hm
    have r := heap_read hP (j := b - 1 - 1 - s) (by omega) ((a' : ℤ) + max (max (((b - 1 : ℕ) : ℤ) - 1) 0 - s) 0)
      (by omega)
    rw [pows_getD _ _ (by omega)] at r
    simp only [c1SS, cEnv, Stp.val, Atom.ev, Op.app, X19, X14, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, r]
    simp only [List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨-, hP⟩ := hm
    have hb : angB0 prec b ≤ Z := hB
    have lt := fun (v : ℤ) (hv : v.natAbs ≤ angB0 prec b) => natAbs_lt_two_pow hv hb
    have l := heap_lt hP (j := b - 1 - 1 - s) (by omega) ((a' : ℤ) + max (max (((b - 1 : ℕ) : ℤ) - 1) 0 - s) 0)
      (by omega)
    have hr := hM.2.2.2
    simp only [c1SS, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, X19, X14, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega), ?_, l, lt _ (by unfold angB0; omega),
      lt _ (by unfold angB0; omega), trivial⟩
    omega

theorem c2Body_PT (W prec b h a h' a' j : ℕ) (hj : j < AngC.nS b) :
    PT c2BodyP 20 (X19 W prec b h a h' a' ++ [(j : ℤ)]) (P14 prec b a a') (cClose j) 10 (angB0 prec b) := by
  have hj' : j < b - 1 := hj
  have hout := PT.outs (k := 20 + 2) (P := P14 prec b a a')
    (X := X19 W prec b h a h' a' ++ [(j : ℤ)] ++ [3 * (j : ℤ), -2 - 3 * (j : ℤ)])
    [.lit 2, .var 21, .lit (-1), .lit 0] (atomsWS_spec (by decide))
    (angB0 prec b) (atoms_lmax (c := 2) (by decide) (by unfold angB0; omega)) (cClose j)
    (by simp [Atom.ev, X19, X14, cClose])
  refine PT.chain (ss := [.bd .mul (.lit 3) (.var 19), .bd .sub (.lit (-2)) (.var 20)]) hout
    (by simp [cWS, Stp.WS, Atom.WS]) (fun m _ => ?_) (fun Z m _ hB _ _ => ?_)
  · simp [cEnv, Stp.val, Atom.ev, Op.app, X19, X14]
  · have lt := fun (v : ℤ) (hv : v.natAbs ≤ angB0 prec b) => natAbs_lt_two_pow hv hB
    simp only [cOK, Stp.OK, Stp.val, Atom.ev, Op.app, X19, X14, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    exact ⟨lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega), trivial⟩

theorem c3_PT (W prec b h a h' a' : ℕ) :
    PT c3P 19 (X19 W prec b h a h' a') (P14 prec b a a')
      [2, -2 - 3 * (AngC.nS b : ℤ), -1, 0, 6, -1, 0, 0] 18 (angB0 prec b) := by
  have hout := PT.outs (k := 19 + 2) (P := P14 prec b a a')
    (X := X19 W prec b h a h' a' ++ [3 * ((b - 1 : ℕ) : ℤ), -2 - 3 * ((b - 1 : ℕ) : ℤ)])
    [.lit 2, .var 20, .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0] (atomsWS_spec (by decide))
    (angB0 prec b) (atoms_lmax (c := 6) (by decide) (by unfold angB0; omega))
    [2, -2 - 3 * ((b - 1 : ℕ) : ℤ), -1, 0, 6, -1, 0, 0] (by simp [Atom.ev, X19, X14])
  refine PT.chain (ss := [.bd .mul (.lit 3) (.var 4), .bd .sub (.lit (-2)) (.var 19)]) hout
    (by simp [cWS, Stp.WS, Atom.WS]) (fun m _ => ?_) (fun Z m _ hB _ _ => ?_)
  · simp [cEnv, Stp.val, Atom.ev, Op.app, X19, X14]
  · have lt := fun (v : ℤ) (hv : v.natAbs ≤ angB0 prec b) => natAbs_lt_two_pow hv hB
    simp only [cOK, Stp.OK, Stp.val, Atom.ev, Op.app, X19, X14, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    exact ⟨lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega), trivial⟩

set_option maxRecDepth 10000 in
theorem c_PT (W prec b h a h' a' : ℕ) :
    PT cP 14 (X14 W prec b h a h' a') (P14 prec b a a') (angEnt W prec b (6 + 3 * AngC.nS b))
      (6 + (64 + ((2 + (b - 1) * 25) + (8 + ((2 + (b - 1) * 12) + 18))))) (angB0 prec b) := by
  have hP := hmp_P14 prec b a a'
  have hX := PT.outs (k := 19) (P := P14 prec b a a') (X := X19 W prec b h a h' a')
    (tX (.var 16) (.var 17) (.var 18)).tok (atomsWS_spec (by decide)) (angB0 prec b)
    (atoms_lmax (c := 6) (by decide) (by unfold angB0; omega)) _ rfl
  have h1 := PT.loop hP (b - 1) (.var 4) (by simp [Atom.WS]) rfl (by simp [X19, X14]) (by simp [Atom.ev, X19, X14])
    (by simp [c1BodyP, c1SS, chain, outsP, LProg.WS, Atom.WS]) (cTerm (AngC.nS b)) 23 (angB0 prec b)
    (fun s hs => c1Body_PT W prec b h a h' a' s hs)
  have h2 := PT.outs (k := 19) (P := P14 prec b a a') (X := X19 W prec b h a h' a')
    [.lit 1, .lit 0, .lit 0, .lit 0] (atomsWS_spec (by decide)) (angB0 prec b)
    (atoms_lmax (c := 1) (by decide) (by unfold angB0; omega)) [1, 0, 0, 0] rfl
  have h3 := PT.loop hP (b - 1) (.var 4) (by simp [Atom.WS]) rfl (by simp [X19, X14]) (by simp [Atom.ev, X19, X14])
    (by simp [c2BodyP, chain, outsP, LProg.WS, Atom.WS]) cClose 10 (angB0 prec b)
    (fun j hj => c2Body_PT W prec b h a h' a' j hj)
  have hall := (PT.seq hP hX (PT.seq hP h1 (PT.seq hP h2 (PT.seq hP h3 (c3_PT W prec b h a h' a'))))).mono
    (fun _ h => h) rfl le_rfl (B' := angB0 prec b) (by simp)
  have hlen : (tX (.var 16) (.var 17) (.var 18)).tok.length = 32 := by decide
  refine (PT.chain (ss := cSS) hall (by simp [cSS, cWS, Stp.WS, Atom.WS]) (fun m hm => ?_)
    (fun Z m hm hB hE hM => ?_)).mono (fun _ h => h) ?_ ?_ (by simp)
  · obtain ⟨-, hp⟩ := hm
    have r := heap_read hp (j := b - 1) (by rw [pows_length]; omega) ((a' : ℤ) + max ((b : ℤ) - 1) 0) (by omega)
    rw [pows_getD _ _ (by omega)] at r
    simp only [cSS, cEnv, Stp.val, Atom.ev, Op.app, X19, X14, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, r]
    simp only [List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨-, hp⟩ := hm
    have hb : angB0 prec b ≤ Z := hB
    have lt := fun (v : ℤ) (hv : v.natAbs ≤ angB0 prec b) => natAbs_lt_two_pow hv hb
    have l := heap_lt hp (j := b - 1) (by rw [pows_length]; omega) ((a' : ℤ) + max ((b : ℤ) - 1) 0) (by omega)
    have r := heap_read hp (j := b - 1) (by rw [pows_length]; omega) ((a' : ℤ) + max ((b : ℤ) - 1) 0) (by omega)
    rw [pows_getD _ _ (by omega)] at r
    have hr := hM.2.2.2
    simp only [cSS, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, X14, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, r]
    refine ⟨lt _ (by unfold angB0; omega), ?_, l, mul_pow_lt (c := 2) (by norm_num) (by unfold angB0 at hb; omega),
      mul_pow_lt (c := 3) (by norm_num) (by unfold angB0 at hb; omega), trivial⟩
    omega
  · rw [partC_eq W prec b (X19 W prec b h a h' a') (.var 16) (.var 17) (.var 18) (by simp [Atom.ev, X19, X14])
      (by simp [Atom.ev, X19, X14]) (by simp [Atom.ev, X19, X14])]
  · simp only [cCost, cSS, Stp.cost, hlen, List.length_cons, List.length_nil]; omega

/-! ## The residue entry -/

def dSS : List Stp :=
  [.bd .mul (.lit 3) (.var 4), .bd .add (.var 14) (.lit 8), .bd .add (.var 13) (.var 2), .hg (.var 16),
    .bd .add (.var 2) (.lit 1)]

def dP : LProg := chain dSS (outsP (TE.tokLE (tD (.var 15) (.var 17) (.var 18))))

set_option maxRecDepth 10000 in
theorem d_PT (W prec b h a h' a' : ℕ) :
    PT dP 14 (X14 W prec b h a h' a') (P14 prec b a a') (angEnt W prec b (7 + 3 * AngC.nS b)) (6 + 80)
      (angB0 prec b) := by
  have hpl := pows_length (prec + b + 1)
  have hout := PT.outs (k := 14 + 5) (P := P14 prec b a a')
    (X := X14 W prec b h a h' a' ++ [3 * ((b - 1 : ℕ) : ℤ), 3 * ((b - 1 : ℕ) : ℤ) + 8, (a' : ℤ) + (b : ℤ),
      2 ^ b, (b : ℤ) + 1])
    (TE.tokLE (tD (.var 15) (.var 17) (.var 18))) (atomsWS_spec (by decide)) (angB0 prec b)
    (atoms_lmax (c := 6) (by decide) (by unfold angB0; omega)) _
    (partD_eq W prec b _ _ _ _ (by simp [Atom.ev, X14]) (by simp [Atom.ev, X14]) (by simp [Atom.ev, X14]))
  have hlen : (TE.tokLE (tD (.var 15) (.var 17) (.var 18))).length = 40 := by decide
  rw [hlen] at hout
  refine PT.chain (ss := dSS) hout (by simp [dSS, cWS, Stp.WS, Atom.WS]) (fun m hm => ?_)
    (fun Z m hm hB hE hM => ?_)
  · obtain ⟨-, hp⟩ := hm
    have r := heap_read hp (j := b) (by omega) ((a' : ℤ) + (b : ℤ)) (by push_cast; ring)
    rw [pows_getD _ _ (by omega)] at r
    simp only [dSS, cEnv, Stp.val, Atom.ev, Op.app, X14, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, r]
  · obtain ⟨-, hp⟩ := hm
    have hb : angB0 prec b ≤ Z := hB
    have lt := fun (v : ℤ) (hv : v.natAbs ≤ angB0 prec b) => natAbs_lt_two_pow hv hb
    have l := heap_lt hp (j := b) (by omega) ((a' : ℤ) + (b : ℤ)) (by push_cast; ring)
    have hr := hM.2.2.2
    simp only [dSS, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, X14, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega), ?_, l, lt _ (by unfold angB0; omega),
      trivial⟩
    omega

/-! ## The part after the copies -/

def restP : LProg := .seq (.loop (.var 4) bBodyP) (.seq cP dP)

/-- The work of `restP`. -/
def restW (b : ℕ) : ℕ := (2 + (b - 1) * (295 + 2)) + (6 + (64 + ((2 + (b - 1) * 25) + (8 + ((2 + (b - 1) * 12) + 18)))) + (6 + 80))

theorem rest_PT (W prec b h a h' a' : ℕ) :
    PT restP 14 (X14 W prec b h a h' a') (P14 prec b a a')
      ((List.range (AngC.nS b)).flatMap (fun s => angEnt W prec b (6 + 3 * s) ++
        (angEnt W prec b (7 + 3 * s) ++ angEnt W prec b (8 + 3 * s))) ++
        (angEnt W prec b (6 + 3 * AngC.nS b) ++ angEnt W prec b (7 + 3 * AngC.nS b)))
      (restW b) (angB0 prec b) := by
  have hP := hmp_P14 prec b a a'
  have hB := PT.loop hP (b - 1) (.var 4) (by simp [Atom.WS]) rfl (by simp [X14]) (by simp [Atom.ev, X14])
    (chain_ws 15 bStepSS _ (by simp [bStepSS, cWS, Stp.WS, Atom.WS]) (outsP_ws (atomsWS_spec (by decide))))
    _ 295 (angB0 prec b) (fun s hs => bBody_PT W prec b h a h' a' s hs)
  exact (PT.seq hP hB (PT.seq hP (c_PT W prec b h a h' a') (d_PT W prec b h a h' a'))).mono (fun _ h => h) rfl
    (by simp [restW]) (by simp)

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
