import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfEm
set_option autoImplicit false

/-! Supporting definitions and lemmas (`call_ws`, `emP_ws`, `pt_callB`, `mod2_le`, `bitm_le`, `natAbs_le_N`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5

theorem call_ws {P : LProg} {k d : ℕ} {args : List Atom} (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d)
    (h : P.WS k) : (P.call k d args).WS d := by
  simpa using ws_call hk hargs P 0 (by simpa using h)

theorem emP_ws : emP.WS 7 := ⟨by simp [Atom.WS], emB_ws⟩

/-- A call whose literal arguments are at most `6`. -/
theorem pt_callB {T : LProg} {L L' : List ℤ} {Q Q' : Mem → Prop} {o : List ℤ} {WT N k dd : ℕ}
    (h : PT T L' Q' o WT (N + 64).size) (args : List Atom) (hk : args.length = k) (hk' : L'.length = k)
    (hd : L.length = dd) (hargs : ∀ a ∈ args, a.WS dd) (hv : argVals L args = L') (hpre : ∀ m, Q m → Q' m)
    (hl : argsLmax args ≤ 6) :
    PT (T.call k dd args) L Q o WT (N + 64).size := by
  subst hk' hd
  exact pt_mono (pt_callT h args hk hargs hv hpre) le_rfl (max_le le_rfl (hl.trans (six_lt_size N).le))

theorem mod2_le (n : ℕ) : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

theorem bitm_le (i p : ℕ) : i / p % 2 * p ≤ i :=
  calc i / p % 2 * p ≤ i / p * p := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
    _ ≤ i := Nat.div_mul_le_self _ _

theorem natAbs_le_N (x : ℤ) (N : ℕ) (h1 : -(N : ℤ) ≤ x) (h2 : x ≤ N) : x.natAbs ≤ N := by
  rcases Int.natAbs_eq x with h | h <;> omega

theorem bit01 (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by omega

/-! ## The four branches -/

section Row

variable (d4 o d P i κ a b pa pb N : ℕ) {Q : Mem → Prop}

/-- The parameters of `rowQ`. -/
def envR : List ℤ := [(d4 : ℤ), (o : ℤ), (d : ℤ), (P : ℤ), (i : ℤ), (κ : ℤ), (a : ℤ), (b : ℤ), (pa : ℤ), (pb : ℤ)]

/-- The bound of `rowQ`. -/
def bndR : ℕ := o + 4 * d + d4 * (2 * (i + pa + pb)) + 2 * (i + pa + pb) + P + 8

variable {d4 o d P i κ a b pa pb N}

theorem emP_bnd {x y : ℕ} (hN : bndR d4 o d P i pa pb ≤ N) (hxy : x + y ≤ 2 * (i + pa + pb)) :
    o + 4 * d + d4 * (x + y) + 3 ≤ N := by
  unfold bndR at hN
  have := Nat.mul_le_mul_left d4 hxy
  omega

theorem brC_pt (hQ : HMono Q) (hN : bndR d4 o d P i pa pb ≤ N) (x1 x2 : ℤ) :
    PT brC (envR d4 o d P i κ a b pa pb ++ [x1] ++ [x2] ++ [((i / pa % 2 : ℕ) : ℤ)]) Q
      ((List.range d).flatMap fun j => tmpl (0, i, i, 0) o d4 j) (2 + d * 117) (N + 64).size := by
  have h := emP_pt d4 o d 0 i i 0 N hQ (by norm_num) (by norm_num) (emP_bnd hN (by omega))
  unfold brC
  refine pt_callB h [.var 0, .var 1, .var 2, .lit 0, .var 4, .var 4, .lit 0] rfl rfl (by simp [envR]) (by simp [Atom.WS]) ?_ (fun _ h => h)
    (by simp [argsLmax, Atom.lmax])
  simp [argVals, Atom.ev, envR]

theorem brH_pt (hQ : HMono Q) (hN : bndR d4 o d P i pa pb ≤ N) (x1 x2 x4 : ℤ) :
    PT brH (envR d4 o d P i κ a b pa pb ++ [x1] ++ [x2] ++ [((i / pa % 2 : ℕ) : ℤ)] ++ [x4]) Q
      ((List.range d).flatMap fun j =>
        tmpl (2, i - i / pa % 2 * pa, i - i / pa % 2 * pa + pa, i / pa % 2) o d4 j) (5 + d * 117) (N + 64).size := by
  unfold brH
  have hN' := hN
  unfold bndR at hN'
  have hle := bitm_le i pa
  have hb := mod2_le (i / pa)
  have hm : i / pa % 2 * pa ≤ pa := by nlinarith
  refine pt_mono (W := 1 + (1 + (1 + (2 + d * 117)))) ?_ (by omega) le_rfl
  refine pt_bindB .mul (.var 12) (.var 8) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((i / pa % 2 * pa : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .sub (.var 4) (.var 14) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((i - i / pa % 2 * pa : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR, Nat.cast_sub hle])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 15) (.var 8) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((i - i / pa % 2 * pa + pa : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  have h := emP_pt d4 o d 2 (i - i / pa % 2 * pa) (i - i / pa % 2 * pa + pa) (i / pa % 2) N hQ (by norm_num) hb
    (emP_bnd hN (by omega))
  refine pt_callB h [.var 0, .var 1, .var 2, .lit 2, .var 15, .var 16, .var 12] rfl rfl (by simp [envR]) (by simp [Atom.WS]) ?_ (fun _ h => h)
    (by simp [argsLmax, Atom.lmax])
  simp [argVals, Atom.ev, envR]

theorem brT_pt (hQ : HMono Q) (hN : bndR d4 o d P i pa pb ≤ N) (x1 x2 x4 x5 : ℤ) :
    PT brT (envR d4 o d P i κ a b pa pb ++ [x1] ++ [x2] ++ [((i / pa % 2 : ℕ) : ℤ)] ++ [x4] ++ [x5]) Q
      ((List.range d).flatMap fun j =>
        tmpl (i / pa % 2, i, i, if κ = 2 then i / pa % 2 else 0) o d4 j) (4 + d * 117) (N + 64).size := by
  unfold brT
  have hN' := hN
  unfold bndR at hN'
  have hb := mod2_le (i / pa)
  refine pt_mono (W := 1 + (1 + (2 + d * 117))) ?_ (by omega) le_rfl
  refine pt_bindB .eq (.var 5) (.lit 2) (by simp [Atom.WS, envR]) trivial
    (x := ((if κ = 2 then 1 else 0 : ℕ) : ℤ)) (N := N) (by
      by_cases hκ : κ = 2
      · simp [Atom.ev, envR, Op.app, hκ]
      · simp [Atom.ev, envR, Op.app, hκ]; omega)
    (by split_ifs <;> simp only [Int.natAbs_natCast] <;> omega) ?_
  refine pt_bindB .mul (.var 15) (.var 12) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((if κ = 2 then i / pa % 2 else 0 : ℕ) : ℤ)) (N := N)
    (by split_ifs <;> simp [Atom.ev, Op.app, envR, *]) (by split_ifs <;> simp only [Int.natAbs_natCast] <;> omega) ?_
  have h := emP_pt d4 o d (i / pa % 2) i i (if κ = 2 then i / pa % 2 else 0) N hQ (by omega)
    (by split_ifs <;> omega) (emP_bnd hN (by omega))
  refine pt_callB h [.var 0, .var 1, .var 2, .var 12, .var 4, .var 4, .var 16] rfl rfl (by simp [envR]) (by simp [Atom.WS]) ?_ (fun _ h => h)
    (by simp [argsLmax, Atom.lmax])
  simp [argVals, Atom.ev, envR]

theorem xcN_eq :
    (i : ℤ) + ((if a = b then 0 else 1 : ℕ) : ℤ) *
      (((i / pa % 2 : ℕ) : ℤ) * ((pb : ℤ) - ((i / pb % 2 * pb + i / pb % 2 * pb : ℕ) : ℤ))) =
      ((xcN a b pa pb i : ℕ) : ℤ) := by
  have hle := bitm_le i pb
  unfold xcN
  by_cases hab : a = b
  · simp [hab]
  · rcases bit01 (i / pa) with h1 | h1 <;> rcases bit01 (i / pb) with h2 | h2 <;>
      simp only [h1, h2] at hle ⊢ <;> simp [hab]; omega

theorem brX_pt (hQ : HMono Q) (hN : bndR d4 o d P i pa pb ≤ N) (x1 x2 x4 x5 : ℤ) :
    PT brX (envR d4 o d P i κ a b pa pb ++ [x1] ++ [x2] ++ [((i / pa % 2 : ℕ) : ℤ)] ++ [x4] ++ [x5]) Q
      ((List.range d).flatMap fun j => tmpl (0, xcN a b pa pb i, xcN a b pa pb i, 0) o d4 j)
      (12 + d * 117) (N + 64).size := by
  unfold brX
  have hN' := hN
  unfold bndR at hN'
  have hb1 := mod2_le (i / pa)
  have hb2 := mod2_le (i / pb)
  have hle := bitm_le i pb
  have hdiv : i / pb ≤ i := Nat.div_le_self _ _
  have hm2 : i / pb % 2 * pb ≤ pb := by nlinarith
  have hxc : xcN a b pa pb i ≤ i + pb := by unfold xcN; split_ifs <;> omega
  have hv21 : ((pb : ℤ) - ((i / pb % 2 * pb + i / pb % 2 * pb : ℕ) : ℤ)).natAbs ≤ pb := by
    apply natAbs_le_N
    · rcases bit01 (i / pb) with h2 | h2 <;> simp [h2]
    · rcases bit01 (i / pb) with h2 | h2 <;> simp [h2]
  have hv22 : (((i / pa % 2 : ℕ) : ℤ) * ((pb : ℤ) - ((i / pb % 2 * pb + i / pb % 2 * pb : ℕ) : ℤ))).natAbs ≤ pb := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    rcases bit01 (i / pa) with h1 | h1 <;> rw [h1] <;> omega
  have hv23 : (((if a = b then 0 else 1 : ℕ) : ℤ) * (((i / pa % 2 : ℕ) : ℤ) *
      ((pb : ℤ) - ((i / pb % 2 * pb + i / pb % 2 * pb : ℕ) : ℤ)))).natAbs ≤ pb := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    split_ifs <;> omega
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + d * 117))))))))))) ?_
    (by omega) le_rfl
  refine pt_bindB .eq (.var 6) (.var 7) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((if a = b then 1 else 0 : ℕ) : ℤ)) (N := N) (by by_cases hab : a = b <;> simp [Atom.ev, envR, Op.app, hab])
    (by split_ifs <;> simp only [Int.natAbs_natCast] <;> omega) ?_
  refine pt_bindB .sub (.lit 1) (.var 15) trivial (by simp [Atom.WS, envR])
    (x := ((if a = b then 0 else 1 : ℕ) : ℤ)) (N := N) (by split_ifs <;> simp [Atom.ev, Op.app, envR, *])
    (by split_ifs <;> simp only [Int.natAbs_natCast] <;> omega) ?_
  refine pt_bindB .div (.var 4) (.var 9) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((i / pb : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .mod (.var 17) (.lit 2) (by simp [Atom.WS, envR]) trivial
    (x := ((i / pb % 2 : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .mul (.var 18) (.var 9) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((i / pb % 2 * pb : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 19) (.var 19) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((i / pb % 2 * pb + i / pb % 2 * pb : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .sub (.var 9) (.var 20) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := (pb : ℤ) - ((i / pb % 2 * pb + i / pb % 2 * pb : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, envR]) (by omega) ?_
  refine pt_bindB .mul (.var 12) (.var 21) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((i / pa % 2 : ℕ) : ℤ) * ((pb : ℤ) - ((i / pb % 2 * pb + i / pb % 2 * pb : ℕ) : ℤ)))
    (N := N) (by simp [Atom.ev, Op.app, envR]) (by omega) ?_
  refine pt_bindB .mul (.var 16) (.var 22) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((if a = b then 0 else 1 : ℕ) : ℤ) *
      (((i / pa % 2 : ℕ) : ℤ) * ((pb : ℤ) - ((i / pb % 2 * pb + i / pb % 2 * pb : ℕ) : ℤ))))
    (N := N) (by simp [Atom.ev, Op.app, envR]) (by omega) ?_
  refine pt_bindB .add (.var 4) (.var 23) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
    (x := ((xcN a b pa pb i : ℕ) : ℤ)) (N := N) ?_ (by simp only [Int.natAbs_natCast]; omega) ?_
  · simp only [Atom.ev, Op.app, envR, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    exact xcN_eq
  have h := emP_pt d4 o d 0 (xcN a b pa pb i) (xcN a b pa pb i) 0 N hQ (by norm_num) (by norm_num)
    (emP_bnd hN (by omega))
  refine pt_callB h [.var 0, .var 1, .var 2, .lit 0, .var 24, .var 24, .lit 0] rfl rfl (by simp [envR]) (by simp [Atom.WS]) ?_ (fun _ h => h)
    (by simp [argsLmax, Atom.lmax])
  simp [argVals, Atom.ev, envR]

end Row

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
