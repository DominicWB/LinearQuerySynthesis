import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapPT

set_option autoImplicit false

/-! Supporting definitions and lemmas (`pmatK`, `pcallK`, `heapAt_self`, `zsE`, `v1E`, `gsE`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC
open RowsTwin (zeroCst patch)

section K

variable {L : List ℤ} {Q : Mem → Prop}

theorem pmatK {T body : LProg} {v o : List ℤ} {WT BT WB BB : ℕ} (k : ℕ) (hk : L.length = k) (hQ : HM Q)
    (hT : PT T L Q v WT BT)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB BB) :
    PT (matP k (shiftP T k 1) body) L Q o (WT + 7 * v.length + WB + 10) (max BT BB) := by
  subst hk; exact pmat hQ hT hb

theorem pcallK {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} {o : List ℤ} (d : ℕ) (hd : L.length = d) (h : IsTwin T k' preT outT WT BT)
    (args : List Atom) (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS d)
    (hpre : ∀ m, Q m → preT (argVals L args) m) (hout : ∀ m, Q m → outT (argVals L args) m = o) :
    PT (T.call k' d args) L Q o (WT (argVals L args)) (max (BT (argVals L args)) (argsLmax args)) := by
  subst hd; exact pcall h args hk hargs hpre hout

end K

theorem heapAt_self (l : List ℤ) : HeapAt ⟨[], l⟩ 0 l := ⟨by simp, fun j _ => by simp⟩

/-- The zeroed expression list. -/
abbrev zsE (W e n : ℕ) : List WExp := [zeroCst (WiredOverflow.expr W (2 ^ (e + 1)) n)]

/-- Its encoding (`exprP`'s value). -/
abbrev v1E (W e n : ℕ) : List ℤ := TwinLX.encLEs ((zsE W e n).map Refined.LX.LE.e)

/-- The compiled zeroed circuit. -/
abbrev gsE (W e n : ℕ) : List Gt := wcirc W n (letsProg n (zsE W e n))

/-- The patch bits. -/
abbrev bsE (W e n : ℕ) : List ℕ := wbits W [WiredOverflow.expr W (2 ^ (e + 1)) n]

/-- The `wcircLets_twin` statement of G0, for one program `T₀` and constant `C₀`. -/
def WcircLets (T₀ : LProg) (C₀ : ℕ) : Prop :=
  ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
    IsTwin T₀ 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
      (fun _ _ => encGtL (wcirc W n (letsProg n es)))
      (fun _ => C₀ * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
      (fun _ => C₀)

/-- The main branch of `gatesP` (`W ≥ 1`). -/
def mainG (T₀ : LProg) : LProg :=
  matP 3 (shiftP exprP 3 1)
    (matP 6 (shiftP (T₀.call 4 6 [.var 0, .var 2, .var 5, .var 3]) 6 1)
      (matP 9 (shiftP (bitsP.call 3 9 [.var 0, .var 1, .var 2]) 9 1)
        (.bind .div (.var 6) (.lit 3) (patchLP.call 4 13 [.var 8, .var 12, .var 11, .var 9]))))

theorem gatesP_eq (T₀ : LProg) :
    gatesP T₀ = .ite (.var 0) (mainG T₀) (TW5.outs [.lit 0, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0]) := rfl

section Main

variable {T₀ : LProg} {C₀ : ℕ} (W e n : ℕ)

theorem v1E_length : (v1E W e n).length = 48 * n + 8 := encLEs_zs_length W _ n

theorem v3_eq : encL (bsE W e n) = bitsV W e n := encL_wbits W e n

theorem out_eq : encGtL (RowsTwin.patch (fun j => (((bsE W e n).getD j 0 : ℕ) : ZMod 2)) 0 (gsE W e n)) =
    encGtL (WiredOverflow.gates W (2 ^ (e + 1)) n) := by
  rw [WiredOverflow.gates, wcirc_patch_pf]
  rfl

/-- The last step: the number of gates, then the patch. -/
theorem body3_pt (aE aG aB : ℕ) :
    PT (.bind .div (.var 6) (.lit 3) (patchLP.call 4 13 [.var 8, .var 12, .var 11, .var 9]))
      ([(W : ℤ), (e : ℤ), (n : ℤ)] ++ [((v1E W e n).length : ℤ), ((aE + (v1E W e n).length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL (gsE W e n)).length : ℤ), ((aG + (encGtL (gsE W e n)).length : ℕ) : ℤ), (aG : ℤ)] ++
        [((bitsV W e n).length : ℤ), ((aB + (bitsV W e n).length : ℕ) : ℤ), (aB : ℤ)])
      (fun m => ((True ∧ HeapAt m aE (v1E W e n)) ∧ HeapAt m aG (encGtL (gsE W e n))) ∧
        HeapAt m aB (bitsV W e n))
      (encGtL (WiredOverflow.gates W (2 ^ (e + 1)) n)) (1 + 33 * ((gsE W e n).length + 1)) 0 := by
  have hlG := encGtL_length (gsE W e n)
  have hlB : (bitsV W e n).length = (bsE W e n).length := by rw [← v3_eq]; simp [encL]
  refine pt_bind .div (.var 6) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((gsE W e n).length : ℤ)) (by simp [Atom.ev, Op.app, hlG]) ?_ (fun Z m _ _ _ hQ h => ?_)
  · refine pt_mono (pcallK 13 (by simp) (patchL_twin_explicit (gsE W e n) (bsE W e n) aG aB)
      [.var 8, .var 12, .var 11, .var 9] rfl (by simp [Atom.WS]) (fun m hm => ⟨?_, hm.1.2, ?_⟩)
      (fun m hm => out_eq W e n)) le_rfl (by simp [argsLmax, Atom.lmax])
    · simp [argVals, Atom.ev, hlB]
    · rw [v3_eq]; exact hm.2
  · have := hQ.1.2.1; rw [hlG] at this
    simp only [Int.natAbs_natCast]; omega

theorem body2_pt (aE aG : ℕ) :
    PT (matP 9 (shiftP (bitsP.call 3 9 [.var 0, .var 1, .var 2]) 9 1)
        (.bind .div (.var 6) (.lit 3) (patchLP.call 4 13 [.var 8, .var 12, .var 11, .var 9])))
      ([(W : ℤ), (e : ℤ), (n : ℤ)] ++ [((v1E W e n).length : ℤ), ((aE + (v1E W e n).length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL (gsE W e n)).length : ℤ), ((aG + (encGtL (gsE W e n)).length : ℕ) : ℤ), (aG : ℤ)])
      (fun m => (True ∧ HeapAt m aE (v1E W e n)) ∧ HeapAt m aG (encGtL (gsE W e n)))
      (encGtL (WiredOverflow.gates W (2 ^ (e + 1)) n))
      ((8 + W * 5 + n * (10 + W * 22)) + 7 * (bitsV W e n).length + (1 + 33 * ((gsE W e n).length + 1)) + 10)
      1 := by
  refine pt_mono (pmatK 9 (by simp) (hm_and (hm_and hm_true (hm_heapAt _ _)) (hm_heapAt _ _))
    (pcallK 9 (by simp) (bitsP_pt W e n) [.var 0, .var 1, .var 2] rfl (by simp [Atom.WS])
      (fun m _ => ⟨by simp [argVals, Atom.ev], trivial⟩) (fun _ _ => rfl))
    (fun aB => body3_pt W e n aE aG aB)) le_rfl (by simp [argsLmax, Atom.lmax])

theorem body1_pt (hT₀ : WcircLets T₀ C₀) (aE : ℕ) (hW : 1 ≤ W) :
    PT (matP 6 (shiftP (T₀.call 4 6 [.var 0, .var 2, .var 5, .var 3]) 6 1)
        (matP 9 (shiftP (bitsP.call 3 9 [.var 0, .var 1, .var 2]) 9 1)
          (.bind .div (.var 6) (.lit 3) (patchLP.call 4 13 [.var 8, .var 12, .var 11, .var 9]))))
      ([(W : ℤ), (e : ℤ), (n : ℤ)] ++ [((v1E W e n).length : ℤ), ((aE + (v1E W e n).length : ℕ) : ℤ), (aE : ℤ)])
      (fun m => True ∧ HeapAt m aE (v1E W e n))
      (encGtL (WiredOverflow.gates W (2 ^ (e + 1)) n))
      (C₀ * (n + (v1E W e n).length + 1) * (W + 1) ^ 2 + 7 * (encGtL (gsE W e n)).length +
        ((8 + W * 5 + n * (10 + W * 22)) + 7 * (bitsV W e n).length + (1 + 33 * ((gsE W e n).length + 1)) + 10)
        + 10) (C₀ + 1) := by
  refine pt_mono (pmatK 6 (by simp) (hm_and hm_true (hm_heapAt _ _))
    (pcallK 6 (by simp) (hT₀ W n (zsE W e n) aE) [.var 0, .var 2, .var 5, .var 3] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, v1E, zsE], hm.2, letsOK_zs W _ n, hW⟩) (fun _ _ => rfl))
    (fun aG => body2_pt W e n aE aG)) le_rfl ?_
  simp only [argsLmax, List.map_cons, List.map_nil, Atom.lmax, List.foldr_cons, List.foldr_nil]
  omega

theorem main_pt (hT₀ : WcircLets T₀ C₀) (hW : 1 ≤ W) :
    PT (mainG T₀) [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True)
      (encGtL (WiredOverflow.gates W (2 ^ (e + 1)) n))
      ((99 * n + 18) + 7 * (v1E W e n).length +
        (C₀ * (n + (v1E W e n).length + 1) * (W + 1) ^ 2 + 7 * (encGtL (gsE W e n)).length +
        ((8 + W * 5 + n * (10 + W * 22)) + 7 * (bitsV W e n).length + (1 + 33 * ((gsE W e n).length + 1)) + 10)
        + 10) + 10) (C₀ + 12) := by
  refine pt_mono (pmatK 3 rfl hm_true (exprP_pt W e n) (fun aE => body1_pt W e n hT₀ aE hW)) le_rfl ?_
  omega

end Main

/-- The work arithmetic of the overflow test. -/
theorem gates_arith (C₀ n W v2 gsl v3 : ℕ) (h2 : v2 ≤ C₀ * (n + (48 * n + 8) + 1) * (W + 1) ^ 2)
    (hg : v2 = gsl * 3) (h3 : v3 ≤ 8 + W * 5 + n * (10 + W * 22)) :
    1 + ((99 * n + 18) + 7 * (48 * n + 8) + (C₀ * (n + (48 * n + 8) + 1) * (W + 1) ^ 2 + 7 * v2 +
      ((8 + W * 5 + n * (10 + W * 22)) + 7 * v3 + (1 + 33 * (gsl + 1)) + 10) + 10) + 10) ≤
      2100 * (C₀ + 1) * (n + 1) * (W + 1) ^ 2 := by
  have hA : C₀ * (n + (48 * n + 8) + 1) * (W + 1) ^ 2 ≤ 49 * (C₀ * ((n + 1) * (W + 1) ^ 2)) := by
    calc C₀ * (n + (48 * n + 8) + 1) * (W + 1) ^ 2 ≤ C₀ * (49 * (n + 1)) * (W + 1) ^ 2 := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
      _ = 49 * (C₀ * ((n + 1) * (W + 1) ^ 2)) := by ring
  have h1 : (n + 1) * (W + 1) ≤ (n + 1) * (W + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  have hB : 8 + W * 5 + n * (10 + W * 22) ≤ 30 * ((n + 1) * (W + 1) ^ 2) := by nlinarith
  have hn : n + 1 ≤ (n + 1) * (W + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hR : 2100 * (C₀ + 1) * (n + 1) * (W + 1) ^ 2 =
      2100 * (C₀ * ((n + 1) * (W + 1) ^ 2)) + 2100 * ((n + 1) * (W + 1) ^ 2) := by ring
  rw [hR]
  generalize C₀ * ((n + 1) * (W + 1) ^ 2) = P at hA ⊢
  generalize (n + 1) * (W + 1) ^ 2 = A at hB hn h1 ⊢
  generalize C₀ * (n + (48 * n + 8) + 1) * (W + 1) ^ 2 = T at hA h2 ⊢
  generalize 8 + W * 5 + n * (10 + W * 22) = B at hB h3 ⊢
  omega

/-- **The overflow test at one argument list.** -/
theorem gates_pt {T₀ : LProg} {C₀ : ℕ} (hT₀ : WcircLets T₀ C₀) (W e n : ℕ) :
    PT (gatesP T₀) [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True)
      (encGtL (WiredOverflow.gates W (2 ^ (e + 1)) n)) (2100 * (C₀ + 1) * (n + 1) * (W + 1) ^ 2) (C₀ + 12) := by
  rw [gatesP_eq]
  have hpos : 0 < (n + 1) * (W + 1) ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · refine pt_mono (pt_iteF (.var 0) (by simp [Atom.WS]) (by simp [Atom.ev])
      (pt_eq (pt_outs _ (by simp [Atom.WS])) ?_) (main_pt 1 e n hT₀ le_rfl).ws) ?_ ?_
    · rw [gates_zero]; simp [Atom.ev]
    · simp only [List.length_cons, List.length_nil]
      have : 1 ≤ (n + 1) * (0 + 1) ^ 2 := hpos
      nlinarith
    · simp [argsLmax, Atom.lmax]
  · have hm := main_pt W e n hT₀ hW
    refine pt_mono (pt_iteT (.var 0) (by simp [Atom.WS]) (by simp [Atom.ev]; omega) hm
      (by simp [TW5.outs, LProg.WS, Atom.WS])) ?_ le_rfl
    have hl1 : (v1E W e n).length = 48 * n + 8 := encLEs_zs_length W _ n
    have h2 : (encGtL (gsE W e n)).length ≤ C₀ * (n + (48 * n + 8) + 1) * (W + 1) ^ 2 := by
      have := out_len_le (hT₀ W n (zsE W e n) 0)
        (xs := [(W : ℤ), (n : ℤ), ((0 : ℕ) : ℤ), ((v1E W e n).length : ℤ)])
        (m := ⟨[], v1E W e n⟩) rfl ⟨rfl, heapAt_self _, letsOK_zs W _ n, hW⟩
      rw [← hl1]; exact this
    have h3 := out_len_le (bitsP_pt W e n) (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
    rw [hl1]
    exact gates_arith C₀ n W _ _ _ h2 (encGtL_length _) h3

end PK

open PK
open IBC IBC.LP SLC TwinRC

/-- **Overflow-test gates twin `ovfGates_twin_const`** (constant fit width, stronger than `ovfGates_twin_pf`: the fit width is a
constant, free of `W`, `e` and `n`). -/
theorem ovfGates_twin_const : ∃ (T : LProg) (C : ℕ), ∀ (W e n : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(W : ℤ), (e : ℤ), (n : ℤ)])
      (fun _ _ => encGtL (WiredOverflow.gates W (2 ^ (e + 1)) n))
      (fun _ => C * (n + 1) * (W + 1) ^ 2) (fun _ => C) := by
  obtain ⟨T₀, C₀, hT₀⟩ := GateTwin.wcircLets_twin
  refine ⟨gatesP T₀, 2100 * (C₀ + 1), fun W e n => ?_⟩
  exact (ofPT (gates_pt hT₀ W e n) rfl le_rfl (by omega)).mono (fun xs m _ hp => ⟨hp, trivial⟩)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

/-- **Overflow-test gates twin `ovfGates_twin_pf`**, derived from `ovfGates_twin_const`. -/
theorem ovfGates_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (W e n : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(W : ℤ), (e : ℤ), (n : ℤ)])
      (fun _ _ => encGtL (WiredOverflow.gates W (2 ^ (e + 1)) n))
      (fun _ => C * (n + 1) * (W + 1) ^ 2) (fun _ => (W + e + n + 2).size + C) := by
  obtain ⟨T, C, h⟩ := ovfGates_twin_const
  exact ⟨T, C, fun W e n => (h W e n).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
    (fun _ => Nat.le_add_left _ _)⟩

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

