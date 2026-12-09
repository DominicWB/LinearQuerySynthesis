import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivBits2

set_option autoImplicit false

/-!
`bq_pt`, `br_pt`: `bqP`, `brP` write `wbits (width d) es` of the division and of the address kernel,
with work `O(d)` and fit width `Bu d m = (4m + d + 2).size + 8`; `eq_pt`, `er_pt`: the TwinLX encodings
of the zeroed let-programs; `to_pt`: the pairs `(u, t)`, `t < W`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace DivZ

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK SLC

/-- The fit width of the bit programs. -/
def Bu (d m : ℕ) : ℕ := (4 * m + d + 2).size + 8

theorem bu_lt {d m Z y : ℕ} (hZ : Bu d m ≤ Z) (hy : y ≤ 256 * (4 * m + d + 2)) : y < 2 ^ Z := by
  have h1 := Nat.lt_size_self (4 * m + d + 2)
  have h2 : 2 ^ ((4 * m + d + 2).size + 8) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  rw [pow_add] at h2
  have : 256 * (4 * m + d + 2) < 2 ^ (4 * m + d + 2).size * 2 ^ 8 := by
    rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right h1 (by norm_num)
  omega

theorem bu_natAbs {d m Z y : ℕ} (hZ : Bu d m ≤ Z) (hy : y ≤ 256 * (4 * m + d + 2)) :
    ((y : ℕ) : ℤ).natAbs < 2 ^ Z := by
  simp only [Int.natAbs_natCast]; exact bu_lt hZ hy

theorem size_le_bu (d m : ℕ) : (2 * m + 2).size + 2 ≤ Bu d m := by
  have := Nat.size_le_size (show 2 * m + 2 ≤ 4 * m + d + 2 by omega)
  unfold Bu; omega

section DB

variable {Q : Mem → Prop}

theorem db_pt (hQ : HMono Q) (d m : ℕ) :
    PT dbP [(d : ℤ), (m : ℤ), ((SignedDivision.width d : ℕ) : ℤ), ((5 * d : ℕ) : ℤ)] Q (encL (dB d m))
      (600 * (d + 1)) ((2 * m + 2).size + 2) := by
  have hdW := d_le_width d
  have hS := hQ.stableM
  have h1 := pt_callP (L := [(d : ℤ), (m : ℤ), ((SignedDivision.width d : ℕ) : ℤ), ((5 * d : ℕ) : ℤ)])
    (sh_pt hS m d _ hdW) [.var 1, .var 0, .var 2] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev])
    (fun _ h => h)
  have h2 := pt_callP (L := [(d : ℤ), (m : ℤ), ((SignedDivision.width d : ℕ) : ℤ), ((5 * d : ℕ) : ℤ)])
    (k_pt hQ m (5 * d) (SignedDivision.width d)) [.var 1, .var 3, .var 2] rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev]) (fun _ h => h)
  have h3 := pt_callP (L := [(d : ℤ), (m : ℤ), ((SignedDivision.width d : ℕ) : ℤ), ((5 * d : ℕ) : ℤ)])
    (sh_pt hS 1 d _ hdW) [.lit 1, .var 0, .var 2] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev])
    (fun _ h => h)
  refine pt_mono (pt_eq (pt_seq hS h1 (pt_seq hS h2 h3)) ?_) ?_ ?_
  · simp [dB, encL]
  · simp only [SignedDivision.width]; omega
  · simp [argsLmax, Atom.lmax]

end DB

/-- The environment of the bit programs after the three binds of `wHead`. -/
abbrev hEnv (d m : ℕ) : List ℤ :=
  [(d : ℤ), (m : ℤ)] ++ [((11 * d : ℕ) : ℤ)] ++ [((SignedDivision.width d : ℕ) : ℤ)] ++ [((5 * d : ℕ) : ℤ)]

theorem wHead_pt {body : LProg} {o : List ℤ} {W : ℕ} (d m : ℕ)
    (h : PT body (hEnv d m) (fun _ => True) o W (Bu d m)) :
    PT (wHead body) [(d : ℤ), (m : ℤ)] (fun _ => True) o (1 + (1 + (1 + W))) (Bu d m) := by
  unfold wHead
  exact pt_bind .mul (.var 0) (.lit 11) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((11 * d : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
    (pt_bind .add (.var 2) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((SignedDivision.width d : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, SignedDivision.width])
      (pt_bind .mul (.var 0) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((5 * d : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) h
        (fun Z mm hB _ _ _ _ => bu_natAbs hB (by omega)))
      (fun Z mm hB _ _ _ _ => bu_natAbs hB (by simp only [SignedDivision.width]; omega)))
    (fun Z mm hB _ _ _ _ => bu_natAbs hB (by omega))

theorem stableM_true : StableM (fun _ : Mem => True) := fun _ _ _ _ => trivial

theorem bq_pt (d m : ℕ) :
    PT bqP [(d : ℤ), (m : ℤ)] (fun _ => True)
      (encL (wbits (SignedDivision.width d) [SignedDivision.divExpr d m 0])) (700 * (d + 1)) (Bu d m) := by
  have hb := size_le_bu d m
  have hdb := pt_callP (L := hEnv d m) (Q := fun _ => True) (db_pt hmono_true d m)
    [.var 0, .var 1, .var 3, .var 4] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
  have inner : PT (.seq (outs [.lit 0, .lit 1]) (dbP.call 4 5 [.var 0, .var 1, .var 3, .var 4])) (hEnv d m)
      (fun _ => True) (encL (wbits (SignedDivision.width d) [SignedDivision.divExpr d m 0]))
      (4 + 600 * (d + 1)) (Bu d m) := by
    refine pt_mono (pt_eq (pt_seq stableM_true (pt_outs [.lit 0, .lit 1] (by simp [Atom.WS])) hdb) ?_)
      (by simp) ?_
    · rw [wbits_quot]; simp [encL, Atom.ev]
    · simp [argsLmax, Atom.lmax]; omega
  exact pt_mono (wHead_pt d m inner) (by omega) le_rfl

theorem br_pt (d m : ℕ) :
    PT brP [(d : ℤ), (m : ℤ)] (fun _ => True)
      (encL (wbits (SignedDivision.width d) (AddressKernel.program d m m 1))) (1700 * (d + 1)) (Bu d m) := by
  have hb := size_le_bu d m
  have hS := stableM_true
  have hdb := pt_callP (L := hEnv d m) (Q := fun _ => True) (db_pt hmono_true d m)
    [.var 0, .var 1, .var 3, .var 4] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
  have hsm := pt_callP (L := hEnv d m) (Q := fun _ => True)
    (sh_pt hS m 0 (SignedDivision.width d) (Nat.zero_le _)) [.var 1, .lit 0, .var 3] rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
  have hs1 := pt_callP (L := hEnv d m) (Q := fun _ => True)
    (sh_pt hS 1 0 (SignedDivision.width d) (Nat.zero_le _)) [.lit 1, .lit 0, .var 3] rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
  have hs0 := pt_callP (L := hEnv d m) (Q := fun _ => True)
    (sh_pt hS 0 0 (SignedDivision.width d) (Nat.zero_le _)) [.lit 0, .lit 0, .var 3] rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
  have inner : PT (.seq (outs [.lit 0, .lit 1]) (.seq (dbP.call 4 5 [.var 0, .var 1, .var 3, .var 4])
      (.seq (dbP.call 4 5 [.var 0, .var 1, .var 3, .var 4]) (.seq (shP.call 3 5 [.var 1, .lit 0, .var 3])
        (.seq (shP.call 3 5 [.lit 1, .lit 0, .var 3]) (shP.call 3 5 [.lit 0, .lit 0, .var 3]))))))
      (hEnv d m) (fun _ => True) (encL (wbits (SignedDivision.width d) (AddressKernel.program d m m 1)))
      (4 + (600 * (d + 1) + (600 * (d + 1) + ((12 * SignedDivision.width d + 8) +
        ((12 * SignedDivision.width d + 8) + (12 * SignedDivision.width d + 8)))))) (Bu d m) := by
    refine pt_mono (pt_eq (pt_seq hS (pt_outs [.lit 0, .lit 1] (by simp [Atom.WS]))
      (pt_seq hS hdb (pt_seq hS hdb (pt_seq hS hsm (pt_seq hS hs1 hs0))))) ?_) (by simp) ?_
    · rw [wbits_rem]; simp [encL, Atom.ev]
    · simp [argsLmax, Atom.lmax]; omega
  exact pt_mono (wHead_pt d m inner) (by simp only [SignedDivision.width]; omega) le_rfl

theorem argsLmax_le (k : ℕ) : ∀ (as : List Atom), (∀ a ∈ as, a.lmax ≤ k) → argsLmax as ≤ k
  | [], _ => by simp [argsLmax]
  | a :: as, h => by
    have h1 := argsLmax_le k as (fun b hb => h b (by simp [hb]))
    simp only [argsLmax, List.map_cons, List.foldr_cons] at h1 ⊢
    exact max_le (h a (by simp)) h1

theorem argsLmax_eq : argsLmax eqAtoms ≤ 8 := argsLmax_le 8 _ (by simp [eqAtoms, Atom.lmax])

theorem argsLmax_er : argsLmax erAtoms ≤ 8 := argsLmax_le 8 _ (by simp [erAtoms, Atom.lmax])

theorem eq_out (d m : ℕ) (L : List ℤ) (hL : L = [(d : ℤ), (m : ℤ), ((5 * d : ℕ) : ℤ), ((11 * d : ℕ) : ℤ)]) :
    eqAtoms.map (Atom.ev L) =
      TwinLX.encLEs (([SignedDivision.divExpr d m 0].map RowsTwin.zeroCst).map Refined.LX.LE.e) := by
  subst hL
  simp [eqAtoms, Atom.ev, TwinLX.encLEs, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, RowsTwin.zeroCst,
    SignedDivision.divExpr, WExp.divE, WExp.size]

theorem er_out (d m : ℕ) (L : List ℤ) (hL : L = [(d : ℤ), (m : ℤ), ((5 * d : ℕ) : ℤ), ((11 * d : ℕ) : ℤ)]) :
    erAtoms.map (Atom.ev L) =
      TwinLX.encLEs (((AddressKernel.program d m m 1).map RowsTwin.zeroCst).map Refined.LX.LE.e) := by
  subst hL
  simp [erAtoms, Atom.ev, TwinLX.encLEs, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, RowsTwin.zeroCst,
    AddressKernel.program, SignedDivision.divExpr, WExp.divE, WExp.geZ, WExp.size, SignedDivision.width]

theorem e_pt (as : List Atom) (has : ∀ a ∈ as, a.WS 4) (hlit : argsLmax as ≤ 8) (d m : ℕ) (o : List ℤ)
    (ho : as.map (Atom.ev [(d : ℤ), (m : ℤ), ((5 * d : ℕ) : ℤ), ((11 * d : ℕ) : ℤ)]) = o) :
    PT (eHead as) [(d : ℤ), (m : ℤ)] (fun _ => True) o (1 + (1 + 2 * as.length)) (Bu d m) := by
  have inner : PT (outs as) ([(d : ℤ), (m : ℤ)] ++ [((5 * d : ℕ) : ℤ)] ++ [((11 * d : ℕ) : ℤ)])
      (fun _ => True) o (2 * as.length) (Bu d m) := by
    refine pt_mono (pt_eq (pt_outs as (fun a ha => by simpa using has a ha)) ?_) le_rfl ?_
    · rw [← ho]; simp
    · unfold Bu; omega
  unfold eHead
  exact pt_bind .mul (.var 0) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((5 * d : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
    (pt_bind .mul (.var 0) (.lit 11) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((11 * d : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) inner
      (fun Z mm hB _ _ _ _ => bu_natAbs hB (by omega)))
    (fun Z mm hB _ _ _ _ => bu_natAbs hB (by omega))

theorem eq_pt (d m : ℕ) :
    PT eqP [(d : ℤ), (m : ℤ)] (fun _ => True)
      (TwinLX.encLEs (([SignedDivision.divExpr d m 0].map RowsTwin.zeroCst).map Refined.LX.LE.e)) 66 (Bu d m) :=
  e_pt eqAtoms (by simp [eqAtoms, Atom.WS]) argsLmax_eq d m _ (eq_out d m _ rfl)

theorem er_pt (d m : ℕ) :
    PT erP [(d : ℤ), (m : ℤ)] (fun _ => True)
      (TwinLX.encLEs (((AddressKernel.program d m m 1).map RowsTwin.zeroCst).map Refined.LX.LE.e)) 210
      (Bu d m) :=
  e_pt erAtoms (by simp [erAtoms, Atom.WS]) argsLmax_er d m _ (er_out d m _ rfl)

theorem to_pt {Q : Mem → Prop} (hS : StableM Q) (W u : ℕ) :
    PT toP [(W : ℤ), (u : ℤ)] Q (TwinRC.encPr ((List.range W).map fun t => (u, t))) (6 * W + 2) 0 := by
  unfold toP
  have h := pt_loop (L := [(W : ℤ), (u : ℤ)]) (Q := Q) (.var 0) (by simp [Atom.WS]) rfl (C := W)
    (by simp [Atom.ev]) hS (body := outs [.var 1, .var 2]) (outs_ws _ (by simp [Atom.WS]))
    (fun t => [(u : ℤ), (t : ℤ)]) (fun _ => 4) 0
    (fun t _ => pt_mono (pt_eq (pt_outs [.var 1, .var 2] (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl
      (by simp [argsLmax, Atom.lmax]))
  refine pt_mono (pt_eq h ?_) ?_ le_rfl
  · simp [TwinRC.encPr, List.flatMap_map]
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

end DivZ

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
