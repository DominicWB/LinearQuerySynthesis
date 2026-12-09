import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivAll
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aLib
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompRefs2
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.WF

set_option autoImplicit false

/-!
`quot_twin_pf` and `rem_twin_pf` prove the quotient and remainder gate-list twins (`quot_twin_stmt`).
The quotient resizes the input word (`resizeTab_twin`), runs the division primitive
(`quotPrim_twin_stmt`) and links it (`link_twin`); the remainder runs the address kernel
(`remBody_twin_stmt`) and links it to the register word.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot

/-! ## Reading bounds of compiled let-programs -/

theorem wwf_lets {n : ℕ} {es : List WExp} (hok : LetsOK es n) : WWF n (letsProg n es) :=
  (letsComp_spec es id n n 0 0 hok (fun _ hu => ⟨hu, rfl⟩)).1

theorem wcirc_reads {W n : ℕ} (hW : 1 ≤ W) {prog : List WIns} (hwf : WWF n prog) :
    ∀ g ∈ wcirc W n prog, g.Reads (n * W + (wcirc W n prog).length) := by
  obtain ⟨h1, -⟩ := wcirc_drop_WF hW hwf
  have hl : (wcirc W n prog).length = 2 + ((wcirc W n prog).drop 2).length := by
    simp [wcirc]; omega
  intro g hg
  have e : wcirc W n prog = Gt.const 0 :: Gt.const 1 :: (wcirc W n prog).drop 2 := by simp [wcirc]
  rw [e] at hg
  rcases List.mem_cons.1 hg with rfl | hg
  · trivial
  rcases List.mem_cons.1 hg with rfl | hg
  · trivial
  have := h1 g hg
  rw [hl]
  cases g with
  | const _ => trivial
  | not a => simp only [Gt.Reads] at this ⊢; omega
  | and a b => simp only [Gt.Reads] at this ⊢; omega
  | xor a b => simp only [Gt.Reads] at this ⊢; omega

theorem letsOK_div (d m : ℕ) : LetsOK [SignedDivision.divExpr d m 0] 1 := by
  intro j hj
  simp at hj; subst hj
  simp [SignedDivision.divExpr, WExp.divE, WExp.VarsLt]

theorem letsOK_addr (d span R tags : ℕ) : LetsOK (AddressKernel.program d span R tags) 1 := by
  intro j hj
  simp [AddressKernel.program] at hj
  interval_cases j <;> simp [AddressKernel.program, SignedDivision.divExpr, WExp.divE, WExp.geZ,
    WExp.VarsLt]

theorem quotPrim_reads (d m : ℕ) : ∀ g ∈ WiredPhaseQuot.prim d m,
    g.Reads (SignedDivision.width d + (WiredPhaseQuot.prim d m).length) := by
  have := wcirc_reads (W := SignedDivision.width d) (n := 1) (by simp [SignedDivision.width])
    (wwf_lets (letsOK_div d m))
  simpa [WiredPhaseQuot.prim] using this

theorem remBody_reads (d m : ℕ) : ∀ g ∈ remBody d m,
    g.Reads (SignedDivision.width d + (remBody d m).length) := by
  have := wcirc_reads (W := SignedDivision.width d) (n := 1) (by simp [SignedDivision.width])
    (wwf_lets (letsOK_addr d m m 1))
  simpa [remBody, AddressKernel.gates] using this

theorem encWords_one (ws : List ℕ) : RowsTwin.encWords 1 (fun _ => ws) = encL ws := by
  simp [RowsTwin.encWords]

/-! ## The address quotient -/

/-- The program of `quot_twin_pf`: `W = 11 d + 1`, the resized word and the primitive to the heap, the
link. -/
def quotP (Tr Tp Tl : LProg) : LProg :=
  .bind .mul (.var 1) (.lit 11) (.bind .add (.var 5) (.lit 1)
    (matP 7 (shiftP (Tr.call 4 7 [.lit 1, .var 4, .var 6, .var 3]) 7 1)
      (matP 10 (shiftP (Tp.call 2 10 [.var 1, .var 2]) 10 1)
        (.bind .div (.var 10) (.lit 3) (Tl.call 5 14 [.var 0, .var 9, .var 6, .var 12, .var 13])))))

theorem quot_pt (Tr Tp Tl : LProg) (Cr Cp Cl base d m a : ℕ) (ws : List ℕ) (gs : List Gt)
    (hr : IsTwin Tr 4 (fun xs mm => xs = [((1 : ℕ) : ℤ), (ws.length : ℤ), ((11 * d + 1 : ℕ) : ℤ), (a : ℤ)] ∧
        HeapAt mm a (RowsTwin.encWords 1 (fun _ => ws)))
      (fun _ _ => RowsTwin.encWords 1 fun _ => WiredScreen.resize ws (11 * d + 1))
      (fun _ => Cr * (1 + 1) * ((11 * d + 1) + 1)) (fun _ => (1 + ws.length + (11 * d + 1) + 1).size + Cr))
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)]) (fun _ _ => encGtL gs)
      (fun _ => Cp * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + Cp))
    (hl : ∀ aP aG : ℕ, IsTwin Tl 5 (fun xs mm => xs = [(base : ℤ), (aP : ℤ),
          ((WiredScreen.resize ws (11 * d + 1)).length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt mm aP (encL (WiredScreen.resize ws (11 * d + 1))) ∧ HeapAt mm aG (encGtL gs))
      (fun _ _ => encGtL (WiredProduct.link base (WiredScreen.resize ws (11 * d + 1)) gs))
      (fun _ => Cl * ((WiredScreen.resize ws (11 * d + 1)).length + gs.length + 1))
      (fun _ => (base + (11 * d + 1 + gs.length)).size + Cl))
    (lp : 3 * gs.length ≤ Cp * (d + 1) ^ 2) :
    PT (quotP Tr Tp Tl) [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)]
      (fun mm => HeapAt mm a (encL ws))
      (encGtL (WiredProduct.link base (WiredScreen.resize ws (11 * d + 1)) gs))
      ((30 * Cr + 8 * Cp + 20 * Cl + Cl * Cp + 100) * (ws.length + (d + 1) ^ 2))
      ((base + 4 * m + ws.length + (30 * Cr + 8 * Cp + 20 * Cl + Cl * Cp + 100) * (d + 1) ^ 2).size +
        (30 * Cr + 8 * Cp + 20 * Cl + Cl * Cp + 100)) := by
  generalize hCdef : 30 * Cr + 8 * Cp + 20 * Cl + Cl * Cp + 100 = C
  generalize hBq : (base + 4 * m + ws.length + C * (d + 1) ^ 2).size + C = Bq
  set g := gs.length with hg
  set V := 11 * d + 1 with hV
  set rz := WiredScreen.resize ws V with hrz
  have lrz : rz.length = V := WiredScreen.resize_length _ _
  have d1 : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + 4 * m + ws.length + C * (d + 1) ^ 2 → x < 2 ^ Z := fun Z x hZ hx =>
    lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) (hBq ▸ hZ))
  have Cbig : 100 ≤ C := by omega
  have hP : 100 * (d + 1) ^ 2 ≤ C * (d + 1) ^ 2 := Nat.mul_le_mul_right _ Cbig
  have hBC : ∀ x c, x ≤ base + 4 * m + ws.length + C * (d + 1) ^ 2 → c ≤ C → x.size + c ≤ Bq :=
    fun x c hx hc => hBq ▸ Nat.add_le_add (size_mono hx) hc
  have gC : g ≤ Cp * (d + 1) ^ 2 := by omega
  have VC : V ≤ 11 * (d + 1) ^ 2 := by omega
  have lvr : (encL rz).length = V := by simp [encL, lrz]
  have lvp : (encGtL gs).length = 3 * g := encGtL_len gs
  have er : RowsTwin.encWords 1 (fun _ => rz) = encL rz := encWords_one rz
  unfold quotP
  have c1 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ++ [((11 * d : ℕ) : ℤ)] ++
      [((V : ℕ) : ℤ)]) (Q := fun mm => HeapAt mm a (encL ws)) hr [.lit 1, .var 4, .var 6, .var 3] rfl
    (by simp [Atom.WS]) (fun mm hq => ⟨by simp [argVals, Atom.ev, hV], by rw [encWords_one]; exact hq⟩)
    (fun _ _ => er)
  refine pt_mono (W := 1 + (1 + (Cr * (1 + 1) * ((11 * d + 1) + 1) + 7 * (encL rz).length +
      (Cp * (d + 1) ^ 2 + 7 * (encGtL gs).length + (1 + Cl * (rz.length + g + 1)) + 10) + 10))) (B := Bq)
    ?_ ?_ le_rfl
  rotate_left
  · have h1 : Cl * g ≤ Cl * (Cp * (d + 1) ^ 2) := Nat.mul_le_mul_left _ gC
    have h2 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [lvr, lvp, lrz]
    rw [← hCdef]
    nlinarith [h1, h2, VC, lp]
  refine pt_bind .mul (.var 1) (.lit 11) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((11 * d : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (11 * d) hZ (by nlinarith); simp; omega)
  refine pt_bind .add (.var 5) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((V : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hV]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z V hZ (by nlinarith); simp; omega)
  refine pt_mono (pt_mat_w5u (WB := Cp * (d + 1) ^ 2 + 7 * (encGtL gs).length +
      (1 + Cl * (rz.length + g + 1)) + 10) (BB := Bq)
    (hmono_heapAt _ _) c1 (fun ar => ?_)) (le_of_eq rfl) ?_
  · have c2 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ++ [((11 * d : ℕ) : ℤ)] ++
        [((V : ℕ) : ℤ)] ++ [((encL rz).length : ℤ), ((ar + (encL rz).length : ℕ) : ℤ), (ar : ℤ)])
      (Q := fun mm => HeapAt mm a (encL ws) ∧ HeapAt mm ar (encL rz)) hp
      [.var 1, .var 2] rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
    refine pt_mono (pt_mat_w5u (WB := 1 + Cl * (rz.length + g + 1)) (BB := Bq)
      (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) c2 (fun ag => ?_)) (le_of_eq rfl) ?_
    · refine pt_bind .div (.var 10) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (g : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lvp]; push_cast; omega) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z g hZ (by nlinarith); simp; omega)
      have c3 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ++ [((11 * d : ℕ) : ℤ)] ++
          [((V : ℕ) : ℤ)] ++ [((encL rz).length : ℤ), ((ar + (encL rz).length : ℕ) : ℤ), (ar : ℤ)] ++
          [((encGtL gs).length : ℤ), ((ag + (encGtL gs).length : ℕ) : ℤ), (ag : ℤ)] ++ [(g : ℤ)])
        (Q := fun mm => (HeapAt mm a (encL ws) ∧ HeapAt mm ar (encL rz)) ∧ HeapAt mm ag (encGtL gs))
        (hl ar ag) [.var 0, .var 9, .var 6, .var 12, .var 13] rfl (by simp [Atom.WS])
        (fun mm hq => ⟨by simp [argVals, Atom.ev, lrz, hV], hq.1.2, hq.2⟩) (fun _ _ => rfl)
      refine pt_mono c3 (le_of_eq rfl) ?_
      simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      refine max_le (hBC _ _ (by nlinarith [hP, d1, gC]) (by omega)) (Nat.zero_le _)
    · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      refine max_le (max_le (hBC _ _ (by nlinarith [hP, d1]) (by omega)) (Nat.zero_le _)) le_rfl
  · have hA : argsLmax [Atom.lit 1, .var 4, .var 6, .var 3] = 1 := rfl
    have h1' : 1 + ws.length + (11 * d + 1) + 1 ≤ base + 4 * m + ws.length + C * (d + 1) ^ 2 := by
      clear hl hr hp c1 er; linarith [hP, d1]
    have hB1 : 1 ≤ Bq := by rw [← hBq]; omega
    rw [hA]
    exact max_le (max_le (hBC _ _ h1' (by omega)) hB1) le_rfl

theorem quot_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
        HeapAt mm a (encL ws))
      (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
      (fun _ => C * (ws.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + ws.length + C * (d + 1) ^ 2).size + C) := by
  obtain ⟨Tr, Cr, hr⟩ := RowsTwin.resizeTab_twin_concrete
  obtain ⟨Tp, Cp, hp⟩ := DivZ.check_quotPrim_twin
  obtain ⟨Tl, Cl, hl⟩ := GateTwin.link_twin
  refine ⟨quotP Tr Tp Tl, 30 * Cr + 8 * Cp + 20 * Cl + Cl * Cp + 100, fun base d m ws a => ?_⟩
  have lp := twin_out_len (hp d m) (xs := [(d : ℤ), (m : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  rw [encGtL_len] at lp
  have hw : SignedDivision.width d = 11 * d + 1 := rfl
  have key := quot_pt Tr Tp Tl Cr Cp Cl base d m a ws (WiredPhaseQuot.prim d m)
    (hr 1 ws.length (11 * d + 1) (fun _ => ws) a (fun _ _ => rfl)) (hp d m)
    (fun aP aG => hl base (11 * d + 1 + (WiredPhaseQuot.prim d m).length) _ _ aP aG
      (fun g hg => by have := quotPrim_reads d m g hg; rwa [hw] at this)) lp
  have e : WiredPhaseQuot.gates base d m ws =
      WiredProduct.link base (WiredScreen.resize ws (11 * d + 1)) (WiredPhaseQuot.prim d m) := rfl
  rw [e]
  exact key

/-! ## The register remainder -/

/-- The program of `rem_twin_pf`: the address kernel to the heap, the link to the register word. -/
def remP (Tp Tl : LProg) : LProg :=
  matP 5 (shiftP (Tp.call 2 5 [.var 1, .var 2]) 5 1)
    (.bind .div (.var 5) (.lit 3) (Tl.call 5 9 [.var 0, .var 3, .var 4, .var 7, .var 8]))

theorem rem_pt (Tp Tl : LProg) (Cp Cl base d m a : ℕ) (r : List ℕ) (gs : List Gt)
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)]) (fun _ _ => encGtL gs)
      (fun _ => Cp * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + Cp))
    (hl : ∀ aG : ℕ, IsTwin Tl 5 (fun xs mm => xs = [(base : ℤ), (a : ℤ), (r.length : ℤ), (aG : ℤ),
          (gs.length : ℤ)] ∧ HeapAt mm a (encL r) ∧ HeapAt mm aG (encGtL gs))
      (fun _ _ => encGtL (WiredProduct.link base r gs))
      (fun _ => Cl * (r.length + gs.length + 1))
      (fun _ => (base + (11 * d + 1 + gs.length)).size + Cl))
    (lp : 3 * gs.length ≤ Cp * (d + 1) ^ 2) :
    PT (remP Tp Tl) [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (r.length : ℤ)]
      (fun mm => HeapAt mm a (encL r))
      (encGtL (WiredProduct.link base r gs))
      ((8 * Cp + 20 * Cl + Cl * Cp + 100) * (r.length + (d + 1) ^ 2))
      ((base + 4 * m + r.length + (8 * Cp + 20 * Cl + Cl * Cp + 100) * (d + 1) ^ 2).size +
        (8 * Cp + 20 * Cl + Cl * Cp + 100)) := by
  generalize hCdef : 8 * Cp + 20 * Cl + Cl * Cp + 100 = C
  generalize hBq : (base + 4 * m + r.length + C * (d + 1) ^ 2).size + C = Bq
  set g := gs.length with hg
  have d1 : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + 4 * m + r.length + C * (d + 1) ^ 2 → x < 2 ^ Z := fun Z x hZ hx =>
    lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) (hBq ▸ hZ))
  have Cbig : 100 ≤ C := by omega
  have hP : 100 * (d + 1) ^ 2 ≤ C * (d + 1) ^ 2 := Nat.mul_le_mul_right _ Cbig
  have hBC : ∀ x c, x ≤ base + 4 * m + r.length + C * (d + 1) ^ 2 → c ≤ C → x.size + c ≤ Bq :=
    fun x c hx hc => hBq ▸ Nat.add_le_add (size_mono hx) hc
  have gC : g ≤ Cp * (d + 1) ^ 2 := by omega
  have lvp : (encGtL gs).length = 3 * g := encGtL_len gs
  have hCp : Cp * (d + 1) ^ 2 ≤ C * (d + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  unfold remP
  have c1 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (r.length : ℤ)])
    (Q := fun mm => HeapAt mm a (encL r)) hp [.var 1, .var 2] rfl (by simp [Atom.WS])
    (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
  refine pt_mono (pt_mat_w5u (WB := 1 + Cl * (r.length + g + 1)) (BB := Bq) (hmono_heapAt _ _) c1
    (fun ag => ?_)) ?_ ?_
  · refine pt_bind .div (.var 5) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (g : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lvp]; push_cast; omega) ?_
      (fun Z mm hZ _ _ _ _ => by have := hsz Z g hZ (by clear hl hp c1; linarith); simp; omega)
    have c3 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (r.length : ℤ)] ++
        [((encGtL gs).length : ℤ), ((ag + (encGtL gs).length : ℕ) : ℤ), (ag : ℤ)] ++ [(g : ℤ)])
      (Q := fun mm => HeapAt mm a (encL r) ∧ HeapAt mm ag (encGtL gs))
      (hl ag) [.var 0, .var 3, .var 4, .var 7, .var 8] rfl (by simp [Atom.WS])
      (fun mm hq => ⟨by simp [argVals, Atom.ev], hq.1, hq.2⟩) (fun _ _ => rfl)
    refine pt_mono c3 (le_of_eq rfl) ?_
    simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    have h1 : base + (11 * d + 1 + g) ≤ base + 4 * m + r.length + C * (d + 1) ^ 2 := by
      clear hl hp c1 c3; linarith [hP, d1, gC, hCp]
    exact max_le (hBC _ _ h1 (by omega)) (Nat.zero_le _)
  · have h1 : Cl * g ≤ Cl * (Cp * (d + 1) ^ 2) := Nat.mul_le_mul_left _ gC
    have h2 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h3 : Cl ≤ Cl * (d + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h4 : 100 ≤ 100 * (d + 1) ^ 2 := by omega
    rw [lvp, ← hCdef]
    clear hl hp c1
    linarith [h1, h3, h4, lp, Nat.zero_le (Cl * r.length), Nat.zero_le (Cp * r.length),
      Nat.zero_le (Cl * Cp * r.length), Nat.zero_le r.length, Nat.zero_le (Cl * Cp * (d + 1) ^ 2),
      Nat.zero_le (Cp * (d + 1) ^ 2), Nat.zero_le (Cl * (d + 1) ^ 2)]
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    have h1 : 4 * m + d + 2 ≤ base + 4 * m + r.length + C * (d + 1) ^ 2 := by
      clear hl hp c1; linarith [hP, d1]
    exact max_le (max_le (hBC _ _ h1 (by omega)) (Nat.zero_le _)) le_rfl

theorem rem_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (base d m : ℕ) (r : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (r.length : ℤ)] ∧
        HeapAt mm a (encL r))
      (fun _ _ => encGtL (remG base d m r))
      (fun _ => C * (r.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + r.length + C * (d + 1) ^ 2).size + C) := by
  obtain ⟨Tp, Cp, hp⟩ := DivZ.check_remBody_twin
  obtain ⟨Tl, Cl, hl⟩ := GateTwin.link_twin
  refine ⟨remP Tp Tl, 8 * Cp + 20 * Cl + Cl * Cp + 100, fun base d m r a => ?_⟩
  have lp := twin_out_len (hp d m) (xs := [(d : ℤ), (m : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  rw [encGtL_len] at lp
  have hw : SignedDivision.width d = 11 * d + 1 := rfl
  exact rem_pt Tp Tl Cp Cl base d m a r (remBody d m) (hp d m)
    (fun aG => hl base (11 * d + 1 + (remBody d m).length) r _ a aG
      (fun g hg => by have := remBody_reads d m g hg; rwa [hw] at this)) lp

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

