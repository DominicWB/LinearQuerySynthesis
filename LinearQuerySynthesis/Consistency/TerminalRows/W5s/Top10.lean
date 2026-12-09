import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top9
set_option autoImplicit false

/-! Supporting definitions and lemmas (`cT`, `cCs`, `wTail`, `yTail`, `rep_enc`, `affine_v`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

/-- The first wire of the first selection tree. -/
def cT (d a Q B base : ℕ) : ℕ := nPre d a Q base + 1 + (d + 1) * RecordTerminalBatch.cost a Q B

/-- The two candidates of the selection. -/
def cCs (d a Q B K₁ K₂ base z o q₂ : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : List SelectArray.Candidate :=
  [⟨cn d a Q base Ts Ns F, (cl d a Q B K₁ K₂ base z o Ts Ns F A).out⟩,
    ⟨q₂, (cr d a Q B K₁ K₂ base z o Ts Ns F A).out⟩]

/-- The work of the tail. -/
def wTail (d a K₁ K₂ : ℕ) : ℕ := 2 ^ hI d a * (hI d a + wq a K₁ K₂ + 1)

/-- The largest number the tail computes. -/
def yTail (d a Q B K₁ K₂ base : ℕ) : ℕ :=
  cT d a Q B base + 9 * wq a K₁ K₂ * 2 ^ hI d a + 2 * 2 ^ hI d a + 2

theorem rep_enc (z : ℕ) : ∀ n : ℕ, (List.range n).flatMap (fun _ => [(z : ℤ)]) = encL (List.replicate n z)
  | 0 => rfl
  | n + 1 => by simp [List.range_succ, List.flatMap_append, rep_enc z n, encL, List.replicate_succ']

theorem affine_v : ∃ (T : LProg) (C : ℕ), ∀ (a s m : ℕ) (out : List ℤ),
    out = encL ((List.range m).map fun i => a + s * i) →
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)]) (fun _ _ => out) (fun _ => C * (m + 1))
      (fun _ => (a + s * m).size + C) := by
  obtain ⟨T, C, hT⟩ := GateTwin.affine_twin
  refine ⟨T, C, fun a s m out h => ?_⟩
  subst h
  exact hT a s m

theorem select_v : ∃ (T : LProg) (C : ℕ), ∀ (base base' w nC : ℕ) (fb : List ℕ) (cs : List SelectArray.Candidate)
    (aF aC : ℕ), fb.length = w → (∀ c ∈ cs, c.bits.length = w) → base' = base → nC = cs.length →
    IsTwin T 5 (fun xs m => xs = [(base' : ℤ), (w : ℤ), (aF : ℤ), (aC : ℤ), (nC : ℤ)] ∧
        HeapAt m aF (encL fb) ∧ HeapAt m aC (cs.flatMap GateTwin.encCand))
      (fun _ _ => encGtL (SelectArray.gates (SelectArray.select base fb cs)))
      (fun _ => C * (cs.length * (w + 1) + w + 1)) (fun _ => (base + 3 * w * cs.length).size + C) := by
  obtain ⟨T, C, hT⟩ := GateTwin.select_twin
  refine ⟨T, C, fun base base' w nC fb cs aF aC hfb hc hb hn => ?_⟩
  subst hb hn
  exact hT base' w fb cs aF aC hfb hc

section Facts

variable (d a Q B K₁ K₂ base z o q₂ : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ)

theorem wq_le : wq a K₁ K₂ ≤ K₁ + K₂ := by
  have := Nat.min_le_left K₂ (RecordTerminalPayload.width a); unfold wq; omega

theorem cCs_bits : ∀ c ∈ cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A, c.bits.length = wq a K₁ K₂ := by
  intro c hc
  simp only [cCs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (cl_len d a Q B K₁ K₂ base z o Ts Ns F A).2
  · exact (cr_len d a Q B K₁ K₂ base z o Ts Ns F A).2

theorem cp_eq : cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A =
    SelectArray.select (cm d a Q B K₁ K₂ base z o Ts Ns F A) (List.replicate (wq a K₁ K₂) z)
      (cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A) := by
  unfold cp
  exact select_trunc _ _ _ z (wq_le a K₁ K₂) (cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A) (by simp [cCs])
    (cCs_bits d a Q B K₁ K₂ base z o q₂ Ts Ns F A)

theorem cs_enc : (cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A).flatMap GateTwin.encCand =
    [((nPre d a Q base : ℕ) : ℤ)] ++ (encL (cl d a Q B K₁ K₂ base z o Ts Ns F A).out ++
      ([((q₂ : ℕ) : ℤ)] ++ encL (cr d a Q B K₁ K₂ base z o Ts Ns F A).out)) := by
  simp [cCs, GateTwin.encCand, cn_eq]

theorem cs_len : ((cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A).flatMap GateTwin.encCand).length =
    2 * wq a K₁ K₂ + 2 := by
  rw [cs_enc]
  simp [encL, (cl_len d a Q B K₁ K₂ base z o Ts Ns F A).2, (cr_len d a Q B K₁ K₂ base z o Ts Ns F A).2]
  omega

theorem cl_out (h0 : hI d a ≠ 0) : (cl d a Q B K₁ K₂ base z o Ts Ns F A).out =
    (List.range (wq a K₁ K₂)).map fun i => cT d a Q B base + (3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2) + 3 * i := by
  have hne : cI d a Q base ≠ [] := fun h => h0 (by rw [← cI_length d a Q base, h]; rfl)
  rw [cl, GateTwin.table_out (ctop d a Q B base z Ts Ns F A) (wq a K₁ K₂)
    (RecordTerminalWriter.row true a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o) (cI d a Q base)
    (fun i _ => row_length' _ _ _ _ _ _ _ _ _ _ _)]
  simp only [hne, ↓reduceIte, cI_length, ctop_eq]
  congr 1

theorem cr_out (h0 : hI d a ≠ 0) : (cr d a Q B K₁ K₂ base z o Ts Ns F A).out =
    (List.range (wq a K₁ K₂)).map fun i => cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) +
      (3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2) + 3 * i := by
  have hne : cJ d a Q base ≠ [] := fun h => h0 (by rw [← cJ_length d a Q base, h]; rfl)
  rw [cr, GateTwin.table_out (cn2 d a Q B K₁ K₂ base z o Ts Ns F A) (wq a K₁ K₂)
    (RecordTerminalWriter.row false a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o) (cJ d a Q base)
    (fun i _ => row_length' _ _ _ _ _ _ _ _ _ _ _)]
  simp only [hne, ↓reduceIte, cJ_length, cn2_eq]
  congr 1

theorem cl_out0 (h0 : hI d a = 0) :
    encL (cl d a Q B K₁ K₂ base z o Ts Ns F A).out = rowsL true d a Q B K₁ K₂ base z o := by
  have he : cI d a Q base = [] := List.eq_nil_of_length_eq_zero (by rw [cI_length, h0])
  rw [cl, GateTwin.table_out (ctop d a Q B base z Ts Ns F A) (wq a K₁ K₂)
    (RecordTerminalWriter.row true a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o) (cI d a Q base)
    (fun i _ => row_length' _ _ _ _ _ _ _ _ _ _ _), ← rowsL_eq true d a Q B K₁ K₂ base z o Ts Ns F 0 h0.symm]
  simp [he, GateTwin.encRows]

theorem cr_out0 (h0 : hI d a = 0) :
    encL (cr d a Q B K₁ K₂ base z o Ts Ns F A).out = rowsL false d a Q B K₁ K₂ base z o := by
  have he : cJ d a Q base = [] := List.eq_nil_of_length_eq_zero (by rw [cJ_length, h0])
  rw [cr, GateTwin.table_out (cn2 d a Q B K₁ K₂ base z o Ts Ns F A) (wq a K₁ K₂)
    (RecordTerminalWriter.row false a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o) (cJ d a Q base)
    (fun i _ => row_length' _ _ _ _ _ _ _ _ _ _ _), ← rowsL_eq false d a Q B K₁ K₂ base z o Ts Ns F 0 h0.symm]
  simp [he, GateTwin.encRows]

theorem cp_out : (cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A).out = (List.range (wq a K₁ K₂)).map fun i =>
    cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) +
      3 * wq a K₁ K₂ + 2 + 3 * i := by
  have hne : cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A ≠ [] := by simp [cCs]
  rw [cp_eq, (GateTwin.select_next_out _ _ _ _ (by simp) (cCs_bits d a Q B K₁ K₂ base z o q₂ Ts Ns F A)).2]
  simp only [hne, ↓reduceIte, cm_eq]
  have hl : (cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A).length = 2 := rfl
  rw [hl, show (2 : ℕ) - 1 = 1 from rfl, Nat.mul_one]
  congr 1

end Facts

def csP (TAf : LProg) : LProg :=
  .seq (outs [av 38]) <|
  .seq (.ite (av 73) (TAf.call 3 108 [av 101, al 3, av 84]) (outHP.call 2 108 [av 89, av 87])) <|
  .seq (outs [av 10]) (.ite (av 76) (TAf.call 3 108 [av 102, al 3, av 84]) (outHP.call 2 108 [av 92, av 90]))

def tail4P (TAf TTb TSl : LProg) : LProg :=
  .bind .mul (al 3) (av 84) <| .bind .monus (av 86) (al 1) <| .bind .mul (av 93) (av 94) <|
  .bind .add (av 62) (av 95) <| .bind .add (av 96) (av 95) <| .bind .monus (av 86) (al 2) <|
  .bind .mul (av 93) (av 98) <| .bind .add (av 99) (al 2) <| .bind .add (av 62) (av 100) <|
  .bind .add (av 96) (av 100) <| .bind .add (av 97) (av 93) <| .bind .add (av 103) (al 2) <|
  matP 105 (shiftP (.loop (av 84) (outs [av 7])) 105 1) <|
  matP 108 (shiftP (csP TAf) 108 1) <|
  .seq (TTb.call 5 111 [av 62, av 84, av 89, av 75, av 73]) <|
  .seq (TTb.call 5 111 [av 96, av 84, av 92, av 78, av 76]) <|
  .seq (TSl.call 5 111 [av 97, av 84, av 107, av 110, al 2]) (TAf.call 3 111 [av 104, al 3, av 84])

theorem tail_twin : ∃ (TAf TTb TSl : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ)
    (Ts Ns : List ℕ) (F A : ℕ → List ℕ) (Hc : Mem → Prop), HM Hc →
    ∀ aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF : ℕ,
    IsTwin (tail4P TAf TTb TSl) 93
      (Pin (rPre3 d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd
        aR0 aR2 aH aI aJ aRo aRT aRF).reverse
        (hPre3 d a Q B K₁ K₂ base z o Hc aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF))
      (fun _ _ => encGtL (cl d a Q B K₁ K₂ base z o Ts Ns F A).code ++
        (encGtL (cr d a Q B K₁ K₂ base z o Ts Ns F A).code ++
        (encGtL (SelectArray.gates (cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A)) ++
          encL (cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A).out)))
      (fun _ => C * wTail d a K₁ K₂) (fun _ => (yTail d a Q B K₁ K₂ base).size + C) := by
  obtain ⟨TAf, CAf, hAf⟩ := affine_v
  obtain ⟨TTb, CTb, hTb⟩ := table_v
  obtain ⟨TSl, CSl, hSl⟩ := select_v
  refine ⟨TAf, TTb, TSl, 64 * (CAf + CTb + CSl + 16), fun d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA
    Ts Ns F A Hc hH aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF => ?_⟩
  have hH3 : HM (hPre3 d a Q B K₁ K₂ base z o Hc aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF) := hPre3_hm hH
  let R3 := rPre3 d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF
  have hP1 : 1 ≤ 2 ^ hI d a := Nat.one_le_two_pow
  have hhP : hI d a < 2 ^ hI d a := Nat.lt_two_pow_self
  have hX1 : 3 * wq a K₁ K₂ ≤ 3 * wq a K₁ K₂ * 2 ^ hI d a := Nat.le_mul_of_pos_right _ hP1
  have hX2 : 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) ≤ 3 * wq a K₁ K₂ * 2 ^ hI d a :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hX3 : 3 * wq a K₁ K₂ * (2 ^ hI d a - 2) ≤ 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hX4 : 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ = 3 * wq a K₁ K₂ * 2 ^ hI d a := by
    have e : 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ = 3 * wq a K₁ K₂ * (2 ^ hI d a - 1 + 1) := by ring
    rw [e, Nat.sub_add_cancel hP1]
  have hY : yTail d a Q B K₁ K₂ base =
      cT d a Q B base + 3 * (3 * wq a K₁ K₂ * 2 ^ hI d a) + 2 * 2 ^ hI d a + 2 := by
    unfold yTail; ring
  have hf : ∀ x, x ≤ cT d a Q B base + 3 * (3 * wq a K₁ K₂ * 2 ^ hI d a) + 2 * 2 ^ hI d a + 2 →
      x ≤ yTail d a Q B K₁ K₂ base := fun x h => hY ▸ h
  have wsAf : ∀ args : List Atom, args.length = 3 → (∀ a ∈ args, a.WS 108) → (TAf.call 3 108 args).WS 108 :=
    fun args hl ha => by simpa using ws_call hl ha TAf 0 (by simpa using (hAf 0 0 0 _ rfl).ws)
  have wsOH : ∀ args : List Atom, args.length = 2 → (∀ a ∈ args, a.WS 108) → (outHP.call 2 108 args).WS 108 :=
    fun args hl ha => by simpa using ws_call hl ha outHP 0 (by simpa using (outH_twin [] 0).ws)
  refine weakC (rePin (E' := R3.reverse) (k := 93) (by rfl) <|
    bindR .mul (al 3) (av 84) trivial (by simp [Atom.WS]) (by rfl) (s := ((3 * wq a K₁ K₂ : ℕ) : ℤ))
      (by exact op_mul 3 _) (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .monus (av 86) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((2 ^ hI d a - 1 : ℕ) : ℤ))
      (by exact op_monus _ 1) (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .mul (av 93) (av 94) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((3 * wq a K₁ K₂ * (2 ^ hI d a - 1) : ℕ) : ℤ)) (by exact op_mul _ _)
      (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .add (av 62) (av 95) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) : ℕ) : ℤ)) (by exact op_add (cT d a Q B base) _)
      (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .add (av 96) (av 95) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) : ℕ) : ℤ))
      (by exact op_add _ _) (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .monus (av 86) (al 2) (by simp [Atom.WS]) trivial (by rfl) (s := ((2 ^ hI d a - 2 : ℕ) : ℤ))
      (by exact op_monus _ 2) (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .mul (av 93) (av 98) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((3 * wq a K₁ K₂ * (2 ^ hI d a - 2) : ℕ) : ℤ)) (by exact op_mul _ _)
      (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .add (av 99) (al 2) (by simp [Atom.WS]) trivial (by rfl)
      (s := ((3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2 : ℕ) : ℤ)) (by exact op_add _ 2)
      (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .add (av 62) (av 100) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((cT d a Q B base + (3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2) : ℕ) : ℤ))
      (by exact op_add (cT d a Q B base) _) (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .add (av 96) (av 100) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + (3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2) : ℕ) : ℤ))
      (by exact op_add _ _) (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .add (av 97) (av 93) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) +
        3 * wq a K₁ K₂ : ℕ) : ℤ))
      (by exact op_add _ _) (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    bindR .add (av 103) (al 2) (by simp [Atom.WS]) trivial (by rfl)
      (s := ((cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) +
        3 * wq a K₁ K₂ + 2 : ℕ) : ℤ))
      (by exact op_add _ 2) (fit_sz (y := yTail d a Q B K₁ K₂ base) (c := 0) (hf _ (by omega))) <|
    letR (hH := hH3)
      (weakC (loopR (hH := hH3) (wq a K₁ K₂) (av 84) (by simp [Atom.WS]) rfl (by rfl)
        (by exact Int.toNat_natCast _) (fun _ => [(z : ℤ)]) 2 0 (by simp [outs, LProg.WS, Atom.WS])
        (fun i _ => weakC (outsP [av 7] (by simp [Atom.WS])) (fun _ _ _ hp => hp) (by rfl) (by simp)
          (by simp [TW5.argsLmax, Atom.lmax])))
        (fun _ _ _ hp => hp) (rep_enc z (wq a K₁ K₂)) le_rfl le_rfl)
    (fun aFb =>
    letR (hH := hH3.and aFb _)
      (v := (cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A).flatMap GateTwin.encCand)
      (wT := 2 * (CAf + 7) * (wq a K₁ K₂ + 1) + 10)
      (bT := (yTail d a Q B K₁ K₂ base).size + CAf + 4)
      (by
        by_cases h0 : hI d a = 0
        · have hz1 : (((IL d a Q base).length : ℕ) : ℤ) = 0 := by rw [IL_length, h0]; rfl
          have hz2 : (((JL d a Q base).length : ℕ) : ℤ) = 0 := by rw [JL_length, h0]; rfl
          refine weakC (seqC ((hH3.and aFb _).pin _) (outsP [av 38] (by simp [Atom.WS])) <|
            seqC ((hH3.and aFb _).pin _) (iteF (by simp [Atom.WS]) (by exact hz1)
              (callP (pin_of (outH_twin (rowsL true d a Q B K₁ K₂ base z o) aRT)) [av 89, av 87] rfl
                (by simp [Atom.WS]) (fun m hm => ⟨rfl, hPre3_RT hm.1⟩)) (wsAf _ rfl (by simp [Atom.WS]))) <|
            seqC ((hH3.and aFb _).pin _) (outsP [av 10] (by simp [Atom.WS]))
              (iteF (by simp [Atom.WS]) (by exact hz2)
              (callP (pin_of (outH_twin (rowsL false d a Q B K₁ K₂ base z o) aRF)) [av 92, av 90] rfl
                (by simp [Atom.WS]) (fun m hm => ⟨rfl, hPre3_RF hm.1⟩)) (wsAf _ rfl (by simp [Atom.WS]))))
            (fun _ _ _ hp => hp)
            (by rw [cs_enc, cl_out0 d a Q B K₁ K₂ base z o Ts Ns F A h0, cr_out0 d a Q B K₁ K₂ base z o Ts Ns F A h0]; rfl)
            ?_ ?_
          · rw [rowsL_length, rowsL_length, h0]
            simp only [List.length_cons, List.length_nil, pow_zero, one_mul]
            have : 14 * (wq a K₁ K₂ + 1) ≤ 2 * (CAf + 7) * (wq a K₁ K₂ + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · simp [TW5.argsLmax, Atom.lmax]
        · have hn1 : (((IL d a Q base).length : ℕ) : ℤ) ≠ 0 := by rw [IL_length]; exact_mod_cast h0
          have hn2 : (((JL d a Q base).length : ℕ) : ℤ) ≠ 0 := by rw [JL_length]; exact_mod_cast h0
          refine weakC (seqC ((hH3.and aFb _).pin _) (outsP [av 38] (by simp [Atom.WS])) <|
            seqC ((hH3.and aFb _).pin _) (iteT (by simp [Atom.WS]) (by exact hn1)
              (callP (pinEq (H := fun _ => True) (hAf (cT d a Q B base + (3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2)) 3
                (wq a K₁ K₂) (encL (cl d a Q B K₁ K₂ base z o Ts Ns F A).out)
                (by rw [cl_out d a Q B K₁ K₂ base z o Ts Ns F A h0])))
                [av 101, al 3, av 84] rfl (by simp [Atom.WS]) (fun _ _ => ⟨rfl, trivial⟩))
              (wsOH _ rfl (by simp [Atom.WS]))) <|
            seqC ((hH3.and aFb _).pin _) (outsP [av 10] (by simp [Atom.WS]))
              (iteT (by simp [Atom.WS]) (by exact hn2)
              (callP (pinEq (H := fun _ => True) (hAf (cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) +
                (3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2)) 3
                (wq a K₁ K₂) (encL (cr d a Q B K₁ K₂ base z o Ts Ns F A).out)
                (by rw [cr_out d a Q B K₁ K₂ base z o Ts Ns F A h0])))
                [av 102, al 3, av 84] rfl (by simp [Atom.WS]) (fun _ _ => ⟨rfl, trivial⟩))
              (wsOH _ rfl (by simp [Atom.WS]))))
            (fun _ _ _ hp => hp) (by rw [cs_enc]; rfl) ?_ ?_
          · simp only [List.length_cons, List.length_nil]
            nlinarith
          · have s1 := size_mono (hf (cT d a Q B base + (3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2) + 3 * wq a K₁ K₂)
              (by omega))
            have s2 := size_mono (hf (cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) +
              (3 * wq a K₁ K₂ * (2 ^ hI d a - 2) + 2) + 3 * wq a K₁ K₂) (by omega))
            simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
              max_le_iff]
            omega)
    (fun aCs =>
    seqC (((hH3.and aFb _).and aCs _).pin _)
      (weakC (callP (pin_of (hTb (ctop d a Q B base z Ts Ns F A) (cT d a Q B base) (wq a K₁ K₂)
          ((IL d a Q base).length) (RecordTerminalWriter.row true a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o)
          (cI d a Q base) aRT aI (rowsL true d a Q B K₁ K₂ base z o) (fun i _ => row_length' _ _ _ _ _ _ _ _ _ _ _)
          (ctop_eq d a Q B base z Ts Ns F A).symm (by rw [IL_length, cI_length])
          (rowsL_eq true d a Q B K₁ K₂ base z o Ts Ns F _ (cI_length d a Q base)).symm))
        [av 62, av 84, av 89, av 75, av 73] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hPre3_RT hm.1.1, hPre3_I hm.1.1⟩))
        (fun _ _ _ hp => hp) (rfl : _ = encGtL (cl d a Q B K₁ K₂ base z o Ts Ns F A).code) le_rfl le_rfl) <|
    seqC (((hH3.and aFb _).and aCs _).pin _)
      (weakC (callP (pin_of (hTb (cn2 d a Q B K₁ K₂ base z o Ts Ns F A)
          (cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1)) (wq a K₁ K₂)
          ((JL d a Q base).length) (RecordTerminalWriter.row false a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o)
          (cJ d a Q base) aRF aJ (rowsL false d a Q B K₁ K₂ base z o) (fun i _ => row_length' _ _ _ _ _ _ _ _ _ _ _)
          (by rw [cn2_eq]; rfl) (by rw [JL_length, cJ_length])
          (rowsL_eq false d a Q B K₁ K₂ base z o Ts Ns F _ (cJ_length d a Q base)).symm))
        [av 96, av 84, av 92, av 78, av 76] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hPre3_RF hm.1.1, hPre3_J hm.1.1⟩))
        (fun _ _ _ hp => hp) (rfl : _ = encGtL (cr d a Q B K₁ K₂ base z o Ts Ns F A).code) le_rfl le_rfl) <|
    seqC (((hH3.and aFb _).and aCs _).pin _)
      (weakC (callP (pin_of (hSl (cm d a Q B K₁ K₂ base z o Ts Ns F A)
          (cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1)) (wq a K₁ K₂) 2
          (List.replicate (wq a K₁ K₂) z) (cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A) aFb aCs (by simp)
          (cCs_bits d a Q B K₁ K₂ base z o q₂ Ts Ns F A) (by rw [cm_eq]; rfl) rfl))
        [av 97, av 84, av 107, av 110, al 2] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hm.1.2, hm.2⟩))
        (fun _ _ _ hp => hp) (by rw [cp_eq d a Q B K₁ K₂ base z o q₂ Ts Ns F A]) le_rfl le_rfl)
      (callP (pinEq (H := fun _ => True) (hAf (cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) +
          3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ + 2) 3 (wq a K₁ K₂)
          (encL (cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A).out) (by rw [cp_out])))
        [av 104, al 3, av 84] rfl (by simp [Atom.WS]) (fun _ _ => ⟨rfl, trivial⟩)))))
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · have hl2 : (cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A).length = 2 := rfl
    have hle : (encL (List.replicate (wq a K₁ K₂) z)).length = wq a K₁ K₂ := by simp [encL]
    rw [cs_len, cI_length, cJ_length, hl2, hle]
    unfold wTail
    have hT1 : wq a K₁ K₂ + 1 ≤ 2 ^ hI d a * (hI d a + wq a K₁ K₂ + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ hP1)
    have h1 := Nat.mul_le_mul_left CAf hT1
    have h2 := Nat.mul_le_mul_left CSl hT1
    nlinarith
  · have hl2 : (cCs d a Q B K₁ K₂ base z o q₂ Ts Ns F A).length = 2 := rfl
    rw [hl2, cI_length, cJ_length, ctop_eq, cn2_eq, cm_eq]
    have s1 := size_mono (hf (nPre d a Q base + 1 + (d + 1) * RecordTerminalBatch.cost a Q B +
      3 * wq a K₁ K₂ * 2 ^ hI d a + 2 ^ hI d a + hI d a) (by unfold cT; omega))
    have s2 := size_mono (hf (nPre d a Q base + 1 + (d + 1) * RecordTerminalBatch.cost a Q B +
      3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * 2 ^ hI d a + 2 ^ hI d a + hI d a) (by unfold cT; omega))
    have s3 := size_mono (hf (nPre d a Q base + 1 + (d + 1) * RecordTerminalBatch.cost a Q B +
      3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * 2)
      (by unfold cT; omega))
    have s4 := size_mono (hf (cT d a Q B base + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) +
      3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ + 2 + 3 * wq a K₁ K₂) (by omega))
    simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
      max_le_iff]
    omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
