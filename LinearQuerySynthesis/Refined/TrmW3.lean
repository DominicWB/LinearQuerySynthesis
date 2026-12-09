/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.TrmW2

/-!
# The attenuation rotation of the terminal by a coefficient gadget

The attenuation `R_y(2 arccos a)` acts on the attenuation flag of the terminal. The flag is
exchanged with a clean target qubit, a round of the coefficient gadget with the constant
coefficients `(round (2^r cos), round (2^r sin))` (written by a constant let-program) rotates the
target, and the exchange is undone. On the clean workspace this is within `8·2^{-r}` of the
attenuation.

* `lcstProg`, `cstO`, **`lcstProg_bits`**: the canonical bits of two constant coefficients, by a
  let-program of `4 (r + 4)` gates.
* `AtA`, `AtW`, `atXE`, `atE`: the attenuation flag with the gadget's space, in binary.
* `atSw`, `atSwC`, `atGC`, `atC`; **`xatt_small_impl`**: the circuit on the small register is within
  `8·2^{-r}` of the attenuation.
* `kron_submatrix_comm`; **`xtrm_att_impl`**: the attenuation of the terminal on the terminal wires.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin

/-! ### Constant coefficients -/

section Cst

variable (r : ℕ)

/-- **The constant program**: the magnitudes and the signs of two constants, as a let-program
with selections without inputs (`4 W` gates on `W`-bit words). -/
def lcstProg (A B : ℤ) : List LX.LE :=
  [.e (.cst A.natAbs), .e (.cst B.natAbs), .e (.cst (if A < 0 then 1 else 0)),
    .e (.cst (if B < 0 then 1 else 0))]

/-- The outputs: the bits of the two magnitudes, then the two signs. -/
def cstO (j : Fin (2 * r + 4)) : ℕ × ℕ :=
  if (j : ℕ) < r + 1 then (0, (j : ℕ))
  else if (j : ℕ) < 2 * r + 2 then (1, (j : ℕ) - (r + 1))
  else if (j : ℕ) = 2 * r + 2 then (2, 0) else (3, 0)

theorem lcstProg_ok (A B : ℤ) : LX.LLetsOK (lcstProg A B) 0 :=
  LX.lletsOK_cons trivial (LX.lletsOK_cons trivial (LX.lletsOK_cons trivial
    (LX.lletsOK_cons trivial (LX.lletsOK_nil _))))

theorem lletsCost_lcstProg (A B : ℤ) (W : ℕ) : LX.lletsCost W (lcstProg A B) = 4 * W := by
  simp only [LX.lletsCost, lcstProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LX.LE.cost, LX.wcostE]
  ring

variable {r}

/-- **The constant program writes the canonical bits** of the two constants. -/
theorem lcstProg_bits {A B : ℤ} (hA : A.natAbs ≤ 2 ^ r) (hB : B.natAbs ≤ 2 ^ r)
    (b : Fin (0 * 0) → ZMod 2) :
    LX.LProgBits (r + 4) (lcstProg A B) (cstO r) b (PrepG.coefBits r A B) := by
  unfold LX.LProgBits
  obtain ⟨F, hF⟩ : ∃ F, LX.lletsEval (lcstProg A B) (LX.wordsZ b) 0 = F := ⟨_, rfl⟩
  have hok := lcstProg_ok A B
  have hlen : (lcstProg A B).length = 4 := rfl
  have hfix : ∀ j (hj : j < 4), F (0 + j) = ((lcstProg A B)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => by rw [← hF]; exact LX.lletsEval_fix _ _ _ hok j _
  have e0 : F 0 = (A.natAbs : ℤ) := hfix 0 (by omega)
  have e1 : F 1 = (B.natAbs : ℤ) := hfix 1 (by omega)
  have e2 : F 2 = if A < 0 then 1 else 0 := hfix 2 (by omega)
  have e3 : F 3 = if B < 0 then 1 else 0 := hfix 3 (by omega)
  have hp : (0 : ℤ) < 2 ^ r := by positivity
  have hAz : (A.natAbs : ℤ) ≤ 2 ^ r := by exact_mod_cast hA
  have hBz : (B.natAbs : ℤ) ≤ 2 ^ r := by exact_mod_cast hB
  rw [hF]
  refine ⟨?_, fun j => ?_⟩
  · refine LX.LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
    rw [hF]
    have hj4 : j < 4 := by simpa [lcstProg] using hj
    interval_cases j
    · show InRange (r + 4) (A.natAbs : ℤ)
      rw [inRange_coef]; constructor <;> omega
    · show InRange (r + 4) (B.natAbs : ℤ)
      rw [inRange_coef]; constructor <;> omega
    · show InRange (r + 4) (if A < 0 then 1 else 0)
      rw [inRange_coef]; split_ifs <;> constructor <;> omega
    · show InRange (r + 4) (if B < 0 then 1 else 0)
      rw [inRange_coef]; split_ifs <;> constructor <;> omega
  · have hj := j.2
    simp only [cstO]
    by_cases h1 : (j : ℕ) < r + 1
    · rw [ite_eq_left h1]
      dsimp only
      refine ⟨by omega, by omega, by rw [e0]; positivity, ?_⟩
      rw [e0, Int.toNat_natCast]
      simp only [PrepG.coefBits, ite_eq_left h1]
      rw [zbit_val]
    · rw [ite_eq_right h1]
      by_cases h2 : (j : ℕ) < 2 * r + 2
      · rw [ite_eq_left h2]
        dsimp only
        refine ⟨by omega, by omega, by rw [e1]; positivity, ?_⟩
        rw [e1, Int.toNat_natCast]
        simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_left h2]
        rw [zbit_val]
      · rw [ite_eq_right h2]
        by_cases h3 : (j : ℕ) = 2 * r + 2
        · rw [ite_eq_left h3]
          dsimp only
          refine ⟨by omega, by omega, by rw [e2]; split_ifs <;> norm_num, ?_⟩
          rw [e2]
          simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          split_ifs <;> rfl
        · rw [ite_eq_right h3]
          dsimp only
          refine ⟨by omega, by omega, by rw [e3]; split_ifs <;> norm_num, ?_⟩
          rw [e3]
          simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          split_ifs <;> rfl

end Cst

/-! ### The attenuation flag with the gadget's space -/

section AttReg

variable (r : ℕ)

/-- The work wires of the constant program. -/
abbrev gAt : ℕ := 2 + 4 * (r + 4)

/-- The coefficient wires and the work wires of the constant program. -/
abbrev AtA := Fin (2 * r + 4) ⊕ Fin (gAt r)

/-- **The pool of the attenuation**: the gadget's workspace and target, the coefficient wires and
the work wires. -/
abbrev AtP := (Fin (nW r) ⊕ Fin 1) ⊕ AtA r

/-- The wires of the attenuation register: the flag, the gadget's workspace and target, the
coefficient and work wires. -/
abbrev AtW := (Fin 1 ⊕ (Fin (nW r) ⊕ Fin 1)) ⊕ AtA r

/-- **The flag with the gadget's space, in binary.** -/
def atXE : Enc (Bool × Gadget.Sp r (ZMod 2)) (AtW r) :=
  encPool (encPr boolLeaf.E (spE r)) (AtA r)

/-- **The flag alone**, the gadget's space clean. -/
def atE : Enc Bool (AtW r) where
  enc z := (atXE r).enc (z, (Gadget.u0 r, 0, 0))
  dec x := ((atXE r).dec x).1
  dec_enc z := by simp only [Enc.dec_enc]

/-- The flag wire. -/
def atFlag : AtW r := .inl (.inl 0)

/-- The target wire. -/
def atTgt : AtW r := .inl (.inr (.inr 0))

/-- The gadget's workspace wires. -/
def atGw : Fin (nW r) ↪ AtW r := ⟨fun j => .inl (.inr (.inl j)), fun a b h => by simpa using h⟩

/-- The coefficient wires. -/
def atOut : Fin (2 * r + 4) ↪ AtW r := ⟨fun j => .inr (.inl j), fun a b h => by simpa using h⟩

/-- The work wires of the constant program. -/
def atWork (g : Fin (gAt r)) : AtW r := .inr (.inr g)

/-- No input wires. -/
def atIn : Fin (0 * 0) ↪ AtW r := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- No padding wires. -/
def atPad (p : Fin 0 × Fin (r + 4 - 0)) : AtW r := Fin.elim0 p.1

variable {r}

theorem at_flag (y : Bool × Gadget.Sp r (ZMod 2)) : (atXE r).enc y (atFlag r) = bz y.1 :=
  boolLeaf_enc_bz y.1 0

theorem at_tgt (y : Bool × Gadget.Sp r (ZMod 2)) : (atXE r).enc y (atTgt r) = y.2.2.2 := rfl

variable (r)

theorem at_hout (j : Fin (2 * r + 4)) (k : Fin (nW r)) : atOut r j ≠ atGw r k := by
  show (.inr (.inl j) : AtW r) ≠ .inl (.inr (.inl k))
  simp

theorem at_ht (k : Fin (nW r)) : atTgt r ≠ atGw r k := by
  show (.inl (.inr (.inr 0)) : AtW r) ≠ .inl (.inr (.inl k))
  simp

theorem at_hot (j : Fin (2 * r + 4)) : atOut r j ≠ atTgt r := by
  show (.inr (.inl j) : AtW r) ≠ .inl (.inr (.inr 0))
  simp

/-- **The exchange of the flag and the target.** -/
def atSw : Equiv.Perm (Bool × Gadget.Sp r (ZMod 2)) where
  toFun y := (bz.symm y.2.2.2, (y.2.1, y.2.2.1, bz y.1))
  invFun y := (bz.symm y.2.2.2, (y.2.1, y.2.2.1, bz y.1))
  left_inv y := by obtain ⟨z, u, f, t⟩ := y; simp
  right_inv y := by obtain ⟨z, u, f, t⟩ := y; simp

theorem atSw_invol (y : Bool × Gadget.Sp r (ZMod 2)) : atSw r (atSw r y) = y :=
  (atSw r).left_inv y

/-- The exchange by three CNOTs. -/
def atSwC : ECirc (AtW r) := RCirc.lower (swapRC (atFlag r) (atTgt r))

/-- **The exchange, exactly.** -/
theorem atSw_impl : Impl (atXE r) (atSwC r).eval (permMat (atSw r)) 0 := by
  rw [atSwC, RCirc.eval_lower]
  refine Impl.of_perm fun y => ?_
  have hne : atFlag r ≠ atTgt r := by simp [atFlag, atTgt]
  obtain ⟨h1, h2, h3⟩ := perm_swapRC hne ((atXE r).enc y)
  funext w
  by_cases hw1 : w = atFlag r
  · subst hw1
    rw [h1, at_flag, at_tgt]
    show y.2.2.2 = bz (bz.symm y.2.2.2)
    rw [Equiv.apply_symm_apply]
  · by_cases hw2 : w = atTgt r
    · subst hw2
      rw [h2, at_flag, at_tgt]
      rfl
    · rw [h3 w hw1 hw2]
      rcases w with ((j | (j | j)) | p)
      · exact absurd (by rw [Fin.fin_one_eq_zero j]; rfl) hw1
      · rfl
      · exact absurd (by rw [Fin.fin_one_eq_zero j]; rfl) hw2
      · rfl

/-- **The gadget round with constant coefficients**: write the coefficients, run the round,
unwrite. -/
noncomputable def atGC (A B : ℤ) : ECirc (AtW r) :=
  LX.lwordActC (r + 4) 0 (atIn r) (atOut r) (atPad r) (atWork r) (atTgt r) (lcstProg A B) (cstO r)
    ((roundW (gcw (atGw r) (atOut r) (atTgt r) (at_hout r) (at_ht r) (at_hot r)) .y).map
      (gψ (atGw r)))

/-- **The gadget round with constant coefficients, exactly.** -/
theorem atG_impl {A B : ℤ} (hA : A.natAbs ≤ 2 ^ r) (hB : B.natAbs ≤ 2 ^ r) :
    Impl (atXE r) (atGC r A B).eval (ctrl fun _ : Bool => gadW r A B) 0 := by
  have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h := lgadget_wordAct_impl (atXE r) (Equiv.refl _) (atGw r) (atTgt r) (atOut r)
    (at_hout r) (at_ht r) (at_hot r) (fun y j => rfl) (fun y => rfl) ?_
    (fun _ : Bool => A) (fun _ => B) (fun _ => lt_of_le_of_lt hA hlt)
    (fun _ => lt_of_le_of_lt hB hlt) (Wd := r + 4) (K := 0) (n := 0) (by omega) (inW := atIn r)
    (pad := atPad r) (work := atWork r) (dflt := atTgt r) ?_ ?_ (lcstProg_ok A B)
    (by rw [lletsCost_lcstProg])
    (fun y p => Fin.elim0 p.1) (fun y g => rfl) (fun y j => rfl)
    (fun y => lcstProg_bits hA hB _) .y
  · exact h
  · intro y y' h1 w hw hk
    rcases w with ((j | (j | j)) | p)
    · show boolLeaf.E.enc y.1 j = boolLeaf.E.enc y'.1 j
      rw [show y.1 = y'.1 from h1]
    · exact absurd rfl (hk j)
    · exact absurd (by rw [Fin.fin_one_eq_zero j]; rfl) hw
    · rfl
  · rintro (i | p | g) (i' | p' | g') e
    all_goals try first
      | exact Fin.elim0 i | exact Fin.elim0 i' | exact Fin.elim0 p.1 | exact Fin.elim0 p'.1
    simp only [Sum.elim_inr, atWork, Sum.inr.injEq] at e
    rw [e]
  · rintro (i | p | g) j
    · exact Fin.elim0 i
    · exact Fin.elim0 p.1
    · show (Sum.inr (Sum.inr g) : AtW r) ≠ Sum.inr (Sum.inl j)
      simp

/-- **The attenuation circuit on the small register**: exchange, round, exchange. -/
noncomputable def atC (A B : ℤ) : ECirc (AtW r) := atSwC r ++ atGC r A B ++ atSwC r

theorem atM_impl {A B : ℤ} (hA : A.natAbs ≤ 2 ^ r) (hB : B.natAbs ≤ 2 ^ r) :
    Impl (atXE r) (atC r A B).eval
      (permMat (atSw r) * ctrl (fun _ : Bool => gadW r A B) * permMat (atSw r)) 0 := by
  have h := implAppend0 (implAppend0 (atSw_impl r) (atG_impl r hA hB)) (atSw_impl r)
  rw [Matrix.mul_assoc]
  exact h

/-- The attenuation as the `y`-rotation of the gadget, in the target's coordinates. -/
theorem attGateE_eq_rotD (a : ℝ) : attGateE a =
    (Gadget.rotD (Real.cos (Real.arccos a)) (Real.sin (Real.arccos a)) (PK.mat .y)).submatrix
      bz bz := by
  have h2 : 2 * Real.arccos a / 2 = Real.arccos a := by ring
  rw [attGateE, ← IvC.rotD_pyB, h2, pyB_eq, rotD_submatrix]

/-- The rounded constant coefficients of the attenuation. -/
noncomputable def attA (r : ℕ) (a : ℝ) : ℤ := round ((2 : ℝ) ^ r * Real.cos (Real.arccos a))
noncomputable def attB (r : ℕ) (a : ℝ) : ℤ := round ((2 : ℝ) ^ r * Real.sin (Real.arccos a))

/-- **The attenuation on the small register, within `8·2^{-r}`.** -/
theorem xatt_small_impl (a : ℝ) :
    Impl (atE r) (atC r (attA r a) (attB r a)).eval (attGateE a) (8 * (1 / 2 ^ r)) := by
  obtain ⟨hA, hcA⟩ := RefP.round_ok r (Real.abs_cos_le_one (Real.arccos a))
  obtain ⟨hB, hsB⟩ := RefP.round_ok r (Real.abs_sin_le_one (Real.arccos a))
  refine Impl.gad_clean (EZ' := atXE r) (fun z => rfl) (atSw r) (atSw_invol r)
    (fun _ => gadW r (attA r a) (attB r a)) (atM_impl r hA hB) (fun z => (false, bz z))
    (fun z z' e => bz.injective (congrArg Prod.snd e)) (fun z => ?_)
    (fun _ => Gadget.rotD (Real.cos (Real.arccos a)) (Real.sin (Real.arccos a)) (PK.mat .y))
    (attGateE a) (fun z₁ z₂ => ?_) (fun z t h => (h (bz.symm t) (by simp)).elim) (by positivity)
    (fun _ => gadW_clean hA hB (Real.cos_sq_add_sin_sq _) hcA hsB)
  · show (bz.symm 0, (Gadget.u0 r, 0, bz z)) = (false, (Gadget.u0 r, 0, bz z))
    rfl
  · show attGateE a z₁ z₂ = if false = false then _ else 0
    rw [ite_eq_left rfl, attGateE_eq_rotD, submatrix_apply]

end AttReg

/-! ### The attenuation of the terminal -/

section Term

/-- A gate on the second factor as a Kronecker product. -/
theorem kron_submatrix_comm {Y S Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype S]
    [DecidableEq S] [Fintype Z] [DecidableEq Z] (e : Y ≃ S × Z) (G : Matrix Z Z ℂ) :
    (G ⊗ₖ (1 : Matrix S S ℂ)).submatrix (e.trans (Equiv.prodComm S Z))
        (e.trans (Equiv.prodComm S Z)) = (ctrl fun _ : S => G).submatrix e e := by
  ext y y'
  simp only [submatrix_apply, Equiv.trans_apply, Equiv.prodComm_apply, kroneckerMap_apply,
    ctrl_apply, one_apply, Prod.fst_swap, Prod.snd_swap]
  split_ifs <;> simp

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

variable (K₁ q Kh β) in
/-- The attenuation wires in the terminal wires: the flag, the pool. -/
def ιAtF (pt : AtP r ↪ PT) : AtW r → TWrX K₁ q Kh r β ⊕ PT
  | .inl (.inl _) => .inl (.inr (.inl (.inr 0)))
  | .inl (.inr w) => .inr (pt (.inl w))
  | .inr p => .inr (pt (.inr p))

variable (K₁ q Kh β) in
def ιAt (pt : AtP r ↪ PT) : AtW r ↪ TWrX K₁ q Kh r β ⊕ PT :=
  ⟨ιAtF K₁ q Kh β pt, by
    rintro ((j | w) | p) ((j' | w') | p') e <;>
      simp only [ιAtF, Sum.inr.injEq, reduceCtorEq] at e
    · rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero j']
    · have := pt.injective e; simp only [Sum.inl.injEq] at this; rw [this]
    · have := pt.injective e; simp at this
    · have := pt.injective e; simp at this
    · have := pt.injective e; simp only [Sum.inr.injEq] at this; rw [this]⟩

/-- The terminal register as the attenuation flag and the rest. -/
abbrev eAtX : TRX K₁ q Kh r β d L ≃
    Bool × ExtAX d L K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) :=
  eAX.trans (Equiv.prodComm _ _)

theorem xatt_h1 (pt : AtP r ↪ PT) (y : TRX K₁ q Kh r β d L) (w : AtW r) :
    (encPool (tXE h) PT).enc y (ιAt K₁ q Kh β pt w) = (atE r).enc (eAtX y).1 w := by
  rcases w with ((j | w) | p)
  · rw [Fin.fin_one_eq_zero j]
    rfl
  · show (0 : ZMod 2) = (spE r).enc (Gadget.u0 r, 0, 0) w
    rw [spE_clean]; rfl
  · rfl

theorem xatt_h2 (pt : AtP r ↪ PT) (y y' : TRX K₁ q Kh r β d L) (hyy : (eAtX y).2 = (eAtX y').2)
    (w : TWrX K₁ q Kh r β ⊕ PT) (hw : w ∉ Set.range (ιAt K₁ q Kh β pt)) :
    (encPool (tXE h) PT).enc y w = (encPool (tXE h) PT).enc y' w := by
  obtain ⟨c, ⟨⟨tg, f⟩, sc⟩⟩ := y
  obtain ⟨c2, ⟨⟨tg2, f2⟩, sc2⟩⟩ := y'
  simp only [eAtX, eAX, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Prod.mk.injEq] at hyy
  obtain ⟨rfl, rfl, rfl⟩ := hyy
  rcases w with ((j | ((m | j) | w)) | p)
  · rfl
  · rfl
  · exact absurd ⟨.inl (.inl 0), by rw [Fin.fin_one_eq_zero j]; rfl⟩ hw
  · rfl
  · rfl

/-- **The attenuation of the terminal, within `8·2^{-r}`**: the attenuation circuit on the flag
and the pool. -/
theorem xtrm_att_impl (pt : AtP r ↪ PT) (a : ℝ) :
    Impl (encPool (tXE h) PT) ((atC r (attA r a) (attB r a)).map (ιAt K₁ q Kh β pt)).eval
      ((ctrl fun _ : ExtAX d L K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) =>
        attGateE a).submatrix eAX eAX) (8 * (1 / 2 ^ r)) := by
  have hs := Impl.sub (eAtX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) (d := d) (L := L))
    (ιAt K₁ q Kh β pt) (EZ := atE r) (E := encPool (tXE h) PT) false
    (eAX (Sum.inl 0, tw₀X (IvC.fw₀ r))).1 (xatt_h1 h pt) (xatt_h2 h pt) (xatt_small_impl r a)
  rwa [kron_submatrix_comm] at hs

end Term

end RS

end Refined

end LinearQuerySynthesis
