/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PrepGW
import LinearQuerySynthesis.Refined.CoefProg

/-!
# The preparation on the words of the wire oracle in elementary gates: the coefficient rotations

The phase gate `IvB.famWΦW` and the flag rotation `IvC.crotW` of the interval unitary `IvB.famWUW`
read their coefficients from the signed fields of the record word. On the register of the
preparation (`PrepG.xEnc` with the parameters `ppW`), each is one round of the gadget of `CoefG`:
a let-program writes the canonical bits of the coefficients onto clean wires (`phProg`, and
`crProg`, which selects the identity coefficients `(2^r, 0)` from the length on), the round runs on
those wires with the flag as its target and the flag register's workspace as its workspace, and the
let-program is undone (`PrepG.lgadget_wordAct_impl`). Both are exact. The let-programs are those of
`LinX.lean` on word inputs, with `O(r)` and `O(q + r)` gates.

* `gwF`, `gw`: the gadget's workspace on the register's wires (the uniform register and the
  failure bit of the flag register, then `9r + 11` gate wires of the pool); `xws`: they hold the
  workspace state `wsSt`.
* `xeS`: the split of the register into the record part (control and offset) and the gadget's space.
* **`ctrl_round_eq`**: the controlled round through the split is `ctrl c ↦ ctrl v ↦ wRot …`.
* `phIn`, **`xPh_impl`**: the phase gate `ctrl (famWΦW …)`, exactly.
* `crIn`, **`xCr_impl`**, **`xCrAdj_impl`**: the flag rotation `ctrl (crotW …)` and its adjoint,
  exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace PrepGW

open Matrix SLC Elem PrepX PrepG CoefG LX

/-! ### The signed fields as values -/

theorem zmod2_eq_one_iff (z : ZMod 2) : z = 1 ↔ z.val = 1 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact ZMod.val_injective _ (by rw [h]; rfl)

/-- **The value of a signed field** is `sval` of its magnitude and sign. -/
theorem sDec_eq (r : ℕ) (f : Fin (CoefR.SW r) → ZMod 2) :
    CoefR.sDec r f = sval (bitsNat (splitL f)) (splitR f 0).val := by
  unfold CoefR.sDec sval
  by_cases h : splitR f 0 = 1
  · rw [ite_eq_left h]
    have h1 : (splitR f 0).val = 1 := (zmod2_eq_one_iff _).1 h
    by_cases hM : 1 ≤ bitsNat (splitL f)
    · rw [ite_eq_left ⟨h1, hM⟩]; ring
    · rw [ite_eq_right (fun h' => hM h'.2)]
      have : bitsNat (splitL f) = 0 := by omega
      rw [this]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((zmod2_eq_one_iff _).2 h'.1))]; ring

/-! ### The wires -/

section Wires

variable (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P]

/-- The wires of the register. -/
abbrev XWg (P : Type*) := XW WT (ppW K₁ q Kh r β) P r

/-- The record wire `i`. -/
def recW (i : Fin (CoefW.KW q Kh r β)) : XWg K₁ q Kh r β WT P :=
  .inl (.inl (.inl (.inr (.inr (.inl i)))))

/-- The offset wire `j`. -/
def offW (j : Fin q) : XWg K₁ q Kh r β WT P := .inl (.inl (.inr (.inl j)))

/-- The flag wire. -/
def flagW : XWg K₁ q Kh r β WT P := .inl (.inl (.inr (.inr 0)))

/-- A pool wire. -/
def poolW (p : P) : XWg K₁ q Kh r β WT P := .inl (.inr p)

theorem nW_eq (r : ℕ) : nW r = r + 2 + (9 * r + 11) := by unfold nW; ring

/-- **The gadget's workspace on the wires**: the branch bit and the integer, the failure bit of the
flag register, then gate wires of the pool. -/
def gwF (pg : Fin (9 * r + 11) ↪ P) (j : Fin (nW r)) : XWg K₁ q Kh r β WT P :=
  if h0 : (j : ℕ) = 0 then .inr (.inl (.inl 0))
  else if h1 : (j : ℕ) ≤ r then .inr (.inl (.inr ⟨(j : ℕ) - 1, by omega⟩))
  else if (j : ℕ) = r + 1 then .inr (.inr 0)
  else .inl (.inr (pg ⟨(j : ℕ) - (r + 2), by have := j.2; have := nW_eq r; omega⟩))

theorem gwF_inj (pg : Fin (9 * r + 11) ↪ P) :
    Function.Injective (gwF K₁ q Kh r β WT pg) := by
  intro j j' h
  have hj := j.2
  have hj' := j'.2
  unfold gwF at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 <;>
    simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h
  all_goals first
    | (ext; omega)
    | (have := congrArg Fin.val h; simp at this; ext; omega)
    | (have := pg.injective h; have := congrArg Fin.val this; simp at this; ext; omega)

/-- The gadget's workspace wires. -/
def gw (pg : Fin (9 * r + 11) ↪ P) : Fin (nW r) ↪ XWg K₁ q Kh r β WT P :=
  ⟨gwF K₁ q Kh r β WT pg, gwF_inj K₁ q Kh r β WT pg⟩

variable {K₁ q Kh r β WT}

theorem gw_ne_rec (pg : Fin (9 * r + 11) ↪ P) (i : Fin (CoefW.KW q Kh r β)) (k : Fin (nW r)) :
    recW K₁ q Kh r β WT i ≠ gw K₁ q Kh r β WT pg k := by
  intro h
  simp only [gw, Function.Embedding.coeFn_mk, gwF, recW] at h
  split_ifs at h
  simp at h

theorem gw_ne_off (pg : Fin (9 * r + 11) ↪ P) (j : Fin q) (k : Fin (nW r)) :
    offW K₁ q Kh r β WT j ≠ gw K₁ q Kh r β WT pg k := by
  intro h
  simp only [gw, Function.Embedding.coeFn_mk, gwF, offW] at h
  split_ifs at h
  simp at h

theorem gw_ne_flag (pg : Fin (9 * r + 11) ↪ P) (k : Fin (nW r)) :
    flagW K₁ q Kh r β WT ≠ gw K₁ q Kh r β WT pg k := by
  intro h
  simp only [gw, Function.Embedding.coeFn_mk, gwF, flagW] at h
  split_ifs at h
  simp at h

theorem gw_ne_pool (pg : Fin (9 * r + 11) ↪ P) (p : P) (hp : ∀ g, pg g ≠ p) (k : Fin (nW r)) :
    poolW K₁ q Kh r β WT p ≠ gw K₁ q Kh r β WT pg k := by
  intro h
  simp only [gw, Function.Embedding.coeFn_mk, gwF, poolW] at h
  split_ifs at h
  simp at h
  exact hp _ h.symm

end Wires

/-! ### The encoding on these wires -/

section Enc

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype WT]
  [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT}

/-- The register of the preparation. -/
abbrev XRg (Tg : Type*) (K₁ q Kh r β : ℕ) :=
  XReg Tg K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)

omit [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] [DecidableEq P] in
theorem xEnc_inl {pp : PPar} (y : XReg Tg pp.K₁ pp.KW pp.Qn (IvC.FW r)) (w : PW WT pp ⊕ P) :
    (xEnc NT pp P r).enc y (Sum.inl w) = (pEnc NT pp P).enc (xgE y).1 w := rfl

omit [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] [DecidableEq P] in
theorem xEnc_inr {pp : PPar} (y : XReg Tg pp.K₁ pp.KW pp.Qn (IvC.FW r)) (w : WSW r) :
    (xEnc NT pp P r).enc y (Sum.inr w) = (wsNE r).E.enc (xgE y).2 w := rfl

theorem x_rec (y : XRg Tg K₁ q Kh r β) (i : Fin (CoefW.KW q Kh r β)) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (recW K₁ q Kh r β WT i) = y.1.2.2.1 i := by
  rw [recW, xEnc_inl, pg_rec]; rfl

theorem x_off (y : XRg Tg K₁ q Kh r β) (j : Fin q) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (offW K₁ q Kh r β WT j) = natBits q y.2.1.val j := rfl

theorem x_flag (y : XRg Tg K₁ q Kh r β) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (flagW K₁ q Kh r β WT) = bz y.2.2.2.2 := by
  rw [flagW, xEnc_inl, pg_flag_bz]; rfl

theorem x_pool (y : XRg Tg K₁ q Kh r β) (p : P) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (poolW K₁ q Kh r β WT p) = 0 := rfl

theorem natBits_one_fin2 (a : Fin 2) : natBits 1 (a : ℕ) 0 = fz a := by
  apply ZMod.val_injective
  rw [natBits_apply]
  have := a.2
  show (a : ℕ) % 2 ^ 1 / 2 ^ 0 % 2 = (a : ℕ)
  simp; omega

/-- **The workspace wires hold the workspace of the flag register.** -/
theorem xws (pg : Fin (9 * r + 11) ↪ P) (y : XRg Tg K₁ q Kh r β) (j : Fin (nW r)) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (gw K₁ q Kh r β WT pg j) =
      wsSt y.2.2.1 y.2.2.2.1 j := by
  simp only [gw, Function.Embedding.coeFn_mk, gwF, wsSt]
  have hj := j.2
  by_cases h0 : (j : ℕ) = 0
  · rw [dite_eq_left h0, dite_eq_left (by omega)]
    show natBits 1 (Enum.equiv y.2.2.1.1 : ℕ) 0 = _
    have : (⟨(j : ℕ), by omega⟩ : Fin (r + 1)) = 0 := by ext; simp [h0]
    rw [this, ue_zero]
    exact natBits_one_fin2 _
  · rw [dite_eq_right h0]
    by_cases h1 : (j : ℕ) ≤ r
    · rw [dite_eq_left h1, dite_eq_left (by omega)]
      show natBits r (Enum.equiv y.2.2.1.2 : ℕ) ⟨(j : ℕ) - 1, by omega⟩ = _
      have : (⟨(j : ℕ), by omega⟩ : Fin (r + 1)) = (⟨(j : ℕ) - 1, by omega⟩ : Fin r).succ := by
        ext; simp; omega
      rw [this, ue_succ]
      apply ZMod.val_injective
      rw [natBits_apply, zbit_val, Nat.mod_eq_of_lt (show ((Enum.equiv y.2.2.1.2 : Fin _) : ℕ) <
        2 ^ r from (Enum.equiv y.2.2.1.2).2)]
      rfl
    · rw [dite_eq_right h1]
      by_cases h2 : (j : ℕ) = r + 1
      · rw [ite_eq_left h2, dite_eq_right (by omega), ite_eq_left h2]
        exact natBits_one_fin2 _
      · rw [ite_eq_right h2, dite_eq_right (by omega), ite_eq_right h2]
        rfl

end Enc

/-! ### The fields of the record word -/

section Fields

variable {q Kh r β : ℕ}

/-- Position of the coefficient fields in the record word. -/
abbrev cOff (q Kh β : ℕ) : ℕ := CoefW.KR q β + Kh

theorem cOff_lt {i : ℕ} (h : i < 4 * (r + 2)) : cOff q Kh β + i < CoefW.KW q Kh r β := by
  show (q + 1) + ((q + 1) + β) + Kh + i < (q + 1) + ((q + 1) + β) + (Kh + ((r + 1 + 1) +
    ((r + 1 + 1) + ((r + 1 + 1) + (r + 1 + 1)))))
  omega

/-- The bits of a word from position `o` on. -/
def wbits (w : Fin (CoefW.KW q Kh r β) → ZMod 2) (o k : ℕ) (h : o + k ≤ CoefW.KW q Kh r β) :
    Fin k → ZMod 2 := fun j => w ⟨o + j, by omega⟩

theorem cFW_eq (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    CoefR.cFW (splitR w) = sval (bitsNat (wbits w (cOff q Kh β + 2 * (r + 2)) (r + 1)
      (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)))
      (w ⟨cOff q Kh β + 2 * (r + 2) + (r + 1), (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)⟩).val := by
  rw [CoefR.cFW, sDec_eq]
  congr 2
  · funext j
    simp only [splitL, splitR, wbits]
    congr 1; ext; simp [cOff, CoefR.SW]; omega
  · simp only [splitL, splitR]
    congr 1; ext; simp [cOff, CoefR.SW]; omega

theorem sFW_eq (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    CoefR.sFW (splitR w) = sval (bitsNat (wbits w (cOff q Kh β + 3 * (r + 2)) (r + 1)
      (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)))
      (w ⟨cOff q Kh β + 3 * (r + 2) + (r + 1), (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)⟩).val := by
  rw [CoefR.sFW, sDec_eq]
  congr 2
  · funext j
    simp only [splitL, splitR, wbits]
    congr 1; ext; simp [cOff, CoefR.SW]; omega
  · simp only [splitR]
    congr 1; ext; simp [cOff, CoefR.SW]; omega

theorem aFW_eq (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    CoefR.aFW (splitR w) = sval (bitsNat (wbits w (cOff q Kh β) (r + 1)
      (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)))
      (w ⟨cOff q Kh β + (r + 1), (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)⟩).val := by
  rw [CoefR.aFW, sDec_eq]
  congr 2
  · funext j
    simp only [splitL, splitR, wbits]
    congr 1; ext; simp [cOff, Nat.add_assoc]
  · simp only [splitL, splitR]
    congr 1; ext; simp [cOff, CoefR.SW]; omega

theorem bFW_eq (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    CoefR.bFW (splitR w) = sval (bitsNat (wbits w (cOff q Kh β + (r + 2)) (r + 1)
      (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)))
      (w ⟨cOff q Kh β + (r + 2) + (r + 1), (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)⟩).val := by
  rw [CoefR.bFW, sDec_eq]
  congr 2
  · funext j
    simp only [splitL, splitR, wbits]
    congr 1; ext; simp [cOff, CoefR.SW]; omega
  · simp only [splitL, splitR]
    congr 1; ext; simp [cOff, CoefR.SW]; omega

theorem dW_eq (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    CoefW.dW w = bitsNat (wbits w (q + 1) (q + 1) (by
      show q + 1 + (q + 1) ≤ (q + 1) + ((q + 1) + β) + (Kh + ((r + 1 + 1) +
        ((r + 1 + 1) + ((r + 1 + 1) + (r + 1 + 1))))); omega)) := by
  rw [CoefW.dW]
  rfl

theorem natAbs_sval_lt {M s r : ℕ} (h : M < 2 ^ (r + 1)) : (sval M s).natAbs < 2 ^ (r + 1) := by
  rw [sval_natAbs]; exact h

end Fields

/-! ### The split and the controlled round -/

section Split

variable {Tg : Type*} {K₁ q Kh r β : ℕ}

/-- **The split of the register**: the record part (control and offset) and the gadget's space
(the uniform register, the failure bit and the flag as a bit). -/
def xeS : XRg Tg K₁ q Kh r β ≃
    (PCtl Tg K₁ (CoefW.KW q Kh r β) × Fin (2 ^ q)) × Gadget.Sp r (ZMod 2) where
  toFun y := ((y.1, y.2.1), (y.2.2.1, y.2.2.2.1, bz y.2.2.2.2))
  invFun p := (p.1.1, (p.1.2, (p.2.1, p.2.2.1, bz.symm p.2.2.2)))
  left_inv y := by simp
  right_inv p := by simp

variable [Fintype Tg] [DecidableEq Tg]

/-- **The controlled round through the split** is the round of `IvC.wRot` controlled by the
control part and the offset. -/
theorem ctrl_round_eq (A B : PCtl Tg K₁ (CoefW.KW q Kh r β) × Fin (2 ^ q) → ℤ) (k : PK) :
    (ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (A ρ) (B ρ) (PK.mat k)) (Gadget.port r)
      (Gadget.port r)).submatrix (xeS (Tg := Tg) (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β))
      xeS =
    ctrl fun c => ctrl fun v => IvC.wRot r (A (c, v)) (B (c, v)) ((PK.mat k).submatrix bz bz) := by
  ext ⟨c, v, u, f, t⟩ ⟨c', v', u', f', t'⟩
  simp only [submatrix_apply, ctrl_apply, xeS, Equiv.coe_fn_mk, wRot_eq, spMap,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  by_cases h1 : c = c' <;> by_cases h2 : v = v'
  · subst h1; subst h2; simp
  · simp [h2]
  · simp [h1]
  · simp [h1]

end Split

/-! ### The ancillas of the coefficient rotations -/

section Pool

/-- The work wires of the phase program. -/
def gPh (r : ℕ) : ℕ := 2 + 48 * (r + 4)

/-- The work wires of the selection program. -/
def gCr (q r : ℕ) : ℕ := 2 + 100 * crWd q r

/-- **The ancillas of the coefficient rotations**: the gadget's gate wires, the coefficient wires,
and the padding and work wires of the two let-programs. -/
abbrev GPA (q r : ℕ) := Fin (9 * r + 11) ⊕ (Fin (2 * r + 4) ⊕
  ((Fin 2 × Fin (r + 4 - (r + 2))) ⊕ (Fin (gPh r) ⊕
  ((Fin 1 × Fin (crWd q r - (2 * q + 2 * r + 5))) ⊕ Fin (gCr q r)))))

variable {K₁ q Kh r β : ℕ} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P] (ga : GPA q r ↪ P)

/-- The gadget's gate wires in the pool. -/
def gpg : Fin (9 * r + 11) ↪ P := ⟨fun i => ga (.inl i), fun a b h => by simpa using h⟩

variable (K₁ Kh β WT) in
/-- The gadget's workspace. -/
abbrev gwA : Fin (nW r) ↪ XWg K₁ q Kh r β WT P := gw K₁ q Kh r β WT (gpg ga)

variable (K₁ Kh β WT) in
/-- The coefficient wires. -/
def poW : Fin (2 * r + 4) ↪ XWg K₁ q Kh r β WT P :=
  ⟨fun j => poolW K₁ q Kh r β WT (ga (.inr (.inl j))), fun a b h => by
    simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ga.injective h⟩

variable (K₁ Kh β WT) in
def padPh (p : Fin 2 × Fin (r + 4 - (r + 2))) : XWg K₁ q Kh r β WT P :=
  poolW K₁ q Kh r β WT (ga (.inr (.inr (.inl p))))

variable (K₁ Kh β WT) in
def workPh (g : Fin (gPh r)) : XWg K₁ q Kh r β WT P :=
  poolW K₁ q Kh r β WT (ga (.inr (.inr (.inr (.inl g)))))

variable (K₁ Kh β WT) in
def padCr (p : Fin 1 × Fin (crWd q r - (2 * q + 2 * r + 5))) : XWg K₁ q Kh r β WT P :=
  poolW K₁ q Kh r β WT (ga (.inr (.inr (.inr (.inr (.inl p))))))

variable (K₁ Kh β WT) in
def workCr (g : Fin (gCr q r)) : XWg K₁ q Kh r β WT P :=
  poolW K₁ q Kh r β WT (ga (.inr (.inr (.inr (.inr (.inr g))))))

theorem poW_ne_gw (j : Fin (2 * r + 4)) (k : Fin (nW r)) :
    poW K₁ Kh β WT ga j ≠ gwA K₁ Kh β WT ga k :=
  gw_ne_pool _ _ (fun g h => by simpa using ga.injective h) k

theorem flag_ne_gw (k : Fin (nW r)) : flagW K₁ q Kh r β WT (P := P) ≠ gwA K₁ Kh β WT ga k :=
  gw_ne_flag _ k

theorem poW_ne_flag (j : Fin (2 * r + 4)) : poW K₁ Kh β WT ga j ≠ flagW K₁ q Kh r β WT := by
  simp [poW, poolW, flagW]

variable (K₁ Kh β WT) in
/-- The record wires of the gadget: the coefficient wires and the flag. -/
def gcwA : Fin (2 * r + 5) ↪ Comp (gwA K₁ Kh β WT ga) :=
  gcw (gwA K₁ Kh β WT ga) (poW K₁ Kh β WT ga) (flagW K₁ q Kh r β WT) (poW_ne_gw ga)
    (flag_ne_gw ga) (poW_ne_flag ga)

/-- A default wire. -/
def dfltW : XWg K₁ q Kh r β WT P := flagW K₁ q Kh r β WT

end Pool

/-! ### The facts shared by the two rotations -/

section Shared

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype WT]
  [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT} (ga : GPA q r ↪ P)

theorem x_ws' (y : XRg Tg K₁ q Kh r β) (j : Fin (nW r)) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (gwA K₁ Kh β WT ga j) =
      wsSt (xeS y).2.1 (xeS y).2.2.1 j := xws _ y j

theorem x_tgt (y : XRg Tg K₁ q Kh r β) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (flagW K₁ q Kh r β WT) = (xeS y).2.2.2 := x_flag y

/-- Every wire of the uniform register and failure bit is a wire of the gadget's workspace. -/
theorem wsw_mem (w : WSW r) : ∃ k, gwA K₁ Kh β WT ga (P := P) k = Sum.inr w := by
  rcases w with (a | i) | a
  · refine ⟨⟨0, by unfold nW; omega⟩, ?_⟩
    simp [gw, gwF, Fin.fin_one_eq_zero a]
  · refine ⟨⟨(i : ℕ) + 1, by unfold nW; omega⟩, ?_⟩
    have hi := i.2
    simp only [gw, Function.Embedding.coeFn_mk, gwF]
    rw [dite_eq_right (by simp), dite_eq_left (by simp)]
    simp
  · refine ⟨⟨r + 1, by unfold nW; omega⟩, ?_⟩
    simp [gw, gwF, Fin.fin_one_eq_zero a]

/-- **The other wires depend only on the record part.** -/
theorem x_rest (y y' : XRg Tg K₁ q Kh r β) (h1 : (xeS y).1 = (xeS y').1)
    (w : XWg K₁ q Kh r β WT P) (hw : w ≠ flagW K₁ q Kh r β WT)
    (hg : ∀ k, w ≠ gwA K₁ Kh β WT ga k) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y w = (xEnc NT (ppW K₁ q Kh r β) P r).enc y' w := by
  have hc : y.1 = y'.1 := by have := congrArg Prod.fst h1; exact this
  have ho : y.2.1 = y'.2.1 := by have := congrArg Prod.snd h1; exact this
  rcases w with ((wc | wo) | p) | ws
  · show (pEnc NT (ppW K₁ q Kh r β) P).enc (xgE y).1 (.inl (.inl wc)) =
      (pEnc NT (ppW K₁ q Kh r β) P).enc (xgE y').1 (.inl (.inl wc))
    show ((pReg NT (ppW K₁ q Kh r β)).E.enc (xgE y).1) (.inl wc) =
      ((pReg NT (ppW K₁ q Kh r β)).E.enc (xgE y').1) (.inl wc)
    have : (xgE y).1.1 = (xgE y').1.1 := hc
    simp only [pReg, NumEnc.prod, Enc.prod]
    rw [show (xgE y).1 = ((xgE y).1.1, (xgE y).1.2) from rfl,
      show (xgE y').1 = ((xgE y').1.1, (xgE y').1.2) from rfl, this]
    rfl
  · rcases wo with j | a
    · show natBits q y.2.1.val j = natBits q y'.2.1.val j
      rw [ho]
    · exact absurd (show (Sum.inl (Sum.inl (Sum.inr (Sum.inr a))) : XWg K₁ q Kh r β WT P) =
        flagW K₁ q Kh r β WT by rw [Fin.fin_one_eq_zero a]; rfl) hw
  · rfl
  · obtain ⟨k, hk⟩ := wsw_mem (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga ws
    exact absurd hk.symm (hg k)

end Shared

/-! ### The phase gate -/

section Phase

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype WT]
  [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT} (ga : GPA q r ↪ P)

variable (K₁ q Kh r β WT P) in
/-- The bits read by the phase program: the phase coefficient fields. -/
def phIn : Fin (2 * r + 4) ↪ XWg K₁ q Kh r β WT P :=
  ⟨fun j => recW K₁ q Kh r β WT ⟨cOff q Kh β + 2 * (r + 2) + j, by
      simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega⟩,
    fun a b h => by simp only [recW, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h; ext; omega⟩

variable (K₁ Kh β WT) in
/-- **The phase gate in elementary gates**: the canonical bits of the phase coefficients, one round
of the gadget with `P = I` on the flag, uncompute. -/
noncomputable def phC : ECirc (XWg K₁ q Kh r β WT P) :=
  lwordActC (r + 4) (r + 2) (n := 2) (phIn K₁ q Kh r β WT P) (poW K₁ Kh β WT ga)
    (padPh K₁ Kh β WT ga) (workPh K₁ Kh β WT ga) dfltW (phProg r) (phO r)
    ((roundW (gcwA K₁ Kh β WT ga) PK.ph).map (gψ (gwA K₁ Kh β WT ga)))

theorem phIn_bits (y : XRg Tg K₁ q Kh r β) :
    (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (phIn K₁ q Kh r β WT P i)) =
      fun i : Fin (2 * r + 4) => y.1.2.2.1 ⟨cOff q Kh β + 2 * (r + 2) + i, by
        simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega⟩ := by
  funext i
  exact x_rec y _

/-- **The phase program reads the phase coefficients** of the register's record word. -/
theorem phIn_progBits (y : XRg Tg K₁ q Kh r β) :
    LProgBits (r + 4) (phProg r) (phO r) (n := 2) (K := r + 2)
      (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (phIn K₁ q Kh r β WT P i))
      (coefBits r (CoefR.cFW (splitR y.1.2.2.1)) (CoefR.sFW (splitR y.1.2.2.1))) := by
  show LProgBits (r + 4) (phProg r) (phO r) (n := 2) (K := r + 2)
    (fun i : Fin (2 * r + 4) => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (phIn K₁ q Kh r β WT P i)) _
  rw [phIn_bits]
  set b' : Fin (2 * r + 4) → ZMod 2 := fun i => y.1.2.2.1 ⟨cOff q Kh β + 2 * (r + 2) + i, by
    simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega⟩ with hb'
  have e1 : CoefR.cFW (splitR y.1.2.2.1) = sval (phA r b') (phSa r b') := by
    rw [cFW_eq]
    congr 2
    funext j
    simp only [wbits, hb']
    exact congrArg _ (Fin.ext (by simp))
  have e2 : CoefR.sFW (splitR y.1.2.2.1) = sval (phB r b') (phSb r b') := by
    rw [sFW_eq]
    congr 1
    · congr 1
      funext j
      simp only [wbits, hb']
      exact congrArg _ (Fin.ext (by simp; omega))
    · simp only [hb']
      exact congrArg _ (congrArg _ (Fin.ext (by simp; omega)))
  rw [e1, e2]
  exact phProg_bits b'

theorem phRound_c (c : PCtl Tg K₁ (CoefW.KW q Kh r β)) :
    (ctrl fun v : Fin (2 ^ q) => IvC.wRot r (CoefR.cFW (splitR (c, v).1.2.2.1))
      (CoefR.sFW (splitR (c, v).1.2.2.1)) ((PK.mat PK.ph).submatrix bz bz)) =
    IvB.famWΦW q Kh r β c.2.2.1 := by
  show (ctrl fun _ : Fin (2 ^ q) => IvC.wRot r (CoefR.cFW (splitR c.2.2.1))
    (CoefR.sFW (splitR c.2.2.1)) ((PK.mat PK.ph).submatrix bz bz)) = IvC.phW r _ _
  rw [IvC.phW, ← one_eq_ph]

/-- The round of the phase gate through the split. -/
theorem phRound_eq : (ctrl fun ρ : PCtl Tg K₁ (CoefW.KW q Kh r β) × Fin (2 ^ q) =>
    oaaRound (Gadget.coefV r (Qh r) (CoefR.cFW (splitR ρ.1.2.2.1)) (CoefR.sFW (splitR ρ.1.2.2.1))
      (PK.mat PK.ph)) (Gadget.port r) (Gadget.port r)).submatrix
      (xeS (Tg := Tg) (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β)) xeS =
    ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => IvB.famWΦW q Kh r β c.2.2.1 :=
  (ctrl_round_eq (fun ρ => CoefR.cFW (splitR ρ.1.2.2.1)) (fun ρ => CoefR.sFW (splitR ρ.1.2.2.1))
    PK.ph).trans (congrArg ctrl (funext fun c => phRound_c c))

set_option maxHeartbeats 4000000 in
/-- **The phase gate, exactly**: `ctrl c ↦ famWΦW (c.2.2.1)` on the register. -/
theorem xPh_impl :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r) (phC K₁ Kh β WT ga).eval
      (ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => IvB.famWΦW q Kh r β c.2.2.1) 0 := by
  have h := lgadget_wordAct_impl (xEnc NT (ppW K₁ q Kh r β) P r) xeS (gwA K₁ Kh β WT ga)
    (flagW K₁ q Kh r β WT) (poW K₁ Kh β WT ga) (poW_ne_gw ga) (flag_ne_gw ga) (poW_ne_flag ga)
    (x_ws' ga) x_tgt (x_rest ga)
    (fun ρ => CoefR.cFW (splitR ρ.1.2.2.1)) (fun ρ => CoefR.sFW (splitR ρ.1.2.2.1))
    (fun ρ => by rw [cFW_eq]; exact natAbs_sval_lt (bitsNat_lt _))
    (fun ρ => by rw [sFW_eq]; exact natAbs_sval_lt (bitsNat_lt _))
    (Wd := r + 4) (K := r + 2) (n := 2) (by omega) (inW := phIn K₁ q Kh r β WT P)
    (pad := padPh K₁ Kh β WT ga)
    (work := workPh K₁ Kh β WT ga) (dflt := dfltW) ?_ ?_ (phProg_ok r) ?_ (o := phO r)
    (fun y p => x_pool y _) (fun y g => x_pool y _) (fun y j => x_pool y _) (fun y => ?_) PK.ph
  · rw [phRound_eq] at h
    exact h
  · rintro (i | p | g) (i' | p' | g') hii <;>
      simp only [Sum.elim_inl, Sum.elim_inr, phIn, padPh, workPh, poolW, recW,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hii
    · simp only [Fin.mk.injEq] at hii; congr 1; ext; omega
    · have := ga.injective hii; simp at this; rw [this]
    · have := ga.injective hii; simp at this
    · have := ga.injective hii; simp at this
    · have := ga.injective hii; simp at this; rw [this]
  · rintro (i | p | g) j hh <;>
      simp only [Sum.elim_inl, Sum.elim_inr, phIn, padPh, workPh, poW, poolW, recW,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hh
    · have := ga.injective hh; simp at this
    · have := ga.injective hh; simp at this
  · have := lletsCost_phProg r (r + 4)
    unfold gPh
    omega
  · exact phIn_progBits y

end Phase

/-! ### The flag rotation -/

section Rot

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype WT]
  [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT} (ga : GPA q r ↪ P)

theorem kw_lt {i : ℕ} (h : i < q + 1) : q + 1 + i < CoefW.KW q Kh r β := by
  simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW]; omega

theorem kwc_lt {i : ℕ} (h : i < 2 * (r + 2)) : cOff q Kh β + i < CoefW.KW q Kh r β := by
  simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega

variable (K₁ q Kh r β WT P) in
/-- The bits read by the selection program: the length field, the offset, the flag coefficient
fields. -/
def crInF (j : Fin (2 * q + 2 * r + 5)) : XWg K₁ q Kh r β WT P :=
  if h1 : (j : ℕ) < q + 1 then recW K₁ q Kh r β WT ⟨q + 1 + j, kw_lt h1⟩
  else if h2 : (j : ℕ) < 2 * q + 1 then offW K₁ q Kh r β WT ⟨(j : ℕ) - (q + 1), by omega⟩
  else recW K₁ q Kh r β WT ⟨cOff q Kh β + ((j : ℕ) - (2 * q + 1)), kwc_lt (by have := j.2; omega)⟩

theorem crInF_inj : Function.Injective (crInF K₁ q Kh r β WT P) := by
  intro j j' h
  have hj := j.2
  have hj' := j'.2
  unfold crInF at h
  split_ifs at h <;> simp only [recW, offW, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq,
    reduceCtorEq] at h <;> ext <;> (try simp only [cOff, CoefW.KR] at h) <;> omega

variable (K₁ q Kh r β WT P) in
def crIn : Fin (2 * q + 2 * r + 5) ↪ XWg K₁ q Kh r β WT P := ⟨crInF K₁ q Kh r β WT P, crInF_inj⟩

variable (K₁ q Kh r β WT P) in
/-- The bits read, as the data bits of one input word. -/
def crIn1 : Fin (1 * (2 * q + 2 * r + 5)) ↪ XWg K₁ q Kh r β WT P :=
  ⟨fun d => crInF K₁ q Kh r β WT P ⟨d, by have := d.2; omega⟩, fun a b h => by
    have := crInF_inj h
    ext; simpa using congrArg Fin.val this⟩

variable (K₁ Kh β WT) in
/-- **The flag rotation in elementary gates**: the canonical bits of the selected coefficients,
one round of the gadget with `P = σ_y` on the flag, uncompute. -/
noncomputable def crC : ECirc (XWg K₁ q Kh r β WT P) :=
  lwordActC (crWd q r) (2 * q + 2 * r + 5) (n := 1) (crIn1 K₁ q Kh r β WT P) (poW K₁ Kh β WT ga)
    (padCr K₁ Kh β WT ga) (workCr K₁ Kh β WT ga) dfltW (crProg q r) (crO r)
    ((roundW (gcwA K₁ Kh β WT ga) PK.y).map (gψ (gwA K₁ Kh β WT ga)))

/-- The selected flag coefficients of a record part. -/
def selAF (ρ : PCtl Tg K₁ (CoefW.KW q Kh r β) × Fin (2 ^ q)) : ℤ :=
  if (ρ.2 : ℕ) < CoefW.dW ρ.1.2.2.1 then CoefR.aFW (splitR ρ.1.2.2.1) else 2 ^ r

def selBF (ρ : PCtl Tg K₁ (CoefW.KW q Kh r β) × Fin (2 ^ q)) : ℤ :=
  if (ρ.2 : ℕ) < CoefW.dW ρ.1.2.2.1 then CoefR.bFW (splitR ρ.1.2.2.1) else 0

theorem selAF_lt (ρ : PCtl Tg K₁ (CoefW.KW q Kh r β) × Fin (2 ^ q)) :
    (selAF ρ).natAbs < 2 ^ (r + 1) := by
  unfold selAF; split_ifs
  · rw [aFW_eq]; exact natAbs_sval_lt (bitsNat_lt _)
  · have : ((2 : ℤ) ^ r).natAbs = 2 ^ r := by simp
    rw [this, pow_succ]; have := Nat.two_pow_pos r; omega

theorem selBF_lt (ρ : PCtl Tg K₁ (CoefW.KW q Kh r β) × Fin (2 ^ q)) :
    (selBF ρ).natAbs < 2 ^ (r + 1) := by
  unfold selBF; split_ifs
  · rw [bFW_eq]; exact natAbs_sval_lt (bitsNat_lt _)
  · simp

theorem crIn_val (y : XRg Tg K₁ q Kh r β) (j : Fin (2 * q + 2 * r + 5)) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (crIn K₁ q Kh r β WT P j) =
      if h1 : (j : ℕ) < q + 1 then y.1.2.2.1 ⟨q + 1 + j, kw_lt h1⟩
      else if h2 : (j : ℕ) < 2 * q + 1 then natBits q y.2.1.val ⟨(j : ℕ) - (q + 1), by omega⟩
      else y.1.2.2.1 ⟨cOff q Kh β + ((j : ℕ) - (2 * q + 1)), kwc_lt (by have := j.2; omega)⟩ := by
  show (xEnc NT (ppW K₁ q Kh r β) P r).enc y (crInF K₁ q Kh r β WT P j) = _
  unfold crInF
  split_ifs
  · exact x_rec y _
  · rfl
  · exact x_rec y _

/-- **The selection program reads the length, the offset and the flag coefficients.** -/
theorem crIn_progBits (y : XRg Tg K₁ q Kh r β) :
    LProgBits (crWd q r) (crProg q r) (crO r)
      (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (crIn1 K₁ q Kh r β WT P i))
      (coefBits r (selAF (y.1, y.2.1)) (selBF (y.1, y.2.1))) := by
  have hv := crIn_val (NT := NT) (P := P) (WT := WT) y
  obtain ⟨b', hb⟩ : ∃ b', (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y
    (crIn K₁ q Kh r β WT P i)) = b' := ⟨_, rfl⟩
  have hb1 : (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (crIn1 K₁ q Kh r β WT P i)) =
      crBits b' := by rw [← hb]; rfl
  rw [hb1]
  have hv' : ∀ j : Fin (2 * q + 2 * r + 5), b' j =
      if h1 : (j : ℕ) < q + 1 then y.1.2.2.1 ⟨q + 1 + j, kw_lt h1⟩
      else if h2 : (j : ℕ) < 2 * q + 1 then natBits q y.2.1.val ⟨(j : ℕ) - (q + 1), by omega⟩
      else y.1.2.2.1 ⟨cOff q Kh β + ((j : ℕ) - (2 * q + 1)), kwc_lt (by have := j.2; omega)⟩ :=
    fun j => by rw [← hb]; exact hv j
  have eD : crD q r b' = CoefW.dW y.1.2.2.1 := by
    rw [dW_eq]
    show bitsNat _ = bitsNat _
    congr 1; funext j
    rw [hv', dite_eq_left (show ((⟨(j : ℕ), by omega⟩ : Fin (2 * q + 2 * r + 5)) : ℕ) < q + 1
      from j.2)]
    exact congrArg _ (Fin.ext (by simp))
  have eO : crOf q r b' = y.2.1.val := by
    have : (fun j : Fin q => b' ⟨q + 1 + j, by omega⟩) = natBits q y.2.1.val := by
      funext j
      rw [hv', dite_eq_right (show ¬ ((⟨q + 1 + (j : ℕ), by omega⟩ : Fin (2 * q + 2 * r + 5)) :
        ℕ) < q + 1 by simp; omega), dite_eq_left (show ((⟨q + 1 + (j : ℕ), by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < 2 * q + 1 by simp; omega)]
      congr 1; ext; simp
    show bitsNat _ = _
    rw [this, bitsNat_natBits y.2.1.2]
  have hA : crA q r b' = bitsNat (wbits y.1.2.2.1 (cOff q Kh β) (r + 1)
      (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)) := by
    show bitsNat _ = bitsNat _
    congr 1; funext j
    rw [hv', dite_eq_right (show ¬ ((⟨2 * q + 1 + (j : ℕ), by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < q + 1 by simp; omega),
      dite_eq_right (show ¬ ((⟨2 * q + 1 + (j : ℕ), by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < 2 * q + 1 by simp; omega)]
    exact congrArg _ (Fin.ext (by simp))
  have hSa : crSa q r b' = (y.1.2.2.1 ⟨cOff q Kh β + (r + 1),
      by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega⟩).val := by
    show (b' _).val = _
    rw [hv', dite_eq_right (show ¬ ((⟨2 * q + r + 2, by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < q + 1 by simp; omega),
      dite_eq_right (show ¬ ((⟨2 * q + r + 2, by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < 2 * q + 1 by simp; omega)]
    exact congrArg _ (congrArg _ (Fin.ext (by simp; omega)))
  have hB : crB q r b' = bitsNat (wbits y.1.2.2.1 (cOff q Kh β + (r + 2)) (r + 1)
      (by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega)) := by
    show bitsNat _ = bitsNat _
    congr 1; funext j
    rw [hv', dite_eq_right (show ¬ ((⟨2 * q + r + 3 + (j : ℕ), by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < q + 1 by simp; omega),
      dite_eq_right (show ¬ ((⟨2 * q + r + 3 + (j : ℕ), by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < 2 * q + 1 by simp; omega)]
    exact congrArg _ (Fin.ext (by simp; omega))
  have hSb : crSb q r b' = (y.1.2.2.1 ⟨cOff q Kh β + (r + 2) + (r + 1),
      by simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, cOff]; omega⟩).val := by
    show (b' _).val = _
    rw [hv', dite_eq_right (show ¬ ((⟨2 * q + 2 * r + 4, by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < q + 1 by simp; omega),
      dite_eq_right (show ¬ ((⟨2 * q + 2 * r + 4, by omega⟩ :
        Fin (2 * q + 2 * r + 5)) : ℕ) < 2 * q + 1 by simp; omega)]
    exact congrArg _ (congrArg _ (Fin.ext (by simp; omega)))
  have e1 : selAF (y.1, y.2.1) = selA q r b' := by
    rw [selAF, selA, eD, eO, aFW_eq, ← hA, ← hSa]
  have e2 : selBF (y.1, y.2.1) = selB q r b' := by
    rw [selBF, selB, eD, eO, bFW_eq, ← hB, ← hSb]
  rw [e1, e2]
  exact crProg_bits b'

theorem crRound_c (c : PCtl Tg K₁ (CoefW.KW q Kh r β)) :
    (ctrl fun v : Fin (2 ^ q) => IvC.wRot r (selAF (c, v)) (selBF (c, v))
      ((PK.mat PK.y).submatrix bz bz)) =
    IvC.crotW r (CoefW.dW c.2.2.1) (IvC.wRot r (CoefR.aFW (splitR c.2.2.1))
      (CoefR.bFW (splitR c.2.2.1)) IvC.pyB) (IvC.wRot r (2 ^ r) 0 IvC.pyB) := by
  rw [IvC.crotW, ← pyB_eq]
  congr 1; funext v
  unfold selAF selBF
  split_ifs <;> rfl

/-- The round of the flag rotation through the split. -/
theorem crRound_eq : (ctrl fun ρ : PCtl Tg K₁ (CoefW.KW q Kh r β) × Fin (2 ^ q) =>
    oaaRound (Gadget.coefV r (Qh r) (selAF ρ) (selBF ρ) (PK.mat PK.y)) (Gadget.port r)
      (Gadget.port r)).submatrix
      (xeS (Tg := Tg) (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β)) xeS =
    ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => IvC.crotW r (CoefW.dW c.2.2.1)
      (IvC.wRot r (CoefR.aFW (splitR c.2.2.1)) (CoefR.bFW (splitR c.2.2.1)) IvC.pyB)
      (IvC.wRot r (2 ^ r) 0 IvC.pyB) :=
  (ctrl_round_eq selAF selBF PK.y).trans (congrArg ctrl (funext fun c => crRound_c c))

set_option maxHeartbeats 4000000 in
/-- **The flag rotation, exactly**: `ctrl c ↦ crotW` with the length and the flag coefficients of
the record word, the identity coefficients from the length on. -/
theorem xCr_impl :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r) (crC K₁ Kh β WT ga).eval
      (ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => IvC.crotW r (CoefW.dW c.2.2.1)
        (IvC.wRot r (CoefR.aFW (splitR c.2.2.1)) (CoefR.bFW (splitR c.2.2.1)) IvC.pyB)
        (IvC.wRot r (2 ^ r) 0 IvC.pyB)) 0 := by
  have h := lgadget_wordAct_impl (xEnc NT (ppW K₁ q Kh r β) P r) xeS (gwA K₁ Kh β WT ga)
    (flagW K₁ q Kh r β WT) (poW K₁ Kh β WT ga) (poW_ne_gw ga) (flag_ne_gw ga) (poW_ne_flag ga)
    (x_ws' ga) x_tgt (x_rest ga) selAF selBF selAF_lt selBF_lt
    (Wd := crWd q r) (K := 2 * q + 2 * r + 5) (n := 1) (by unfold crWd; omega)
    (inW := crIn1 K₁ q Kh r β WT P) (pad := padCr K₁ Kh β WT ga)
    (work := workCr K₁ Kh β WT ga) (dflt := dfltW) ?_ ?_ (crProg_ok q r) ?_ (o := crO r)
    (fun y p => x_pool y _) (fun y g => x_pool y _) (fun y j => x_pool y _)
    (fun y => crIn_progBits y) PK.y
  · rw [crRound_eq] at h
    exact h
  · rintro (i | p | g) (i' | p' | g') hii
    · exact congrArg Sum.inl ((crIn1 K₁ q Kh r β WT P).injective hii)
    all_goals first
      | (exfalso; revert hii; simp only [Sum.elim_inl, Sum.elim_inr, crIn1, crInF, padCr, workCr,
          poolW, recW, offW, Function.Embedding.coeFn_mk]; split_ifs <;> simp)
      | (simp only [Sum.elim_inl, Sum.elim_inr, padCr, workCr, poolW, Sum.inl.injEq,
          Sum.inr.injEq] at hii
         have := ga.injective hii
         simp at this
         try rw [this])
  · rintro (i | p | g) j hh
    · revert hh
      simp only [Sum.elim_inl, crIn1, crInF, poW, poolW, recW, offW, Function.Embedding.coeFn_mk]
      split_ifs <;> simp
    all_goals
      simp only [Sum.elim_inr, Sum.elim_inl, padCr, workCr, poW, poolW,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, Sum.inr.injEq] at hh
      have := ga.injective hh
      simp at this
  · have := lletsCost_crProg q r (crWd q r)
    unfold gCr
    omega

theorem crotW_ctrl_mem :
    (ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => IvC.crotW (Q := 2 ^ q) r (CoefW.dW c.2.2.1)
      (IvC.wRot r (CoefR.aFW (splitR c.2.2.1)) (CoefR.bFW (splitR c.2.2.1)) IvC.pyB)
      (IvC.wRot r (2 ^ r) 0 IvC.pyB)) ∈ unitaryGroup _ ℂ :=
  ctrl_mem_unitaryGroup fun _ => IvC.crotW_mem r _ (IvC.wRot_mem r IvC.pyB_mem _ _)
    (IvC.wRot_mem r IvC.pyB_mem _ _)

/-- **The reversed flag rotation implements its adjoint, exactly.** -/
theorem xCrAdj_impl :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r) (crC K₁ Kh β WT ga).adj.eval
      (ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => IvC.crotW r (CoefW.dW c.2.2.1)
        (IvC.wRot r (CoefR.aFW (splitR c.2.2.1)) (CoefR.bFW (splitR c.2.2.1)) IvC.pyB)
        (IvC.wRot r (2 ^ r) 0 IvC.pyB))ᴴ 0 :=
  (xCr_impl ga).adj_circ crotW_ctrl_mem

end Rot

end PrepGW

end Refined

end LinearQuerySynthesis
