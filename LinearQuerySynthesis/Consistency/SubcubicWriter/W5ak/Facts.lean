import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.A1Iface

set_option autoImplicit false

/-! # Facts about the reads and the clamp of the column part -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5akF

open SLC OracleRecords WiredProduct ColumnKinds ColumnSelect RecordTerminalJobs

attribute [-instance] Refined.instEnumPiFin

/-! ## The register word -/

theorem cRegP_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) :
    cRegP C es i = (List.range (AssembledBit.W C)).map fun t => 2 + AssembledBit.W C + t := by
  unfold cRegP RecordRoot.word WiredScreen.wordPins
  rw [List.range_eq_range']
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range'_1] at ht
  simp only [RecordRoot.idx, dite_eq_left (show t < AssembledBit.W C by omega), RecordRoot.num]
  have e : ((Enum.equiv (@RecordRoot.reg (dim C (i + 1)) (AssembledBit.W C) (es (i + 1)) ⟨t, by omega⟩)) : ℕ) =
      2 + (AssembledBit.W C + t) := rfl
  omega

theorem cRegP_length (C : Config) (es : ℕ → ℕ) (i : ℕ) : (cRegP C es i).length = AssembledBit.W C := by
  rw [cRegP_eq]; simp

/-! ## Cardinalities -/

section Cards

variable (C : Config) (i : ℕ)

/-- `Enum.card (Scr K₁ K₂ Q)`. -/
def cS : ℕ := 2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q

/-- The grid, degree and column factor of `RecordWordPermAddress.Rest`. -/
def gR : ℕ := 2 ^ C.K * (2 ^ C.K) ^ C.L * ((C.L + 1) * dim C i)

theorem rest_eq : Enum.card (RecordWordPermAddress.Rest C i) = gR C i * (2 * cS C) * (cS C * 2) := rfl

theorem card_succ_eq :
    card C (i + 1) = (dim C (i + 1) + C.L) * Enum.card (RecordWordPermAddress.Rest C i) * card C i := rfl

theorem target_eq : FieldRead.Div.target C i = card C i * Enum.card (RecordWordPermAddress.Rest C i) := rfl

theorem wct_eq : FieldRead.Div.wct C i = card C i * (cS C * 2) := rfl

theorem lDiv_eq : lDiv C i = card C i * (cS C * 2) * C.Q * (2 ^ C.K₂ * 2 ^ C.K₁) := rfl

theorem tgt_eq : Enum.card (TgtT C i) = dim C (i + 1) + C.L := rfl

theorem dim_pos (j : ℕ) : 1 ≤ dim C j := dimR_pos C.drop C.positive j

/-- The target divisor from the public numbers: one division. -/
theorem target_div : FieldRead.Div.target C i = card C (i + 1) / (dim C (i + 1) + C.L) := by
  have hp : 0 < dim C (i + 1) + C.L := by have := dim_pos C (i + 1); omega
  rw [card_succ_eq, target_eq, Nat.mul_assoc, Nat.mul_comm (Enum.card _) (card C i),
    Nat.mul_div_cancel_left _ hp]

end Cards

/-! ## Below the top level every divisor and modulus is at most `card (i+1) ≤ 2^D` -/

section Bounds

variable (C : Config) [NeZero C.Q] (i : ℕ)

theorem cS_pos : 1 ≤ cS C := by
  have hQ := NeZero.pos C.Q
  exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) hQ

omit [NeZero C.Q] in
theorem gR_pos : 1 ≤ gR C i := by
  have := dim_pos C i
  exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _)))
    (Nat.mul_pos (by omega) this)

/-- **The six numbers of the three reads** are at most `card (i+1)`. -/
theorem reads_le :
    FieldRead.Div.target C i ≤ card C (i + 1) ∧ dim C (i + 1) + C.L ≤ card C (i + 1) ∧
      FieldRead.Div.wct C i ≤ card C (i + 1) ∧ C.Q ≤ card C (i + 1) ∧ lDiv C i ≤ card C (i + 1) ∧
      2 ^ C.K₁ ≤ card C (i + 1) := by
  have h1 := cS_pos C
  have h2 := gR_pos C i
  have h3 : 1 ≤ card C i := AssembledBit.card_pos C i
  have h4 : 1 ≤ dim C (i + 1) + C.L := by have := dim_pos C (i + 1); omega
  have hQ : 1 ≤ C.Q := NeZero.pos C.Q
  rw [card_succ_eq, rest_eq, target_eq, rest_eq, wct_eq, lDiv_eq]
  generalize hc : cS C = c at *
  generalize hg : gR C i = g at *
  generalize hM : dim C (i + 1) + C.L = M at *
  generalize hci : card C i = ci at *
  have hcd : cS C = 2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q := rfl
  have hc1 : C.Q * (2 ^ C.K₂ * 2 ^ C.K₁) ≤ c := by
    rw [← hc, hcd, Nat.mul_comm (2 ^ C.K₁ * _) C.Q]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hc2 : C.Q ≤ c := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) hc1
  have hc3 : 2 ^ C.K₁ ≤ c := by
    rw [← hc, hcd, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) hQ)
  -- `R = g (2c) (2c)` dominates `2c`, and `M R ci` dominates `R` and `ci R`
  have hR2 : c * 2 ≤ g * (2 * c) * (c * 2) := Nat.le_mul_of_pos_left _ (Nat.mul_pos h2 (by omega))
  have hRc : c ≤ g * (2 * c) * (c * 2) := le_trans (by omega) hR2
  have hMR : g * (2 * c) * (c * 2) ≤ M * (g * (2 * c) * (c * 2)) * ci := by
    calc g * (2 * c) * (c * 2) = 1 * (g * (2 * c) * (c * 2)) * 1 := by ring
      _ ≤ M * (g * (2 * c) * (c * 2)) * ci := Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc ci * (g * (2 * c) * (c * 2)) = 1 * (g * (2 * c) * (c * 2)) * ci := by ring
      _ ≤ M * (g * (2 * c) * (c * 2)) * ci := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
  · calc M = M * 1 * 1 := by ring
      _ ≤ M * (g * (2 * c) * (c * 2)) * ci :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (by omega) hRc)) h3
  · calc ci * (c * 2) = 1 * (c * 2) * ci := by ring
      _ ≤ M * (g * (2 * c) * (c * 2)) * ci := Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 hR2)
  · exact le_trans hc2 (le_trans hRc hMR)
  · have hgc : C.Q * (2 ^ C.K₂ * 2 ^ C.K₁) ≤ g * (2 * c) :=
      le_trans hc1 (le_trans (by omega) (Nat.le_mul_of_pos_left _ h2))
    calc ci * (c * 2) * C.Q * (2 ^ C.K₂ * 2 ^ C.K₁) = 1 * ((C.Q * (2 ^ C.K₂ * 2 ^ C.K₁)) * (c * 2)) * ci := by
          ring
      _ ≤ M * (g * (2 * c) * (c * 2)) * ci :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ hgc))
  · exact le_trans hc3 (le_trans hRc hMR)

/-- Below the top level, `card (i+1) ≤ 2^D` (`AssembledBit.caps`, `RecordRoot.card_mono`). -/
theorem card_le_D {i : ℕ} (hi : i + 1 ≤ C.J) : card C (i + 1) ≤ 2 ^ AssembledBit.D C := by
  obtain ⟨_, _, _, hR, _⟩ := AssembledBit.caps C
  exact (RecordRoot.card_mono C hi).trans hR

omit [NeZero C.Q] in
theorem D_lt_W : AssembledBit.D C < AssembledBit.W C := by
  show AssembledBit.D C < 11 * AssembledBit.D C + 1
  omega

/-- A number at most `card (i+1)` is below `2^W` (below the top level). -/
theorem lt_W {i x : ℕ} (hi : i + 1 ≤ C.J) (hx : x ≤ card C (i + 1)) : x < 2 ^ AssembledBit.W C :=
  lt_of_le_of_lt (hx.trans (card_le_D C hi)) (Nat.pow_lt_pow_right (by norm_num) (D_lt_W C))

end Bounds

/-! ## One read at working width `W` -/

theorem bits_W {U D M : ℕ} (hD : D < 2 ^ U) (hM : M < 2 ^ U) : FieldRead.bits U D M = U :=
  FieldRead.bits_eq hD hM

theorem fr_gates {U D M : ℕ} (h : FieldRead.bits U D M = U) (base : ℕ) (reg : List ℕ) :
    FieldRead.gates base U D M reg = WiredPhaseQuot.gates base U D reg ++
      RecordRoot.remG (base + (WiredPhaseQuot.gates base U D reg).length) U M
        (WiredPhaseQuot.refs base U D (SignedDivision.width U) reg) := by
  unfold FieldRead.gates FieldRead.quotG FieldRead.quotPins
  rw [h]

theorem fr_pins {U D M : ℕ} (h : FieldRead.bits U D M = U) (base B : ℕ) (reg : List ℕ) :
    FieldRead.pins base U D M B reg = WiredScreen.resize
      (RecordRoot.remPins (base + (WiredPhaseQuot.gates base U D reg).length) U M
        (WiredPhaseQuot.refs base U D (SignedDivision.width U) reg)) B := by
  unfold FieldRead.pins FieldRead.quotG FieldRead.quotPins
  rw [h]

theorem numW_zero : ∀ l : List ℕ, numW (fun _ => (0 : ZMod 2)) l = 0
  | [] => rfl
  | _ :: l => by simp [numW, numW_zero l]

/-- **The remainder's output word is never empty** (its length is `width d`). -/
theorem remPins_ne {base d m : ℕ} (r : List ℕ) (hd : 0 < d) (hm : 0 < m) (hmd : m ≤ 2 ^ d) :
    RecordRoot.remPins base d m r ≠ [] := by
  have key : (RecordRoot.remPins base d m r).length =
      (RecordRoot.remPins 1 d m (List.replicate (SignedDivision.width d) 0)).length := by
    simp [RecordRoot.remPins]
  have hH : Holds (fun _ => (0 : ZMod 2)) (List.replicate (SignedDivision.width d) 0)
      (SignedDivision.width d) ((0 : ℕ) : ℤ) := ⟨by simp, by simp [numW_zero]⟩
  obtain ⟨_, _, hh, _⟩ := RecordRoot.remainder (v := 0) (base := 1) (fun _ => (0 : ZMod 2))
    (List.replicate (SignedDivision.width d) 0) hd hm hmd (Nat.zero_le _) hH
    (fun j hj => by simp at hj; omega)
  intro h
  have e := hh.1
  rw [← key, h] at e
  simp [SignedDivision.width] at e

/-! ## The clamp -/

theorem flat_one (W : ℕ) (l : List ℕ) (hl : l.length = W) :
    RecordTerminalBatch.flat W 1 (fun _ => l) = l := by
  unfold RecordTerminalBatch.flat
  apply List.ext_getElem
  · simp [hl]
  · intro j h1 h2
    simp only [List.getElem_ofFn]
    have hj : j < W := by simpa using h1
    rw [Nat.mod_eq_of_lt hj, List.getD_eq_getElem _ _ (by omega)]

theorem pinT_length (C : Config) (es : ℕ → ℕ) (i b : ℕ) : (pinT C es i b).length = selM C i + 2 := by
  unfold pinT FieldRead.pins; exact WiredScreen.resize_length _ _

/-- **The clamp's gates**: one link at `pos₄` of the target pins and the canonical circuit. -/
theorem clG_eq (C : Config) (es : ℕ → ℕ) (i b : ℕ) :
    clG C es i b = link (pos₄ C es i b) (pinT C es i b)
      (wcirc (selM C i + 2) 1 (letsProg 1 (prog (dim C i) (C.drop (i + 1)) (selM C i)))) := by
  unfold clG
  simp only [Op.jobs, Op.one, List.nil_append, Nat.zero_mul, Nat.add_zero]
  rw [show (clO C i).w = selM C i + 2 from rfl, show (clO C i).arity = 1 from rfl,
    flat_one _ _ (pinT_length C es i b)]
  rfl

/-- **The clamp's output words** (`flagP` at `j = 1`, `idxP` at `j = 2`). -/
theorem clOut_eq (C : Config) (i base j : ℕ) :
    (clO C i).out base j =
      (wout (selM C i + 2) 1 (letsProg 1 (prog (dim C i) (C.drop (i + 1)) (selM C i)))
          (letsReg 1 (prog (dim C i) (C.drop (i + 1)) (selM C i)) j)).map fun t =>
        base + min t (selM C i + 2 +
          (wcirc (selM C i + 2) 1 (letsProg 1 (prog (dim C i) (C.drop (i + 1)) (selM C i)))).length) := by
  unfold Op.out port
  simp only [show (clO C i).arity = 1 from rfl, show (clO C i).w = selM C i + 2 from rfl, Nat.one_mul]
  rfl

theorem sar_neg {a : ℤ} {P : ℤ} (hP : 0 < P) (h1 : -P ≤ a) (h2 : a < 0) : a / P = -1 := by
  have := (Int.ediv_emod_unique (a := a) (b := P) (r := a + P) (q := -1) hP).mpr ⟨by ring, by omega, by omega⟩
  exact this.1

theorem sar_nonneg {a : ℤ} {P : ℤ} (h1 : 0 ≤ a) (h2 : a < P) : a / P = 0 := Int.ediv_eq_zero_of_lt h1 h2

theorem prog_ok (k s M : ℕ) : LetsOK (prog k s M) 1 := by
  intro j hj
  have : j = 0 ∨ j = 1 := by simp [prog] at hj; omega
  rcases this with rfl | rfl <;> simp [prog, fE, rE, aE, WExp.VarsLt]

theorem prog_size (k s M : ℕ) : letsSize (prog k s M) = 29 := rfl

/-- The clamp program's values stay in range (matching `ColumnSelect.clamp` at any input
`u < 2^M`). -/
theorem prog_in (k s M u : ℕ) (hu : u < 2 ^ M) (hks : k + s ≤ 2 ^ M) :
    LetsIn (M + 2) (prog k s M) (fun _ => (u : ℤ)) 1 := by
  have hP : (0:ℤ) < 2 ^ M := by positivity
  have hu' : (u:ℤ) < 2 ^ M := by exact_mod_cast hu
  have hks' : (k:ℤ) + s ≤ 2 ^ M := by exact_mod_cast hks
  have hW : (2:ℤ) ^ (M + 2 - 1) = 2 * 2 ^ M := by rw [show M + 2 - 1 = M + 1 by omega, pow_succ]; ring
  let v : ℕ → ℤ := fun _ => (u:ℤ)
  have s1 : ((u:ℤ) - k) / 2 ^ M = if u < k then -1 else 0 := by
    split_ifs with h
    · exact sar_neg hP (by omega) (by omega)
    · exact sar_nonneg (by omega) (by omega)
  have s2 : ((u:ℤ) - k - s) / 2 ^ M = if u < k + s then -1 else 0 := by
    split_ifs with h
    · exact sar_neg hP (by omega) (by omega)
    · exact sar_nonneg (by omega) (by omega)
  have up (y : ℤ) : Function.update v 1 y 0 = (u:ℤ) := by
    rw [Function.update_of_ne (by omega)]
  have v0 : v 0 = (u:ℤ) := rfl
  show LetsIn (M + 2) (prog k s M) v 1
  by_cases h1 : u < k <;> by_cases h2 : u < k + s <;>
    simp only [prog, LetsIn, fE, rE, aE, WExp.AllIn, WExp.eval, up, v0, and_true, s1, s2, h1, h2, ite_true,
      ite_false] <;> norm_num <;> (repeat' constructor) <;> (try rw [hW]) <;> omega

/-- **The canonical clamp circuit** is well formed over its input word and has at most
`2 + 174 (M+2)^2` gates. -/
theorem clamp_wf (k s M : ℕ) (hks : k + s ≤ 2 ^ M) :
    WF (1 * (M + 2)) (wcirc (M + 2) 1 (letsProg 1 (prog k s M))) ∧
      (wcirc (M + 2) 1 (letsProg 1 (prog k s M))).length ≤ 2 + 174 * (M + 2) ^ 2 := by
  have hW : (2:ℤ) ^ (M + 2 - 1) = 2 * 2 ^ M := by rw [show M + 2 - 1 = M + 1 by omega, pow_succ]; ring
  have hP : (0:ℤ) < 2 ^ M := by positivity
  obtain ⟨cwf, _, clen⟩ := letCirc_spec (W := M + 2) (by omega) (prog_ok k s M) (fun _ => ((0 : ℕ) : ℤ))
    (fun j _ => by unfold InRange; rw [hW]; constructor <;> push_cast <;> linarith)
    (prog_in k s M 0 (by positivity) hks)
  refine ⟨cwf, clen.trans ?_⟩
  rw [prog_size]; nlinarith

/-- Every gate of a well-formed list reads below its end. -/
theorem reads_of_wf {n : ℕ} {gs : List Gt} (h : WF n gs) : ∀ g ∈ gs, g.Reads (n + gs.length) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have := h j hj
  cases hg' : gs[j] with
  | const _ => trivial
  | not a => rw [hg'] at this; exact lt_of_lt_of_le this (by omega)
  | and a c => rw [hg'] at this; exact ⟨lt_of_lt_of_le this.1 (by omega), lt_of_lt_of_le this.2 (by omega)⟩
  | xor a c => rw [hg'] at this; exact ⟨lt_of_lt_of_le this.1 (by omega), lt_of_lt_of_le this.2 (by omega)⟩

/-- The clamp's work word is fixed: `selM` is the size of a number at least `k + s`. -/
theorem ks_le (C : Config) (i : ℕ) : dim C i + C.drop (i + 1) ≤ 2 ^ selM C i := by
  have h := Nat.lt_size_self (Enum.card (TgtT C i) + C.Q + 2 ^ C.K₁)
  have e : Enum.card (TgtT C i) = dim C i + C.drop (i + 1) + C.L := rfl
  have h2 : dim C i + C.drop (i + 1) ≤ Enum.card (TgtT C i) + C.Q + 2 ^ C.K₁ := by
    rw [e]
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  exact le_trans h2 h.le

end W5akF

end RandomSubcubic

end LinearQuerySynthesis
