import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Mach
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootPh
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.RRootBody

set_option autoImplicit false

/-!
* **`rootTab_spec`** (explicit form): `rtP c A₁ A₂` writes `AsmT.rreL pr bb` into `A₁` and `AsmT.rimL pr bb`
 into `A₂` (zero beyond), keeps the registers outside `c … c+15`, the other arrays and the tape, within
 `(16 + 10 pr + (bb - 1)(20 + 7 kk)) · iC (2 pr + bb + 3) Zi`, `kk = 2 + ⌊log₂ (2 pr + 1)⌋`.
* `rootTab_cost`: that is at most `10000 (bb + pr + 1)³ (⌊log₂ (bb + pr + 1)⌋ + 1) cB Zi`.
* **`rootTabW: RootTabW`** with `P = rtP`, `K = 10000`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12nR

open Exec Gen W1jB

theorem Runs.assoc {p q r : Prog} {s s' : St} {c : ℕ} (h : Runs (.seq (.seq p q) r) s s' c) :
    Runs (.seq p (.seq q r)) s s' c := by
  refine ⟨h.1, ?_⟩
  have := h.2
  simp only [run_seq_cost] at this ⊢
  rw [run_seq_val] at this
  omega

/-- The explicit time of the root-table writer. -/
def rtTime (pr bb Zi : ℕ) : ℕ :=
  (16 + 10 * pr + (bb - 1) * (20 + 7 * (2 + Nat.log 2 (2 * pr + 1)))) * iC (2 * pr + bb + 2 + 1) Zi

/-- **The root-table writer, explicit form.** -/
theorem rootTab_spec (c A₁ A₂ Zi : ℕ) (hA : A₁ ≠ A₂) (hZ : c + 16 + A₁ + A₂ < 2 ^ Zi) (pr bb : ℕ) :
    Triple (fun s => s.reg c = pr ∧ s.reg (c + 1) = bb ∧ (∀ i, s.arr A₁ i = 0) ∧ ∀ i, s.arr A₂ i = 0)
      (rtP c A₁ A₂)
      (fun s s' => (∀ i, s'.arr A₁ i = (AsmT.rreL pr bb).getD i 0) ∧
        (∀ i, s'.arr A₂ i = (AsmT.rimL pr bb).getD i 0) ∧
        (∀ j, (j < c ∨ c + 16 ≤ j) → s'.reg j = s.reg j) ∧ (∀ A, A ≠ A₁ → A ≠ A₂ → s'.arr A = s.arr A) ∧
        s'.out = s.out)
      (rtTime pr bb Zi) := by
  intro s ⟨h0, h1, hz1, hz2⟩
  set V := 2 * pr + bb + 2 with hVdef
  have hV : 1 ≤ V := by omega
  have hVV : 2 ^ V ≤ 2 ^ (V + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hF1 : 2 * 2 ^ pr * 2 ^ pr < 2 ^ V := by
    have e : 2 * 2 ^ pr * 2 ^ pr = 2 ^ (2 * pr + 1) := by
      rw [show 2 * pr + 1 = pr + pr + 1 by ring, pow_succ, pow_add]; ring
    rw [e]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hF3 : 2 * pr + 3 < 2 ^ V := by
    have h1' : 2 * pr < 2 ^ (2 * pr) := Nat.lt_two_pow_self
    have e : 2 ^ (2 * pr + 2) = 4 * 2 ^ (2 * pr) := by rw [pow_add]; ring
    have h2' : 2 ^ (2 * pr + 2) ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbb : bb < 2 ^ V :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hc : ∀ i, i ≤ 15 → c + i < 2 ^ Zi := fun i hi => by omega
  have hP1 : 1 ≤ 2 ^ pr := Nat.one_le_two_pow
  have hPV : 2 ^ pr < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- phase 1
  have R1 := ph1_runs c Zi pr V s (by omega) hF1 hF3 h0
  set s1 := s.setReg (c + 2) ((2 ^ pr : ℕ) : ℤ) with hs1
  have s1c : s1.reg c = pr := by rw [hs1, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), h0]
  -- phase 2
  have Ri3 : Runs (.ins (.op .add (.reg (c + 7)) (.reg c) (.reg c))) s1 (s1.setReg (c + 7) ((2 * pr : ℕ) : ℤ))
      (iC (V + 1) Zi) :=
    op_rr' .add (c + 7) c c s1 _ (by show s1.reg c + s1.reg c = _; rw [s1c]; push_cast; ring)
      (hc 7 (by norm_num)) (hc 0 (by norm_num)) (hc 0 (by norm_num))
      (by rw [s1c]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega)) (by rw [s1c]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
      (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
  set s2a := s1.setReg (c + 7) ((2 * pr : ℕ) : ℤ) with hs2a
  have Ri4 : Runs (.ins (.op .add (.reg (c + 7)) (.reg (c + 7)) (.imm 1))) s2a
      (s2a.setReg (c + 7) ((2 * pr + 1 : ℕ) : ℤ)) (iC (V + 1) Zi) :=
    op_ri' .add (c + 7) (c + 7) 1 s2a _
      (by show s2a.reg (c + 7) + 1 = _; rw [hs2a, setReg_reg_self]; push_cast; ring)
      (hc 7 (by norm_num)) (hc 7 (by norm_num)) (by rw [hs2a, setReg_reg_self]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
      (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 1) (by omega)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
  set s2b := s2a.setReg (c + 7) ((2 * pr + 1 : ℕ) : ℤ) with hs2b
  have Ri5 : Runs (.ins (.mov (.reg (c + 8)) (.reg (c + 7)))) s2b (s2b.setReg (c + 8) ((2 * pr + 1 : ℕ) : ℤ))
      (iC (V + 1) Zi) :=
    mov_rr' (c + 8) (c + 7) s2b _ (by rw [hs2b, setReg_reg_self]) (hc 8 (by norm_num)) (hc 7 (by norm_num))
      (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
  set s2c := s2b.setReg (c + 8) ((2 * pr + 1 : ℕ) : ℤ) with hs2c
  have Ri6 : Runs (.ins (.mov (.reg (c + 3)) (.imm 2))) s2c (s2c.setReg (c + 3) 2) (iC (V + 1) Zi) :=
    mov_ri' (c + 3) 2 s2c _ rfl (hc 3 (by norm_num)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 2) (by omega))
  set s2d := s2c.setReg (c + 3) 2 with hs2d
  have s2d7 : s2d.reg (c + 7) = ((2 * pr + 1 : ℕ) : ℤ) := by
    rw [hs2d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hs2c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hs2b, setReg_reg_self]
  have s2d8 : s2d.reg (c + 8) = ((2 * pr + 1 : ℕ) : ℤ) := by
    rw [hs2d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hs2c, setReg_reg_self]
  have s2d3 : s2d.reg (c + 3) = 2 := by rw [hs2d, setReg_reg_self]
  have s2dfr : ∀ r, r ≠ c + 2 → r ≠ c + 3 → r ≠ c + 7 → r ≠ c + 8 → s2d.reg r = s.reg r := by
    intro r n2 n3 n7 n8
    rw [hs2d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n3, hs2c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n8, hs2b, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n7, hs2a,
      _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n7, hs1, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n2]
  have s2d2 : s2d.reg (c + 2) = ((2 ^ pr : ℕ) : ℤ) := by
    rw [hs2d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hs2c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hs2b,
      _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hs2a, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hs1, setReg_reg_self]
  obtain ⟨u2, R2, u23, u2fr, u2arr, u2out⟩ := lg_runs c Zi pr V s2d (by omega) hF3 s2d7 s2d8 s2d3
  have u21 : u2.reg (c + 1) = bb := by
    rw [u2fr _ (by omega) (by omega) (by omega), s2dfr _ (by omega) (by omega) (by omega) (by omega), h1]
  have u22 : u2.reg (c + 2) = ((2 ^ pr : ℕ) : ℤ) := by rw [u2fr _ (by omega) (by omega) (by omega), s2d2]
  have u2frs : ∀ r, (r < c ∨ c + 16 ≤ r) → u2.reg r = s.reg r := by
    intro r hr
    rw [u2fr _ (by omega) (by omega) (by omega), s2dfr _ (by omega) (by omega) (by omega) (by omega)]
  have u2arrs : u2.arr = s.arr := u2arr
  have u2outs : u2.out = s.out := u2out
  -- phase 3: the initial values
  have Ri8 : Runs (.ins (.mov (.reg (c + 4)) (.imm 0))) u2 (u2.setReg (c + 4) ((rC (2 ^ pr) 0).1 : ℤ)) (iC (V + 1) Zi) :=
    mov_ri' (c + 4) 0 u2 _ rfl (hc 4 (by norm_num)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 0) (by omega))
  set u3a := u2.setReg (c + 4) ((rC (2 ^ pr) 0).1 : ℤ) with hu3a
  have hr0 : ((rC (2 ^ pr) 0).2 : ℤ) = ((2 ^ pr : ℕ) : ℤ) := rfl
  have Ri9 : Runs (.ins (.mov (.reg (c + 5)) (.reg (c + 2)))) u3a (u3a.setReg (c + 5) ((rC (2 ^ pr) 0).2 : ℤ)) (iC (V + 1) Zi) :=
    mov_rr' (c + 5) (c + 2) u3a _ (by rw [hr0, hu3a, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), u22])
      (hc 5 (by norm_num)) (hc 2 (by norm_num)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 2 ^ pr) (by omega))
  set u3b := u3a.setReg (c + 5) ((rC (2 ^ pr) 0).2 : ℤ) with hu3b
  have Ri10 : Runs (.ins (.mov (.reg (c + 6)) (.imm 0))) u3b (u3b.setReg (c + 6) (((bb - 1) - (bb - 1) : ℕ) : ℤ)) (iC (V + 1) Zi) :=
    mov_ri' (c + 6) 0 u3b _ (by simp) (hc 6 (by norm_num)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 0) (by omega))
  set u3c := u3b.setReg (c + 6) (((bb - 1) - (bb - 1) : ℕ) : ℤ) with hu3c
  have Ri11 : Runs (.ins (.op .monus (.reg (c + 7)) (.reg (c + 1)) (.imm 1))) u3c
      (u3c.setReg (c + 7) ((bb - 1 : ℕ) : ℤ)) (iC (V + 1) Zi) :=
    op_ri' .monus (c + 7) (c + 1) 1 u3c _
      (by
        show max (u3c.reg (c + 1) - 1) 0 = _
        rw [hu3c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3b, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3a,
          _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), u21]
        exact _root_.LinearQuerySynthesis.IBC.W1x.max_sub_zero bb 1)
      (hc 7 (by norm_num)) (hc 1 (by norm_num))
      (by rw [hu3c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3b, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3a,
          _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), u21]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hbb)
      (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 1) (by omega)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
  set u3d := u3c.setReg (c + 7) ((bb - 1 : ℕ) : ℤ) with hu3d
  -- phase 3: the loop
  let I : ℕ → St → Prop := fun i u => i ≤ (bb - 1) ∧ u.reg (c + 2) = ((2 ^ pr : ℕ) : ℤ) ∧ u.reg (c + 3) = ((2 + Nat.log 2 (2 * pr + 1) : ℕ) : ℤ) ∧
    u.reg (c + 4) = ((rC (2 ^ pr) ((bb - 1) - i)).1 : ℤ) ∧ u.reg (c + 5) = ((rC (2 ^ pr) ((bb - 1) - i)).2 : ℤ) ∧
    u.reg (c + 6) = (((bb - 1) - i : ℕ) : ℤ) ∧
    (∀ i', u.arr A₁ i' = if i' < (bb - 1) - i then ((rC (2 ^ pr) (i' + 1)).1 : ℤ) else 0) ∧
    (∀ i', u.arr A₂ i' = if i' < (bb - 1) - i then ((rC (2 ^ pr) (i' + 1)).2 : ℤ) else 0) ∧
    (∀ r, (r < c ∨ c + 16 ≤ r) → u.reg r = s.reg r) ∧ (∀ A, A ≠ A₁ → A ≠ A₂ → u.arr A = s.arr A) ∧
    u.out = s.out
  have hstep : ∀ i u, I (i + 1) u → I i ((rtBody c A₁ A₂).run u).val ∧
      ((rtBody c A₁ A₂).run u).cost ≤ 12 * iC (V + 1) Zi + ((2 + Nat.log 2 (2 * pr + 1)) + 1) * (7 * iC (V + 1) Zi) := by
    intro i u ⟨hi, v2, v3, v4, v5, v6, va1, va2, vfr, vA, vo⟩
    have hji : (bb - 1) - i = (bb - 1) - (i + 1) + 1 := by omega
    obtain ⟨u', ⟨e1, e2⟩, w2, w3, w4, w5, w6, wa1, wa2, wfr, wA, wo⟩ :=
      rtBody_runs c A₁ A₂ Zi pr V ((bb - 1) - (i + 1)) u hA hZ hV hF1 hF3 (by omega) v2 v3 v4 v5 v6
    rw [e1]
    refine ⟨⟨by omega, w2, w3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e2⟩
    · rw [w4, hji]
    · rw [w5, hji]
    · rw [w6, hji]
    · intro i'
      rw [wa1, va1, hji]
      by_cases h : i' = (bb - 1) - (i + 1)
      · subst h; simp
      · by_cases h' : i' < (bb - 1) - (i + 1)
        · have h'' : i' < (bb - 1) - (i + 1) + 1 := by omega
          simp only [h, h', h'', ↓reduceIte]
        · have h'' : ¬ i' < (bb - 1) - (i + 1) + 1 := by omega
          simp only [h, h', h'', ↓reduceIte]
    · intro i'
      rw [wa2, va2, hji]
      by_cases h : i' = (bb - 1) - (i + 1)
      · subst h; simp
      · by_cases h' : i' < (bb - 1) - (i + 1)
        · have h'' : i' < (bb - 1) - (i + 1) + 1 := by omega
          simp only [h, h', h'', ↓reduceIte]
        · have h'' : ¬ i' < (bb - 1) - (i + 1) + 1 := by omega
          simp only [h, h', h'', ↓reduceIte]
    · intro r hr; rw [wfr r hr, vfr r hr]
    · intro A n1 n2; rw [wA A n1 n2, vA A n1 n2]
    · rw [wo, vo]
  have hI0 : I (bb - 1) u3d := by
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu3d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3b,
        _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3a, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), u22]
    · rw [hu3d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3b,
        _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3a, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), u23]
    · rw [hu3d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3b,
        _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3a, setReg_reg_self, Nat.sub_self]
    · rw [hu3d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3b, setReg_reg_self,
        Nat.sub_self]
    · rw [hu3d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3c, setReg_reg_self]
    · intro i'
      show u2.arr A₁ i' = _
      rw [u2arrs, hz1, Nat.sub_self]; simp
    · intro i'
      show u2.arr A₂ i' = _
      rw [u2arrs, hz2, Nat.sub_self]; simp
    · intro r hr
      rw [hu3d, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3c, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3b,
        _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu3a, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), u2frs r hr]
    · intro A _ _
      show u2.arr A = s.arr A
      rw [u2arrs]
    · exact u2outs
  have u3d7 : u3d.reg (c + 7) = ((bb - 1 : ℕ) : ℤ) := by rw [hu3d, setReg_reg_self]
  obtain ⟨⟨_, _, _, _, _, _, fa1, fa2, ffr, fA, fo⟩, fcost⟩ :=
    _root_.LinearQuerySynthesis.IBC.W1x.rep_rule (c + 7) (rtBody c A₁ A₂) u3d (bb - 1) u3d7 I (12 * iC (V + 1) Zi + ((2 + Nat.log 2 (2 * pr + 1)) + 1) * (7 * iC (V + 1) Zi)) hstep hI0
  have R3 : Runs (.rep (.reg (c + 7)) (rtBody c A₁ A₂)) u3d ((Prog.rep (.reg (c + 7)) (rtBody c A₁ A₂)).run u3d).val
      (iC (V + 1) Zi + (bb - 1) * (13 * iC (V + 1) Zi + ((2 + Nat.log 2 (2 * pr + 1)) + 1) * (7 * iC (V + 1) Zi))) := by
    refine ⟨rfl, fcost.trans ?_⟩
    have a1 : acc (c + 7) ((bb - 1 : ℕ) : ℤ) + 1 ≤ iC (V + 1) Zi := acc_le_iC (hc 7 (by norm_num)) (by omega)
    have a2 : cN (bb - 1) 1 ≤ iC (V + 1) Zi := cN_le_iC Zi (by omega)
    have a3 : (bb - 1) * (cN (bb - 1) 1 + (12 * iC (V + 1) Zi + ((2 + Nat.log 2 (2 * pr + 1)) + 1) * (7 * iC (V + 1) Zi))) ≤ (bb - 1) * (13 * iC (V + 1) Zi + ((2 + Nat.log 2 (2 * pr + 1)) + 1) * (7 * iC (V + 1) Zi)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- the whole run
  have R : Runs (rtP c A₁ A₂) s ((Prog.rep (.reg (c + 7)) (rtBody c A₁ A₂)).run u3d).val
      ((2 * pr + 2) * iC (V + 1) Zi + (iC (V + 1) Zi + (iC (V + 1) Zi + (iC (V + 1) Zi + (iC (V + 1) Zi + ((iC (V + 1) Zi + (2 * pr + 1) * (4 * iC (V + 1) Zi)) +
        (iC (V + 1) Zi + (iC (V + 1) Zi + (iC (V + 1) Zi + (iC (V + 1) Zi + ((iC (V + 1) Zi + (bb - 1) * (13 * iC (V + 1) Zi + ((2 + Nat.log 2 (2 * pr + 1)) + 1) * (7 * iC (V + 1) Zi))) + 0))))))))))) :=
    Runs.assoc (R1.seq (Ri3.seq (Ri4.seq (Ri5.seq (Ri6.seq (R2.seq (Ri8.seq (Ri9.seq (Ri10.seq
      (Ri11.seq (R3.seq (Runs.skip _))))))))))))
  rw [R.1]
  refine ⟨⟨?_, ?_, ffr, fA, fo⟩, R.2.trans ?_⟩
  · intro i; rw [fa1, Nat.sub_zero, rreL_getD]
  · intro i; rw [fa2, Nat.sub_zero, rimL_getD]
  · show _ ≤ (16 + 10 * pr + (bb - 1) * (20 + 7 * (2 + Nat.log 2 (2 * pr + 1)))) * iC (V + 1) Zi
    have e1 : (2 * pr + 2) * iC (V + 1) Zi = 2 * (pr * iC (V + 1) Zi) + 2 * iC (V + 1) Zi := by ring
    have e2 : (2 * pr + 1) * (4 * iC (V + 1) Zi) = 8 * (pr * iC (V + 1) Zi) + 4 * iC (V + 1) Zi := by ring
    have e3 : (bb - 1) * (13 * iC (V + 1) Zi + ((2 + Nat.log 2 (2 * pr + 1)) + 1) * (7 * iC (V + 1) Zi)) = (bb - 1) * ((20 + 7 * (2 + Nat.log 2 (2 * pr + 1))) * iC (V + 1) Zi) := by ring
    have e4 : (16 + 10 * pr + (bb - 1) * (20 + 7 * (2 + Nat.log 2 (2 * pr + 1)))) * iC (V + 1) Zi = 16 * iC (V + 1) Zi + 10 * (pr * iC (V + 1) Zi) + (bb - 1) * ((20 + 7 * (2 + Nat.log 2 (2 * pr + 1))) * iC (V + 1) Zi) := by
      ring
    omega

/-- **The explicit time is within the target bound** `10000 (bb + pr + 1)³ (⌊log₂ (bb + pr + 1)⌋ + 1) cB Zi`. -/
theorem rootTab_cost (pr bb Zi : ℕ) :
    rtTime pr bb Zi ≤ 10000 * ((bb + pr + 1) ^ 3 * (Nat.log 2 (bb + pr + 1) + 1)) * cB Zi := by
  set m := bb + pr + 1 with hm
  set l := Nat.log 2 m + 1 with hl
  have hm1 : 1 ≤ m := by omega
  have hl1 : 1 ≤ l := by omega
  have hlog : Nat.log 2 (2 * pr + 1) ≤ Nat.log 2 m + 1 := by
    have h1 : Nat.log 2 (2 * pr + 1) ≤ Nat.log 2 (m * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base (by norm_num) (by omega)] at h1
    exact h1
  have hb1 : (bb - 1) * (20 + 7 * (2 + Nat.log 2 (2 * pr + 1))) ≤ m * (34 + 7 * l) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hml : m ≤ m * l := Nat.le_mul_of_pos_right m (by omega)
  have hbr : 16 + 10 * pr + (bb - 1) * (20 + 7 * (2 + Nat.log 2 (2 * pr + 1))) ≤ 67 * (m * l) := by
    have e : m * (34 + 7 * l) = 34 * m + 7 * (m * l) := by ring
    omega
  have hQ : iC (2 * pr + bb + 2 + 1) Zi ≤ 128 * (m ^ 2 * cB Zi) := by
    unfold iC iQ
    have h1 : 2 * pr + bb + 2 + 1 + 1 ≤ 4 * m := by omega
    have h2 : (2 * pr + bb + 2 + 1 + 1) ^ 2 ≤ (4 * m) ^ 2 := Nat.pow_le_pow_left h1 2
    have e : 8 * ((4 * m) ^ 2 * cB Zi) = 128 * (m ^ 2 * cB Zi) := by ring
    rw [← e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
  unfold rtTime
  calc (16 + 10 * pr + (bb - 1) * (20 + 7 * (2 + Nat.log 2 (2 * pr + 1)))) * iC (2 * pr + bb + 2 + 1) Zi
      ≤ (67 * (m * l)) * (128 * (m ^ 2 * cB Zi)) := Nat.mul_le_mul hbr hQ
    _ = 8576 * (m ^ 3 * l) * cB Zi := by ring
    _ ≤ 10000 * (m ^ 3 * l) * cB Zi := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; norm_num

/--  **`RootTabW`**, with `P = rtP` and `K = 10000`. -/
theorem rootTabW : RootTabW := by
  refine ⟨rtP, 10000, fun c A₁ A₂ Zi hA hZ pr bb => ?_⟩
  intro s hs
  obtain ⟨h1, h2⟩ := rootTab_spec c A₁ A₂ Zi hA hZ pr bb s hs
  exact ⟨h1, h2.trans (rootTab_cost pr bb Zi)⟩

end W12nR

end IBC

end LinearQuerySynthesis

