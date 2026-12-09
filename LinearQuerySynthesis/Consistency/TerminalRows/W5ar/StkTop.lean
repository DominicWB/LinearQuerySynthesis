import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.StkTail
set_option autoImplicit false

/-! Supporting definitions and lemmas (`topR0`, `topR0_rev`, `encCirc_stack`, `clog_le`, `x_le`, `pows_length`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace E3

open IBC IBC.LP TW5 ConnTwin TwinRC RecordTerminalFront

/-- The stack's parameters, newest first. -/
def topR0 (C : OracleRecords.Config) (es : ℕ → ℕ) (base z o q₁ q₂ aP aT nT aN nN : ℕ) : List ℤ :=
  [(nN : ℤ), (aN : ℤ), (nT : ℤ), (aT : ℤ), (aP : ℤ), (q₂ : ℤ), (q₁ : ℤ), (o : ℤ), (z : ℤ), (base : ℤ),
    (AssembledBit.W C : ℤ), (es 0 : ℤ), (C.Bbits : ℤ), (C.prec : ℤ), (C.K₂ : ℤ), (C.K₁ : ℤ), (C.Q : ℤ), (C.L : ℤ),
    (C.d₀ : ℤ)]

theorem topR0_rev (C : OracleRecords.Config) (es : ℕ → ℕ) (base z o q₁ q₂ aP aT nT aN nN : ℕ) :
    (topR0 C es base z o q₁ q₂ aP aT nT aN nN).reverse =
      termArgs C es ++ [(base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ), (q₂ : ℤ), (aP : ℤ), (aT : ℤ), (nT : ℤ), (aN : ℤ),
        (nN : ℤ)] := rfl

theorem encCirc_stack (s : Params) (a K₁ K₂ base z o q₁ q₂ : ℕ) (ps : ℕ → List ℕ) (T lb : List ℕ) :
    encCirc (RecordTerminalStack.circuit s a K₁ K₂ base z o q₁ q₂ ps T lb) =
      encGtL (s.gates base ps) ++ encCirc (RecordTerminalPort.connector s.d a s.Q (2 ^ s.b) K₁ K₂
        (base + (s.gates base ps).length) z o q₁ q₂ T lb (s.F base) (s.A base)) := by
  simp only [encCirc, RecordTerminalStack.circuit, encGtL_append, List.append_assoc]

/-! ### Arithmetic of the configuration (under `Q = 2^prec`) -/

theorem clog_le (C : OracleRecords.Config) (hQ : C.Q = 2 ^ C.prec) :
    Nat.clog 2 (2 * (C.d₀ + 1) * (C.Q + 1)) ≤ C.d₀ + C.prec + 2 := by
  apply Nat.clog_le_of_le_pow
  have h1 : C.d₀ < 2 ^ C.d₀ := Nat.lt_two_pow_self
  have h2 : C.Q + 1 ≤ 2 * 2 ^ C.prec := by rw [hQ]; have := Nat.one_le_two_pow (n := C.prec); omega
  calc 2 * (C.d₀ + 1) * (C.Q + 1) ≤ 2 * 2 ^ C.d₀ * (2 * 2 ^ C.prec) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) h2
    _ = 2 ^ (C.d₀ + C.prec + 2) := by ring

theorem x_le (C : OracleRecords.Config) (hQ : C.Q = 2 ^ C.prec) :
    2 * (C.d₀ + 1) * (C.Q + 1) ≤ 2 ^ (C.d₀ + C.prec + C.Bbits + 2) := by
  have h1 : C.d₀ < 2 ^ C.d₀ := Nat.lt_two_pow_self
  have h2 : C.Q + 1 ≤ 2 * 2 ^ C.prec := by rw [hQ]; have := Nat.one_le_two_pow (n := C.prec); omega
  calc 2 * (C.d₀ + 1) * (C.Q + 1) ≤ 2 * 2 ^ C.d₀ * (2 * 2 ^ C.prec) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) h2
    _ = 2 ^ (C.d₀ + C.prec + 2) := by ring
    _ ≤ 2 ^ (C.d₀ + C.prec + C.Bbits + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem pows_length (N : ℕ) : (encL ((List.range (N + 1)).map (2 ^ ·))).length = N + 1 := by
  simp [encL]

/-- The number of powers of two `topP` writes, minus one. -/
abbrev Nn (C : OracleRecords.Config) : ℕ := C.d₀ + C.prec + C.Bbits + 2

/-- The argument of `clog₂` in the field exponent. -/
abbrev xv (C : OracleRecords.Config) : ℕ := 2 * (C.d₀ + 1) * (C.Q + 1)

/-- The powers of two on the heap. -/
abbrev VP (C : OracleRecords.Config) : List ℤ := encL ((List.range (Nn C + 1)).map (2 ^ ·))

/-- The marks counting `clog₂ (xv C)`. -/
abbrev VM (C : OracleRecords.Config) : List ℤ :=
  (List.range (Nn C)).flatMap fun i => if 2 ^ i < xv C then [(0 : ℤ)] else []

/-- A common bound of the scalars `topP` computes. -/
abbrev VV (C : OracleRecords.Config) (es : ℕ → ℕ) : ℕ :=
  2 ^ Nn C + 32 * ((termSize C es + 1) * (termSize C es + 1))

theorem vv_size (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) :
    (VV C es).size ≤ 3 * (termSize C es + 1) + 6 := by
  have hts : termSize C es = C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 +
    AssembledBit.W C := rfl
  have hQs : C.Q.size = C.prec + 1 := by rw [hQ]; exact Nat.size_pow
  set T := termSize C es + 1 with hT
  have hNT : Nn C ≤ T := by simp only [Nn]; omega
  apply Nat.size_le.2
  have h1 : T < 2 ^ T := Nat.lt_two_pow_self
  have h2 : 2 ^ Nn C ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hNT
  have h3 : T * T ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul h1.le h1.le
  have h4 : 2 ^ (3 * T + 6) = 64 * (2 ^ T * 2 ^ T * 2 ^ T) := by ring
  generalize 2 ^ T = u at h1 h2 h3 h4
  have hu : 1 ≤ u := by omega
  have h5 : u ≤ u * u := Nat.le_mul_self u
  have h6 : u * u ≤ u * u * u := Nat.le_mul_of_pos_right _ (by omega)
  show 2 ^ Nn C + 32 * (T * T) < 2 ^ (3 * T + 6)
  omega

theorem front_le (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) :
    frontSize (RecordTerminalLeaf.prm C es) + (es 0 + 4) + 1 ≤ 64 * (termSize C es + 1) := by
  have hts : termSize C es = C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 +
    AssembledBit.W C := rfl
  have hQs : C.Q.size = C.prec + 1 := by rw [hQ]; exact Nat.size_pow
  have hcl := clog_le C hQ
  show C.d₀ + C.Q.size + es 0 + (es 0 + 3) + C.prec + C.Bbits +
    (C.K₁ + C.K₂ + C.Bbits + Nat.clog 2 (2 * (C.d₀ + 1) * (C.Q + 1)) + 1 + 2 * (es 0 + 3) + 4) + 1 +
    (es 0 + 4) + 1 ≤ _
  omega

theorem pb_le (C : OracleRecords.Config) (es : ℕ → ℕ) :
    (C.prec + 3) * (C.Bbits + 1) ≤ 4 * ((termSize C es + 1) * (termSize C es + 1)) := by
  have hts : termSize C es = C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 +
    AssembledBit.W C := rfl
  calc (C.prec + 3) * (C.Bbits + 1) ≤ (4 * (termSize C es + 1)) * (termSize C es + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem conn_le (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) (nT nN : ℕ)
    (hT : nT = RecordTerminalLeaf.idxW C) (hN : nN = RecordTerminalLeaf.idxW C) :
    connSize (RecordTerminalLeaf.prm C es).d (RecordTerminalLeaf.fexp C) (RecordTerminalLeaf.prm C es).Q
      (2 ^ C.Bbits) C.K₁ C.K₂ nT nN (RecordTerminalLeaf.prm C es).wf
      (WiredTerminalPhase.width (RecordTerminalLeaf.prm C es).M (RecordTerminalLeaf.prm C es).prec
        (RecordTerminalLeaf.prm C es).b) ≤ 1024 * ((termSize C es + 1) * (termSize C es + 1)) := by
  have hts : termSize C es = C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 +
    AssembledBit.W C := rfl
  have hQs : C.Q.size = C.prec + 1 := by rw [hQ]; exact Nat.size_pow
  have hBs : (2 ^ C.Bbits).size = C.Bbits + 1 := Nat.size_pow
  have hcl : Nat.clog 2 (xv C) ≤ C.d₀ + C.prec + 2 := clog_le C hQ
  have hpb := pb_le C es
  have hTT : termSize C es + 1 ≤ (termSize C es + 1) * (termSize C es + 1) := Nat.le_mul_self _
  have e1 : connSize (RecordTerminalLeaf.prm C es).d (RecordTerminalLeaf.fexp C) (RecordTerminalLeaf.prm C es).Q
      (2 ^ C.Bbits) C.K₁ C.K₂ nT nN (RecordTerminalLeaf.prm C es).wf
      (WiredTerminalPhase.width (RecordTerminalLeaf.prm C es).M (RecordTerminalLeaf.prm C es).prec
        (RecordTerminalLeaf.prm C es).b) = C.d₀ + RecordTerminalLeaf.fexp C + C.Q.size + (2 ^ C.Bbits).size +
      C.K₁ + C.K₂ + nT + nN + RecordTerminalLeaf.floorW C es + WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits + 1 :=
    rfl
  have e2 : RecordTerminalLeaf.idxW C = (RecordTerminalLeaf.fexp C + 2) * 40 + 2 := rfl
  have e3 : RecordTerminalLeaf.fexp C = C.K₁ + C.K₂ + C.Bbits + Nat.clog 2 (xv C) + 1 := rfl
  have e4 : RecordTerminalLeaf.floorW C es = RecordTerminalLeaf.fexp C + 2 * (es 0 + 3) + 4 := rfl
  have e5 : WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits =
    2 * (es 0 + 3) + (C.prec + 3) * (C.Bbits + 1) + 10 := rfl
  rw [e1]
  omega

theorem dwf_le (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) :
    ((RecordTerminalLeaf.prm C es).d + 1) * (RecordTerminalLeaf.prm C es).wf ≤
      64 * ((termSize C es + 1) * (termSize C es + 1)) := by
  have hts : termSize C es = C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 +
    AssembledBit.W C := rfl
  have hQs : C.Q.size = C.prec + 1 := by rw [hQ]; exact Nat.size_pow
  have hcl := clog_le C hQ
  calc ((RecordTerminalLeaf.prm C es).d + 1) * (RecordTerminalLeaf.prm C es).wf ≤
        (termSize C es + 1) * (64 * (termSize C es + 1)) := by
        apply Nat.mul_le_mul
        · show C.d₀ + 1 ≤ _; omega
        · show C.K₁ + C.K₂ + C.Bbits + Nat.clog 2 (2 * (C.d₀ + 1) * (C.Q + 1)) + 1 + 2 * (es 0 + 3) + 4 ≤ _
          omega
    _ = _ := by ring

theorem dwA_le (C : OracleRecords.Config) (es : ℕ → ℕ) :
    (RecordTerminalLeaf.prm C es).d * WiredTerminalPhase.width (RecordTerminalLeaf.prm C es).M
      (RecordTerminalLeaf.prm C es).prec (RecordTerminalLeaf.prm C es).b ≤
      64 * ((termSize C es + 1) * (termSize C es + 1) * (termSize C es + 1)) := by
  have hts : termSize C es = C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 +
    AssembledBit.W C := rfl
  have hpb := pb_le C es
  have hTT : termSize C es + 1 ≤ (termSize C es + 1) * (termSize C es + 1) := Nat.le_mul_self _
  calc (RecordTerminalLeaf.prm C es).d * WiredTerminalPhase.width (RecordTerminalLeaf.prm C es).M
        (RecordTerminalLeaf.prm C es).prec (RecordTerminalLeaf.prm C es).b ≤
        (termSize C es + 1) * (64 * ((termSize C es + 1) * (termSize C es + 1))) := by
        apply Nat.mul_le_mul
        · show C.d₀ ≤ _; omega
        · show 2 * (es 0 + 3) + (C.prec + 3) * (C.Bbits + 1) + 10 ≤ _
          omega
    _ = _ := by ring

theorem pow8_le (x T : ℕ) (h : x ≤ 64 * T) (hT : 1 ≤ T) : x ^ 8 ≤ 2 ^ 48 * T ^ 12 := by
  calc x ^ 8 ≤ (64 * T) ^ 8 := Nat.pow_le_pow_left h 8
    _ = 2 ^ 48 * T ^ 8 := by ring
    _ ≤ 2 ^ 48 * T ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by norm_num))

theorem pow6_le (x T : ℕ) (h : x ≤ 1024 * (T * T)) : x ^ 6 ≤ 2 ^ 60 * T ^ 12 := by
  calc x ^ 6 ≤ (1024 * (T * T)) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ 60 * T ^ 12 := by ring

theorem mul_le_AP {Ci A x k P : ℕ} (hC : Ci ≤ A) (h : x ≤ k * P) : Ci * x ≤ k * (A * P) :=
  calc Ci * x ≤ A * (k * P) := Nat.mul_le_mul hC h
    _ = k * (A * P) := by ring

/-! ### The stack twin, for every instance -/

theorem top_twin {σ : Sig} {e : ℕ} (he : 1 ≤ e)
    (hσ : ∀ (C : OracleRecords.Config) (es : ℕ → ℕ), C.Q = 2 ^ C.prec →
      σ C.d₀ (RecordTerminalLeaf.fexp C) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ (RecordTerminalLeaf.idxW C)
        (RecordTerminalLeaf.idxW C) (RecordTerminalLeaf.floorW C es)
        (WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits) ≤ 2 ^ 20 * (termSize C es + 1) ^ e)
    {TF TFF TFA TC : LProg} {CF CFF CFA CC : ℕ}
    (hF : FrontSpec TF CF) (hFF : FrontFSpec TFF CFF) (hFA : FrontASpec TFA CFA) (hC : ConnSpec σ TC CC)
    (C : OracleRecords.Config) (es : ℕ → ℕ) (base z o q₁ q₂ : ℕ) (ps : ℕ → List ℕ) (Ts Ns : List ℕ)
    (aP aT aN : ℕ) (hQ : C.Q = 2 ^ C.prec) (hps : ∀ i < 2 * C.d₀, (ps i).length = es 0 + 4)
    (hTs : Ts.length = RecordTerminalLeaf.idxW C) (hNs : Ns.length = RecordTerminalLeaf.idxW C) :
    IsTwin (topP TF TFF TFA TC) 19 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ),
          (q₂ : ℤ), (aP : ℤ), (aT : ℤ), (Ts.length : ℤ), (aN : ℤ), (Ns.length : ℤ)] ∧
        HeapAt m aP (encWords (2 * C.d₀) ps) ∧ HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns))
      (fun _ _ => encCirc (RecordTerminalStack.circuit (RecordTerminalLeaf.prm C es)
        (RecordTerminalLeaf.fexp C) C.K₁ C.K₂ base z o q₁ q₂ ps Ts Ns))
      (fun _ => 2 ^ 70 * (CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ 12)
      (fun _ => (base + 2 ^ 70 * (CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ 12).size +
        2 ^ 70 * (CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ e) := by
  -- facts for the value bounds
  have hN : Nn C = C.d₀ + C.prec + C.Bbits + 2 := rfl
  have hts : termSize C es = C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 +
    AssembledBit.W C := rfl
  have hQs : C.Q.size = C.prec + 1 := by rw [hQ]; exact Nat.size_pow
  have hTT : termSize C es + 1 ≤ (termSize C es + 1) * (termSize C es + 1) := Nat.le_mul_self _
  have hVV : VV C es = 2 ^ Nn C + 32 * ((termSize C es + 1) * (termSize C es + 1)) := rfl
  have hx : xv C ≤ 2 ^ Nn C := x_le C hQ
  have hxv : xv C = 2 * ((C.d₀ + 1) * (C.Q + 1)) := by simp only [xv]; ring
  have hd1 : C.d₀ + 1 ≤ (C.d₀ + 1) * (C.Q + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hq1 : C.Q + 1 ≤ (C.d₀ + 1) * (C.Q + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hfexp : RecordTerminalLeaf.fexp C = C.K₁ + C.K₂ + C.Bbits + Nat.clog 2 (xv C) + 1 := rfl
  have hcl : Nat.clog 2 (xv C) ≤ C.d₀ + C.prec + 2 := clog_le C hQ
  have hfW : RecordTerminalLeaf.floorW C es = RecordTerminalLeaf.fexp C + 2 * (es 0 + 3) + 4 := rfl
  have hwA : WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits =
    2 * (es 0 + 3) + (C.prec + 3) * (C.Bbits + 1) + 10 := rfl
  have hpb := pb_le C es
  have hVM : (VM C).length = Nat.clog 2 (xv C) := marks_length _ _ (by omega)
  have hVP : (VP C).length = Nn C + 1 := pows_length _
  have hH0 := tailH_hm (RecordTerminalLeaf.prm C es) aP aT aN ps Ts Ns
  have ht := tail_twin hF hFF hFA hC (RecordTerminalLeaf.prm C es) base (es 0 + 4) aP (RecordTerminalLeaf.fexp C)
    (2 ^ C.Bbits) C.K₁ C.K₂ z o q₁ q₂ aT aN ps Ts Ns hps
  -- level 48: the tail
  have h48 : ∀ aw am : ℕ, IsTwin ((tailP TF TFF TFA TC).call 23 48 [av 0, av 2, av 7, av 19, av 5, av 6, av 40,
      av 9, av 20, av 14, av 37, av 42, av 3, av 4, av 10, av 11, av 12, av 13, av 15, av 16, av 17, av 18, av 47]) 48
      (Pin (((WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits : ℕ) : ℤ) ::
        ((2 * (es 0 + 3) + (C.prec + 3) * (C.Bbits + 1) : ℕ) : ℤ) ::
        (((C.prec + 3) * (C.Bbits + 1) : ℕ) : ℤ) :: ((C.Bbits + 1 : ℕ) : ℤ) :: ((C.prec + 3 : ℕ) : ℤ) ::
        ((2 ^ C.Bbits : ℕ) : ℤ) :: ((aw + C.Bbits : ℕ) : ℤ) :: ((RecordTerminalLeaf.floorW C es : ℕ) : ℤ) ::
        ((RecordTerminalLeaf.fexp C + 2 * (es 0 + 3) : ℕ) : ℤ) :: ((2 * (es 0 + 3) : ℕ) : ℤ) ::
        ((RecordTerminalLeaf.fexp C : ℕ) : ℤ) :: ((C.K₁ + C.K₂ + C.Bbits + Nat.clog 2 (xv C) : ℕ) : ℤ) ::
        ((C.K₁ + C.K₂ + C.Bbits : ℕ) : ℤ) :: ((C.K₁ + C.K₂ : ℕ) : ℤ) ::
        (am : ℤ) :: ((am + (VM C).length : ℕ) : ℤ) :: ((VM C).length : ℤ) ::
        ((xv C : ℕ) : ℤ) :: (((C.d₀ + 1) * (C.Q + 1) : ℕ) : ℤ) :: ((C.Q + 1 : ℕ) : ℤ) :: ((C.d₀ + 1 : ℕ) : ℤ) ::
        (aw : ℤ) :: ((aw + (VP C).length : ℕ) : ℤ) :: ((VP C).length : ℤ) ::
        ((Nn C : ℕ) : ℤ) :: ((C.d₀ + C.prec + C.Bbits : ℕ) : ℤ) :: ((C.d₀ + C.prec : ℕ) : ℤ) ::
        ((es 0 + 4 : ℕ) : ℤ) :: ((es 0 + 3 : ℕ) : ℤ) ::
        topR0 C es base z o q₁ q₂ aP aT Ts.length aN Ns.length).reverse
        (fun m => (tailH (RecordTerminalLeaf.prm C es) aP aT aN ps Ts Ns m ∧ HeapAt m aw (VP C)) ∧
          HeapAt m am (VM C))) _ _ _ :=
    fun aw am => callP ht _ rfl (by simp [Atom.WS]) (fun m hm => ⟨by rfl, hm.1.1⟩)
  -- levels 34 - 47: field exponent, floor width, `B`, phase width
  have hA : ∀ aw am : ℕ, IsTwin (.bind .add (av 3) (av 4) <| .bind .add (av 34) (av 6) <| .bind .add (av 35) (av 31) <|
      .bind .add (av 36) (al 1) <| .bind .mul (al 2) (av 19) <| .bind .add (av 37) (av 38) <|
      .bind .add (av 39) (al 4) <| .bind .add (av 26) (av 6) <| .hget (av 41) <| .bind .add (av 5) (al 3) <|
      .bind .add (av 6) (al 1) <| .bind .mul (av 43) (av 44) <| .bind .add (av 38) (av 45) <|
      .bind .add (av 46) (al 10) <|
      (tailP TF TFF TFA TC).call 23 48 [av 0, av 2, av 7, av 19, av 5, av 6, av 40, av 9, av 20, av 14, av 37,
        av 42, av 3, av 4, av 10, av 11, av 12, av 13, av 15, av 16, av 17, av 18, av 47]) 34
      (Pin ((am : ℤ) :: ((am + (VM C).length : ℕ) : ℤ) :: ((VM C).length : ℤ) ::
        ((xv C : ℕ) : ℤ) :: (((C.d₀ + 1) * (C.Q + 1) : ℕ) : ℤ) :: ((C.Q + 1 : ℕ) : ℤ) :: ((C.d₀ + 1 : ℕ) : ℤ) ::
        (aw : ℤ) :: ((aw + (VP C).length : ℕ) : ℤ) :: ((VP C).length : ℤ) ::
        ((Nn C : ℕ) : ℤ) :: ((C.d₀ + C.prec + C.Bbits : ℕ) : ℤ) :: ((C.d₀ + C.prec : ℕ) : ℤ) ::
        ((es 0 + 4 : ℕ) : ℤ) :: ((es 0 + 3 : ℕ) : ℤ) ::
        topR0 C es base z o q₁ q₂ aP aT Ts.length aN Ns.length).reverse
        (fun m => (tailH (RecordTerminalLeaf.prm C es) aP aT aN ps Ts Ns m ∧ HeapAt m aw (VP C)) ∧
          HeapAt m am (VM C))) _ _ _ := fun aw am =>
    bindR .add (av 3) (av 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (by exact op_add C.K₁ C.K₂)
      (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 34) (av 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add (C.K₁ + C.K₂) C.Bbits) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 35) (av 31) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by rw [← hVM]; exact op_add _ _) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 36) (al 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add (C.K₁ + C.K₂ + C.Bbits + Nat.clog 2 (xv C)) 1) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .mul (al 2) (av 19) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_mul 2 (es 0 + 3)) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 37) (av 38) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add (RecordTerminalLeaf.fexp C) (2 * (es 0 + 3))) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 39) (al 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add (RecordTerminalLeaf.fexp C + 2 * (es 0 + 3)) 4) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 26) (av 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add aw C.Bbits) (fit_addr (fun m hm => by have := hm.1.2.1; rw [hVP] at this; omega)) <|
    hgetR (av 41) (by simp [Atom.WS]) (by rfl) (fun m hm => by
      have h := hget_encL hm.1.2 (j := C.Bbits) (by simp; omega)
      rw [pows_getD (Nn C) C.Bbits (by omega)] at h
      exact h) <|
    bindR .add (av 5) (al 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add C.prec 3) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 6) (al 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add C.Bbits 1) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .mul (av 43) (av 44) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_mul (C.prec + 3) (C.Bbits + 1)) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 38) (av 45) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add (2 * (es 0 + 3)) ((C.prec + 3) * (C.Bbits + 1))) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 46) (al 10) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add (2 * (es 0 + 3) + (C.prec + 3) * (C.Bbits + 1)) 10)
      (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    h48 aw am
  -- levels 27 - 33: `x = 2 (d₀+1)(Q+1)`, then the marks of `clog₂ x`
  have hB : ∀ aw : ℕ, IsTwin (.bind .add (av 0) (al 1) <| .bind .add (av 2) (al 1) <| .bind .mul (av 27) (av 28) <|
      .bind .mul (al 2) (av 29) <| matP 31 (shiftP (clogP.call 3 31 [av 23, av 26, av 30]) 31 1) <|
      .bind .add (av 3) (av 4) <| .bind .add (av 34) (av 6) <| .bind .add (av 35) (av 31) <|
      .bind .add (av 36) (al 1) <| .bind .mul (al 2) (av 19) <| .bind .add (av 37) (av 38) <|
      .bind .add (av 39) (al 4) <| .bind .add (av 26) (av 6) <| .hget (av 41) <| .bind .add (av 5) (al 3) <|
      .bind .add (av 6) (al 1) <| .bind .mul (av 43) (av 44) <| .bind .add (av 38) (av 45) <|
      .bind .add (av 46) (al 10) <|
      (tailP TF TFF TFA TC).call 23 48 [av 0, av 2, av 7, av 19, av 5, av 6, av 40, av 9, av 20, av 14, av 37,
        av 42, av 3, av 4, av 10, av 11, av 12, av 13, av 15, av 16, av 17, av 18, av 47]) 27
      (Pin ((aw : ℤ) :: ((aw + (VP C).length : ℕ) : ℤ) :: ((VP C).length : ℤ) ::
        ((Nn C : ℕ) : ℤ) :: ((C.d₀ + C.prec + C.Bbits : ℕ) : ℤ) :: ((C.d₀ + C.prec : ℕ) : ℤ) ::
        ((es 0 + 4 : ℕ) : ℤ) :: ((es 0 + 3 : ℕ) : ℤ) ::
        topR0 C es base z o q₁ q₂ aP aT Ts.length aN Ns.length).reverse
        (fun m => tailH (RecordTerminalLeaf.prm C es) aP aT aN ps Ts Ns m ∧ HeapAt m aw (VP C))) _ _ _ := fun aw =>
    bindR .add (av 0) (al 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (by exact op_add C.d₀ 1)
      (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 2) (al 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (by exact op_add C.Q 1)
      (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .mul (av 27) (av 28) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_mul (C.d₀ + 1) (C.Q + 1)) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .mul (al 2) (av 29) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact (op_mul 2 ((C.d₀ + 1) * (C.Q + 1))).trans (by rw [hxv]))
      (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    letR (hH0.and aw (VP C))
      (callP (clog_twin (Nn C) aw (xv C) (hm_heapAt aw (VP C)) (fun _ h => h)) [av 23, av 26, av 30] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨by rfl, hm.2⟩)) <|
    fun am => hA aw am
  -- levels 19 - 26: `M`, `w`, `N`, then the powers of two
  have h19 := bindR (R := topR0 C es base z o q₁ q₂ aP aT Ts.length aN Ns.length)
      .add (av 7) (al 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (by exact op_add (es 0) 3)
      (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 7) (al 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (by exact op_add (es 0) 4)
      (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 0) (av 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (by exact op_add C.d₀ C.prec)
      (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 21) (av 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add (C.d₀ + C.prec) C.Bbits) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    bindR .add (av 22) (al 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (by exact op_add (C.d₀ + C.prec + C.Bbits) 2) (fit_sz (y := VV C es) (c := 0) (by omega)) <|
    letR hH0 (callP (pw2_twin (Nn C)) [av 23] rfl (by simp [Atom.WS]) (fun _ _ => ⟨by rfl, trivial⟩)) <|
    fun aw => hB aw
  -- polynomial bounds, with `A = CF + CFF + CFA + CC + 1`, `P = T^12`, `T = termSize + 1`
  have hT1 : 1 ≤ termSize C es + 1 := by omega
  have hP1 : termSize C es + 1 ≤ (termSize C es + 1) ^ 12 := by
    calc _ = (termSize C es + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hT1 (by norm_num)
  have hP2 : (termSize C es + 1) * (termSize C es + 1) ≤ (termSize C es + 1) ^ 12 := by
    calc _ = (termSize C es + 1) ^ 2 := (sq _).symm
      _ ≤ _ := Nat.pow_le_pow_right hT1 (by norm_num)
  have hP3 : (termSize C es + 1) * (termSize C es + 1) * (termSize C es + 1) ≤ (termSize C es + 1) ^ 12 := by
    calc _ = (termSize C es + 1) ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hT1 (by norm_num)
  have hTe : termSize C es + 1 ≤ (termSize C es + 1) ^ e := by
    calc _ = (termSize C es + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hT1 he
  have hA1 : (termSize C es + 1) ^ 12 ≤ (CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ 12 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hAe : (termSize C es + 1) ^ e ≤ (CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ e :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hfront := front_le C es hQ
  have X1 : (frontSize (RecordTerminalLeaf.prm C es) + (es 0 + 4) + 1) ^ 8 ≤ 2 ^ 48 * (termSize C es + 1) ^ 12 :=
    pow8_le _ _ hfront hT1
  have X2 : (frontSize (RecordTerminalLeaf.prm C es) + 1) ^ 8 ≤ 2 ^ 48 * (termSize C es + 1) ^ 12 :=
    pow8_le _ _ (by omega) hT1
  have Y := pow6_le _ _ (conn_le C es hQ _ _ hTs hNs)
  have w1 := mul_le_AP (Ci := CF) (A := CF + CFF + CFA + CC + 1) (by omega) X1
  have w2 := mul_le_AP (Ci := CF) (A := CF + CFF + CFA + CC + 1) (by omega) X2
  have w3 := mul_le_AP (Ci := CFF) (A := CF + CFF + CFA + CC + 1) (by omega) X2
  have w4 := mul_le_AP (Ci := CFA) (A := CF + CFF + CFA + CC + 1) (by omega) X2
  have w5 := mul_le_AP (Ci := CC) (A := CF + CFF + CFA + CC + 1) (by omega) Y
  have w6 := dwf_le C es hQ
  have w7 := dwA_le C es
  have hm0 : HeapAt (⟨[], encWords (2 * (RecordTerminalLeaf.prm C es).d) ps⟩ : Mem) 0
      (encWords (2 * (RecordTerminalLeaf.prm C es).d) ps) := ⟨by simp, fun j _ => by simp⟩
  have hGL := out_le_work (hF (RecordTerminalLeaf.prm C es) base (es 0 + 4) ps 0 hps)
    (frontArgs (RecordTerminalLeaf.prm C es) base ++ [((es 0 + 4 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
    ⟨[], encWords (2 * (RecordTerminalLeaf.prm C es).d) ps⟩ (by simp [frontArgs]) ⟨rfl, hm0⟩
  rw [length_encGtL] at hGL
  have hVP' : (encL (List.map (fun x => 2 ^ x) (List.range (Nn C + 1)))).length = Nn C + 1 := hVP
  have hVM' : (List.flatMap (fun i => if 2 ^ i < xv C then [(0 : ℤ)] else []) (List.range (Nn C))).length =
    Nat.clog 2 (xv C) := hVM
  have hR : 2 ^ 70 * (CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ 12 =
    2 ^ 70 * ((CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ 12) := by ring
  have hRe : 2 ^ 70 * (CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ e =
    2 ^ 70 * ((CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ e) := by ring
  refine weakC (rePin (topR0_rev C es base z o q₁ q₂ aP aT Ts.length aN Ns.length) h19)
    (fun _ _ _ hp => hp) (encCirc_stack _ _ _ _ _ _ _ _ _ _ _ _).symm ?_ ?_
  · rw [hVP', hVM', hR]
    omega
  · have hVs := vv_size C es hQ
    have hσv : σ (RecordTerminalLeaf.prm C es).d (RecordTerminalLeaf.fexp C) (RecordTerminalLeaf.prm C es).Q
        (2 ^ C.Bbits) C.K₁ C.K₂ Ts.length Ns.length (RecordTerminalLeaf.prm C es).wf
        (WiredTerminalPhase.width (RecordTerminalLeaf.prm C es).M (RecordTerminalLeaf.prm C es).prec
          (RecordTerminalLeaf.prm C es).b) ≤ 2 ^ 20 * (termSize C es + 1) ^ e := by
      rw [hTs, hNs]; exact hσ C es hQ
    have g1 := mul_le_AP (Ci := CF) (A := CF + CFF + CFA + CC + 1)
      (x := frontSize (RecordTerminalLeaf.prm C es) + 1) (k := 64) (P := (termSize C es + 1) ^ e) (by omega) (by omega)
    have g2 := mul_le_AP (Ci := CFF) (A := CF + CFF + CFA + CC + 1)
      (x := frontSize (RecordTerminalLeaf.prm C es) + 1) (k := 64) (P := (termSize C es + 1) ^ e) (by omega) (by omega)
    have g3 := mul_le_AP (Ci := CFA) (A := CF + CFF + CFA + CC + 1)
      (x := frontSize (RecordTerminalLeaf.prm C es) + 1) (k := 64) (P := (termSize C es + 1) ^ e) (by omega) (by omega)
    have g4 := mul_le_AP (Ci := CC) (A := CF + CFF + CFA + CC + 1) (by omega) hσv
    have hs := size_mono (x := base + ((RecordTerminalLeaf.prm C es).gates base ps).length +
        CF * (frontSize (RecordTerminalLeaf.prm C es) + 1) ^ 8 +
        CFF * (frontSize (RecordTerminalLeaf.prm C es) + 1) ^ 8 +
        CFA * (frontSize (RecordTerminalLeaf.prm C es) + 1) ^ 8 +
        CC * connSize (RecordTerminalLeaf.prm C es).d (RecordTerminalLeaf.fexp C) (RecordTerminalLeaf.prm C es).Q
          (2 ^ C.Bbits) C.K₁ C.K₂ Ts.length Ns.length (RecordTerminalLeaf.prm C es).wf
          (WiredTerminalPhase.width (RecordTerminalLeaf.prm C es).M (RecordTerminalLeaf.prm C es).prec
            (RecordTerminalLeaf.prm C es).b) ^ 6)
      (y := base + 2 ^ 70 * ((CF + CFF + CFA + CC + 1) * (termSize C es + 1) ^ 12)) (by omega)
    have e1 : TW5.argsLmax [av 23] = 0 := rfl
    have e2 : TW5.argsLmax [av 23, av 26, av 30] = 0 := rfl
    have e3 : TW5.argsLmax [av 0, av 2, av 7, av 19, av 5, av 6, av 40, av 9, av 20, av 14, av 37, av 42, av 3,
      av 4, av 10, av 11, av 12, av 13, av 15, av 16, av 17, av 18, av 47] = 0 := rfl
    rw [hR, hRe]
    simp only [e1, e2, e3, max_le_iff]
    repeat' apply And.intro
    all_goals omega

end E3

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
