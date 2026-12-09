import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.StkLib
set_option autoImplicit false

/-! Supporting definitions and lemmas (`FrontSpec`, `FrontFSpec`, `FrontASpec`, `Sig`, `ConnSpec`, `tailH`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace E3

open IBC IBC.LP TW5 ConnTwin TwinRC RecordTerminalFront

/-- The body of the target `front_twin`. -/
def FrontSpec (TF : LProg) (CF : ℕ) : Prop := ∀ (s : Params) (base w : ℕ) (ps : ℕ → List ℕ) (a : ℕ),
    (∀ i < 2 * s.d, (ps i).length = w) →
    IsTwin TF 10 (fun xs m => xs = frontArgs s base ++ [(w : ℤ), (a : ℤ)] ∧ HeapAt m a (encWords (2 * s.d) ps))
      (fun _ _ => encGtL (s.gates base ps))
      (fun _ => CF * (frontSize s + w + 1) ^ 8)
      (fun _ => (base + CF * (frontSize s + 1) ^ 8).size + CF * (frontSize s + 1))

/-- Interface predicate for `frontF_twin'`. -/
def FrontFSpec (T : LProg) (C : ℕ) : Prop := ∀ (s : Params) (base : ℕ),
    IsTwin T 8 (fun xs _ => xs = frontArgs s base) (fun _ _ => encWords (s.d + 1) (s.F base))
      (fun _ => C * (frontSize s + 1) ^ 8)
      (fun _ => (base + C * (frontSize s + 1) ^ 8).size + C * (frontSize s + 1))

/-- Interface predicate for `frontA_twin'`. -/
def FrontASpec (T : LProg) (C : ℕ) : Prop := ∀ (s : Params) (base : ℕ),
    IsTwin T 8 (fun xs _ => xs = frontArgs s base) (fun _ _ => encWords s.d (s.A base))
      (fun _ => C * (frontSize s + 1) ^ 8)
      (fun _ => (base + C * (frontSize s + 1) ^ 8).size + C * (frontSize s + 1))

/-- A linear fit term of the connector, a function of `connSize`'s arguments. -/
abbrev Sig := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

/--
 Interface predicate for `connector_twinW'` / `connector_twinS'`, with its linear fit term `C * connSize …` replaced by
`C * σ …`.
-/
def ConnSpec (σ : Sig) (T : LProg) (C : ℕ) : Prop := ∀ (d a Q B K₁ K₂ base z o q₁ q₂ : ℕ)
    (Ts Ns : List ℕ) (F A : ℕ → List ℕ) (wF wA aT aN aF aA : ℕ),
    (∀ j ≤ d, (F j).length = wF) → (∀ k < d, (A k).length = wA) →
    IsTwin T 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA ∧
        HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns) ∧ HeapAt m aF (encWords (d + 1) F) ∧
        HeapAt m aA (encWords d A))
      (fun _ _ => encCirc (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Ts Ns F A))
      (fun _ => C * (connSize d a Q B K₁ K₂ Ts.length Ns.length wF wA) ^ 6)
      (fun _ => (base + C * (connSize d a Q B K₁ K₂ Ts.length Ns.length wF wA) ^ 6).size +
        C * σ d a Q B K₁ K₂ Ts.length Ns.length wF wA)

/-! ## Section definitions (`tailH`, `tailH_hm`, `tR`, `tR_rev`, `tail6`, ...) -/


/-- The heap of the stack's precondition. -/
abbrev tailH (s : Params) (aP aT aN : ℕ) (ps : ℕ → List ℕ) (Ts Ns : List ℕ) : Mem → Prop := fun m =>
  HeapAt m aP (encWords (2 * s.d) ps) ∧ HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns)

theorem tailH_hm (s : Params) (aP aT aN : ℕ) (ps : ℕ → List ℕ) (Ts Ns : List ℕ) :
    HM (tailH s aP aT aN ps Ts Ns) :=
  fun _ _ ht h => ⟨heapAt_mono ht h.1, heapAt_mono ht h.2.1, heapAt_mono ht h.2.2⟩

/-- `tailArgs`, newest first. -/
def tR (s : Params) (base w aP a B K₁ K₂ z o q₁ q₂ aT nT aN nN : ℕ) : List ℤ :=
  [(WiredTerminalPhase.width s.M s.prec s.b : ℤ), (nN : ℤ), (aN : ℤ), (nT : ℤ), (aT : ℤ), (q₂ : ℤ), (q₁ : ℤ),
    (o : ℤ), (z : ℤ), (K₂ : ℤ), (K₁ : ℤ), (B : ℤ), (a : ℤ), (aP : ℤ), (w : ℤ), (base : ℤ), (s.wf : ℤ), (s.b : ℤ),
    (s.prec : ℤ), (s.M : ℤ), (s.E : ℤ), (s.Q : ℤ), (s.d : ℤ)]

theorem tR_rev (s : Params) (base w aP a B K₁ K₂ z o q₁ q₂ aT nT aN nN : ℕ) :
    (tR s base w aP a B K₁ K₂ z o q₁ q₂ aT nT aN nN).reverse = tailArgs s base w aP a B K₁ K₂ z o q₁ q₂ aT nT aN nN :=
  rfl

/-- The last call of the tail: the front's gates, then the connector. -/
def tail6 (TF TC : LProg) : LProg :=
  .seq (TF.call 10 34 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9])
    (TC.call 19 34 [av 0, av 10, av 1, av 11, av 12, av 13, av 27, av 14, av 15, av 16, av 17, av 18,
      av 19, av 20, av 21, av 6, av 30, av 22, av 33])

theorem tailP_eq (TF TFF TFA TC : LProg) : tailP TF TFF TFA TC =
    matP 23 (shiftP (TF.call 10 23 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9]) 23 1)
    (.bind .div (av 23) (al 3) (.bind .add (av 7) (av 26)
    (matP 28 (shiftP (TFF.call 8 28 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 28 1)
    (matP 31 (shiftP (TFA.call 8 31 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 31 1) (tail6 TF TC))))) := rfl

/-- **The tail**: the front's gates, then the connector at `base + |G|`. -/
theorem tail_twin {σ : Sig} {TF TFF TFA TC : LProg} {CF CFF CFA CC : ℕ}
    (hF : FrontSpec TF CF) (hFF : FrontFSpec TFF CFF) (hFA : FrontASpec TFA CFA) (hC : ConnSpec σ TC CC)
    (s : Params) (base w aP a B K₁ K₂ z o q₁ q₂ aT aN : ℕ) (ps : ℕ → List ℕ) (Ts Ns : List ℕ)
    (hps : ∀ i < 2 * s.d, (ps i).length = w) :
    IsTwin (tailP TF TFF TFA TC) 23
      (Pin (tailArgs s base w aP a B K₁ K₂ z o q₁ q₂ aT Ts.length aN Ns.length) (tailH s aP aT aN ps Ts Ns))
      (fun _ _ => encGtL (s.gates base ps) ++ encCirc (RecordTerminalPort.connector s.d a s.Q B K₁ K₂
        (base + (s.gates base ps).length) z o q₁ q₂ Ts Ns (s.F base) (s.A base)))
      (fun _ => 2 * (CF * (frontSize s + w + 1) ^ 8) + CFF * (frontSize s + 1) ^ 8 + CFA * (frontSize s + 1) ^ 8 +
        CC * (connSize s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) ^ 6 +
        21 * (s.gates base ps).length + 7 * ((s.d + 1) * s.wf) + 7 * (s.d * WiredTerminalPhase.width s.M s.prec s.b) +
        32)
      (fun _ => (base + (s.gates base ps).length + CF * (frontSize s + 1) ^ 8 + CFF * (frontSize s + 1) ^ 8 +
          CFA * (frontSize s + 1) ^ 8 +
          CC * (connSize s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) ^ 6).size +
        CF * (frontSize s + 1) + CFF * (frontSize s + 1) + CFA * (frontSize s + 1) +
        CC * σ s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) := by
  have hH0 : HM (tailH s aP aT aN ps Ts Ns) := tailH_hm s aP aT aN ps Ts Ns
  have hv1 : (encGtL (s.gates base ps)).length = 3 * (s.gates base ps).length := length_encGtL _
  have hvF : (encWords (s.d + 1) (s.F base)).length = (s.d + 1) * s.wf :=
    encWords_length _ _ _ (fun j _ => frontF_len s base j)
  have hvA : (encWords s.d (s.A base)).length = s.d * WiredTerminalPhase.width s.M s.prec s.b :=
    encWords_length _ _ _ (fun k _ => frontA_len s base k)
  -- level 34: the front's gates, then the connector
  have h6 : ∀ aG aF aA : ℕ, IsTwin (tail6 TF TC) 34
      (Pin ((aA : ℤ) :: ((aA + (encWords s.d (s.A base)).length : ℕ) : ℤ) :: ((encWords s.d (s.A base)).length : ℤ) ::
        (aF : ℤ) :: ((aF + (encWords (s.d + 1) (s.F base)).length : ℕ) : ℤ) ::
        ((encWords (s.d + 1) (s.F base)).length : ℤ) :: ((base + (s.gates base ps).length : ℕ) : ℤ) ::
        ((s.gates base ps).length : ℤ) :: (aG : ℤ) :: ((aG + (encGtL (s.gates base ps)).length : ℕ) : ℤ) ::
        ((encGtL (s.gates base ps)).length : ℤ) :: tR s base w aP a B K₁ K₂ z o q₁ q₂ aT Ts.length aN Ns.length).reverse
        (fun m => ((tailH s aP aT aN ps Ts Ns m ∧ HeapAt m aG (encGtL (s.gates base ps))) ∧
          HeapAt m aF (encWords (s.d + 1) (s.F base))) ∧ HeapAt m aA (encWords s.d (s.A base))))
      (fun _ _ => encGtL (s.gates base ps) ++ encCirc (RecordTerminalPort.connector s.d a s.Q B K₁ K₂
        (base + (s.gates base ps).length) z o q₁ q₂ Ts Ns (s.F base) (s.A base))) _ _ :=
    fun aG aF aA => seqC ((((hH0.and aG _).and aF _).and aA _).pin _)
      (callP (hF s base w ps aP hps) [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨rfl, hm.1.1.1.1⟩))
      (callP (hC s.d a s.Q B K₁ K₂ (base + (s.gates base ps).length) z o q₁ q₂ Ts Ns (s.F base) (s.A base) s.wf
          (WiredTerminalPhase.width s.M s.prec s.b) aT aN aF aA
          (fun j _ => frontF_len s base j) (fun k _ => frontA_len s base k))
        [av 0, av 10, av 1, av 11, av 12, av 13, av 27, av 14, av 15, av 16, av 17, av 18,
          av 19, av 20, av 21, av 6, av 30, av 22, av 33] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hm.1.1.1.2.1, hm.1.1.1.2.2, hm.1.2, hm.2⟩))
  -- level 31: the phase words to the heap
  have h5 : ∀ aG aF : ℕ, IsTwin (matP 31 (shiftP (TFA.call 8 31 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 31 1)
      (tail6 TF TC)) 31
      (Pin ((aF : ℤ) :: ((aF + (encWords (s.d + 1) (s.F base)).length : ℕ) : ℤ) ::
        ((encWords (s.d + 1) (s.F base)).length : ℤ) :: ((base + (s.gates base ps).length : ℕ) : ℤ) ::
        ((s.gates base ps).length : ℤ) :: (aG : ℤ) :: ((aG + (encGtL (s.gates base ps)).length : ℕ) : ℤ) ::
        ((encGtL (s.gates base ps)).length : ℤ) :: tR s base w aP a B K₁ K₂ z o q₁ q₂ aT Ts.length aN Ns.length).reverse
        (fun m => (tailH s aP aT aN ps Ts Ns m ∧ HeapAt m aG (encGtL (s.gates base ps))) ∧
          HeapAt m aF (encWords (s.d + 1) (s.F base))))
      (fun _ _ => encGtL (s.gates base ps) ++ encCirc (RecordTerminalPort.connector s.d a s.Q B K₁ K₂
        (base + (s.gates base ps).length) z o q₁ q₂ Ts Ns (s.F base) (s.A base))) _ _ :=
    fun aG aF => letR ((hH0.and aG _).and aF _)
      (callP (hFA s base) [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7] rfl (by simp [Atom.WS])
        (fun _ _ => rfl)) (fun aA => h6 aG aF aA)
  -- level 28: the floor words to the heap
  have h4 : ∀ aG : ℕ, IsTwin (matP 28 (shiftP (TFF.call 8 28 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 28 1)
      (matP 31 (shiftP (TFA.call 8 31 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 31 1) (tail6 TF TC))) 28
      (Pin (((base + (s.gates base ps).length : ℕ) : ℤ) :: ((s.gates base ps).length : ℤ) :: (aG : ℤ) ::
        ((aG + (encGtL (s.gates base ps)).length : ℕ) : ℤ) :: ((encGtL (s.gates base ps)).length : ℤ) ::
        tR s base w aP a B K₁ K₂ z o q₁ q₂ aT Ts.length aN Ns.length).reverse
        (fun m => tailH s aP aT aN ps Ts Ns m ∧ HeapAt m aG (encGtL (s.gates base ps))))
      (fun _ _ => encGtL (s.gates base ps) ++ encCirc (RecordTerminalPort.connector s.d a s.Q B K₁ K₂
        (base + (s.gates base ps).length) z o q₁ q₂ Ts Ns (s.F base) (s.A base))) _ _ :=
    fun aG => letR (hH0.and aG _)
      (callP (hFF s base) [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7] rfl (by simp [Atom.WS])
        (fun _ _ => rfl)) (fun aF => h5 aG aF)
  -- levels 26, 27: `|G| = |encGtL G| / 3`, then `base + |G|`
  have h3 : ∀ aG : ℕ, IsTwin (.bind .add (av 7) (av 26)
      (matP 28 (shiftP (TFF.call 8 28 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 28 1)
      (matP 31 (shiftP (TFA.call 8 31 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 31 1) (tail6 TF TC)))) 27
      (Pin (((s.gates base ps).length : ℤ) :: (aG : ℤ) ::
        ((aG + (encGtL (s.gates base ps)).length : ℕ) : ℤ) :: ((encGtL (s.gates base ps)).length : ℤ) ::
        tR s base w aP a B K₁ K₂ z o q₁ q₂ aT Ts.length aN Ns.length).reverse
        (fun m => tailH s aP aT aN ps Ts Ns m ∧ HeapAt m aG (encGtL (s.gates base ps))))
      (fun _ _ => encGtL (s.gates base ps) ++ encCirc (RecordTerminalPort.connector s.d a s.Q B K₁ K₂
        (base + (s.gates base ps).length) z o q₁ q₂ Ts Ns (s.F base) (s.A base))) _ _ :=
    fun aG => bindR .add (av 7) (av 26) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((base + (s.gates base ps).length : ℕ) : ℤ)) (by exact op_add base (s.gates base ps).length)
      (fit_sz (y := base + (s.gates base ps).length) (c := 0) le_rfl) (h4 aG)
  have h2 : ∀ aG : ℕ, IsTwin (.bind .div (av 23) (al 3) (.bind .add (av 7) (av 26)
      (matP 28 (shiftP (TFF.call 8 28 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 28 1)
      (matP 31 (shiftP (TFA.call 8 31 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 31 1) (tail6 TF TC))))) 26
      (Pin ((aG : ℤ) :: ((aG + (encGtL (s.gates base ps)).length : ℕ) : ℤ) :: ((encGtL (s.gates base ps)).length : ℤ) ::
        tR s base w aP a B K₁ K₂ z o q₁ q₂ aT Ts.length aN Ns.length).reverse
        (fun m => tailH s aP aT aN ps Ts Ns m ∧ HeapAt m aG (encGtL (s.gates base ps))))
      (fun _ _ => encGtL (s.gates base ps) ++ encCirc (RecordTerminalPort.connector s.d a s.Q B K₁ K₂
        (base + (s.gates base ps).length) z o q₁ q₂ Ts Ns (s.F base) (s.A base))) _ _ :=
    fun aG => bindR .div (av 23) (al 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((s.gates base ps).length : ℤ))
      (by show Op.app .div (((encGtL (s.gates base ps)).length : ℕ) : ℤ) 3 = ((s.gates base ps).length : ℤ)
          rw [hv1]; simp only [Op.app]; push_cast; omega)
      (fit_nat (y := (encGtL (s.gates base ps)).length) (by simp) (by omega)) (h3 aG)
  -- level 23: count the front's gates
  have h1 := letR (R := tR s base w aP a B K₁ K₂ z o q₁ q₂ aT Ts.length aN Ns.length) hH0
    (callP (hF s base w ps aP hps) [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9]
      rfl (by simp [Atom.WS]) (fun m hm => ⟨rfl, hm.1⟩)) h2
  rw [tailP_eq]
  refine weakC (rePin (tR_rev s base w aP a B K₁ K₂ z o q₁ q₂ aT Ts.length aN Ns.length) h1)
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · rw [hv1, hvF, hvA]; omega
  · have e1 : TW5.argsLmax [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9] = 0 := rfl
    have e2 : TW5.argsLmax [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7] = 0 := rfl
    have e3 : TW5.argsLmax [av 0, av 10, av 1, av 11, av 12, av 13, av 27, av 14, av 15, av 16, av 17, av 18,
        av 19, av 20, av 21, av 6, av 30, av 22, av 33] = 0 := rfl
    have s1 : (base + CF * (frontSize s + 1) ^ 8).size ≤ (base + (s.gates base ps).length + CF * (frontSize s + 1) ^ 8 +
        CFF * (frontSize s + 1) ^ 8 + CFA * (frontSize s + 1) ^ 8 +
        CC * (connSize s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) ^ 6).size :=
      size_mono (by omega)
    have s2 : (base + CFF * (frontSize s + 1) ^ 8).size ≤ (base + (s.gates base ps).length + CF * (frontSize s + 1) ^ 8 +
        CFF * (frontSize s + 1) ^ 8 + CFA * (frontSize s + 1) ^ 8 +
        CC * (connSize s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) ^ 6).size :=
      size_mono (by omega)
    have s3 : (base + CFA * (frontSize s + 1) ^ 8).size ≤ (base + (s.gates base ps).length + CF * (frontSize s + 1) ^ 8 +
        CFF * (frontSize s + 1) ^ 8 + CFA * (frontSize s + 1) ^ 8 +
        CC * (connSize s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) ^ 6).size :=
      size_mono (by omega)
    have s4 : (base + (s.gates base ps).length +
        CC * (connSize s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) ^ 6).size ≤
        (base + (s.gates base ps).length + CF * (frontSize s + 1) ^ 8 +
        CFF * (frontSize s + 1) ^ 8 + CFA * (frontSize s + 1) ^ 8 +
        CC * (connSize s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) ^ 6).size :=
      size_mono (by omega)
    have s5 : (base + (s.gates base ps).length).size ≤ (base + (s.gates base ps).length + CF * (frontSize s + 1) ^ 8 +
        CFF * (frontSize s + 1) ^ 8 + CFA * (frontSize s + 1) ^ 8 +
        CC * (connSize s.d a s.Q B K₁ K₂ Ts.length Ns.length s.wf (WiredTerminalPhase.width s.M s.prec s.b)) ^ 6).size :=
      size_mono (by omega)
    simp only [e1, e2, e3, max_le_iff]
    repeat' apply And.intro
    all_goals omega

end E3

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
