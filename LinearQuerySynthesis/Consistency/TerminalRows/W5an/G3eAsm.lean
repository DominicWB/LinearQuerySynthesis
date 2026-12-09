import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eSt1
import LinearQuerySynthesis.Consistency.SubcubicSchedule
set_option autoImplicit false

/-! Supporting definitions and lemmas (`Pg`, `pt_of_twin`, `heapAt_zero`, `base6_eq`, `base0_eq`, `jP_length`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermAsm

open IBC IBC.LP IBC.LP.TW5 TwinRC GuardTwin TermTwin

/-- **The assembly program** of the terminal twin. -/
def Pg (T1 T2 T3 TM TA : LProg) : LProg := matP 9 (shiftP T1 9 1) (S1 T2 T3 TM TA)

theorem pt_of_twin {T : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} {o : List ℤ} {W B B' : ℕ}
    (h : IsTwin T k (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B)) (hk : L.length = k)
    (hB : B ≤ B') : PT T L Q o W B' := by
  subst hk
  exact IsTwin.mono h (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => hB)

theorem heapAt_zero : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.heapAt_self :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.heapAt_self

theorem base6_eq (C : OracleRecords.Config) (es : ℕ → ℕ) :
    RecordTerminalLeaf.base₆ C es = RecordTerminalLeaf.base₀ C es + (RecordTerminalLeaf.pre C es).length := by
  simp only [RecordTerminalLeaf.base₆, RecordTerminalLeaf.base₅, RecordTerminalLeaf.base₄,
    RecordTerminalLeaf.base₃, RecordTerminalLeaf.base₂, RecordTerminalLeaf.base₁, RecordTerminalLeaf.pre,
    List.length_append]
  omega

theorem base0_eq (C : OracleRecords.Config) (es : ℕ → ℕ) :
    RecordTerminalLeaf.base₀ C es = 2 + 2 * AssembledBit.W C + 2 * C.d₀ * C.d₀ * (es 0 + 4) :=
  RecordRoot.length_formula _ _ _

theorem jP_length (C : OracleRecords.Config) (es : ℕ → ℕ) :
    (RecordTerminalLeaf.jP C es).length = RecordTerminalLeaf.colBits C := by
  simp [RecordTerminalLeaf.jP, FieldRead.pins, WiredScreen.resize_length]

theorem tP_length (C : OracleRecords.Config) (es : ℕ → ℕ) :
    (RecordTerminalLeaf.tP C es).length = RecordTerminalLeaf.idxW C := by
  simp [RecordTerminalLeaf.tP, FieldRead.pins, WiredScreen.resize_length]

theorem nP_length (C : OracleRecords.Config) (es : ℕ → ℕ) :
    (RecordTerminalLeaf.nP C es).length = RecordTerminalLeaf.idxW C := by
  simp [RecordTerminalLeaf.nP, FieldRead.pins, WiredScreen.resize_length]

/-- The terminal circuit, in the order the assembly writes it. -/
theorem out_eq (C : OracleRecords.Config) (es : ℕ → ℕ) :
    encCirc (RecordTerminalLeaf.circuit C es) =
      encGtL (RecordTerminalLeaf.pre C es) ++
        (encGtL (selC C es (RecordTerminalLeaf.base₆ C es) (RecordTerminalLeaf.jP C es)).code ++
          (encGtL (RecordTerminalLeaf.stack C es).code ++
            (encGtL (RecordWordMask.gates (RecordTerminalLeaf.flagP C es) (RecordTerminalLeaf.stack C es).out) ++
              encL (RecordWordMask.pins (RecordTerminalLeaf.base₆ C es +
                (selC C es (RecordTerminalLeaf.base₆ C es) (RecordTerminalLeaf.jP C es)).code.length +
                (RecordTerminalLeaf.stack C es).code.length) (RecordTerminalLeaf.stack C es).out.length)))) := by
  simp only [encCirc, RecordTerminalLeaf.circuit, encGtL_append, List.append_assoc]
  rfl

/-- The stack of the terminal is the stack of stage 2 at `base₇` (the constant pins are `0`, `1`). -/
theorem stack_eq (C : OracleRecords.Config) (es : ℕ → ℕ) :
    RecordTerminalLeaf.stack C es =
      stk C es (RecordTerminalLeaf.base₆ C es +
          (selC C es (RecordTerminalLeaf.base₆ C es) (RecordTerminalLeaf.jP C es)).code.length)
        (RecordTerminalLeaf.q₁ C es) (RecordTerminalLeaf.q₂ C es)
        (RecordTerminalColumn.coord (selC C es (RecordTerminalLeaf.base₆ C es)
          (RecordTerminalLeaf.jP C es)).out (es 0 + 4))
        (RecordTerminalLeaf.tP C es) (RecordTerminalLeaf.nP C es) := rfl

/-- `2 + 2 W + 2 d d (e + 4) ≤ 14 t³` for `d, W, e < t`. -/
theorem cube_bound {d W e t : ℕ} (hd : d ≤ t) (hW : W ≤ t) (he : e ≤ t) (h1 : 1 ≤ t) :
    2 + 2 * W + 2 * d * d * (e + 4) ≤ 14 * t ^ 3 := by
  have a : d * d ≤ t * t := Nat.mul_le_mul hd hd
  have b : d * d * (e + 4) ≤ t * t * (5 * t) := Nat.mul_le_mul a (by omega)
  have c : 1 ≤ t * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have c2 : t * 1 ≤ t * (t * t) := Nat.mul_le_mul_left t c
  have e3 : t ^ 3 = t * t * t := by ring
  rw [e3]
  linarith only [b, c2, hW, h1]

/-- **The core of the assembly**: the program `Pg` is the twin, with explicit constants. -/
theorem core {T1 T2 T3 TM TA : LProg} {c1 j1 c2 j2 c3 j3 cM cA : ℕ}
    (h1 : ∀ (C : OracleRecords.Config) (es : ℕ → ℕ), C.Q = 2 ^ C.prec →
      IsTwin T1 9 (fun xs _ => xs = termArgs C es)
        (fun _ _ => preRec C es ++ encGtL (RecordTerminalLeaf.pre C es))
        (fun _ => c1 * (termSize C es + 1) ^ j1) (fun _ => c1 * (termSize C es + 1)))
    (h2 : ∀ (C : OracleRecords.Config) (es : ℕ → ℕ) (base : ℕ) (idx : List ℕ) (aJ : ℕ),
      idx.length = RecordTerminalLeaf.colBits C →
      IsTwin T2 12 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (aJ : ℤ), (idx.length : ℤ)] ∧
          HeapAt m aJ (encL idx))
        (fun _ _ => encGtL (RecordTerminalColumn.selection (RecordTerminalLeaf.mat C es) (es 0 + 4)
            (RecordTerminalLeaf.zP C es) base idx).code ++
          encWords (2 * C.d₀) (RecordTerminalColumn.coord (RecordTerminalColumn.selection
            (RecordTerminalLeaf.mat C es) (es 0 + 4) (RecordTerminalLeaf.zP C es) base idx).out (es 0 + 4)))
        (fun _ => c2 * (termSize C es + 1) ^ j2)
        (fun _ => (base + c2 * (termSize C es + 1) ^ j2).size + c2 * (termSize C es + 1)))
    (h3 : ∀ (C : OracleRecords.Config) (es : ℕ → ℕ) (base z o q₁ q₂ : ℕ) (ps : ℕ → List ℕ)
      (Ts Ns : List ℕ) (aP aT aN : ℕ),
      C.Q = 2 ^ C.prec → (∀ i < 2 * C.d₀, (ps i).length = es 0 + 4) →
      Ts.length = RecordTerminalLeaf.idxW C → Ns.length = RecordTerminalLeaf.idxW C →
      IsTwin T3 19 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ), (q₂ : ℤ),
            (aP : ℤ), (aT : ℤ), (Ts.length : ℤ), (aN : ℤ), (Ns.length : ℤ)] ∧
          HeapAt m aP (encWords (2 * C.d₀) ps) ∧ HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns))
        (fun _ _ => encCirc (RecordTerminalStack.circuit (RecordTerminalLeaf.prm C es)
          (RecordTerminalLeaf.fexp C) C.K₁ C.K₂ base z o q₁ q₂ ps Ts Ns))
        (fun _ => c3 * (termSize C es + 1) ^ j3)
        (fun _ => (base + c3 * (termSize C es + 1) ^ j3).size + c3 * (termSize C es + 1)))
    (hM : ∀ (flag : ℕ) (ps : List ℕ) (a : ℕ),
      IsTwin TM 3 (fun xs m => xs = [(flag : ℤ), (a : ℤ), (ps.length : ℤ)] ∧ HeapAt m a (encL ps))
        (fun _ _ => encGtL (ps.map (SLC.Gt.and flag))) (fun _ => cM * (ps.length + 1)) (fun _ => cM))
    (hA : ∀ (a s m : ℕ), IsTwin TA 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => cA * (m + 1))
      (fun _ => (a + s * m).size + cA))
    (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) :
    IsTwin (Pg T1 T2 T3 TM TA) 9 (fun xs _ => xs = termArgs C es)
      (fun _ _ => encCirc (RecordTerminalLeaf.circuit C es))
      (fun _ => (15 * c1 + 15 * c2 + 29 * c3 + cM + cA + 73) * (termSize C es + 1) ^ (j1 + j2 + j3 + 3))
      (fun _ => (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) * (termSize C es + 1)) := by
  -- the values of the record and the circuits
  have hj := jP_length C es
  have htl := tP_length C es
  have hnl := nP_length C es
  set pre := RecordTerminalLeaf.pre C es with hpre
  set b6 := RecordTerminalLeaf.base₆ C es with hb6
  set jP := RecordTerminalLeaf.jP C es with hjP
  set tP := RecordTerminalLeaf.tP C es with htP
  set nP := RecordTerminalLeaf.nP C es with hnP
  set S := selC C es b6 jP with hS
  set ps := RecordTerminalColumn.coord S.out (es 0 + 4) with hps
  set K := stk C es (b6 + S.code.length) (RecordTerminalLeaf.q₁ C es) (RecordTerminalLeaf.q₂ C es) ps tP nP
    with hK
  have hpsl : ∀ i < 2 * C.d₀, (ps i).length = es 0 + 4 := fun i _ => by
    simp [hps, RecordTerminalColumn.coord]
  -- numbers
  obtain ⟨t, ht⟩ : ∃ t, t = termSize C es + 1 := ⟨_, rfl⟩
  have hts : C.d₀ ≤ t ∧ AssembledBit.W C ≤ t ∧ es 0 ≤ t ∧ C.K₁ + C.K₂ + 1 ≤ t := by
    rw [ht]; unfold termSize; omega
  have t1 : 1 ≤ t := by omega
  have pw : ∀ a ≤ j1 + j2 + j3 + 3, t ^ a ≤ t ^ (j1 + j2 + j3 + 3) := fun a ha => Nat.pow_le_pow_right t1 ha
  obtain ⟨P, hP⟩ : ∃ P, P = t ^ (j1 + j2 + j3 + 3) := ⟨_, rfl⟩
  have p1 : t ^ j1 ≤ P := hP ▸ pw j1 (by omega)
  have p2 : t ^ j2 ≤ P := hP ▸ pw j2 (by omega)
  have p3 : t ^ j3 ≤ P := hP ▸ pw j3 (by omega)
  have p0 : t ≤ P := by have := pw 1 (by omega); rw [pow_one] at this; rw [hP]; exact this
  have p03 : t ^ 3 ≤ P := hP ▸ pw 3 (by omega)
  -- lengths of the three outputs
  have l1 : (preRec C es ++ encGtL pre).length ≤ c1 * t ^ j1 := by
    rw [ht]; exact len_le_W (h1 C es hQ) (xs := termArgs C es) (m := ⟨[], []⟩) rfl rfl
  have l2 : (encGtL S.code ++ encWords (2 * C.d₀) ps).length ≤ c2 * t ^ j2 := by
    rw [ht]
    exact len_le_W (h2 C es b6 jP 0 hj) (xs := termArgs C es ++ [(b6 : ℤ), ((0 : ℕ) : ℤ), (jP.length : ℤ)])
      (m := ⟨[], encL jP⟩) rfl ⟨rfl, heapAt_zero _⟩
  have l3 : (encCirc K).length ≤ c3 * t ^ j3 := by
    have H0 := heapAt_zero (encWords (2 * C.d₀) ps ++ (encL tP ++ encL nP))
    have Ha := heapAt_take H0
    have Hb := heapAt_drop H0
    have Hc := heapAt_take Hb
    have Hd := heapAt_drop Hb
    rw [Nat.zero_add] at Hb Hc Hd
    rw [ht]
    exact len_le_W (h3 C es (b6 + S.code.length) 0 1 (RecordTerminalLeaf.q₁ C es) (RecordTerminalLeaf.q₂ C es)
      ps tP nP 0 _ _ hQ hpsl htl hnl) rfl ⟨rfl, Ha, Hc, Hd⟩
  have q1' : c1 * t ^ j1 ≤ c1 * P := Nat.mul_le_mul_left c1 p1
  have q2' : c2 * t ^ j2 ≤ c2 * P := Nat.mul_le_mul_left c2 p2
  have q3' : c3 * t ^ j3 ≤ c3 * P := Nat.mul_le_mul_left c3 p3
  have e1 : (preRec C es ++ encGtL pre).length = (preRec C es).length + 3 * pre.length := by
    rw [List.length_append, encGtL_length]
  have e2 : (encGtL S.code ++ encWords (2 * C.d₀) ps).length =
      3 * S.code.length + (encWords (2 * C.d₀) ps).length := by
    rw [List.length_append, encGtL_length]
  have e3 : (encCirc K).length = 3 * K.code.length + K.out.length := by
    simp [encCirc, encGtL_length, encL_length]
  have hb6le : b6 ≤ 14 * P + c1 * P := by
    have f1 := base6_eq C es
    have f0 := base0_eq C es
    have cb := cube_bound hts.1 hts.2.1 hts.2.2.1 t1
    rw [← hb6, ← hpre] at f1
    linarith only [f1, f0, cb, p03, e1, l1, q1']
  -- fit widths
  have sz : ∀ x : ℕ, x ≤ (15 + c1 + c2 + c3) * P → x.size ≤ (15 + c1 + c2 + c3) + (j1 + j2 + j3 + 3) * t :=
    fun x hx => size_le_lin (hP ▸ hx)
  have tm : ∀ a : ℕ, a ≤ a * t := fun a => Nat.le_mul_of_pos_right a t1
  have tD := tm (15 + c1 + c2 + c3)
  have mr : ∀ a b : ℕ, a ≤ b → a * t ≤ b * t := fun a b h => Nat.mul_le_mul_right t h
  have z1 : 0 ≤ c1 * P := Nat.zero_le _
  have z2 : 0 ≤ c2 * P := Nat.zero_le _
  have z3 : 0 ≤ c3 * P := Nat.zero_le _
  have hB1 : 1 ≤ (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) * t :=
    le_trans t1 (Nat.le_mul_of_pos_left t (by omega))
  have hBM : cM ≤ (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) * t :=
    le_trans (tm cM) (mr _ _ (by omega))
  have hB0 : c1 * t ≤ (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) * t := mr _ _ (by omega)
  have hB2 : (b6 + c2 * t ^ j2).size + c2 * t ≤
      (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) * t := by
    have s := sz (b6 + c2 * t ^ j2) (by linarith only [hb6le, q2', z3])
    have m := mr ((15 + c1 + c2 + c3) + (j1 + j2 + j3 + 3) + c2)
      (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) (by omega)
    linarith only [s, tD, m]
  have hB3 : (b6 + S.code.length + c3 * t ^ j3).size + c3 * t ≤
      (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) * t := by
    have s := sz (b6 + S.code.length + c3 * t ^ j3) (by linarith only [hb6le, q3', e2, l2, q2'])
    have m := mr ((15 + c1 + c2 + c3) + (j1 + j2 + j3 + 3) + c3)
      (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) (by omega)
    linarith only [s, tD, m]
  have hBA : (b6 + S.code.length + K.code.length + 1 * (C.K₁ + C.K₂)).size + cA ≤
      (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) * t := by
    have s := sz (b6 + S.code.length + K.code.length + 1 * (C.K₁ + C.K₂))
      (by linarith only [hb6le, e2, l2, q2', e3, l3, q3', hts.2.2.2, p0])
    have m := mr ((15 + c1 + c2 + c3) + (j1 + j2 + j3 + 3) + cA)
      (2 * (c1 + c2 + c3) + 15 + (j1 + j2 + j3 + 3) + cM + cA + 1) (by omega)
    linarith only [s, tD, m, tm cA]
  have hW : c1 * t ^ j1 + 7 * (preRec C es ++ encGtL pre).length +
        (25 + (7 * (encGtL pre).length + 2) + (c2 * t ^ j2 +
          7 * (encGtL S.code ++ encWords (2 * C.d₀) ps).length +
          (7 + (7 * (encGtL S.code).length + 2) + (c3 * t ^ j3 + 7 * (encCirc K).length +
            (7 + 21 * K.code.length + (cM + cA) * (C.K₁ + C.K₂ + 1)) + 10)) + 10)) + 10 ≤
      (15 * c1 + 15 * c2 + 29 * c3 + cM + cA + 73) * P := by
    have f1 : (encGtL pre).length ≤ (preRec C es ++ encGtL pre).length := by simp
    have f2 : (encGtL S.code).length ≤ (encGtL S.code ++ encWords (2 * C.d₀) ps).length := by simp
    have f4 : (cM + cA) * (C.K₁ + C.K₂ + 1) ≤ (cM + cA) * P :=
      Nat.mul_le_mul_left _ (le_trans hts.2.2.2 p0)
    have P1 : 1 ≤ P := le_trans t1 p0
    linarith only [l1, q1', f1, l2, q2', f2, l3, q3', e3, f4, P1]
  -- the twin at one argument list
  subst ht hP
  have top := pt_matB (n := 9) (Q := fun _ => True) (L := termArgs C es) rfl hs_true
    (pt_of_twin (h1 C es hQ) rfl hB0)
    (fun h => st1 h2 h3 hM hA C es hQ (RecordTerminalLeaf.flagP C es) (RecordTerminalLeaf.q₁ C es)
      (RecordTerminalLeaf.q₂ C es) b6 h jP tP nP pre hj htl hnl _ hB2 hB3 hBM hB1 hBA)
  have tw := pt_true top
  refine IsTwin.mono tw (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => hW) (fun _ => le_rfl)
  rw [out_eq, stack_eq]

end TermAsm

end RandomSubcubic

end LinearQuerySynthesis
