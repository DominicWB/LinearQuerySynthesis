import LinearQuerySynthesis.RandomSubcubic.WiredTerminalDigits

/-! Public width for the wrapped-record circuit on every entrywise accepted
matrix, whether or not the column is a normalised quantum state. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredTerminalBounds
open SLC Exec OracleRecords TermS WiredTerminal
set_option maxHeartbeats 900000

theorem mass_le {C : Config} (X : ArrayAt C 0) (h : fits X=true) (c : Fin C.d₀ ⊕ Fin C.L)
    (i : Fin C.d₀) : colMs X.get c i ≤ 2 := by
  have hh := of_decide_eq_true h
  cases c with
  | inr _ => change (0:ℚ)≤2; norm_num
  | inl j =>
    obtain ⟨hr,hi⟩ := hh i j
    have re := abs_le.mp hr
    have im := abs_le.mp hi
    change ((X.get i j).re*(X.get i j).re+(X.get i j).im*(X.get i j).im)/4≤2
    nlinarith [mul_nonneg (show 0≤2-(X.get i j).re by linarith) (show 0≤2+(X.get i j).re by linarith),
      mul_nonneg (show 0≤2-(X.get i j).im by linarith) (show 0≤2+(X.get i j).im by linarith)]

theorem floor_le {d : ℕ} (Q : ℕ) (ms : Fin d → ℚ) (hm : ∀ i,0≤ms i) (h₂ : ∀ i,ms i≤2)
    (k : ℕ) (hk : k≤d) : cumF Q ms k≤2*d*Q := by
  apply (cumF_mono Q hm hk).trans
  unfold cumF
  rw [cumM_d]
  apply Nat.floor_le_of_le
  have hh : (∑ i,ms i)≤(d:ℚ)*2 := by
    calc _ ≤ ∑ _ : Fin d,(2:ℚ) := Finset.sum_le_sum (fun i _ => h₂ i)
         _ = _ := by simp
  push_cast
  linarith [mul_nonneg (show (0:ℚ)≤Q by positivity) (sub_nonneg.mpr hh)]

def fieldBits (d Q Bbits : ℕ) := 1+max Bbits (Nat.clog 2 (max (Q+1) (2*d*Q)))

private theorem cap (d Q b : ℕ) :
    0<fieldBits d Q b ∧ Q+1≤2^fieldBits d Q b ∧ 2^b≤2^fieldBits d Q b ∧ 2*d*Q≤2^fieldBits d Q b := by
  have h := Nat.le_pow_clog (by decide : 1<2) (max (Q+1) (2*d*Q))
  have m := Nat.pow_le_pow_right (by decide : 0<2)
    (show Nat.clog 2 (max (Q+1) (2*d*Q))≤fieldBits d Q b by unfold fieldBits;omega)
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show b≤fieldBits d Q b by unfold fieldBits;omega)
  exact ⟨by unfold fieldBits;omega,by omega,z,by omega⟩

def fields {d : ℕ} (Q : ℕ) (ms : Fin d → ℚ) (ph : Fin d → ℕ) (x : Fin d ⊕ Unit) (i : ℕ) :=
  if i=0 then leftOf Q ms x else if i=1 then lenOf Q ms x else phOf ph x

theorem record {C : Config} (X : ArrayAt C 0) (h : fits X=true) (c : Fin C.d₀ ⊕ Fin C.L)
    (x : Fin C.d₀ ⊕ Unit) :
    let ms := colMs X.get c
    let ph := colPh C.prec C.Bbits X.get c
    let a := fieldBits C.d₀ C.Q C.Bbits
    let W := SignedDivision.width a
    let g := WiredTerminalDigits.gates a C.Q (2^C.Bbits)
    let v := fields C.Q ms ph x
    WF (3*W) g ∧ g.length≤2+6*W^2*36 ∧ Holds (run (inBits W 3 (fun i => (v i:ℤ))) (3*W) g)
      (WiredTerminalDigits.out a C.Q (2^C.Bbits)) W (digits C.Q (2^C.Bbits) ms ph x : ℤ) := by
  dsimp only
  let ms := colMs X.get c
  let ph := colPh C.prec C.Bbits X.get c
  let a := fieldBits C.d₀ C.Q C.Bbits
  obtain ⟨apos,qb,bb,mass⟩ := cap C.d₀ C.Q C.Bbits
  have bound (k) (hk:k≤C.d₀) : cumF C.Q ms k≤2^a :=
    (floor_le C.Q ms (colMs_nonneg X.get c) (mass_le X h c) k hk).trans mass
  have hl : leftOf C.Q ms x≤2^a := by cases x with
                                        | inl i => exact bound _ i.isLt.le
                                        | inr _ => exact bound _ le_rfl
  have hs : lenOf C.Q ms x≤2^a := by
    cases x with
    | inl i => exact (Nat.sub_le _ _).trans (bound (i+1) i.isLt)
    | inr _ => exact (Nat.sub_le _ _).trans ((Nat.le_succ _).trans qb)
  have hp : phOf ph x≤2^a := by
    cases x with
    | inl i => exact (colPh_lt _ _ X.get c i).le.trans bb
    | inr _ => exact Nat.zero_le _
  have hv (i : ℕ) (_ : i<3) : fields C.Q ms ph x i≤2^a := by
    by_cases h₀ : i=0
    · simpa only [fields,ite_eq_left h₀] using hl
    · by_cases h₁ : i=1
      · simpa only [fields,ite_eq_right h₀,ite_eq_left h₁] using hs
      · simpa only [fields,ite_eq_right h₀,ite_eq_right h₁] using hp
  have proof := WiredTerminalDigits.circuit apos qb (Nat.two_pow_pos C.Bbits) bb (fields C.Q ms ph x) hv
  simpa only [fields,ite_true,Nat.reduceEqDiff,ite_false,digits] using proof

end LinearQuerySynthesis.RandomSubcubic.WiredTerminalBounds
