import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2BodyFacts
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2PayTJ

set_option autoImplicit false

/-!
`bodyP` (64 parameters `frontArgs H aK aU ++ pubArgs C₀ n p i`; the public numbers at `38, …, 63`):
1. copy to the heap: the ports of the front (`ports_twin_stmt`, at `a₁`), the chosen array
   (`chosen_twin_pf`, at `a₂`), the table of `GateFactor.front` (two G0 progressions, at `a₃`);
2. the front gates (G1d `front_twin`);
3. `base = ports[0]`; the payload (`pay_twin_lt_proved_stmt`) copied to the heap (at `a₄`); its gate part to the
   output (`outH`), `rb = base + |payGates|`;
4. the tag pins `[2, 3, 4]` to the heap (at `a_Z`); the eight-way read (G2 `read_twin`);
5. the ports of the body: `active = ports[1]`, `flag = ports[2]`, `K`, the winner word
   (`ports[3 …]`), `K`, the read outputs (a G0 progression from `rb + 18 K + 2`), `|child|`, the
   child pins (`ports[3 + K …]`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP

/-- The public numbers: parameters `38, …, 63`. -/
def pubAt : List Atom := (List.range 26).map fun t => Atom.var (38 + t)

/-- The table of the public front permutation, at depth 70 (`drop` at 51, `dim i` at 53). -/
def permP (Taff : LProg) : LProg :=
  .seq (Taff.call 3 70 [.var 51, .lit 1, .var 53]) (Taff.call 3 70 [.lit 0, .lit 1, .var 51])

/-- The ports of the body, at depth 85. -/
def portsP (Taff : LProg) : LProg :=
  .bind .add (.var 66) (.lit 1) <| .hget (.var 85) <|
  .bind .add (.var 66) (.lit 2) <| .hget (.var 87) <|
  .bind .add (.var 66) (.lit 3) <| .bind .add (.var 89) (.var 59) <|
  .bind .sub (.var 64) (.var 59) <| .bind .sub (.var 91) (.lit 3) <|
  .bind .mul (.var 59) (.lit 18) <| .bind .add (.var 80) (.var 93) <| .bind .add (.var 94) (.lit 2) <|
  .seq (outsP [.var 86, .var 88, .var 59]) <| .seq (outHP.call 2 96 [.var 89, .var 59]) <|
  .seq (outsP [.var 59]) <| .seq (Taff.call 3 96 [.var 95, .lit 3, .var 59]) <|
  .seq (outsP [.var 92]) (outHP.call 2 96 [.var 90, .var 92])

/-- **The body program.** -/
def bodyP (Tf Tp Tc Taff Tpay Tread : LProg) : LProg :=
  matP 64 (shiftP (Tp.call 38 64 (idArgs 38)) 64 1) <|
  matP 67 (shiftP (Tc.call 38 67 (idArgs 38)) 67 1) <|
  matP 70 (shiftP (permP Taff) 70 1) <|
  .seq (Tf.call 38 73 (idArgs 38)) <| .hget (.var 66) <|
  matP 74 (shiftP (Tpay.call 29 74 (pubAt ++ [.var 73, .var 69, .var 72])) 74 1) <|
  .bind .mul (.var 59) (.lit 8) <| .bind .sub (.var 74) (.var 77) <|
  .seq (outHP.call 2 79 [.var 76, .var 78]) <|
  .bind .div (.var 78) (.lit 3) <| .bind .add (.var 73) (.var 79) <| .bind .add (.var 76) (.var 78) <|
  matP 82 (shiftP (outsP [.lit 2, .lit 3, .lit 4]) 82 1) <|
  .seq (Tread.call 5 85 [.var 80, .var 59, .var 81, .var 84, .lit 3]) (portsP Taff)

section
variable {k : ℕ} {α : Type} {e : α → List ℤ} {Q : α → Mem → Prop} {B : ℕ}

/-- A twin for each value of a hidden parameter. -/
theorem twinEx {β : Type} (b0 : β) {T : LProg} {pre : β → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W Bf : List ℤ → ℕ} (h : ∀ b, IsTwin T k (pre b) out W Bf) :
    IsTwin T k (fun xs m => ∃ b, pre b xs m) out W Bf :=
  ⟨(h b0).ws, fun xs m hk ⟨b, hp⟩ => (h b).run xs m hk hp, fun xs m hk ⟨b, hp⟩ => (h b).work xs m hk hp,
    fun Z xs m hk ⟨b, hp⟩ => (h b).fits Z xs m hk hp⟩

/-- **A call whose callee's precondition depends on the hidden parameters.** -/
theorem callVA [Inhabited α] {T : LProg} {k' : ℕ} {preT : α → List ℤ → Mem → Prop} {o : List ℤ}
    {WT BT : ℕ} {args : List Atom}
    (h : ∀ A, IsTwin T k' (preT A) (fun _ _ => o) (fun _ => WT) (fun _ => BT))
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS k)
    (hpre : ∀ A m, Q A m → preT A (argVals (e A) args) m) (W : ℕ) (hW : WT ≤ W)
    (hB : ∀ Z, B ≤ Z → BT ≤ Z ∧ ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k' k args) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => o) (fun _ => W)
      (fun _ => B) := by
  have h' : IsTwin T k' (fun xs m => ∃ A, preT A xs m) (fun _ _ => o) (fun _ => WT) (fun _ => BT) :=
    twinEx default h
  exact h'.callT hk hargs _ (fun ys m _ ⟨A, hx, hQ⟩ => ⟨A, by rw [hx]; exact hpre A m hQ⟩) _ _
    (fun _ _ _ _ => hW) (fun Z _ _ _ _ hBZ => hB Z hBZ)

/-- **Output cells** with values independent of the hidden parameters. -/
theorem outsV (as : List Atom) (o : List ℤ) (ho : ∀ A, as.map (Atom.ev (e A)) = o)
    (hws : ∀ a ∈ as, a.WS k) (hlit : ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z) :
    IsTwin (outsP as) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => o) (fun _ => 2 * as.length)
      (fun _ => B) :=
  (isTwin_outs_T (k := k) (B := fun _ => B) as hws (fun _ Z h => hlit Z h)).mono
    (fun _ _ _ _ => trivial) (fun xs m _ ⟨A, hx, _⟩ => by rw [hx, ho]) (fun _ => le_rfl) (fun _ => le_rfl)

end

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis
