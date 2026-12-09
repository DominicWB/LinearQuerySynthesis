import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Lib
set_option autoImplicit false

/-!
* `stageP`: a heap-state loop (`stLoopP`) whose body calls a program on the old environment and the
  final state (`argsR`), so every stage of a chain sees a fixed list of values. `stage_twin`.
* `lets_twin'`: `lets_twin` on a fixed environment.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

/-- The call arguments after a heap-state loop: the old environment, then the final state. -/
def argsR (k : ℕ) : List Atom := (List.range k).map Atom.var ++ [.var (k + 2), .var (k + 4)]

theorem argsR_length (k : ℕ) : (argsR k).length = k + 2 := by simp [argsR]

theorem argsR_ws (k : ℕ) : ∀ a ∈ argsR k, a.WS (k + 5) := by
  intro a ha
  simp only [argsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with ⟨j, hj, rfl⟩ | rfl | rfl
  · show j < k + 5; omega
  · show k + 2 < k + 5; omega
  · show k + 4 < k + 5; omega

theorem argsLmax_zero : ∀ (args : List Atom), (∀ a ∈ args, a.lmax = 0) → TW5.argsLmax args = 0
  | [], _ => rfl
  | a :: l, h => by
    have h1 := argsLmax_zero l (fun b hb => h b (List.mem_cons_of_mem a hb))
    have h2 : a.lmax = 0 := h a (by simp)
    simp only [TW5.argsLmax, List.map_cons, List.foldr_cons] at h1 ⊢
    rw [h2, h1]
    rfl

theorem argsR_lmax (k : ℕ) : TW5.argsLmax (argsR k) = 0 := by
  apply argsLmax_zero
  intro a ha
  simp only [argsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with ⟨j, _, rfl⟩ | rfl | rfl <;> rfl

theorem argVals_readEnv {xs : List ℤ} {k : ℕ} (hk : xs.length = k) (h u v : ℤ) :
    argVals (readEnv xs h u v) (argsR k) = xs ++ [u, v] := by
  subst hk
  simp only [argVals, argsR, List.map_append, List.map_map, readEnv]
  congr 1
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Atom.ev,
      List.getD_eq_getElem?_getD]
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
    rfl
  · simp [Atom.ev, List.getD_eq_getElem?_getD]

/-- **A stage**: a heap-state loop, then the program `T` on the old environment and the final
state. -/
def stageP (k : ℕ) (x0 y0 c : Atom) (L : List Stp) (fA gA : Atom) (T : LProg) : LProg :=
  stLoopP k x0 y0 c L fA gA (T.call (k + 2) (k + 5) (argsR k))

/-- **A stage on a fixed environment is a twin.** -/
theorem stage_twin {k : ℕ} {x0 y0 c fA gA : Atom} {L : List Stp} {T : LProg} (V : List ℤ)
    (hV : V.length = k) {O : List ℤ} {WT BT : ℕ} (K : ℕ) (st : ℕ → ℤ × ℤ) (Bc : ℕ)
    (hT : IsTwin T (k + 2) (fun ys _ => ys = V ++ [(st K).1, (st K).2]) (fun _ _ => O)
      (fun _ => WT) (fun _ => BT))
    (hx0 : x0.WS k) (hy0 : y0.WS k) (hc : c.WS k) (hcl : c.lmax = 0)
    (hws : LetsWS (k + 6) L) (hf : fA.WS (k + 6 + L.length)) (hg : gA.WS (k + 6 + L.length))
    (hK : (c.ev V).toNat = K) (h0 : st 0 = (x0.ev V, y0.ev V))
    (hst : ∀ i < K, ∀ h : ℤ, (fA.ev (letsEnv L (stepEnv V i h (st i).1 (st i).2)),
      gA.ev (letsEnv L (stepEnv V i h (st i).1 (st i).2))) = st (i + 1))
    (hBv : ∀ i < K, ∀ h : ℤ,
      ∀ w ∈ (letsEnv L (stepEnv V i h (st i).1 (st i).2)).drop (k + 6), w.natAbs < 2 ^ Bc)
    (hlit : x0.lmax ≤ Bc ∧ y0.lmax ≤ Bc ∧ (stepP k L fA gA).lmax < 2 ^ Bc)
    (W B : ℕ) (hW : 6 + K * (13 + L.length) + (7 + WT) ≤ W) (hB : Bc ≤ B ∧ BT ≤ B) :
    IsTwin (stageP k x0 y0 c L fA gA T) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => W)
      (fun _ => B) := by
  have hC := TW5.call hT (argsR k) (argsR_length k) (argsR_ws k)
    (fun ys _ => ∃ h : ℤ, ys = readEnv V h (st K).1 (st K).2)
    (fun ys m _ hp => by obtain ⟨h, rfl⟩ := hp; exact argVals_readEnv hV h _ _)
  refine stLoop_twin (P := fun xs => xs = V) (preB := fun ys => ∃ h : ℤ, ys = readEnv V h (st K).1 (st K).2)
    hC hx0 hy0 hc hcl hws hf hg (fun _ => K) (fun _ => st) (fun _ => Bc)
    (fun xs _ hp => by subst hp; exact hK) (fun xs _ hp => by subst hp; exact h0)
    (fun xs _ hp => by subst hp; exact hst) (fun xs _ hp => by subst hp; exact hBv)
    (fun xs _ => hlit) (fun xs h _ hp => by subst hp; exact ⟨h, rfl⟩) (fun _ => O)
    (fun _ _ _ _ _ => rfl) (fun _ => W) (fun _ => B)
    (fun xs h _ hp => by subst hp; exact hW)
    (fun xs h _ hp => by
      subst hp
      refine ⟨hB.1, ?_⟩
      simp only [argsR_lmax]
      exact max_le hB.2 (Nat.zero_le _))

/-- **`lets_twin` on a fixed environment.** -/
theorem lets_twin' (L : List Stp) {k : ℕ} {body : LProg} (V : List ℤ) (hV : V.length = k)
    {O : List ℤ} {WB BB : ℕ}
    (hb : IsTwin body (k + L.length) (fun ys _ => ys = letsEnv L V) (fun _ _ => O) (fun _ => WB)
      (fun _ => BB))
    (hws : LetsWS k L) (W B : ℕ) (hW : L.length + WB ≤ W) (hB : BB ≤ B)
    (hv : ∀ v ∈ (letsEnv L V).drop k, v.natAbs < 2 ^ B) :
    IsTwin (letsP L body) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => W) (fun _ => B) :=
  lets_twin L (pre := fun xs => xs = V) (preB := fun ys => ys = letsEnv L V) (fun _ => W) (fun _ => B)
    hb hws (fun xs _ hp => by rw [hp]) (fun xs _ hp => by subst hp; exact hW)
    (fun xs _ hp => by subst hp; exact ⟨hB, hv⟩)

end TN

end LP

end IBC

end LinearQuerySynthesis

