import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.E8
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Stp`, `letsP`, `letsEnv`, `LetsWS`, `letsLmax`, `letsEnv_prefix`, ...). -/

namespace LinearQuerySynthesis

namespace TW18

open IBC IBC.LP

/-- One binder: an operation and its two operands. -/
abbrev Stp : Type := Op × Atom × Atom

/-- The binders `L`, then `body`. -/
def letsP : List Stp → LProg → LProg
  | [], body => body
  | (o, a, b) :: L, body => .bind o a b (letsP L body)

/-- The environment after the binders. -/
def letsEnv : List Stp → List ℤ → List ℤ
  | [], xs => xs
  | (o, a, b) :: L, xs => letsEnv L (xs ++ [o.app (a.ev xs) (b.ev xs)])

/-- The binders are well scoped from depth `k`. -/
def LetsWS : ℕ → List Stp → Prop
  | _, [] => True
  | k, (_, a, b) :: L => a.WS k ∧ b.WS k ∧ LetsWS (k + 1) L

/-- The largest literal of the binders. -/
def letsLmax : List Stp → ℕ
  | [] => 0
  | (_, a, b) :: L => max (max a.lmax b.lmax) (letsLmax L)

theorem letsEnv_prefix : ∀ (L : List Stp) (xs : List ℤ), ∃ t, letsEnv L xs = xs ++ t
  | [], xs => ⟨[], by simp [letsEnv]⟩
  | (o, a, b) :: L, xs => by
    obtain ⟨t, ht⟩ := letsEnv_prefix L (xs ++ [o.app (a.ev xs) (b.ev xs)])
    exact ⟨o.app (a.ev xs) (b.ev xs) :: t, by simp [letsEnv, ht]⟩

theorem letsEnv_length : ∀ (L : List Stp) (xs : List ℤ), (letsEnv L xs).length = xs.length + L.length
  | [], xs => by simp [letsEnv]
  | (o, a, b) :: L, xs => by
    simp only [letsEnv, letsEnv_length L, List.length_append, List.length_cons, List.length_nil]
    omega

theorem run_letsP : ∀ (L : List Stp) (body : LProg) (xs : List ℤ) (m : Mem),
    (letsP L body).run xs m = body.run (letsEnv L xs) m
  | [], _, _, _ => rfl
  | (_, _, _) :: L, body, _, m => run_letsP L body _ m

theorem work_letsP : ∀ (L : List Stp) (body : LProg) (xs : List ℤ) (m : Mem),
    (letsP L body).work xs m = L.length + body.work (letsEnv L xs) m
  | [], _, _, _ => by simp [letsP, letsEnv]
  | (_, _, _) :: L, body, _, m => by
    simp only [letsP, LProg.work, work_letsP L body _ m, letsEnv, List.length_cons]
    omega

theorem fits_letsP {Z : ℕ} : ∀ (L : List Stp) (body : LProg) (xs : List ℤ) (m : Mem),
    (∀ w ∈ (letsEnv L xs).drop xs.length, w.natAbs < 2 ^ Z) → body.Fits Z (letsEnv L xs) m →
    (letsP L body).Fits Z xs m
  | [], _, _, _, _, hb => hb
  | (o, a, b) :: L, body, xs, m, hv, hb => by
    refine ⟨?_, fits_letsP L body _ m (fun w hw => hv w ?_) hb⟩
    · apply hv
      obtain ⟨t, ht⟩ := letsEnv_prefix L (xs ++ [o.app (a.ev xs) (b.ev xs)])
      show _ ∈ (letsEnv L _).drop xs.length
      rw [ht, List.append_assoc, List.drop_left]
      simp
    · obtain ⟨t, ht⟩ := letsEnv_prefix L (xs ++ [o.app (a.ev xs) (b.ev xs)])
      show _ ∈ (letsEnv L _).drop xs.length
      rw [ht] at hw ⊢
      rw [List.append_assoc, List.drop_left]
      simp only [List.length_append, List.length_cons, List.length_nil] at hw
      rw [List.drop_left' (by simp)] at hw
      simp [hw]

theorem ws_letsP : ∀ (L : List Stp) (k : ℕ) (body : LProg), LetsWS k L → body.WS (k + L.length) →
    (letsP L body).WS k
  | [], k, body, _, hb => by simpa [letsP] using hb
  | (_, _, _) :: L, k, body, ⟨ha, hb', hL⟩, hb =>
    ⟨ha, hb', ws_letsP L (k + 1) body hL (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩

theorem lmax_letsP : ∀ (L : List Stp) (body : LProg), (letsP L body).lmax = max (letsLmax L) body.lmax
  | [], body => by simp [letsP, letsLmax]
  | (_, a, b) :: L, body => by
    simp only [letsP, LProg.lmax, lmax_letsP L body, letsLmax]
    omega

theorem envB_append' {Z : ℕ} {xs t : List ℤ} (hE : EnvB Z xs) (ht : ∀ w ∈ t, w.natAbs < 2 ^ Z) :
    EnvB Z (xs ++ t) := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · exact hE w hw
  · exact ht w hw

/-- **Binders before a twin**: the values bound by `L` are below `2^Z` at every admissible width. -/
theorem IsTwin.lets (L : List Stp) {k : ℕ} {body : LProg} {pre preB : List ℤ → Mem → Prop}
    {outB : List ℤ → Mem → List ℤ} {WB BB : List ℤ → ℕ}
    (h : IsTwin body (k + L.length) preB outB WB BB) (hws : LetsWS k L)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (letsEnv L xs) m)
    (W B : List ℤ → ℕ) (hW : ∀ xs m, xs.length = k → pre xs m → L.length + WB (letsEnv L xs) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z →
      (∀ w ∈ (letsEnv L xs).drop k, w.natAbs < 2 ^ Z) ∧ BB (letsEnv L xs) ≤ Z) :
    IsTwin (letsP L body) k pre (fun xs m => outB (letsEnv L xs) m) W B where
  ws := ws_letsP L k body hws h.ws
  run xs m hl hp := by
    rw [run_letsP]
    exact h.run _ m (by rw [letsEnv_length, hl]) (hpre xs m hl hp)
  work xs m hl hp := by
    rw [work_letsP]
    have := h.work _ m (by rw [letsEnv_length, hl]) (hpre xs m hl hp)
    have := hW xs m hl hp
    omega
  fits Z xs m hl hp hBZ hE hM h1 h2 := by
    obtain ⟨hv, hb⟩ := hB Z xs m hl hp hBZ hE hM h1 h2
    have hw := hW xs m hl hp
    have EB : EnvB Z (letsEnv L xs) := by
      obtain ⟨t, ht⟩ := letsEnv_prefix L xs
      have hd : (letsEnv L xs).drop k = t := by rw [ht, ← hl, List.drop_left]
      rw [ht]
      exact envB_append' hE (fun w hw => hv w (by rw [hd]; exact hw))
    obtain ⟨F, M⟩ := h.fits Z _ m (by rw [letsEnv_length, hl]) (hpre xs m hl hp) hb EB hM (by omega) (by omega)
    refine ⟨fits_letsP L body xs m (by rw [hl]; exact hv) F, ?_⟩
    rw [run_letsP]
    exact M

end TW18

end LinearQuerySynthesis
