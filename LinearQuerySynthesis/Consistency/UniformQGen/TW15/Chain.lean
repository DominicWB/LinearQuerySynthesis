import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Kit

set_option autoImplicit false

/-!
A chain is a list of steps, each a machine operation `bind o a b` (`(some o, a, b)`) or a heap read
`hget a` (`(none, a, _)`), followed by a body. `chainP L body` is the program, `chainEnv m L xs` the
environment it leaves, `chainOK` its fit conditions; **`chain_tw`**: a twin of the body is a twin of
the chain, the body seeing the chain's environment.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW15

open Exec Gen

/-- One step: `(some o, a, b)` binds `o a b`; `(none, a, _)` reads the heap cell at `a`. -/
abbrev Stq : Type := Option Op × Atom × Atom

/-- The program of a chain. -/
def chainP : List Stq → LProg → LProg
  | [], body => body
  | (some o, a, b) :: L, body => .bind o a b (chainP L body)
  | (none, a, _) :: L, body => .hget a (chainP L body)

/-- The value of one step. -/
def stepV (m : Mem) (xs : List ℤ) : Stq → ℤ
  | (some o, a, b) => o.app (a.ev xs) (b.ev xs)
  | (none, a, _) => m.heap.getD (a.ev xs).toNat 0

/-- The environment after a chain. -/
def chainEnv (m : Mem) : List Stq → List ℤ → List ℤ
  | [], xs => xs
  | s :: L, xs => chainEnv m L (xs ++ [stepV m xs s])

/-- The cost of a chain. -/
def chainCost : List Stq → ℕ
  | [] => 0
  | (some _, _, _) :: L => 1 + chainCost L
  | (none, _, _) :: L => 2 + chainCost L

/-- The fit conditions of a chain: every bound value below `2^Z`, every heap read inside the heap. -/
def chainOK (Z : ℕ) (m : Mem) : List Stq → List ℤ → Prop
  | [], _ => True
  | (some o, a, b) :: L, xs => (o.app (a.ev xs) (b.ev xs)).natAbs < 2 ^ Z ∧
      chainOK Z m L (xs ++ [o.app (a.ev xs) (b.ev xs)])
  | (none, a, _) :: L, xs => (a.ev xs).toNat < m.heap.length ∧
      chainOK Z m L (xs ++ [m.heap.getD (a.ev xs).toNat 0])

/-- The steps are well scoped from depth `k`. -/
def ChainWS : ℕ → List Stq → Prop
  | _, [] => True
  | k, (some _, a, b) :: L => a.WS k ∧ b.WS k ∧ ChainWS (k + 1) L
  | k, (none, a, _) :: L => a.WS k ∧ ChainWS (k + 1) L

theorem run_chainP : ∀ (L : List Stq) (body : LProg) (xs : List ℤ) (m : Mem),
    (chainP L body).run xs m = body.run (chainEnv m L xs) m
  | [], _, _, _ => rfl
  | (some _, _, _) :: L, body, _, m => run_chainP L body _ m
  | (none, _, _) :: L, body, _, m => run_chainP L body _ m

theorem work_chainP : ∀ (L : List Stq) (body : LProg) (xs : List ℤ) (m : Mem),
    (chainP L body).work xs m = chainCost L + body.work (chainEnv m L xs) m
  | [], _, _, _ => by simp [chainP, chainEnv, chainCost]
  | (some _, _, _) :: L, body, _, m => by
    simp only [chainP, LProg.work, work_chainP L body _ m, chainEnv, chainCost, stepV]
    omega
  | (none, _, _) :: L, body, _, m => by
    simp only [chainP, LProg.work, work_chainP L body _ m, chainEnv, chainCost, stepV]
    omega

theorem fits_chainP {Z : ℕ} : ∀ (L : List Stq) (body : LProg) (xs : List ℤ) (m : Mem),
    chainOK Z m L xs → body.Fits Z (chainEnv m L xs) m → (chainP L body).Fits Z xs m
  | [], _, _, _, _, hb => hb
  | (some _, _, _) :: L, body, _, m, ⟨h1, h2⟩, hb => ⟨h1, fits_chainP L body _ m h2 hb⟩
  | (none, _, _) :: L, body, _, m, ⟨h1, h2⟩, hb => ⟨h1, fits_chainP L body _ m h2 hb⟩

theorem ws_chainP : ∀ (L : List Stq) (k : ℕ) {body : LProg}, ChainWS k L → body.WS (k + L.length) →
    (chainP L body).WS k
  | [], k, _, _, hb => by simpa [chainP] using hb
  | (some _, _, _) :: L, k, _, ⟨ha, hb', hL⟩, hb => ⟨ha, hb', ws_chainP L (k + 1) hL (by
      simp only [List.length_cons] at hb; rwa [Nat.add_assoc, Nat.add_comm 1])⟩
  | (none, _, _) :: L, k, _, ⟨ha, hL⟩, hb => ⟨ha, ws_chainP L (k + 1) hL (by
      simp only [List.length_cons] at hb; rwa [Nat.add_assoc, Nat.add_comm 1])⟩

theorem chainEnv_prefix (m : Mem) : ∀ (L : List Stq) (xs : List ℤ),
    ∃ t, chainEnv m L xs = xs ++ t ∧ t.length = L.length
  | [], xs => ⟨[], by simp [chainEnv]⟩
  | s :: L, xs => by
    obtain ⟨t, ht, hl⟩ := chainEnv_prefix m L (xs ++ [stepV m xs s])
    exact ⟨stepV m xs s :: t, by simp [chainEnv, ht], by simp [hl]⟩

theorem chainEnv_length (m : Mem) (L : List Stq) (xs : List ℤ) :
    (chainEnv m L xs).length = xs.length + L.length := by
  obtain ⟨t, ht, hl⟩ := chainEnv_prefix m L xs
  rw [ht, List.length_append, hl]

theorem chainEnv_append (m : Mem) : ∀ (L₁ L₂ : List Stq) (xs : List ℤ),
    chainEnv m (L₁ ++ L₂) xs = chainEnv m L₂ (chainEnv m L₁ xs)
  | [], _, _ => rfl
  | s :: L₁, L₂, xs => chainEnv_append m L₁ L₂ (xs ++ [stepV m xs s])

theorem chainCost_append : ∀ (L₁ L₂ : List Stq), chainCost (L₁ ++ L₂) = chainCost L₁ + chainCost L₂
  | [], _ => by simp [chainCost]
  | (some _, _, _) :: L₁, L₂ => by
    simp only [List.cons_append, chainCost, chainCost_append L₁ L₂]; omega
  | (none, _, _) :: L₁, L₂ => by
    simp only [List.cons_append, chainCost, chainCost_append L₁ L₂]; omega

theorem chainOK_append {Z : ℕ} (m : Mem) : ∀ (L₁ L₂ : List Stq) (xs : List ℤ),
    chainOK Z m L₁ xs → chainOK Z m L₂ (chainEnv m L₁ xs) → chainOK Z m (L₁ ++ L₂) xs
  | [], _, _, _, h => h
  | (some _, _, _) :: L₁, L₂, _, ⟨h1, h2⟩, h => ⟨h1, chainOK_append m L₁ L₂ _ h2 h⟩
  | (none, _, _) :: L₁, L₂, _, ⟨h1, h2⟩, h => ⟨h1, chainOK_append m L₁ L₂ _ h2 h⟩

theorem chainWS_append : ∀ (L₁ L₂ : List Stq) (k : ℕ), ChainWS k L₁ → ChainWS (k + L₁.length) L₂ →
    ChainWS k (L₁ ++ L₂)
  | [], _, k, _, h => by simpa using h
  | (some _, _, _) :: L₁, L₂, k, ⟨ha, hb, h1⟩, h2 => ⟨ha, hb, chainWS_append L₁ L₂ (k + 1) h1 (by
      simp only [List.length_cons] at h2; rwa [Nat.add_assoc, Nat.add_comm 1])⟩
  | (none, _, _) :: L₁, L₂, k, ⟨ha, h1⟩, h2 => ⟨ha, chainWS_append L₁ L₂ (k + 1) h1 (by
      simp only [List.length_cons] at h2; rwa [Nat.add_assoc, Nat.add_comm 1])⟩

/-- **A chain of bindings before a twin.** -/
theorem chain_tw (L : List Stq) {k : ℕ} {body : LProg} {pre preB : List ℤ → Mem → Prop}
    {outB : List ℤ → Mem → List ℤ} {WB BB : List ℤ → ℕ}
    (hb : IsTwin body (k + L.length) preB outB WB BB) (hws : ChainWS k L)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (chainEnv m L xs) m)
    (W B : List ℤ → ℕ) (hW : ∀ xs m, xs.length = k → pre xs m → chainCost L + WB (chainEnv m L xs) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z →
      chainOK Z m L xs ∧ (∀ v ∈ (chainEnv m L xs).drop k, v.natAbs < 2 ^ Z) ∧ BB (chainEnv m L xs) ≤ Z) :
    IsTwin (chainP L body) k pre (fun xs m => outB (chainEnv m L xs) m) W B := by
  have hE : ∀ xs m, xs.length = k → xs ++ (chainEnv m L xs).drop k = chainEnv m L xs := by
    intro xs m hl
    obtain ⟨t, ht, -⟩ := chainEnv_prefix m L xs
    rw [ht, ← hl, List.drop_left]
  have h := IsTwin.extN (P := chainP L body) (pre := pre) hb (fun xs m => (chainEnv m L xs).drop xs.length)
    (fun xs m => by rw [List.length_drop, chainEnv_length]; omega) (chainCost L)
    (fun Z xs m => chainOK Z m L xs) (ws_chainP L k hws hb.ws)
    (fun xs m hl => by rw [run_chainP, hl, hE xs m hl])
    (fun xs m hl => by rw [work_chainP, hl, hE xs m hl])
    (fun Z xs m hl hc hf => fits_chainP L body xs m hc (by rw [hl, hE xs m hl] at hf; exact hf))
    (fun xs m hl hp => by rw [hl, hE xs m hl]; exact hpre xs m hl hp) W B
    (fun xs m hl hp => by rw [hl, hE xs m hl]; exact hW xs m hl hp)
    (fun Z xs m hl hp hBZ hEn hM h1 h2 => by
      obtain ⟨a, b, c⟩ := hB Z xs m hl hp hBZ hEn hM h1 h2
      exact ⟨a, by rw [hl]; exact b, by rw [hl, hE xs m hl]; exact c⟩)
  refine h.mono (fun _ _ _ h => h) (fun xs m hl _ => ?_) (fun _ => le_refl _) (fun _ => le_refl _)
  rw [hl, hE xs m hl]

end TW15

end LP

end IBC

end LinearQuerySynthesis
