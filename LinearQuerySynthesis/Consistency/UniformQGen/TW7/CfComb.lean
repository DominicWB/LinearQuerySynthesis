import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfProg

/-!
The shared combinators (`TwinComb`, `TwinGlue`, `TwinIface`) specialised to a precondition
`ys = L ∧ P m` with a concrete list `L`, a constant output, and constant work and bit bounds: `bindE`,
`hgetE`, `outsE`, `callE`, `letE` (`IsTwin.mat` + `hget` + `callT`), `seqE`, `foldE` (`IsTwin.foldS`),
`unionE`, `wmono`. Work as in the final `TwinIface` (`mat`: `WT + 7·|outT| + WB + 10`; `foldS`:
`WI + K·(Wu + 7·Ls + 32) + 14·Ls + 32`). Each states its work exactly, so a chain of them computes the work of a program.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace CfP

open Exec Gen

theorem natAbs_lt_of_le_pow {x : ℤ} {B Z : ℕ} (h : x.natAbs < 2 ^ B) (hZ : B ≤ Z) : x.natAbs < 2 ^ Z :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hZ)

/-- Weaken the work and the bit bound. -/
theorem wmono {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W W' B B' : ℕ} (h : IsTwin T k pre out (fun _ => W) (fun _ => B)) (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin T k pre out (fun _ => W') (fun _ => B') :=
  h.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => hB)

/-- **A family of twins** with a common output map. -/
theorem unionE {ι : Type} {P : LProg} {k : ℕ} {pre : ι → List ℤ → Mem → Prop} {o : ι → List ℤ}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (hws : P.WS k)
    (h : ∀ i, IsTwin P k (pre i) (fun _ _ => o i) W B) (hout : ∀ i ys m, pre i ys m → out ys m = o i) :
    IsTwin P k (fun ys m => ∃ i, pre i ys m) out W B where
  ws := hws
  run ys m hl hp := by
    obtain ⟨i, hp⟩ := hp
    rw [hout i ys m hp]
    exact (h i).run ys m hl hp
  work ys m hl hp := by
    obtain ⟨i, hp⟩ := hp
    exact (h i).work ys m hl hp
  fits Z ys m hl hp := by
    obtain ⟨i, hp⟩ := hp
    exact (h i).fits Z ys m hl hp

/-- `bind o a b body` on exact parameters. -/
theorem bindE {body : LProg} {k : ℕ} {L : List ℤ} {P : Mem → Prop} {o : Op} {a b : Atom} {x : ℤ}
    {out : List ℤ} {WB B : ℕ} (hL : L.length = k) (ha : a.WS k) (hb : b.WS k)
    (hv : o.app (a.ev L) (b.ev L) = x) (hx : ∀ Z m, P m → B ≤ Z → MemB Z m → x.natAbs < 2 ^ Z)
    (h : IsTwin body (k + 1) (fun ys m => ys = L ++ [x] ∧ P m) (fun _ _ => out) (fun _ => WB)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun ys m => ys = L ∧ P m) (fun _ _ => out) (fun _ => 1 + WB)
      (fun _ => B) := by
  have := h.bind (pre := fun ys m => ys = L ∧ P m) o ha hb
    (fun xs m _ hp => by obtain ⟨rfl, hp⟩ := hp; rw [hv]; exact ⟨rfl, hp⟩) (fun _ => 1 + WB) (fun _ => B)
    (fun _ _ _ _ => le_rfl)
    (fun Z xs m _ hp hBZ _ hM _ _ => by obtain ⟨rfl, hp⟩ := hp; rw [hv]; exact ⟨hx Z m hp hBZ hM, hBZ⟩)
  exact this

/-- A value bound below `2 ^ B`. -/
theorem xB {P : Mem → Prop} {x : ℤ} {B : ℕ} (h : x.natAbs < 2 ^ B) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → x.natAbs < 2 ^ Z :=
  fun _ _ _ hZ _ => natAbs_lt_of_le_pow h hZ

/-- `hget a body` on exact parameters: the memory condition `P` gives the cell. -/
theorem hgetE {body : LProg} {k : ℕ} {L : List ℤ} {P P' : Mem → Prop} {a : Atom} {x : ℤ}
    {out : List ℤ} {WB B : ℕ} (ha : a.WS k)
    (hr : ∀ m, P m → (a.ev L).toNat < m.heap.length ∧ m.heap.getD (a.ev L).toNat 0 = x ∧ P' m)
    (h : IsTwin body (k + 1) (fun ys m => ys = L ++ [x] ∧ P' m) (fun _ _ => out) (fun _ => WB)
      (fun _ => B)) :
    IsTwin (.hget a body) k (fun ys m => ys = L ∧ P m) (fun _ _ => out) (fun _ => 2 + WB) (fun _ => B) := by
  have := h.hget (pre := fun ys m => ys = L ∧ P m) ha
    (fun xs m _ hp => by
      obtain ⟨rfl, hp⟩ := hp
      obtain ⟨-, e, h'⟩ := hr m hp
      rw [e]; exact ⟨rfl, h'⟩) (fun _ => 2 + WB) (fun _ => B) (fun _ _ _ _ => le_rfl)
    (fun Z xs m _ hp hBZ _ _ _ _ => by obtain ⟨rfl, hp⟩ := hp; exact ⟨(hr m hp).1, hBZ⟩)
  exact this

/-- Reading a heap list. -/
theorem heapAt_cell {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) :
    a + j < m.heap.length ∧ m.heap.getD (a + j) 0 = l.getD j 0 :=
  ⟨by have := h.1; omega, h.2 j hj⟩

/-- The output cells `as` on exact parameters. -/
theorem outsE {k : ℕ} {L : List ℤ} {P : Mem → Prop} {as : List Atom} {vals : List ℤ} {B : ℕ}
    (hws : ∀ a ∈ as, a.WS k) (hlit : ∀ a ∈ as, a.lmax ≤ B) (hv : as.map (Atom.ev L) = vals) :
    IsTwin (outsP as) k (fun ys m => ys = L ∧ P m) (fun _ _ => vals) (fun _ => 2 * as.length)
      (fun _ => B) :=
  (isTwin_outs (pre := fun ys m => ys = L ∧ P m) (B := fun _ => B) as hws
    (fun _ Z hZ a ha => TW5.lit_lt_of_le ((hlit a ha).trans hZ))).mono (fun _ _ _ h => h)
    (fun xs m _ hp => by rw [hp.1, hv]) (fun _ => le_rfl) (fun _ => le_rfl)

/-- A call on exact parameters. -/
theorem callE {G : LProg} {kG k : ℕ} {LG L : List ℤ} {P : Mem → Prop} {args : List Atom}
    {out : List ℤ} {WG B : ℕ}
    (hG : IsTwin G kG (fun ys _ => ys = LG ∧ True) (fun _ _ => out) (fun _ => WG) (fun _ => B))
    (hk : args.length = kG) (hws : ∀ a ∈ args, a.WS k) (hlit : ∀ a ∈ args, a.lmax ≤ B)
    (hv : argVals L args = LG) :
    IsTwin (G.call kG k args) k (fun ys m => ys = L ∧ P m) (fun _ _ => out) (fun _ => WG) (fun _ => B) :=
  hG.callT hk hws _ (fun ys m _ hp => ⟨by rw [hp.1, hv], trivial⟩) _ _ (fun _ _ _ _ => le_rfl)
    (fun Z ys m _ _ hBZ => ⟨hBZ, fun a ha => TW5.lit_lt_of_le ((hlit a ha).trans hBZ)⟩)

theorem getD_append_three (L : List ℤ) (j₁ j₂ j₃ : ℤ) :
    (L ++ [j₁, j₂, j₃]).getD (L.length + 2) 0 = j₃ := by
  simp [List.getD_eq_getElem?_getD]

/-- **`let`** on exact parameters: run `T`, bind the first cell of its output (level `k + 3`) and
call `R` on `args`. -/
theorem letE {T R : LProg} {k kR : ℕ} {L LR : List ℤ} {P : Mem → Prop} {x : ℤ} {rest out : List ℤ}
    {args : List Atom} {WT WR B : ℕ} (hL : L.length = k)
    (hT : IsTwin T k (fun ys m => ys = L ∧ P m) (fun _ _ => x :: rest) (fun _ => WT) (fun _ => B))
    (hk : args.length = kR) (hws : ∀ a ∈ args, a.WS (k + 4)) (hlit : ∀ a ∈ args, a.lmax ≤ B)
    (hv : ∀ j₁ j₂ j₃ : ℤ, argVals (L ++ [j₁, j₂, j₃, x]) args = LR)
    (hR : IsTwin R kR (fun ys _ => ys = LR ∧ True) (fun _ _ => out) (fun _ => WR) (fun _ => B)) :
    IsTwin (letP k T (R.call kR (k + 4) args)) k (fun ys m => ys = L ∧ P m) (fun _ _ => out)
      (fun _ => WT + 7 * (rest.length + 1) + WR + 12) (fun _ => B) := by
  have hC : IsTwin (R.call kR (k + 4) args) (k + 4) (fun ys _ => ∃ j₁ j₂ j₃ : ℤ, ys = L ++ [j₁, j₂, j₃, x])
      (fun _ _ => out) (fun _ => WR) (fun _ => B) :=
    hR.callT hk hws _ (fun ys m _ hp => by obtain ⟨j₁, j₂, j₃, rfl⟩ := hp; exact ⟨hv j₁ j₂ j₃, trivial⟩) _ _
      (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ _ hBZ => ⟨hBZ, fun a ha => TW5.lit_lt_of_le ((hlit a ha).trans hBZ)⟩)
  have hH : IsTwin (.hget (.var (k + 2)) (R.call kR (k + 4) args)) (k + 3)
      (fun ys m => ∃ (j₁ j₂ : ℤ) (a : ℕ), ys = L ++ [j₁, j₂, (a : ℤ)] ∧ a < m.heap.length ∧
        m.heap.getD a 0 = x)
      (fun _ _ => out) (fun _ => 2 + WR) (fun _ => B) := by
    refine hC.hget (a := .var (k + 2)) (show k + 2 < k + 3 by omega) ?_ _ _ (fun _ _ _ _ => le_rfl) ?_
    · intro ys m _ hp
      obtain ⟨j₁, j₂, a, rfl, -, hx⟩ := hp
      refine ⟨j₁, j₂, a, ?_⟩
      have e : (Atom.var (k + 2)).ev (L ++ [j₁, j₂, (a : ℤ)]) = a := by
        show (L ++ [j₁, j₂, (a : ℤ)]).getD (k + 2) 0 = a
        rw [← hL]; exact getD_append_three L j₁ j₂ a
      rw [e, Int.toNat_natCast, hx]
      simp
    · intro Z ys m _ hp hBZ _ _ _ _
      obtain ⟨j₁, j₂, a, rfl, ha, -⟩ := hp
      have e : (Atom.var (k + 2)).ev (L ++ [j₁, j₂, (a : ℤ)]) = a := by
        show (L ++ [j₁, j₂, (a : ℤ)]).getD (k + 2) 0 = a
        rw [← hL]; exact getD_append_three L j₁ j₂ a
      rw [e, Int.toNat_natCast]
      exact ⟨ha, hBZ⟩
  have hm := IsTwin.mat hT hH
    (fun xs m _ hp => by
      refine ⟨_, _, (T.run xs m).heap.length, by rw [hp.1]; rfl, ?_, ?_⟩
      · simp [matMem]
      · simp [matMem, List.getD_eq_getElem?_getD])
    (fun _ => WT + 7 * (rest.length + 1) + WR + 12) (fun _ => B) (fun _ _ _ _ => by simp only [List.length_cons]; omega)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  exact hm

/-- Two twins one after the other, on exact parameters (memory-free precondition). -/
theorem seqE {T₁ T₂ : LProg} {k : ℕ} {L : List ℤ} {o₁ o₂ : List ℤ} {W₁ W₂ B : ℕ}
    (h₁ : IsTwin T₁ k (fun ys _ => ys = L ∧ True) (fun _ _ => o₁) (fun _ => W₁) (fun _ => B))
    (h₂ : IsTwin T₂ k (fun ys _ => ys = L ∧ True) (fun _ _ => o₂) (fun _ => W₂) (fun _ => B)) :
    IsTwin (.seq T₁ T₂) k (fun ys _ => ys = L ∧ True) (fun _ _ => o₁ ++ o₂) (fun _ => W₁ + W₂)
      (fun _ => B) :=
  h₁.seq h₂ (fun _ _ _ hp => hp)

theorem getD_append_len (L : List ℤ) (x : ℤ) (r : List ℤ) : (L ++ x :: r).getD L.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

/-- **A fold with the state on the heap**, on exact parameters: the state after `i` steps is `s i`. -/
theorem foldE {init step : LProg} {k : ℕ} {L : List ℤ} {c : Atom} {K : ℕ} {s : ℕ → List ℤ}
    {WI Wu B : ℕ} (Ls : ℕ) (hL : L.length = k) (hc : c.WS k) (hK : (c.ev L).toNat = K) (hB : 2 ≤ B)
    (hcB : c.lmax ≤ B) (hLs : ∀ i ≤ K, (s i).length ≤ Ls) (hws : step.WS (k + 3))
    (hI : IsTwin init k (fun ys _ => ys = L ∧ True) (fun _ _ => s 0) (fun _ => WI) (fun _ => B))
    (hS : ∀ i a : ℕ, i < K → IsTwin step (k + 3)
      (fun ys m => ys = L ++ [(i : ℤ), (a : ℤ), ((s i).length : ℤ)] ∧ HeapAt m a (s i))
      (fun _ _ => s (i + 1)) (fun _ => Wu) (fun _ => B)) :
    IsTwin (foldSP k c init step) k (fun ys _ => ys = L ∧ True) (fun _ _ => s K)
      (fun _ => WI + K * (Wu + 7 * Ls + 32) + 14 * Ls + 32) (fun _ => B) := by
  have hS' : IsTwin step (k + 3)
      (fun ys m => ∃ q : {q : ℕ × ℕ // q.1 < K},
        ys = L ++ [(q.1.1 : ℤ), (q.1.2 : ℤ), ((s q.1.1).length : ℤ)] ∧ HeapAt m q.1.2 (s q.1.1))
      (fun ys _ => s ((ys.getD k 0).toNat + 1)) (fun _ => Wu) (fun _ => B) :=
    unionE hws (fun q => hS q.1.1 q.1.2 q.2) (fun q ys m hp => by
      rw [hp.1, ← hL, getD_append_len, Int.toNat_natCast])
  exact IsTwin.foldS hI hS' hc (fun _ => K) (fun _ => s) (fun _ => Wu) (fun _ => Ls) (fun _ => B)
    (fun xs m _ hp => by rw [hp.1, hK]) (fun _ i _ hi => hLs i hi) (fun _ _ _ _ hp => hp)
    (fun xs m _ hp => ⟨hp, rfl⟩)
    (fun xs m i a _ hp hi hH => by
      rw [hp.1]
      refine ⟨⟨⟨(i, a), hi⟩, rfl, hH⟩, ?_, le_rfl, le_rfl⟩
      show s (((L ++ [(i : ℤ), (a : ℤ), ((s i).length : ℤ)]).getD k 0).toNat + 1) = s (i + 1)
      rw [← hL, getD_append_len, Int.toNat_natCast])
    (fun _ => ⟨hB, le_rfl, hcB⟩)

end CfP

end LP

end IBC

end LinearQuerySynthesis

