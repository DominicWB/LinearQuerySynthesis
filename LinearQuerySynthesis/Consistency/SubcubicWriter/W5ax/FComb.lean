import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`HP`, `HP.run`, `HP.and`, `hp_true`, `hp_heapAt`, `getD_append_len_zero`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace FrE

open Exec Gen

/-- **A heap condition**: it reads only the heap and survives its growth. -/
def HP (P : Mem → Prop) : Prop := ∀ (m m' : Mem) (t : List ℤ), P m → m'.heap = m.heap ++ t → P m'

theorem HP.run {P : Mem → Prop} (hP : HP P) {m : Mem} (h : P m) (T : LProg) (env : List ℤ) :
    P (T.run env m) := by
  obtain ⟨t, ht⟩ := run_hprefix T env m
  exact hP m _ t h ht

theorem HP.and {P Q : Mem → Prop} (hP : HP P) (hQ : HP Q) : HP (fun m => P m ∧ Q m) :=
  fun m m' t h e => ⟨hP m m' t h.1 e, hQ m m' t h.2 e⟩

theorem hp_true : HP (fun _ => True) := fun _ _ _ _ _ => trivial

theorem hp_heapAt (a : ℕ) (l : List ℤ) : HP (fun m => HeapAt m a l) := by
  intro m m' t h e
  refine ⟨?_, fun j hj => ?_⟩
  · rw [e, List.length_append]; have := h.1; omega
  · rw [e, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem getD_append_len_zero (L : List ℤ) (x : ℤ) (r : List ℤ) : (L ++ x :: r).getD L.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem natAbs_lt_of_le_pow {x : ℤ} {B Z : ℕ} (h : x.natAbs < 2 ^ B) (hZ : B ≤ Z) : x.natAbs < 2 ^ Z :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hZ)

/-- A natural number below `N` fits every width at least `N.size`. -/
theorem natB {P : Mem → Prop} {x N B : ℕ} (hx : x ≤ N) (hB : N.size ≤ B) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → ((x : ℤ)).natAbs < 2 ^ Z := by
  intro Z _ _ hZ _
  rw [Int.natAbs_natCast]
  exact lt_of_lt_of_le (lt_of_le_of_lt hx (Nat.lt_size_self N))
    (Nat.pow_le_pow_right (by norm_num) (hB.trans hZ))

/-- Weaken the work and the bit bound. -/
theorem wmono {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W W' B B' : ℕ} (h : IsTwin T k pre out (fun _ => W) (fun _ => B)) (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin T k pre out (fun _ => W') (fun _ => B') :=
  h.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => hB)

/-- Change a constant output along an equation. -/
theorem omono {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {o o' : List ℤ} {W B : List ℤ → ℕ}
    (h : IsTwin T k pre (fun _ _ => o) W B) (e : o = o') : IsTwin T k pre (fun _ _ => o') W B :=
  e ▸ h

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
    {out : List ℤ} {WB B : ℕ} (ha : a.WS k) (hb : b.WS k)
    (hv : o.app (a.ev L) (b.ev L) = x) (hx : ∀ Z m, P m → B ≤ Z → MemB Z m → x.natAbs < 2 ^ Z)
    (h : IsTwin body (k + 1) (fun ys m => ys = L ++ [x] ∧ P m) (fun _ _ => out) (fun _ => WB)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun ys m => ys = L ∧ P m) (fun _ _ => out) (fun _ => 1 + WB)
      (fun _ => B) :=
  h.bind (pre := fun ys m => ys = L ∧ P m) o ha hb
    (fun xs m _ hp => by obtain ⟨rfl, hp⟩ := hp; rw [hv]; exact ⟨rfl, hp⟩) (fun _ => 1 + WB) (fun _ => B)
    (fun _ _ _ _ => le_rfl)
    (fun Z xs m _ hp hBZ _ hM _ _ => by obtain ⟨rfl, hp⟩ := hp; rw [hv]; exact ⟨hx Z m hp hBZ hM, hBZ⟩)

/-- `hget a body` on exact parameters: the memory condition `P` gives the cell. -/
theorem hgetE {body : LProg} {k : ℕ} {L : List ℤ} {P : Mem → Prop} {a : Atom} {x : ℤ}
    {out : List ℤ} {WB B : ℕ} (ha : a.WS k)
    (hr : ∀ m, P m → (a.ev L).toNat < m.heap.length ∧ m.heap.getD (a.ev L).toNat 0 = x)
    (h : IsTwin body (k + 1) (fun ys m => ys = L ++ [x] ∧ P m) (fun _ _ => out) (fun _ => WB)
      (fun _ => B)) :
    IsTwin (.hget a body) k (fun ys m => ys = L ∧ P m) (fun _ _ => out) (fun _ => 2 + WB) (fun _ => B) :=
  h.hget (pre := fun ys m => ys = L ∧ P m) ha
    (fun xs m _ hp => by
      obtain ⟨rfl, hp⟩ := hp
      rw [(hr m hp).2]; exact ⟨rfl, hp⟩) (fun _ => 2 + WB) (fun _ => B) (fun _ _ _ _ => le_rfl)
    (fun Z xs m _ hp hBZ _ _ _ _ => by obtain ⟨rfl, hp⟩ := hp; exact ⟨(hr m hp).1, hBZ⟩)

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

/-- A call on exact parameters, the callee's heap condition implied by the caller's. -/
theorem callE {G : LProg} {kG k : ℕ} {LG L : List ℤ} {P PG : Mem → Prop} {args : List Atom}
    {out : List ℤ} {WG BG B : ℕ}
    (hG : IsTwin G kG (fun ys m => ys = LG ∧ PG m) (fun _ _ => out) (fun _ => WG) (fun _ => BG))
    (hk : args.length = kG) (hws : ∀ a ∈ args, a.WS k) (hlit : ∀ a ∈ args, a.lmax ≤ B)
    (hBG : ∀ m, P m → BG ≤ B) (hv : argVals L args = LG) (hP : ∀ m, P m → PG m) :
    IsTwin (G.call kG k args) k (fun ys m => ys = L ∧ P m) (fun _ _ => out) (fun _ => WG) (fun _ => B) :=
  hG.callT hk hws _ (fun ys m _ hp => ⟨by rw [hp.1, hv], hP m hp.2⟩) _ _ (fun _ _ _ _ => le_rfl)
    (fun Z ys m _ hp hBZ => ⟨(hBG m hp.2).trans hBZ, fun a ha => TW5.lit_lt_of_le ((hlit a ha).trans hBZ)⟩)

/-- Two twins one after the other, on exact parameters. -/
theorem seqE {T₁ T₂ : LProg} {k : ℕ} {L : List ℤ} {P : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B : ℕ}
    (hP : HP P)
    (h₁ : IsTwin T₁ k (fun ys m => ys = L ∧ P m) (fun _ _ => o₁) (fun _ => W₁) (fun _ => B))
    (h₂ : IsTwin T₂ k (fun ys m => ys = L ∧ P m) (fun _ _ => o₂) (fun _ => W₂) (fun _ => B)) :
    IsTwin (.seq T₁ T₂) k (fun ys m => ys = L ∧ P m) (fun _ _ => o₁ ++ o₂) (fun _ => W₁ + W₂)
      (fun _ => B) :=
  h₁.seq h₂ (fun xs _ _ hp => ⟨hp.1, hP.run hp.2 T₁ xs⟩)

/-- **`let`** on exact parameters: run `T`, copy its output `o` to the heap (address at level `k + 2`,
length at level `k`) and continue with `body`. -/
theorem matE {T body : LProg} {k : ℕ} {L : List ℤ} {P : Mem → Prop} {o out : List ℤ} {WT WB B : ℕ}
    (hP : HP P) (hL : L.length = k)
    (hT : IsTwin T k (fun ys m => ys = L ∧ P m) (fun _ _ => o) (fun _ => WT) (fun _ => B))
    (hb : ∀ a : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = L ++ [(o.length : ℤ), ((a + o.length : ℕ) : ℤ), (a : ℤ)] ∧ (P m ∧ HeapAt m a o))
      (fun _ _ => out) (fun _ => WB) (fun _ => B)) :
    IsTwin (matP k (shiftP T k 1) body) k (fun ys m => ys = L ∧ P m) (fun _ _ => out)
      (fun _ => WT + 7 * o.length + WB + 10) (fun _ => B) := by
  have hU : IsTwin body (k + 3)
      (fun ys m => ∃ a : ℕ, ys = L ++ [(o.length : ℤ), ((a + o.length : ℕ) : ℤ), (a : ℤ)] ∧
        (P m ∧ HeapAt m a o)) (fun _ _ => out) (fun _ => WB) (fun _ => B) :=
    unionE (hb 0).ws hb (fun _ _ _ _ => rfl)
  refine IsTwin.mat hT hU ?_ _ _ (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  rintro xs m - ⟨rfl, hp⟩
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  refine ⟨(T.run xs m).heap.length, rfl, ?_, ?_⟩
  · exact hP m _ (t ++ o) hp (by simp [matMem, ht])
  · refine ⟨by simp [matMem], fun j hj => ?_⟩
    simp only [matMem, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    congr 2
    omega

/-!  ## Additions -/

/-- A twin whose precondition fixes only the parameters, with a trivial memory condition. -/
theorem preTrue {T : LProg} {k : ℕ} {L : List ℤ} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ}
    (h : IsTwin T k (fun xs _ => xs = L) out W B) :
    IsTwin T k (fun ys m => ys = L ∧ (fun _ : Mem => True) m) out W B :=
  h.mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

/-- Change the parameter list along an equation and strengthen the memory condition. -/
theorem preEq {T : LProg} {k : ℕ} {L L' : List ℤ} {P P' : Mem → Prop} {out : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun ys m => ys = L' ∧ P' m) (fun _ _ => out) (fun _ => W) (fun _ => B))
    (hL : L = L') (hP : ∀ m, P m → P' m) :
    IsTwin T k (fun ys m => ys = L ∧ P m) (fun _ _ => out) (fun _ => W) (fun _ => B) :=
  h.mono (fun _ m _ hp => ⟨hp.1.trans hL, hP m hp.2⟩) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
    (fun _ => le_rfl)

/-- **`let` with a bound on the copied length.** -/
theorem matW {T body : LProg} {k : ℕ} {L : List ℤ} {P : Mem → Prop} {o out : List ℤ} {WT WB B Lo : ℕ}
    (hP : HP P) (hL : L.length = k) (ho : o.length ≤ Lo)
    (hT : IsTwin T k (fun ys m => ys = L ∧ P m) (fun _ _ => o) (fun _ => WT) (fun _ => B))
    (hb : ∀ a : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = L ++ [(o.length : ℤ), ((a + o.length : ℕ) : ℤ), (a : ℤ)] ∧ (P m ∧ HeapAt m a o))
      (fun _ _ => out) (fun _ => WB) (fun _ => B)) :
    IsTwin (matP k (shiftP T k 1) body) k (fun ys m => ys = L ∧ P m) (fun _ _ => out)
      (fun _ => WT + 7 * Lo + WB + 10) (fun _ => B) :=
  wmono (matE hP hL hT hb) (by omega) le_rfl

/-- **A call with a bound on its work** (`callE`, then `wmono`). -/
theorem callW {G : LProg} {kG k : ℕ} {LG L : List ℤ} {P PG : Mem → Prop} {args : List Atom}
    {out : List ℤ} {WG BG B W : ℕ}
    (hG : IsTwin G kG (fun ys m => ys = LG ∧ PG m) (fun _ _ => out) (fun _ => WG) (fun _ => BG))
    (hk : args.length = kG) (hws : ∀ a ∈ args, a.WS k) (hlit : ∀ a ∈ args, a.lmax ≤ B)
    (hBG : BG ≤ B) (hv : argVals L args = LG) (hP : ∀ m, P m → PG m) (hW : WG ≤ W) :
    IsTwin (G.call kG k args) k (fun ys m => ys = L ∧ P m) (fun _ _ => out) (fun _ => W) (fun _ => B) :=
  wmono (callE hG hk hws hlit (fun _ _ => hBG) hv hP) hW le_rfl

/-- **A heap slice to the output** at two parameters of the caller. -/
theorem outHE {k : ℕ} {L : List ℤ} {P : Mem → Prop} {ia il : ℕ} {l : List ℤ} {a B Lo : ℕ}
    (hia : ia < k) (hil : il < k) (ha : L.getD ia 0 = (a : ℤ)) (hl : L.getD il 0 = (l.length : ℤ))
    (hH : ∀ m, P m → HeapAt m a l) (ho : l.length ≤ Lo) :
    IsTwin (outHP.call 2 k [.var ia, .var il]) k (fun ys m => ys = L ∧ P m) (fun _ _ => l)
      (fun _ => 7 * Lo + 2) (fun _ => B) :=
  callW (outH_twin l a) rfl (by simp [Atom.WS]; omega) (by simp [Atom.lmax]) (Nat.zero_le _)
    (by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, ha, hl]) hH (by omega)

/-- The size of a multiple: `(2^j · N).size ≤ N.size + j`. -/
theorem size_le_of_le_pow_mul {y N j : ℕ} (h : y ≤ 2 ^ j * N) : y.size ≤ N.size + j := by
  rw [Nat.size_le]
  calc y ≤ 2 ^ j * N := h
    _ < 2 ^ j * 2 ^ N.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self N) (Nat.two_pow_pos j)
    _ = 2 ^ (N.size + j) := by rw [← pow_add, Nat.add_comm]

end FrE

end LP

end IBC

end LinearQuerySynthesis
