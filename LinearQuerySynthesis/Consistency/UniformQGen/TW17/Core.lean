import LinearQuerySynthesis.Consistency.UniformQGen.TW17.CoreP

set_option autoImplicit false

/-!
* `hLoop_twin`: the registers of one block (`revLoopP (var 3) 12 hBody`);
* `sum_twin`: the counted prefix sum (`sumP`);
* `uBody_twin`: one block of the grid;
* Downstream in `TW17/Core2.lean`: `core_twin` (`coreP` writing `encC (coreN E O o nR L es)`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open IBC IBC.LP IBC.LP.TW17 IBC.LP.TW17S Elem SLC TwinRC

/-- The value bound of the grid. -/
def VC (E o O nR L M : ℕ) : ℕ := O + 11 * E + o + nR * (L + 1) * M + 9 * M + 16

/-! ### The registers of one block -/

section HLoop

variable (E o O nR L aE Bc M u S e : ℕ)

/-- The environment of the register loop of block `u` (sum `S`, size `e`). -/
def b12 : List ℤ := [(E : ℤ), o, O, nR, L, aE, u, (aE : ℤ) + u, e, S, (o : ℤ) + E, (o : ℤ) + E + S]

/-- The output of register `h` (read at level `12`). -/
def hOut (ys : List ℤ) : List ℤ := encC (wsN E O (o + E + S + e * (ys.getD 12 0).toNat) e)

theorem hBody_twin (hB9 : 900 ≤ Bc) (he : e ≤ M) (hS : S ≤ nR * L * M)
    (hBc : 64 * (VC E o O nR L M + 1) ≤ 2 ^ Bc) :
    IsTwin hBody 13 (fun ys _ => ∃ h, h < nR ∧ ys = b12 E o O nR L aE u S e ++ [(h : ℤ)])
      (fun ys _ => hOut E o O S e ys) (fun _ => 2 + Wws M) (fun _ => Bc) := by
  have hws : hBody.WS 13 := by
    refine ws_bindsP _ _ 13 (by simp [BindsWS, Atom.WS]) ?_
    exact ws_call (k := 4) (d := 15) rfl (by simp [Atom.WS]) wsP 0
      (ws_twin 0 0 0 0 Bc hB9 (le_trans (by unfold VW VC; omega) hBc)).ws
  refine TW17S.IsTwin.exists fun h => TW17S.IsTwin.guard hws fun hh => ?_
  have heh : e * h ≤ M * nR := Nat.mul_le_mul he hh.le
  have hw := ws_twin E O (o + E + S + e * h) e Bc hB9 (le_trans (by unfold VW VC; nlinarith) hBc)
  have hc := hw.callT (d := 15) (args := [.var 0, .var 2, .var 14, .var 8]) rfl (by simp [Atom.WS])
    (fun ys _ => ys = b12 E o O nR L aE u S e ++ [(h : ℤ), (e : ℤ) * h, (o : ℤ) + E + S + (e : ℤ) * h])
    (fun ys _ _ hy => by
      subst hy
      show [(E : ℤ), O, (o : ℤ) + E + S + (e : ℤ) * h, e] = _
      push_cast
      rfl)
    (fun _ => Wws e) (fun _ => Bc) (fun _ _ _ _ => le_rfl) (fun Z ys _ _ _ hZ => ⟨hZ, by simp [Atom.Lit]⟩)
  have hB := binds_twin (k := 13) [(.mul, .var 8, .var 12), (.add, .var 11, .var 13)]
    (pre := fun ys _ => ys = b12 E o O nR L aE u S e ++ [(h : ℤ)]) hc (by simp [BindsWS, Atom.WS])
    (fun xs _ _ hx => by subst hx; rfl)
    (fun Z xs _ _ hx hZ => by
      subst hx
      have h2 : 2 ^ Bc ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
      refine ⟨?_, ?_, trivial⟩
      · show ((e : ℤ) * h).natAbs < 2 ^ Z
        unfold VC at hBc
        have : ((e : ℤ) * h).natAbs = e * h := by push_cast [Int.natAbs_mul]; simp
        rw [this]
        nlinarith
      · show ((o : ℤ) + E + S + (e : ℤ) * h).natAbs < 2 ^ Z
        unfold VC at hBc
        have : ((o : ℤ) + E + S + (e : ℤ) * h).natAbs = o + E + S + e * h := by
          rw [show ((o : ℤ) + E + S + (e : ℤ) * h) = ((o + E + S + e * h : ℕ) : ℤ) by push_cast; ring]
          exact Int.natAbs_natCast _
        rw [this]
        nlinarith)
  refine hB.mono (fun _ _ _ hy => hy) (fun ys _ _ hy => ?_) (fun _ => ?_) (fun _ => le_rfl)
  · subst hy
    simp only [hOut]
    congr 4
  · show 2 + Wws e ≤ 2 + Wws M
    unfold Wws
    have : (e + 1) ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

/-- **The registers of one block.** -/
theorem hLoop_twin (hB9 : 900 ≤ Bc) (he : e ≤ M) (hS : S ≤ nR * L * M)
    (hBc : 64 * (VC E o O nR L M + 1) ≤ 2 ^ Bc) :
    IsTwin (revLoopP (.var 3) 12 hBody) 12 (fun ys _ => ys = b12 E o O nR L aE u S e)
      (fun _ _ => (List.range nR).flatMap fun j => encC (wsN E O (o + E + S + e * (nR - 1 - j)) e))
      (fun _ => 2 + nR * (2 + Wws M + 4)) (fun _ => Bc) := by
  have hl := IsTwin.revLoop (pre := fun ys _ => ys = b12 E o O nR L aE u S e)
    (hBody_twin E o O nR L aE Bc M u S e hB9 he hS hBc) (c := .var 3) (show 3 < 12 by omega) (fun _ => nR)
    (fun _ => 2 + Wws M) (fun _ => Bc) (fun xs _ _ hx => by subst hx; show ((nR : ℤ)).toNat = nR; omega)
    (fun xs _ i _ hx hi => ⟨i, hi, by rw [hx]⟩) (fun _ _ _ _ hx _ => hx) (fun _ _ _ _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ => trivial)
  refine hl.mono (fun _ _ _ hx => hx) (fun xs _ _ hx => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  subst hx
  refine List.flatMap_congr fun j _ => ?_
  simp only [hOut]
  congr 4

end HLoop

/-! ### The prefix sum -/

section Sum

variable (E o O nR L aE Bc M u e : ℕ) (es : List ℕ)

/-- The environment of block `u` after its size `e` is read. -/
def b9 : List ℤ := [(E : ℤ), o, O, nR, L, aE, u, (aE : ℤ) + u, e]

theorem encL_getD (l : List ℕ) (v : ℕ) : (encL l).getD v 0 = ((l.getD v 0 : ℕ) : ℤ) := by
  by_cases h : v < l.length
  · simp [encL, List.getD_eq_getElem?_getD, h]
  · simp [encL, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ v by omega)]

theorem flatMap_const0 {α : Type*} (l : List α) : (l.flatMap fun _ => [(0 : ℤ)]) = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, ih]; rfl

/-- One step of the prefix sum: `nR · es[v]` zeros. -/
theorem sBody_twin (hL : es.length = L) (hM : ∀ x ∈ es, x ≤ M) (hBc : 64 * (VC E o O nR L M + 1) ≤ 2 ^ Bc)
    (hu : u ≤ L) :
    IsTwin (bindsP [(.add, .var 5, .var 10)] (.hget (.var 11)
        (.bind .mul (.var 3) (.var 12) (.loop (.var 13) (.out (.lit 0)))))) 11
      (fun ys mem => ∃ b v, v < u ∧ ys = b9 E o O nR L aE u e ++ [b, (v : ℤ)] ∧ HeapAt mem aE (encL es))
      (fun ys _ => List.replicate (nR * es.getD (ys.getD 10 0).toNat 0) 0)
      (fun _ => 1 + (2 + (1 + (2 + nR * M * (2 + 2))))) (fun _ => Bc) := by
  have hBc' : 64 ≤ 2 ^ Bc := le_trans (by omega) hBc
  have hBZ : ∀ Z, Bc ≤ Z → 64 ≤ 2 ^ Z := fun Z hZ => le_trans hBc' (Nat.pow_le_pow_right (by norm_num) hZ)
  have hWS : (bindsP [(.add, .var 5, .var 10)] (.hget (.var 11)
      (.bind .mul (.var 3) (.var 12) (.loop (.var 13) (.out (.lit 0)))))).WS 11 := by
    simp [bindsP, LProg.WS, Atom.WS]
  refine TW17S.IsTwin.exists fun b => TW17S.IsTwin.exists fun v => TW17S.IsTwin.guard hWS fun hv => ?_
  set ev : ℕ := es.getD v 0 with hev
  have hevM : ev ≤ M := by
    have hvL : v < es.length := by omega
    rw [hev, List.getD_eq_getElem _ _ hvL]
    exact hM _ (List.getElem_mem _)
  -- the inner loop
  have hout := isTwin_out (k := 15) (pre := fun _ _ => True) (B := fun _ => Bc) (a := .lit 0) trivial
    (fun _ Z hZ => by show (0 : ℤ).natAbs < 2 ^ Z; simp)
  have hloop := IsTwin.loop (pre := fun ys (_ : Mem) => ys = b9 E o O nR L aE u e ++ [b, (v : ℤ), (aE : ℤ) + v,
      (ev : ℤ), (nR : ℤ) * ev]) hout (.var 13) (show 13 < 14 by omega) (fun _ => nR * ev) (fun _ => 2)
    (fun xs _ _ hx => by subst hx; show ((nR : ℤ) * ev).toNat = nR * ev; omega)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ hx _ => hx) (fun _ _ _ _ _ _ => le_rfl) (fun _ => Bc)
    (fun _ _ _ _ _ _ => le_rfl)
  have hmul := hloop.bind .mul (a := .var 3) (b := .var 12) (show 3 < 13 by omega) (show 12 < 13 by omega)
    (pre := fun ys (_ : Mem) => ys = b9 E o O nR L aE u e ++ [b, (v : ℤ), (aE : ℤ) + v, (ev : ℤ)])
    (fun xs _ _ hx => by subst hx; rfl) (fun _ => 1 + (2 + nR * M * (2 + 2))) (fun _ => Bc)
    (fun _ _ _ _ => by
      have : nR * ev ≤ nR * M := Nat.mul_le_mul_left _ hevM
      have := Nat.mul_le_mul_right (2 + 2) this
      omega)
    (fun Z xs _ _ hx hZ _ _ _ _ => by
      subst hx
      refine ⟨?_, hZ⟩
      show ((nR : ℤ) * ev).natAbs < 2 ^ Z
      have h1 : ((nR : ℤ) * ev).natAbs = nR * ev := by rw [Int.natAbs_mul]; simp
      have h2 : nR * ev ≤ nR * (L + 1) * M := by
        calc nR * ev ≤ nR * M := Nat.mul_le_mul_left _ hevM
          _ ≤ nR * M * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
          _ = nR * (L + 1) * M := by ring
      have h3 : 2 ^ Bc ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
      unfold VC at hBc
      omega)
  have hget := hmul.hget (a := .var 11) (show 11 < 12 by omega)
    (pre := fun ys mem => ys = b9 E o O nR L aE u e ++ [b, (v : ℤ), (aE : ℤ) + v] ∧ HeapAt mem aE (encL es))
    (fun xs mem _ hx => by
      obtain ⟨rfl, hA⟩ := hx
      have hvl : v < (encL es).length := by simp [encL]; omega
      show _ ++ [mem.heap.getD (((aE : ℤ) + v).toNat) 0] = _
      rw [show ((aE : ℤ) + v).toNat = aE + v by omega, hA.2 v hvl, encL_getD]
      rfl)
    (fun _ => 2 + (1 + (2 + nR * M * (2 + 2)))) (fun _ => Bc) (fun _ _ _ _ => le_rfl)
    (fun Z xs mem _ hx hZ _ _ _ _ => by
      obtain ⟨rfl, hA⟩ := hx
      have hvl : v < (encL es).length := by simp [encL]; omega
      refine ⟨?_, hZ⟩
      show ((aE : ℤ) + v).toNat < mem.heap.length
      rw [show ((aE : ℤ) + v).toNat = aE + v by omega]
      have := hA.1
      omega)
  have hadd := hget.bind .add (a := .var 5) (b := .var 10) (show 5 < 11 by omega) (show 10 < 11 by omega)
    (pre := fun ys mem => ys = b9 E o O nR L aE u e ++ [b, (v : ℤ)] ∧ HeapAt mem aE (encL es))
    (fun xs mem _ hx => by obtain ⟨rfl, hA⟩ := hx; exact ⟨rfl, hA⟩)
    (fun _ => 1 + (2 + (1 + (2 + nR * M * (2 + 2))))) (fun _ => Bc) (fun _ _ _ _ => le_rfl)
    (fun Z xs mem _ hx hZ _ hMem _ _ => by
      obtain ⟨rfl, hA⟩ := hx
      refine ⟨?_, hZ⟩
      show ((aE : ℤ) + v).natAbs < 2 ^ Z
      have h1 := hA.1
      have h2 := hMem.2.2.2
      simp only [encL, List.length_map] at h1
      omega)
  refine hadd.mono (fun _ _ _ h => h) (fun ys _ _ hy => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨rfl, -⟩ := hy
  simp only [Atom.ev, flatMap_const0, List.length_range]
  congr 2

/-- The work of one step of the prefix sum. -/
def Wsb (nR M : ℕ) : ℕ := 1 + (2 + (1 + (2 + nR * M * (2 + 2))))

/-- **The prefix sum of block `u`.** -/
theorem sum_twin (hL : es.length = L) (hM : ∀ x ∈ es, x ≤ M) (hBc : 64 * (VC E o O nR L M + 1) ≤ 2 ^ Bc)
    (hu : u ≤ L) :
    IsTwin sumP 10 (fun ys mem => (∃ b, ys = b9 E o O nR L aE u e ++ [b]) ∧ HeapAt mem aE (encL es))
      (fun _ _ => (List.range u).flatMap fun v => List.replicate (nR * es.getD v 0) 0)
      (fun _ => 2 + L * (Wsb nR M + 2)) (fun _ => Bc) := by
  have hl := IsTwin.loop (pre := fun ys mem => (∃ b, ys = b9 E o O nR L aE u e ++ [b]) ∧ HeapAt mem aE (encL es))
    (sBody_twin E o O nR L aE Bc M u e es hL hM hBc hu) (.var 6) (show 6 < 10 by omega) (fun _ => u)
    (fun _ => Wsb nR M) (fun xs _ _ hx => by
      obtain ⟨⟨b, rfl⟩, -⟩ := hx
      show ((u : ℤ)).toNat = u
      omega)
    (fun xs _ i _ hx hi => by
      obtain ⟨⟨b, rfl⟩, hA⟩ := hx
      exact ⟨b, i, hi, by simp, hA⟩)
    (fun xs _ _ _ hx _ => ⟨hx.1, HeapAt.run hx.2 _ _⟩) (fun _ _ _ _ _ _ => le_rfl) (fun _ => Bc)
    (fun _ _ _ _ _ _ => le_rfl)
  refine twin_monoP hl (fun _ _ _ h => h) (fun xs _ hl hx => ?_) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  · refine List.flatMap_congr fun v _ => ?_
    rw [getD_snoc_len hl.symm]
    simp
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) 2

theorem length_sum (u : ℕ) : ((List.range u).flatMap fun v => List.replicate (nR * es.getD v 0) (0 : ℤ)).length =
    ((List.range u).map fun v => nR * es.getD v 0).sum := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.map_append, List.sum_append]
    simp

end Sum

/-! ### One block -/

section Block

variable (E o O nR L aE Bc M : ℕ) (es : List ℕ)

/-- The prefix sum of block `u`. -/
def Su (u : ℕ) : ℕ := ((List.range u).map fun v => nR * es.getD v 0).sum

/-- The output of block `u`. -/
def uOut (u : ℕ) : List ℤ :=
  (List.range nR).flatMap fun j =>
    encC (wsN E O (o + E + Su nR es u + es.getD u 0 * (nR - 1 - j)) (es.getD u 0))

/-- The work of one block. -/
def WuB (L nR M : ℕ) : ℕ :=
  1 + (2 + (4 + (2 + L * (Wsb nR M + 2)) + (2 + (2 + nR * (2 + Wws M + 4)))))

theorem Su_le (hL : es.length = L) (hM : ∀ x ∈ es, x ≤ M) (u : ℕ) (hu : u ≤ L) : Su nR es u ≤ nR * L * M := by
  unfold Su
  have : ∀ v ∈ List.range u, nR * es.getD v 0 ≤ nR * M := by
    intro v hv
    rw [List.mem_range] at hv
    apply Nat.mul_le_mul_left
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hM _ (List.getElem_mem _)
  calc ((List.range u).map fun v => nR * es.getD v 0).sum ≤ ((List.range u).map fun _ => nR * M).sum :=
        List.sum_le_sum this
    _ = u * (nR * M) := by simp
    _ ≤ L * (nR * M) := Nat.mul_le_mul_right _ hu
    _ = nR * L * M := by ring

/-- **One block of the grid.** -/
theorem uBody_twin (hL : es.length = L) (hM : ∀ x ∈ es, x ≤ M) (hB9 : 900 ≤ Bc)
    (hBc : 64 * (VC E o O nR L M + 1) ≤ 2 ^ Bc) (u : ℕ) (hu : u < L) :
    IsTwin uBody 7 (fun ys mem => ys = [(E : ℤ), o, O, nR, L, aE, u] ∧ HeapAt mem aE (encL es))
      (fun _ _ => uOut E o O nR es u) (fun _ => WuB L nR M) (fun _ => Bc) := by
  set e := es.getD u 0 with he
  have heM : e ≤ M := by
    rw [he, List.getD_eq_getElem _ _ (by omega)]
    exact hM _ (List.getElem_mem _)
  have hS := Su_le nR L M es hL hM u hu.le
  have hsum := sum_twin E o O nR L aE Bc M u e es hL hM hBc hu.le
  have hbody := binds_twin (k := 10) [(.add, .var 1, .var 0), (.add, .var 10, .var 9)]
    (pre := fun ys (_ : Mem) => ys = b9 E o O nR L aE u e ++ [(Su nR es u : ℤ)])
    (hLoop_twin E o O nR L aE Bc M u (Su nR es u) e hB9 heM hS hBc) (by simp [BindsWS, Atom.WS])
    (fun xs _ _ hx => by subst hx; rfl)
    (fun Z xs _ _ hx hZ => by
      subst hx
      have h2 : 2 ^ Bc ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
      unfold VC at hBc
      refine ⟨?_, ?_, trivial⟩
      · show ((o : ℤ) + E).natAbs < 2 ^ Z
        omega
      · show ((o : ℤ) + E + (Su nR es u : ℤ)).natAbs < 2 ^ Z
        have : nR * L * M ≤ nR * (L + 1) * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        omega)
  have hcount := IsTwin.count (k := 9) (pre := fun ys mem => ys = b9 E o O nR L aE u e ∧ HeapAt mem aE (encL es))
    hsum hbody (fun xs mem _ hx => by obtain ⟨rfl, hA⟩ := hx; exact ⟨⟨_, rfl⟩, hA⟩)
    (fun xs mem _ hx => by
      obtain ⟨rfl, -⟩ := hx
      rw [length_sum]
      rfl)
    (fun _ => 4 + (2 + L * (Wsb nR M + 2)) + (2 + (2 + nR * (2 + Wws M + 4)))) (fun _ => Bc)
    (fun _ _ _ _ => by simp [List.length_cons])
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  have hget := hcount.hget (a := .var 7) (show 7 < 8 by omega)
    (pre := fun ys mem => ys = [(E : ℤ), o, O, nR, L, aE, u, (aE : ℤ) + u] ∧ HeapAt mem aE (encL es))
    (fun xs mem _ hx => by
      obtain ⟨rfl, hA⟩ := hx
      have hul : u < (encL es).length := by simp [encL]; omega
      refine ⟨?_, hA⟩
      show _ ++ [mem.heap.getD (((aE : ℤ) + u).toNat) 0] = _
      rw [show ((aE : ℤ) + u).toNat = aE + u by omega, hA.2 u hul, encL_getD]
      rfl)
    (fun _ => 2 + (4 + (2 + L * (Wsb nR M + 2)) + (2 + (2 + nR * (2 + Wws M + 4))))) (fun _ => Bc)
    (fun _ _ _ _ => le_rfl)
    (fun Z xs mem _ hx hZ _ _ _ _ => by
      obtain ⟨rfl, hA⟩ := hx
      refine ⟨?_, hZ⟩
      show ((aE : ℤ) + u).toNat < mem.heap.length
      have := hA.1
      simp only [encL, List.length_map] at this
      omega)
  have hadd := hget.bind .add (a := .var 5) (b := .var 6) (show 5 < 7 by omega) (show 6 < 7 by omega)
    (pre := fun ys mem => ys = [(E : ℤ), o, O, nR, L, aE, u] ∧ HeapAt mem aE (encL es))
    (fun xs mem _ hx => by obtain ⟨rfl, hA⟩ := hx; exact ⟨rfl, hA⟩)
    (fun _ => WuB L nR M) (fun _ => Bc) (fun _ _ _ _ => by simp [WuB])
    (fun Z xs mem _ hx hZ _ hMem _ _ => by
      obtain ⟨rfl, hA⟩ := hx
      refine ⟨?_, hZ⟩
      show ((aE : ℤ) + u).natAbs < 2 ^ Z
      have h1 := hA.1
      have h2 := hMem.2.2.2
      simp only [encL, List.length_map] at h1
      omega)
  refine hadd.mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [uOut, he]

end Block

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
