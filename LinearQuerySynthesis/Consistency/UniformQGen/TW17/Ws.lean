import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Blk2

set_option autoImplicit false

/-!
`wsP` over `[E, O, s, len]`: a loop over the Hadamard steps (`blkP` on the wire `s + (len - 1 - i)`
with `i` later wires), then a loop over the cyclic shifts of the bit reversal. **`ws_twin`**: it
writes `encC (wsN E O s len)` with work at most `30000 (len + 1)^2`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open IBC IBC.LP IBC.LP.TW17 IBC.LP.TW17S Elem SLC TwinRC

/-! ### The work of a step -/

theorem Wmats_le (m : ℕ) : Wmats m ≤ 20000 * (m + 1) := by
  simp only [Wmats, Wp, segsW, tIn, tOut, tPF, tGF, tOF, tPI, tGI, tOI, addC, GradG.length_fwdG,
    GradG.length_invG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  ring_nf
  omega

set_option exponentiation.threshold 1024 in
theorem blkP_ws : blkP.WS 4 := by
  refine (blk_twin 1 0 0 0 1000 (by norm_num) ?_).ws
  unfold Vb
  exact (lt_of_lt_of_le (by norm_num : 64 * (0 + 2 * 1 + 0 + 8 * 0 + 16 + 1) < 2 ^ 11)
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))).le

/-! ### The loops -/

/-- The binds `s + len`, `s + len - 1`, `w = s + len - 1 - i` after `[E, O, s, len, i]`. -/
def wBs : List (Op × Atom × Atom) := [(.add, .var 2, .var 3), (.sub, .var 5, .lit 1), (.sub, .var 6, .var 4)]

/-- The environment after them. -/
def envW (E O s len i : ℕ) : List ℤ :=
  [(E : ℤ), (O : ℤ), (s : ℤ), (len : ℤ), (i : ℤ), (s : ℤ) + len, (s : ℤ) + len - 1, (s : ℤ) + len - 1 - i]

theorem bindVals_w (E O s len i : ℕ) : bindVals wBs [(E : ℤ), O, s, len, i] = envW E O s len i := by
  simp [bindVals, wBs, envW, Atom.ev, Op.app]

theorem envW_w (s len i : ℕ) (hi : i < len) : (s : ℤ) + len - 1 - i = ((s + (len - 1 - i) : ℕ) : ℤ) := by
  omega

/-- One Hadamard step inside the loop. -/
def blkBody : LProg := bindsP wBs (blkP.call 4 8 [.var 0, .var 1, .var 7, .var 4])

/-- The cells of one exchange `w + t ↔ w + t + 1` (three CNOTs). -/
def swCells : List Cell :=
  [.lit 3, .aff 7 1 0, .aff 7 1 1, .lit 3, .aff 7 1 1, .aff 7 1 0, .lit 3, .aff 7 1 0, .aff 7 1 1]

/-- One cyclic shift inside the loop. -/
def swBody : LProg := bindsP wBs (segP 8 (.var 4, swCells))

/-- **The transform of a register** over `[E, O, s, len]`. -/
def wsP : LProg := .seq (.loop (.var 3) blkBody) (.loop (.var 3) swBody)

/-- The value bound of a register's transform. -/
def VW (E O s len : ℕ) : ℕ := O + 2 * E + s + 9 * len + 16

section Reg

variable (E O s len Bc : ℕ)

theorem envW_le (i : ℕ) (hi : i < len) : ∀ x ∈ envW E O s len i, x.natAbs ≤ VW E O s len := by
  intro x hx
  simp only [envW, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold VW
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The output of one Hadamard step, read from the environment. -/
def blkOut (ys : List ℤ) : List ℤ :=
  encC (blkN E O (s + (len - 1 - (ys.getD 4 0).toNat)) (ys.getD 4 0).toNat)

theorem blkBody_twin (hB9 : 900 ≤ Bc) (hBc : 64 * (VW E O s len + 1) ≤ 2 ^ Bc) :
    IsTwin blkBody 5 (fun ys _ => ∃ i, i < len ∧ ys = [(E : ℤ), O, s, len, i]) (fun ys _ => blkOut E O s len ys)
      (fun _ => 30 + 20000 * len) (fun _ => Bc) := by
  have hws : blkBody.WS 5 := by
    refine ws_bindsP _ wBs 5 (by simp [BindsWS, wBs, Atom.WS]) ?_
    exact ws_call (k := 4) (d := 8) rfl (by simp [Atom.WS]) blkP 0 blkP_ws
  refine TW17S.IsTwin.exists fun i => TW17S.IsTwin.guard hws fun hi => ?_
  have hb := blk_twin E O (s + (len - 1 - i)) i Bc hB9 (le_trans (by unfold Vb VW; omega) hBc)
  have hc := hb.callT (d := 8) (args := [.var 0, .var 1, .var 7, .var 4]) rfl (by simp [Atom.WS])
    (fun ys _ => ys = envW E O s len i)
    (fun ys _ _ h => by
      subst h
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, envW]
      rw [envW_w s len i hi]
      rfl)
    (fun _ => 26 + Wmats i) (fun _ => Bc) (fun _ _ _ _ => le_rfl)
    (fun Z ys _ _ _ hZ => ⟨hZ, by simp [Atom.Lit]⟩)
  have hB := binds_twin (k := 5) wBs (pre := fun ys _ => ys = [(E : ℤ), O, s, len, i]) hc
    (by simp [BindsWS, wBs, Atom.WS]) (fun xs _ _ h => by subst h; exact bindVals_w E O s len i)
    (fun Z xs _ _ h hZ => by
      subst h
      apply bindsFit_of
      rw [bindVals_w]
      intro x hx
      have h1 := envW_le E O s len i hi x hx
      have h2 : 2 ^ Bc ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
      omega)
  refine hB.mono (fun _ _ _ h => h) (fun ys _ _ h => ?_) (fun _ => ?_) (fun _ => le_rfl)
  · subst h
    simp [blkOut]
  · have := Wmats_le i
    simp only [wBs, List.length_cons, List.length_nil]
    omega

/-- The output of one cyclic shift. -/
def swOut (ys : List ℤ) : List ℤ := encC (swN (s + (len - 1 - (ys.getD 4 0).toNat)) (ys.getD 4 0).toNat)

theorem encC_flatMap {α : Type*} (l : List α) (f : α → ECirc ℕ) :
    encC (l.flatMap f) = l.flatMap fun x => encC (f x) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, encC_append, ih, List.flatMap_cons]

theorem encC_swN (w r : ℕ) : encC (swN w r) = (List.range r).flatMap fun t : ℕ =>
    [3, (w : ℤ) + t, (w : ℤ) + t + 1, 3, (w : ℤ) + t + 1, (w : ℤ) + t, 3, (w : ℤ) + t, (w : ℤ) + t + 1] := by
  rw [swN, encC_flatMap]
  refine List.flatMap_congr fun t _ => ?_
  simp [encC, IBC.LP.encG]

theorem swBody_twin (hBc : 64 * (VW E O s len + 1) ≤ 2 ^ Bc) (h16 : 16 ≤ Bc) :
    IsTwin swBody 5 (fun ys _ => ∃ i, i < len ∧ ys = [(E : ℤ), O, s, len, i]) (fun ys _ => swOut s len ys)
      (fun _ => 3 + (2 + len * (5 * 9 + 2))) (fun _ => Bc) := by
  have hseg := seg_twin 8 (VW E O s len) len Bc (by unfold VW; omega) hBc h16 (.var 4, swCells)
    ⟨by simp [Atom.WS], by simp [swCells, Cell.OK]⟩
  have hws : swBody.WS 5 := ws_bindsP _ wBs 5 (by simp [BindsWS, wBs, Atom.WS]) hseg.ws
  refine TW17S.IsTwin.exists fun i => TW17S.IsTwin.guard hws fun hi => ?_
  have hs := twin_monoP hseg (pre' := fun ys _ => ys = envW E O s len i)
    (fun ys _ _ h => by
      subst h
      refine ⟨envW_le E O s len i hi, ?_⟩
      show ((i : ℤ)).toNat ≤ len
      omega)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hB := binds_twin (k := 5) wBs (pre := fun ys _ => ys = [(E : ℤ), O, s, len, i]) hs
    (by simp [BindsWS, wBs, Atom.WS]) (fun xs _ _ h => by subst h; exact bindVals_w E O s len i)
    (fun Z xs _ _ h hZ => by
      subst h
      apply bindsFit_of
      rw [bindVals_w]
      intro x hx
      have h1 := envW_le E O s len i hi x hx
      have h2 : 2 ^ Bc ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
      omega)
  refine hB.mono (fun _ _ _ h => h) (fun ys _ _ h => ?_) (fun _ => ?_) (fun _ => le_rfl)
  · subst h
    rw [bindVals_w]
    have hc : ((Atom.var 4).ev (envW E O s len i)).toNat = i := by
      show ((i : ℤ)).toNat = i
      omega
    have h4 : (([(E : ℤ), O, s, len, i] : List ℤ).getD 4 0).toNat = i := by
      show ((i : ℤ)).toNat = i
      omega
    have w7 : ∀ t : ℤ, (envW E O s len i ++ [t]).getD 7 0 = (s : ℤ) + len - 1 - i := fun _ => rfl
    have w8 : ∀ t : ℤ, (envW E O s len i ++ [t]).getD 8 0 = t := fun _ => rfl
    simp only [swOut, h4, encC_swN, segOut, hc]
    refine List.flatMap_congr fun t _ => ?_
    simp only [swCells, List.map_cons, List.map_nil, Cell.val, w7, w8, ← envW_w s len i hi]
    ring_nf
  · simp [wBs, swCells]

/-- The work bound of a register's transform. -/
def Wws (len : ℕ) : ℕ := 30000 * (len + 1) ^ 2

/-- **The transform of a register, a twin.** -/
theorem ws_twin (hB9 : 900 ≤ Bc) (hBc : 64 * (VW E O s len + 1) ≤ 2 ^ Bc) :
    IsTwin wsP 4 (fun xs _ => xs = [(E : ℤ), (O : ℤ), (s : ℤ), (len : ℤ)]) (fun _ _ => encC (wsN E O s len))
      (fun _ => Wws len) (fun _ => Bc) := by
  have hK : ∀ xs (mem : Mem), xs.length = 4 → xs = [(E : ℤ), (O : ℤ), (s : ℤ), (len : ℤ)] →
      ((Atom.var 3).ev xs).toNat = len := by
    rintro xs mem - rfl
    show ((len : ℤ)).toNat = len
    omega
  have hP : ∀ xs (mem : Mem) (i : ℕ), xs.length = 4 → xs = [(E : ℤ), (O : ℤ), (s : ℤ), (len : ℤ)] → i < len →
      ∃ i', i' < len ∧ xs ++ [(i : ℤ)] = [(E : ℤ), O, s, len, i'] := by
    rintro xs mem i - rfl hi
    exact ⟨i, hi, rfl⟩
  have l1 := IsTwin.loop (pre := fun xs _ => xs = [(E : ℤ), (O : ℤ), (s : ℤ), (len : ℤ)])
    (blkBody_twin E O s len Bc hB9 hBc) (.var 3) (show 3 < 4 by omega) (fun _ => len)
    (fun _ => 30 + 20000 * len) hK hP (fun _ _ _ _ h _ => h) (fun _ _ _ _ _ _ => le_rfl) (fun _ => Bc)
    (fun _ _ _ _ _ _ => le_rfl)
  have l2 := IsTwin.loop (pre := fun xs _ => xs = [(E : ℤ), (O : ℤ), (s : ℤ), (len : ℤ)])
    (swBody_twin E O s len Bc hBc (by omega)) (.var 3) (show 3 < 4 by omega) (fun _ => len)
    (fun _ => 3 + (2 + len * (5 * 9 + 2))) hK hP (fun _ _ _ _ h _ => h) (fun _ _ _ _ _ _ => le_rfl) (fun _ => Bc)
    (fun _ _ _ _ _ _ => le_rfl)
  refine (l1.seq l2 fun _ _ _ h => h).mono (fun _ _ _ h => h) ?_ (fun _ => ?_) (fun _ => le_rfl)
  · rintro xs mem - rfl
    have h4 : ∀ i : ℕ, ((([(E : ℤ), O, s, len] ++ [(i : ℤ)]) : List ℤ).getD 4 0).toNat = i := by
      intro i
      show ((i : ℤ)).toNat = i
      omega
    simp only [wsN, encC_append, encC_flatMap, blkOut, swOut, h4]
  · show 2 + len * (30 + 20000 * len + 2) + (2 + len * (3 + (2 + len * (5 * 9 + 2)) + 2)) ≤ 30000 * (len + 1) ^ 2
    nlinarith

end Reg

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
