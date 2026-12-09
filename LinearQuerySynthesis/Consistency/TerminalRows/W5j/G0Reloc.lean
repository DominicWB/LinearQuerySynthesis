import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Pairs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPBase
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Basic
set_option autoImplicit false

/-!
`sigO d p` (at depth `d`, with `[aT, |tab|, base]` at levels `0, 1, 2` and a wire `x` at level `p`)
writes `relocT tab base x`: a table read below `|tab|`, `x - |tab| + base` above.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-- Write `relocT tab base x` (see the module doc). -/
@[irreducible] def sigO (d p : ℕ) : LProg :=
  .bind .lt (.var p) (.var 1) (.ite (.var d)
    (.bind .add (.var 0) (.var p) (.hget (.var (d + 1)) (.out (.var (d + 2)))))
    (.bind .sub (.var p) (.var 1) (.bind .add (.var (d + 1)) (.var 2) (.out (.var (d + 2))))))

theorem relocT_lt {tab : List ℕ} {base x : ℕ} (h : x < tab.length) : relocT tab base x = tab.getD x 0 := by
  simp only [relocT]; exact relocS_lt h

theorem relocT_ge {tab : List ℕ} {base x : ℕ} (h : tab.length ≤ x) : relocT tab base x = x - tab.length + base := by
  simp only [relocT, relocS]; rw [ite_eq_right_iff.2 (fun h' => absurd h' (by omega))]

section Sig

variable {d p : ℕ} {env : List ℤ} {m : Mem} {tab : List ℕ} {aT base x : ℕ}

theorem getD_pre {l : List ℤ} {i : ℕ} (h : i < env.length) : (env ++ l).getD i 0 = env.getD i 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.getD_append_lt, *]

theorem sigO_spec (hd : env.length = d) (hp : p < d) (h3 : 3 ≤ d) (e0 : env.getD 0 0 = aT)
    (e1 : env.getD 1 0 = tab.length) (e2 : env.getD 2 0 = base) (ex : env.getD p 0 = x)
    (hT : HeapAt m aT (encL tab)) :
    (sigO d p).run env m = ⟨m.buf ++ [(relocT tab base x : ℤ)], m.heap⟩ ∧ (sigO d p).work env m ≤ 7 ∧
      ∀ Z top, x < tab.length + top → base + top < 2 ^ Z → 1 ≤ Z → m.heap.length < 2 ^ Z →
        m.buf.length + 1 < 2 ^ Z →
        (sigO d p).Fits Z env m := by
  have g0 : ∀ l : List ℤ, (env ++ l).getD 0 0 = aT := fun l => by rw [getD_pre (by omega), e0]
  have g1 : ∀ l : List ℤ, (env ++ l).getD 1 0 = tab.length := fun l => by rw [getD_pre (by omega), e1]
  have g2 : ∀ l : List ℤ, (env ++ l).getD 2 0 = base := fun l => by rw [getD_pre (by omega), e2]
  have gp : ∀ l : List ℤ, (env ++ l).getD p 0 = x := fun l => by rw [getD_pre (by omega), ex]
  have gd : ∀ (a : ℤ) (l : List ℤ), (env ++ a :: l).getD d 0 = a := fun a l => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hd, Nat.sub_self]; rfl
  have gd1 : ∀ (a b : ℤ) (l : List ℤ), (env ++ a :: b :: l).getD (d + 1) 0 = b := fun a b l => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hd,
      show d + 1 - d = 1 by omega]; rfl
  have gd2 : ∀ (a b c : ℤ) (l : List ℤ), (env ++ a :: b :: c :: l).getD (d + 2) 0 = c := fun a b c l => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hd,
      show d + 2 - d = 2 by omega]; rfl
  by_cases hx : x < tab.length
  · have hr := relocT_lt (base := base) hx
    have hh := TW5.heapAt_encL hT hx
    have hl := TW5.heapAt_encL_lt hT hx
    simp only [sigO, LProg.run, LProg.work, LProg.Fits, Atom.ev, Op.app, List.append_assoc,
      List.cons_append, List.nil_append, g0, g1, g2, gp, gd, gd1, gd2, e1, ex,
      Nat.cast_lt, hx, ite_true,
      ne_eq, one_ne_zero, not_false_eq_true, TW5.toNat_cast_add, hh, hr]
    refine ⟨by simp, by omega, fun Z top _ _ hZ hM hb => ⟨?_, ?_, ?_, hb⟩⟩
    · have : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp; omega
    · omega
    · omega
  · have hr := relocT_ge (base := base) (by omega : tab.length ≤ x)
    have hs : ((x : ℤ) - (tab.length : ℤ)) = ((x - tab.length : ℕ) : ℤ) := by omega
    simp only [sigO, LProg.run, LProg.work, LProg.Fits, Atom.ev, Op.app, List.append_assoc,
      List.cons_append, List.nil_append, g0, g1, g2, gp, gd, gd1, gd2, e1, ex,
      Nat.cast_lt, hx, ite_false,
      ne_eq, not_true_eq_false, hs, hr, ← Nat.cast_add]
    refine ⟨by simp, by omega, fun Z top htop hb hZ hM hbuf => ⟨?_, ?_, ?_, hbuf⟩⟩
    · simp
    · simp; omega
    · simp; omega

end Sig

theorem sigO_mem {d p : ℕ} {env : List ℤ} {m : Mem} {tab : List ℕ} {aT base x : ℕ}
    (hd : env.length = d) (hp : p < d) (h3 : 3 ≤ d) (e0 : env.getD 0 0 = aT)
    (e1 : env.getD 1 0 = tab.length) (e2 : env.getD 2 0 = base) (ex : env.getD p 0 = x)
    (hT : HeapAt m aT (encL tab)) (b : List ℤ) :
    (sigO d p).run env ⟨b, m.heap⟩ = ⟨b ++ [(relocT tab base x : ℤ)], m.heap⟩ ∧
      (sigO d p).work env ⟨b, m.heap⟩ ≤ 7 ∧
      ∀ Z top, x < tab.length + top → base + top < 2 ^ Z → 1 ≤ Z → m.heap.length < 2 ^ Z →
        b.length + 1 < 2 ^ Z → (sigO d p).Fits Z env ⟨b, m.heap⟩ :=
  sigO_spec (m := ⟨b, m.heap⟩) hd hp h3 e0 e1 e2 ex hT


/-! ## Gate lists -/

theorem encGt_length : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGt :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encGt

export _root_.LinearQuerySynthesis.TwinRC (length_encGtL)

theorem encGtL_cell : ∀ (gs : List Gt) (j : ℕ) (hj : j < gs.length) (r : ℕ), r < 3 →
    (encGtL gs).getD (3 * j + r) 0 = (encGt gs[j]).getD r 0
  | g :: gs, 0, _, r, hr => by
    simp only [encGtL, List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [encGt_length]; exact hr),
      ← List.getD_eq_getElem?_getD]
  | g :: gs, j + 1, hj, r, hr => by
    have ih := encGtL_cell gs j (by simpa using hj) r hr
    simp only [encGtL, List.flatMap_cons, List.getElem_cons_succ] at ih ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [encGt_length]; omega),
      encGt_length, show 3 * (j + 1) + r - 3 = 3 * j + r by omega, ← List.getD_eq_getElem?_getD, ih]

theorem flatMap_range_getD' : type_of% @_root_.LinearQuerySynthesis.TwinRC.flatMap_range_getD :=
  @_root_.LinearQuerySynthesis.TwinRC.flatMap_range_getD

theorem encGtL_map (f : Gt → Gt) (gs : List Gt) :
    encGtL (gs.map f) = (List.range gs.length).flatMap fun j => encGt (f (gs.getD j (Gt.const 0))) := by
  rw [flatMap_range_getD' (fun g => encGt (f g)) (Gt.const 0) gs]
  simp [encGtL, List.flatMap_map]

/-! ## Relocating a gate list -/

/-- The tail of one step (depth 15): the tag, then the two wires, relocated as the tag says. -/
@[irreducible] def relT : LProg :=
  .seq (.out (.var 8)) (.seq (.ite (.var 13) (.out (.var 10)) (sigO 15 10))
    (.ite (.var 13) (.out (.var 12)) (.ite (.var 14) (.out (.var 12)) (sigO 15 12))))

/-- One step (gate `j` at level 5) over `[aT, |tab|, base, aG, |gs|]`. -/
def relB : LProg :=
  .bind .mul (.lit 3) (.var 5) <| .bind .add (.var 3) (.var 6) <| .hget (.var 7) <|
  .bind .add (.var 7) (.lit 1) <| .hget (.var 9) <| .bind .add (.var 7) (.lit 2) <| .hget (.var 11) <|
  .bind .eq (.var 8) (.lit 0) <| .bind .eq (.var 8) (.lit 1) relT

def relP : LProg := .loop (.var 4) relB

/-- The environment of the tail. -/
def relE (aT L base aG n j : ℕ) (H0 H1 H2 : ℤ) : List ℤ :=
  [(aT : ℤ), (L : ℤ), (base : ℤ), (aG : ℤ), (n : ℤ), (j : ℤ), 3 * (j : ℤ), (aG : ℤ) + 3 * (j : ℤ), H0,
    (aG : ℤ) + 3 * (j : ℤ) + 1, H1, (aG : ℤ) + 3 * (j : ℤ) + 2, H2, if H0 = 0 then 1 else 0,
    if H0 = 1 then 1 else 0]

theorem relB_eval (aT L base aG n j : ℕ) (m : Mem) :
    relB.run [(aT : ℤ), L, base, aG, n, j] m = relT.run (relE aT L base aG n j (m.heap.getD (aG + 3 * j) 0)
      (m.heap.getD (aG + 3 * j + 1) 0) (m.heap.getD (aG + 3 * j + 2) 0)) m ∧
    relB.work [(aT : ℤ), L, base, aG, n, j] m = 12 + relT.work (relE aT L base aG n j
      (m.heap.getD (aG + 3 * j) 0) (m.heap.getD (aG + 3 * j + 1) 0) (m.heap.getD (aG + 3 * j + 2) 0)) m ∧
    ∀ Z, aG + 3 * j + 2 < m.heap.length → m.heap.length < 2 ^ Z → 1 ≤ Z →
      relT.Fits Z (relE aT L base aG n j (m.heap.getD (aG + 3 * j) 0)
        (m.heap.getD (aG + 3 * j + 1) 0) (m.heap.getD (aG + 3 * j + 2) 0)) m →
      relB.Fits Z [(aT : ℤ), L, base, aG, n, j] m := by
  have t7 : ((aG : ℤ) + 3 * (j : ℤ)).toNat = aG + 3 * j := by omega
  have t9 : ((aG : ℤ) + 3 * (j : ℤ) + 1).toNat = aG + 3 * j + 1 := by omega
  have t11 : ((aG : ℤ) + 3 * (j : ℤ) + 2).toNat = aG + 3 * j + 2 := by omega
  simp only [relB, LProg.run, LProg.work, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, t7, t9, t11, relE]
  refine ⟨by simp, by ring, fun Z hl hZ h1 hF => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF⟩⟩ <;> omega

section RelT

variable (aT L base aG n j : ℕ) (H0 H1 H2 : ℤ)

@[simp] theorem relE_8 : (relE aT L base aG n j H0 H1 H2).getD 8 0 = H0 := rfl
@[simp] theorem relE_10 : (relE aT L base aG n j H0 H1 H2).getD 10 0 = H1 := rfl
@[simp] theorem relE_12 : (relE aT L base aG n j H0 H1 H2).getD 12 0 = H2 := rfl
@[simp] theorem relE_13 : (relE aT L base aG n j H0 H1 H2).getD 13 0 = if H0 = 0 then 1 else 0 := rfl
@[simp] theorem relE_14 : (relE aT L base aG n j H0 H1 H2).getD 14 0 = if H0 = 1 then 1 else 0 := rfl

end RelT

/-- **One gate relocated** (the tail on the three cells of `g`). -/
theorem relT_spec (tab : List ℕ) (base top aT aG n j : ℕ) (g : Gt) (hg : g.Reads (tab.length + top)) (m : Mem)
    (hT : HeapAt m aT (encL tab)) :
    relT.run (relE aT tab.length base aG n j ((encGt g).getD 0 0) ((encGt g).getD 1 0) ((encGt g).getD 2 0)) m =
        ⟨m.buf ++ encGt (g.reloc (relocT tab base)), m.heap⟩ ∧
      relT.work (relE aT tab.length base aG n j ((encGt g).getD 0 0) ((encGt g).getD 1 0)
        ((encGt g).getD 2 0)) m ≤ 19 ∧
      ∀ Z, base + top < 2 ^ Z → 1 ≤ Z → m.heap.length < 2 ^ Z → m.buf.length + 3 < 2 ^ Z →
        relT.Fits Z (relE aT tab.length base aG n j ((encGt g).getD 0 0) ((encGt g).getD 1 0)
          ((encGt g).getD 2 0)) m := by
  cases g with
  | const b =>
    simp only [relT, encGt, Gt.reloc, LProg.run, LProg.work, LProg.Fits, Atom.ev, relE_8, relE_10, relE_12,
      relE_13, List.getD_cons_zero, List.getD_cons_succ, List.append_assoc, List.cons_append,
      List.nil_append, List.length_append, List.length_cons, List.length_nil]
    refine ⟨by simp, by simp, fun Z _ _ _ hb => ?_⟩
    simp; omega
  | not i =>
    obtain ⟨r1, w1, f1⟩ := sigO_mem (d := 15) (p := 10) (env := relE aT tab.length base aG n j 1 i 0) (x := i)
      (m := m) rfl (by omega) (by omega) rfl rfl rfl rfl hT (m.buf ++ [1])
    simp only [relT, encGt, Gt.reloc, LProg.run, LProg.work, LProg.Fits, Atom.ev, relE_8, relE_10, relE_12,
      relE_13, relE_14, List.getD_cons_zero, List.getD_cons_succ]
    simp only [show ((1 : ℤ) = 0) = False by norm_num, ite_false, ite_true, ne_eq, not_true_eq_false,
      not_false_eq_true, r1, List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨by simp, by simp; omega, fun Z hZ h1 hH hb => ⟨by omega, f1 Z top hg hZ h1 hH (by simp; omega), ?_⟩⟩
    simp; omega
  | and i k =>
    obtain ⟨hi, hk⟩ := hg
    obtain ⟨r1, w1, f1⟩ := sigO_mem (d := 15) (p := 10) (env := relE aT tab.length base aG n j 2 i k) (x := i)
      (m := m) rfl (by omega) (by omega) rfl rfl rfl rfl hT (m.buf ++ [2])
    obtain ⟨r2, w2, f2⟩ := sigO_mem (d := 15) (p := 12) (env := relE aT tab.length base aG n j 2 i k) (x := k)
      (m := m) rfl (by omega) (by omega) rfl rfl rfl rfl hT (m.buf ++ [2] ++ [(relocT tab base i : ℤ)])
    simp only [relT, encGt, Gt.reloc, LProg.run, LProg.work, LProg.Fits, Atom.ev, relE_8, relE_10, relE_12,
      relE_13, relE_14, List.getD_cons_zero, List.getD_cons_succ]
    simp only [show ((2 : ℤ) = 0) = False by norm_num, show ((2 : ℤ) = 1) = False by norm_num, ite_false,
      ne_eq, not_true_eq_false, r1, r2]
    refine ⟨by simp, by omega, fun Z hZ h1 hH hb => ⟨by omega, f1 Z top hi hZ h1 hH (by simp; omega),
      f2 Z top hk hZ h1 hH (by simp; omega)⟩⟩
  | xor i k =>
    obtain ⟨hi, hk⟩ := hg
    obtain ⟨r1, w1, f1⟩ := sigO_mem (d := 15) (p := 10) (env := relE aT tab.length base aG n j 3 i k) (x := i)
      (m := m) rfl (by omega) (by omega) rfl rfl rfl rfl hT (m.buf ++ [3])
    obtain ⟨r2, w2, f2⟩ := sigO_mem (d := 15) (p := 12) (env := relE aT tab.length base aG n j 3 i k) (x := k)
      (m := m) rfl (by omega) (by omega) rfl rfl rfl rfl hT (m.buf ++ [3] ++ [(relocT tab base i : ℤ)])
    simp only [relT, encGt, Gt.reloc, LProg.run, LProg.work, LProg.Fits, Atom.ev, relE_8, relE_10, relE_12,
      relE_13, relE_14, List.getD_cons_zero, List.getD_cons_succ]
    simp only [show ((3 : ℤ) = 0) = False by norm_num, show ((3 : ℤ) = 1) = False by norm_num, ite_false,
      ne_eq, not_true_eq_false, r1, r2]
    refine ⟨by simp, by omega, fun Z hZ h1 hH hb => ⟨by omega, f1 Z top hi hZ h1 hH (by simp; omega),
      f2 Z top hk hZ h1 hH (by simp; omega)⟩⟩

theorem stable_heap2 (v : List ℤ) (a1 a2 : ℕ) (l1 l2 : List ℤ) :
    TW5.Stable (fun xs m => xs = v ∧ HeapAt m a1 l1 ∧ HeapAt m a2 l2) :=
  fun _ _ P env h => ⟨h.1, TW5.heapAt_run h.2.1 P env, TW5.heapAt_run h.2.2 P env⟩

theorem one_le_of_size {x C Z : ℕ} (hC : 1 ≤ C) (h : x.size + C ≤ Z) : 1 ≤ Z := by omega

/-- **A heap-held gate list renumbered by a table.** -/
theorem reloc_twin : ∃ (T : LProg) (C : ℕ), ∀ (tab : List ℕ) (base top : ℕ) (gs : List Gt) (aT aG : ℕ),
    (∀ g ∈ gs, g.Reads (tab.length + top)) →
    IsTwin T 5 (fun xs m => xs = [(aT : ℤ), (tab.length : ℤ), (base : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aT (encL tab) ∧ HeapAt m aG (encGtL gs))
      (fun _ _ => encGtL (gs.map (Gt.reloc (relocT tab base))))
      (fun _ => C * (gs.length + 1)) (fun _ => (base + top).size + C) := by
  refine ⟨relP, 40, fun tab base top gs aT aG hR => ?_⟩
  let f : ℕ → List ℤ := fun j => encGt (Gt.reloc (relocT tab base) (gs.getD j (Gt.const 0)))
  have hb : IsTwin relB 6 (fun ys m => ∃ (xs : List ℤ) (j : ℕ), ys = xs ++ [(j : ℤ)] ∧ xs.length = 5 ∧
      j < gs.length ∧ (xs = [(aT : ℤ), (tab.length : ℤ), (base : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aT (encL tab) ∧ HeapAt m aG (encGtL gs)))
      (fun ys _ => f (ys.getD 5 0).toNat) (fun _ => 31) (fun _ => (base + top).size + 40) := by
    refine TW5.ofFits (by simp [relB, relT, sigO, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [relB, relT, sigO, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨xs, j, rfl, -, hj, rfl, hT, hG⟩)
      | (rintro Z ys m - ⟨xs, j, rfl, -, hj, rfl, hT, hG⟩ hB - hM h1 -)
    all_goals
      have hc : ∀ r < 3, m.heap.getD (aG + 3 * j + r) 0 = (encGt gs[j]).getD r 0 := fun r hr => by
        rw [Nat.add_assoc, hG.2 _ (by rw [length_encGtL]; omega), encGtL_cell gs j hj r hr]
      have hc0 := hc 0 (by norm_num)
      have hc1 := hc 1 (by norm_num)
      have hc2 := hc 2 (by norm_num)
      simp only [Nat.add_zero] at hc0
      obtain ⟨e1, e2, e3⟩ := relB_eval aT tab.length base aG gs.length j m
      obtain ⟨g1, g2, g3⟩ := relT_spec tab base top aT aG gs.length j gs[j] (hR _ (List.getElem_mem hj)) m hT
      rw [hc0, hc1, hc2] at e1 e2 e3
    · have hgj : gs.getD j (Gt.const 0) = gs[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      show (relB.run [(aT : ℤ), tab.length, base, aG, gs.length, j] m).buf = _
      rw [e1, g1]
      simp only [f, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, hgj]
    · show relB.work [(aT : ℤ), tab.length, base, aG, gs.length, j] m ≤ _
      rw [e2]; omega
    · have hl : aG + 3 * j + 2 < m.heap.length := by
        have := hG.1; rw [length_encGtL] at this; omega
      exact e3 Z hl hM.2.2.2 (one_le_of_size (by norm_num) hB)
        (g3 Z (lt_of_size_le (C := 0) (by omega)) (one_le_of_size (by norm_num) hB) hM.2.2.2 (by omega))
  have hl := loopF (stable_heap2 _ aT aG _ _) gs.length (.var 4) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f 31 _ hb
  refine TW5.weaken hl (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => le_refl _)
  rw [encGtL_map]

/-! ## Relocating a wire list -/

/-- One step (wire `j` at level 5) over `[aT, |tab|, base, aL, |l|]`. -/
def rpB : LProg := .bind .add (.var 3) (.var 5) (.hget (.var 6) (sigO 8 7))

def rpP : LProg := .loop (.var 4) rpB

theorem relocPins_twin : ∃ (T : LProg) (C : ℕ), ∀ (tab : List ℕ) (base top : ℕ) (l : List ℕ) (aT aL : ℕ),
    (∀ t ∈ l, t < tab.length + top) →
    IsTwin T 5 (fun xs m => xs = [(aT : ℤ), (tab.length : ℤ), (base : ℤ), (aL : ℤ), (l.length : ℤ)] ∧
        HeapAt m aT (encL tab) ∧ HeapAt m aL (encL l))
      (fun _ _ => encL (l.map (relocT tab base)))
      (fun _ => C * (l.length + 1)) (fun _ => (base + top).size + C) := by
  refine ⟨rpP, 16, fun tab base top l aT aL hR => ?_⟩
  let f : ℕ → List ℤ := fun j => [((relocT tab base (l.getD j 0) : ℕ) : ℤ)]
  have hb : IsTwin rpB 6 (fun ys m => ∃ (xs : List ℤ) (j : ℕ), ys = xs ++ [(j : ℤ)] ∧ xs.length = 5 ∧
      j < l.length ∧ (xs = [(aT : ℤ), (tab.length : ℤ), (base : ℤ), (aL : ℤ), (l.length : ℤ)] ∧
        HeapAt m aT (encL tab) ∧ HeapAt m aL (encL l)))
      (fun ys _ => f (ys.getD 5 0).toNat) (fun _ => 10) (fun _ => (base + top).size + 16) := by
    refine TW5.ofFits (by simp [rpB, sigO, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [rpB, sigO, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨xs, j, rfl, -, hj, rfl, hT, hL⟩)
      | (rintro Z ys m - ⟨xs, j, rfl, -, hj, rfl, hT, hL⟩ hB - hM h1 -)
    all_goals
      have hh := TW5.heapAt_encL hL hj
      have hl := TW5.heapAt_encL_lt hL hj
      obtain ⟨r1, w1, f1⟩ := sigO_spec (d := 8) (p := 7) (x := l.getD j 0) (m := m) (tab := tab) (base := base)
        (env := [(aT : ℤ), (tab.length : ℤ), (base : ℤ), (aL : ℤ), (l.length : ℤ), (j : ℤ), (aL : ℤ) + (j : ℤ),
          ((l.getD j 0 : ℕ) : ℤ)]) rfl (by omega) (by omega) rfl rfl rfl rfl hT
    · simp only [rpB, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add, hh]
      rw [r1]; simp [f]
    · simp only [rpB, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add, hh]
      omega
    · have hx : l.getD j 0 < tab.length + top := hR _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj)
      simp only [rpB, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add, hh]
      refine ⟨by have := hM.2.2.2; omega, hl, f1 Z top hx (lt_of_size_le (C := 0) (by omega))
        (one_le_of_size (by norm_num) hB) hM.2.2.2 (by omega)⟩
  have hl := loopF (stable_heap2 _ aT aL _ _) l.length (.var 4) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f 10 _ hb
  refine TW5.weaken hl (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => le_refl _)
  show (List.range l.length).flatMap (fun i => (fun t => [((relocT tab base t : ℕ) : ℤ)]) (l.getD i 0)) = _
  rw [flatMap_range_getD' (fun t => [((relocT tab base t : ℕ) : ℤ)]) 0 l]
  simp [encL, flatMap_single]

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
