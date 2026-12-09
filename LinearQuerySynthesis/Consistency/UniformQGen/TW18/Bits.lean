import LinearQuerySynthesis.Consistency.UniformQGen.TW18.Val

set_option autoImplicit false

/-!
* `rngTw`: `rngP` over `[s, c]` writes `s, …, s + c - 1`.
* `bitsTw`: `bitsP` over `[w0, v, c]` writes `xW (w0 + i)` for the set bits `i < c` of `v`.
* `setTw`: `setP` over `[base, A, B, r]` writes `setOut base A B r` (`setRC` lowered, `encC_setRC`).
* `tabTw`: `tabP` over `[base, oj, r]` writes `tabOut base oj r` (the tables of the round, `tab_eq`).
-/

namespace LinearQuerySynthesis

namespace TW18

open IBC IBC.LP TwinRC Elem Elem.GenQ
open Refined Refined.RS Refined.RS.GenA2

theorem sixteen_lt {Z : ℕ} (h : 16 ≤ Z) : 65536 ≤ 2 ^ Z :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem list2_eq {a b c d : ℤ} (h1 : a = c) (h2 : b = d) : [a, b] = [c, d] := by rw [h1, h2]

theorem list3_eq {a b c d e f : ℤ} (h1 : a = d) (h2 : b = e) (h3 : c = f) : [a, b, c] = [d, e, f] := by
  rw [h1, h2, h3]

/-! ### Ranges -/

theorem rngBTw (s c : ℕ) : IsTwin rngB 3 (fun ys _ => ∃ i : ℕ, i < c ∧ ys = [(s : ℤ), (c : ℤ), (i : ℤ)])
    (fun ys _ => [ys.getD 0 0 + ys.getD 2 0]) (fun _ => 3 + s + c) (fun _ => 16) :=
  isTwin_of (by simp [rngB, LProg.WS, Atom.WS]) (by rintro ys m - ⟨i, -, rfl⟩; rfl)
    (by rintro ys m - ⟨i, -, rfl⟩; show 1 + 2 ≤ _; omega)
    (by
      rintro Z ys m - ⟨i, hi, rfl⟩ - - - h1 -
      exact ⟨by show ((s : ℤ) + (i : ℤ)).natAbs < 2 ^ Z; omega, by show m.buf.length + 1 < 2 ^ Z; omega⟩)
    (fun _ => by simp [rngB, LProg.lmax, Atom.lmax])

theorem rngTw (s c : ℕ) : IsTwin rngP 2 (fun xs _ => xs = [(s : ℤ), (c : ℤ)]) (fun _ _ => rngOut s c)
    (fun _ => 2 + c * (5 + s + c)) (fun _ => 16) := by
  have h := IsTwin.loop (pre := fun xs _ => xs = [(s : ℤ), (c : ℤ)]) (rngBTw s c) (V 1) (show 1 < 2 by omega)
    (fun _ => c) (fun _ => 3 + s + c) (fun xs m _ hp => by subst hp; simp)
    (fun xs m i _ hp hi => ⟨i, hi, by subst hp; rfl⟩) (fun xs m i _ hp _ => hp)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 16) (fun _ _ _ _ _ _ => le_refl _)
  refine h.mono (fun _ _ _ h => h) ?_ (fun _ => le_of_eq (by ring)) (fun _ => le_refl _)
  rintro xs m - rfl
  rw [rngOut, List.map_eq_flatMap]
  apply List.flatMap_congr
  intro i _
  simp

/-! ### The bits of a number -/

theorem bitsB_run (w0 v c i : ℕ) (m : Mem) (H : List ℤ) (x : ℕ) (hm : m.heap = H ++ [(x : ℤ)]) :
    bitsB.run [(w0 : ℤ), (v : ℤ), (c : ℤ), (i : ℤ)] m =
      ⟨m.buf ++ (if x % 2 = 1 then encC (xW (w0 + i)) else []), m.heap ++ [((x / 2 : ℕ) : ℤ)]⟩ := by
  have hl : ((m.heap.length : ℤ) - 1).toNat = H.length := by rw [hm]; simp
  have hx : m.heap.getD H.length 0 = (x : ℤ) := by rw [hm]; simp
  have e : bitsB.run [(w0 : ℤ), (v : ℤ), (c : ℤ), (i : ℤ)] m =
      (LProg.seq (.ite (V 7) (emit (tXW (V 8))) .skip) (.push (V 9))).run
        [(w0 : ℤ), (v : ℤ), (c : ℤ), (i : ℤ), (m.heap.length : ℤ), (m.heap.length : ℤ) - 1,
          m.heap.getD (((m.heap.length : ℤ) - 1).toNat) 0,
          m.heap.getD (((m.heap.length : ℤ) - 1).toNat) 0 % 2, (w0 : ℤ) + (i : ℤ),
          m.heap.getD (((m.heap.length : ℤ) - 1).toNat) 0 / 2] m := rfl
  rw [e, hl, hx]
  by_cases h : x % 2 = 1
  · have h' : (x : ℤ) % 2 ≠ 0 := by omega
    simp only [LProg.run, ev_V, List.getD_cons_succ, List.getD_cons_zero, h', ne_eq, not_false_eq_true,
      ite_true, run_emit, h]
    rw [ev_tXW (x := w0 + i) (by simp)]
    simp
  · have h' : (x : ℤ) % 2 = 0 := by omega
    simp [LProg.run, h', h]

theorem bitsB_work (w0 v c i : ℕ) (m : Mem) : bitsB.work [(w0 : ℤ), (v : ℤ), (c : ℤ), (i : ℤ)] m ≤ 46 := by
  simp only [bitsB, LProg.work, work_emit]
  split_ifs <;> simp [tXW, tH, tT]

theorem bitsBTw (w0 v c : ℕ) : IsTwin bitsB 4
    (fun ys m => ∃ (i : ℕ) (H : List ℤ), i < c ∧ ys = [(w0 : ℤ), (v : ℤ), (c : ℤ), (i : ℤ)] ∧
      m.heap = H ++ [((v / 2 ^ i : ℕ) : ℤ)])
    (fun ys _ => if v / 2 ^ (ys.getD 3 0).toNat % 2 = 1 then encC (xW (w0 + (ys.getD 3 0).toNat)) else [])
    (fun _ => 46 + w0 + c) (fun _ => 16) := by
  refine isTwin_of (by simp [bitsB, LProg.WS, Atom.WS, emit, tXW, tH, tT]) ?_ ?_ ?_ (fun _ => by decide)
  · rintro ys m - ⟨i, H, -, rfl, hm⟩
    rw [bitsB_run w0 v c i m H _ hm]
    simp
  · rintro ys m - ⟨i, H, -, rfl, -⟩
    have := bitsB_work w0 v c i m
    omega
  · rintro Z ys m - ⟨i, H, hi, rfl, hm⟩ hB hE hM h1 h2
    have hZ := sixteen_lt hB
    obtain ⟨x, hxv⟩ : ∃ x, v / 2 ^ i = x := ⟨_, rfl⟩
    rw [hxv] at hm
    have hl : ((m.heap.length : ℤ) - 1).toNat = H.length := by rw [hm]; simp
    have hx : m.heap.getD H.length 0 = (x : ℤ) := by rw [hm]; simp
    have hlen : m.heap.length = H.length + 1 := by rw [hm]; simp
    have hxZ : (x : ℤ).natAbs < 2 ^ Z := hM.2.1 (x : ℤ) (by rw [hm]; simp)
    have hhZ := hM.2.2.2
    have e : bitsB.Fits Z [(w0 : ℤ), (v : ℤ), (c : ℤ), (i : ℤ)] m ↔
        (((m.heap.length : ℤ) - 1).natAbs < 2 ^ Z ∧ (((m.heap.length : ℤ) - 1).toNat < m.heap.length ∧
          ((m.heap.getD (((m.heap.length : ℤ) - 1).toNat) 0 % 2).natAbs < 2 ^ Z ∧
            (((w0 : ℤ) + (i : ℤ)).natAbs < 2 ^ Z ∧
              ((m.heap.getD (((m.heap.length : ℤ) - 1).toNat) 0 / 2).natAbs < 2 ^ Z ∧
                (LProg.seq (.ite (V 7) (emit (tXW (V 8))) .skip) (.push (V 9))).Fits Z
                  [(w0 : ℤ), (v : ℤ), (c : ℤ), (i : ℤ), (m.heap.length : ℤ), (m.heap.length : ℤ) - 1,
                    m.heap.getD (((m.heap.length : ℤ) - 1).toNat) 0,
                    m.heap.getD (((m.heap.length : ℤ) - 1).toNat) 0 % 2, (w0 : ℤ) + (i : ℤ),
                    m.heap.getD (((m.heap.length : ℤ) - 1).toNat) 0 / 2] m))))) := Iff.rfl
    rw [e, hl, hx]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    refine ⟨?_, ?_⟩
    · show (if _ then _ else _)
      split_ifs
      · exact fits_emit _ _ _ (by simp [tXW, tH, tT]; omega)
      · trivial
    · show ((LProg.ite _ _ _).run _ m).heap.length + 1 < 2 ^ Z
      simp only [LProg.run]
      split_ifs <;> (try simp) <;> omega

theorem bitsTw (w0 v c : ℕ) : IsTwin bitsP 3 (fun xs _ => xs = [(w0 : ℤ), (v : ℤ), (c : ℤ)])
    (fun _ _ => bitsOut w0 v c) (fun _ => 4 + c * (48 + w0 + c)) (fun _ => 16) := by
  have hL := TW5.loop (k := 3) (V 2) (show 2 < 3 by omega) (bitsBTw w0 v c)
    (pre := fun xs m => xs = [(w0 : ℤ), (v : ℤ), (c : ℤ)] ∧ ∃ H, m.heap = H ++ [(v : ℤ)])
    (out := fun _ _ => bitsOut w0 v c) (W := fun _ => 2 + c * (48 + w0 + c)) (B := fun _ => 16)
    (fun _ _ i m' => ∃ H, m'.heap = H ++ [((v / 2 ^ i : ℕ) : ℤ)])
    (fun _ i => if v / 2 ^ i % 2 = 1 then encC (xW (w0 + i)) else [])
    (by rintro xs m - ⟨-, H, hH⟩; exact ⟨H, by simpa using hH⟩)
    (by
      rintro xs m i m' - ⟨rfl, -⟩ hi ⟨H, hH⟩
      have hi' : i < c := by simpa using hi
      refine ⟨⟨i, H, hi', rfl, hH⟩, by simp, ?_⟩
      refine ⟨m'.heap, ?_⟩
      rw [show ([(w0 : ℤ), (v : ℤ), (c : ℤ)] ++ [(i : ℤ)]) = [(w0 : ℤ), (v : ℤ), (c : ℤ), (i : ℤ)] from rfl,
        bitsB_run w0 v c i m' H _ hH]
      show m'.heap ++ [((v / 2 ^ i / 2 : ℕ) : ℤ)] = _
      rw [Nat.div_div_eq_div_mul, ← pow_succ])
    (by rintro xs m - ⟨rfl, -⟩; simp [bitsOut])
    (by
      rintro xs m - ⟨rfl, -⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      simp only [ev_V, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      ring_nf
      omega)
    (fun _ _ _ _ _ _ => le_refl _) rfl
  have hP := TW5.push (k := 3) (V 1) (show 1 < 3 by omega) (fun xs _ => xs = [(w0 : ℤ), (v : ℤ), (c : ℤ)])
  refine TW5.weaken (TW5.seq hP hL (fun xs m _ hp => ⟨hp, hp, m.heap, by subst hp; rfl⟩) (fun _ _ _ _ => rfl))
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by simp [Atom.lmax])

/-! ### `setRC`, lowered -/

/-- The work bound of `setP`. -/
def Wset (base r : ℕ) : ℕ := 100 + 2 * ((r + 1) * (base + 2 * r + 52))

theorem setEnv_eq (base r : ℕ) (A B : ℤ) : letsEnv setL [(base : ℤ), A, B, (r : ℤ)] =
    [(base : ℤ), A, B, (r : ℤ), (if A < 0 then 1 else 0), (if A < 0 then 1 else 0) * 2,
      1 - (if A < 0 then 1 else 0) * 2, A * (1 - (if A < 0 then 1 else 0) * 2),
      (if B < 0 then 1 else 0), (if B < 0 then 1 else 0) * 2,
      1 - (if B < 0 then 1 else 0) * 2, B * (1 - (if B < 0 then 1 else 0) * 2),
      (r : ℤ) + 1, (base : ℤ) + ((r : ℤ) + 1), ((r : ℤ) + 1) + ((r : ℤ) + 1),
      (base : ℤ) + (((r : ℤ) + 1) + ((r : ℤ) + 1)), (base : ℤ) + (((r : ℤ) + 1) + ((r : ℤ) + 1)) + 1] := rfl

theorem abs_eq' (A : ℤ) : A * (1 - (if A < 0 then 1 else 0) * 2) = (A.natAbs : ℤ) := by
  split_ifs <;> omega

theorem setTw (base : ℕ) (A B : ℤ) (r : ℕ) : IsTwin setP 4 (fun xs _ => xs = [(base : ℤ), A, B, (r : ℤ)])
    (fun _ _ => setOut base A B r) (fun _ => Wset base r) (fun _ => 16) := by
  set env := letsEnv setL [(base : ℤ), A, B, (r : ℤ)] with henv
  have hws : ∀ a ∈ ([V 0, V 7, V 12] : List Atom), a.WS 17 := by simp [Atom.WS]
  have hws2 : ∀ a ∈ ([V 13, V 11, V 12] : List Atom), a.WS 17 := by simp [Atom.WS]
  have p1 := (bitsTw base A.natAbs (r + 1)).callT (d := 17) (args := [V 0, V 7, V 12]) rfl hws
    (fun ys _ => ys = env)
    (by
      rintro ys m - rfl
      rw [show argVals env [V 0, V 7, V 12] = [(base : ℤ), A * (1 - (if A < 0 then 1 else 0) * 2), (r : ℤ) + 1]
        by rw [henv]; rfl]
      exact list3_eq rfl (abs_eq' A) (by push_cast; ring))
    (fun _ => 4 + (r + 1) * (48 + base + (r + 1))) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have p2 := (bitsTw (base + r + 1) B.natAbs (r + 1)).callT (d := 17) (args := [V 13, V 11, V 12]) rfl hws2
    (fun ys _ => ys = env)
    (by
      rintro ys m - rfl
      rw [show argVals env [V 13, V 11, V 12] = [(base : ℤ) + ((r : ℤ) + 1), B * (1 - (if B < 0 then 1 else 0) * 2),
          (r : ℤ) + 1] by rw [henv]; rfl]
      exact list3_eq (by push_cast; ring) (abs_eq' B) (by push_cast; ring))
    (fun _ => 4 + (r + 1) * (48 + (base + r + 1) + (r + 1))) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have hX : ∀ (s : ℕ) (w : ℕ) (P : Prop) [Decidable P], ((V s).ev env ≠ 0 ↔ P) →
      (V w).ev env = ((base + 2 * r + 2 + (w - 15) : ℕ) : ℤ) → 15 ≤ w → w < 17 → s < 17 →
      IsTwin (.ite (V s) (emit (tXW (V w))) .skip) 17 (fun ys _ => ys = env)
        (fun _ _ => if P then encC (xW (base + 2 * r + 2 + (w - 15))) else []) (fun _ => 37) (fun _ => 16) := by
    intro s w P _ hP hw hw1 hw2 hs
    have hE := emitTw (k := 17) (fun ys _ => ys = env) (tXW (V w)) (by simp [tXW, tH, tT, Atom.WS]; omega) 16
      (by simp [tXW, tH, tT, lmaxL, Atom.lmax])
    have hS := isTwin_skip (k := 17) (pre := fun ys _ => ys = env) (B := fun _ => 16)
      (fun _ => 2 * (tXW (V w)).length)
    refine (IsTwin.ite hE hS (c := V s) hs).mono (fun _ _ _ h => h) ?_ (fun _ => by simp [tXW, tH, tT])
      (fun _ => le_refl _)
    rintro ys m - rfl
    by_cases h : P
    · rw [ite_eq_left (hP.2 h), ite_eq_left h, ev_tXW hw]
    · rw [ite_eq_right (fun h' => h (hP.1 h')), ite_eq_right h]
  have p3 := hX 4 15 (A < 0) (by rw [henv, setEnv_eq]; simp) (by rw [henv, setEnv_eq]; simp; ring) (by omega)
    (by omega) (by omega)
  have p4 := hX 8 16 (B < 0) (by rw [henv, setEnv_eq]; simp) (by rw [henv, setEnv_eq]; simp; ring) (by omega)
    (by omega) (by omega)
  have hS := p1.seq (p2.seq (p3.seq p4 (fun _ _ _ h => h)) (fun _ _ _ h => h)) (fun _ _ _ h => h)
  have hL := IsTwin.lets setL (k := 4) (pre := fun xs _ => xs = [(base : ℤ), A, B, (r : ℤ)]) hS
    (by simp [setL, LetsWS, Atom.WS]) (by rintro xs m - rfl; rfl) (fun _ => Wset base r) (fun _ => 16)
    (by
      rintro xs m - rfl
      have h1 : (r + 1) * (48 + base + (r + 1)) ≤ (r + 1) * (base + 2 * r + 52) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (r + 1) * (48 + (base + r + 1) + (r + 1)) ≤ (r + 1) * (base + 2 * r + 52) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [setL, List.length_cons, List.length_nil, Wset]
      omega)
    (by
      rintro Z xs m - rfl hB hE - h1 -
      have hZ := sixteen_lt hB
      have hb : base + 2 * r + 52 ≤ (r + 1) * (base + 2 * r + 52) := Nat.le_mul_of_pos_left _ (by omega)
      simp only [Wset] at h1
      have hA := hE A (by simp)
      have hB' := hE B (by simp)
      refine ⟨?_, hB⟩
      rw [setEnv_eq]
      intro w hw
      simp only [List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | omega
        | (rw [abs_eq']; omega))
  refine hL.mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - rfl
  simp only [setOut, List.append_assoc]

/-! ### The tables of the round -/

/-- The work bound of `tabP`. -/
def Wtab (base r : ℕ) : ℕ := 11 + (2 * r + 4) * (base + 2 * r + 9) + (10 * r + 13) * (base + 12 * r + 22)

theorem tabEnv_eq (base oj r : ℕ) : letsEnv tabL [(base : ℤ), (oj : ℤ), (r : ℤ)] =
    [(base : ℤ), (oj : ℤ), (r : ℤ), (r : ℤ) + (r : ℤ), (r : ℤ) + (r : ℤ) + 4,
      (base : ℤ) + ((r : ℤ) + (r : ℤ) + 4), (r : ℤ) * 10, (r : ℤ) * 10 + 13] := rfl

theorem tabTw (base oj r : ℕ) : IsTwin tabP 3 (fun xs _ => xs = [(base : ℤ), (oj : ℤ), (r : ℤ)])
    (fun _ _ => tabOut base oj r) (fun _ => Wtab base r) (fun _ => 16) := by
  set env := letsEnv tabL [(base : ℤ), (oj : ℤ), (r : ℤ)] with henv
  have p1 := (rngTw base (2 * r + 4)).callT (d := 8) (args := [V 0, V 4]) rfl (by simp [Atom.WS])
    (fun ys _ => ys = env)
    (by
      rintro ys m - rfl
      rw [show argVals env [V 0, V 4] = [(base : ℤ), (r : ℤ) + (r : ℤ) + 4] by rw [henv]; rfl]
      exact list2_eq rfl (by push_cast; ring))
    (fun _ => 2 + (2 * r + 4) * (base + 2 * r + 9)) (fun _ => 16)
    (fun _ _ _ _ => by
      have : (2 * r + 4) * (5 + base + (2 * r + 4)) = (2 * r + 4) * (base + 2 * r + 9) := by ring
      omega)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have p2 := isTwin_out (k := 8) (pre := fun ys _ => ys = env) (B := fun _ => 16) (a := V 1)
    (show 1 < 8 by omega) (fun _ _ _ => trivial)
  have p3 := (rngTw (base + 2 * r + 4) (10 * r + 13)).callT (d := 8) (args := [V 5, V 7]) rfl
    (by simp [Atom.WS]) (fun ys _ => ys = env)
    (by
      rintro ys m - rfl
      rw [show argVals env [V 5, V 7] = [(base : ℤ) + ((r : ℤ) + (r : ℤ) + 4), (r : ℤ) * 10 + 13] by rw [henv]; rfl]
      exact list2_eq (by push_cast; ring) (by push_cast; ring))
    (fun _ => 2 + (10 * r + 13) * (base + 12 * r + 22)) (fun _ => 16)
    (fun _ _ _ _ => by
      have : (10 * r + 13) * (5 + (base + 2 * r + 4) + (10 * r + 13)) =
          (10 * r + 13) * (base + 12 * r + 22) := by ring
      omega)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have hS := p1.seq (p2.seq p3 (fun _ _ _ h => h)) (fun _ _ _ h => h)
  have hL := IsTwin.lets tabL (k := 3) (pre := fun xs _ => xs = [(base : ℤ), (oj : ℤ), (r : ℤ)]) hS
    (by simp [tabL, LetsWS, Atom.WS]) (by rintro xs m - rfl; rfl) (fun _ => Wtab base r) (fun _ => 16)
    (by
      rintro xs m - rfl
      simp only [tabL, List.length_cons, List.length_nil, Wtab]
      omega)
    (by
      rintro Z xs m - rfl hB hE - h1 -
      have hb : base + 12 * r + 22 ≤ (10 * r + 13) * (base + 12 * r + 22) :=
        Nat.le_mul_of_pos_left _ (by omega)
      simp only [Wtab] at h1
      refine ⟨?_, hB⟩
      rw [tabEnv_eq]
      intro w hw
      simp only [List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
  refine hL.mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - rfl
  rw [tabEnv_eq]
  simp [tabOut]

end TW18

end LinearQuerySynthesis
