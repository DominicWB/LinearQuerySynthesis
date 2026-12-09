import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbMath

set_option autoImplicit false

/-!
Each gadget runs at the depth `env.length` with its inputs in atoms, keeps the output, ends the heap
in its value, and has an explicit work bound and a fitting condition.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen

/-! ### Helpers -/

/-- The powers `2^0, …, 2^T` at the heap address `a`. -/
def PowTab (a T : ℕ) (h : List ℤ) : Prop := a + T < h.length ∧ ∀ k ≤ T, h.getD (a + k) 0 = 2 ^ k

theorem powTab_mono (a T : ℕ) : HMono (PowTab a T) := by
  intro h t ⟨h1, h2⟩
  refine ⟨by simp only [List.length_append]; omega, fun k hk => ?_⟩
  rw [getD_append_lt (by omega)]
  exact h2 k hk

theorem nab {v : ℤ} {Z : ℕ} (h0 : 0 ≤ v) (h1 : v < 2 ^ Z) : v.natAbs < 2 ^ Z := by
  have h2 : ((2 ^ Z : ℕ) : ℤ) = 2 ^ Z := by push_cast; ring
  rw [← h2] at h1
  omega

theorem nab' {v : ℤ} {Z : ℕ} (h0 : -(2 ^ Z) < v) (h1 : v < 2 ^ Z) : v.natAbs < 2 ^ Z := by
  have h2 : ((2 ^ Z : ℕ) : ℤ) = 2 ^ Z := by push_cast; ring
  rw [← h2] at h0 h1
  omega

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℤ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

theorem two_pow_lt {a b : ℕ} (h : a < b) : (2 : ℤ) ^ a < 2 ^ b := pow_lt_pow_right₀ (by norm_num) h

theorem nat_lt_two_pow (k : ℕ) : (k : ℤ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self

theorem len_lt {Z : ℕ} {l : List ℤ} (h : l.length < 2 ^ Z) : (l.length : ℤ) < 2 ^ Z := by exact_mod_cast h

theorem cast_lt_two_pow {k Z : ℕ} (h : k < 2 ^ Z) : (k : ℤ) < 2 ^ Z := by exact_mod_cast h

@[simp] theorem ev_var (env : List ℤ) (i : ℕ) : (Atom.var i).ev env = env.getD i 0 := rfl

@[simp] theorem ev_lit (env : List ℤ) (k : ℤ) : (Atom.lit k).ev env = k := rfl

theorem ite01_nab {c : Prop} [Decidable c] {Z : ℕ} (hZ : 1 < 2 ^ Z) : (if c then (1 : ℤ) else 0).natAbs < 2 ^ Z := by
  split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega

/-! ### The table of powers -/

/-- The body of `powTabP`. -/
def powBody (d : ℕ) : LProg := .bind .mul (.var (d + 3)) (.lit 2) (.push (.var (d + 4)))

theorem powTabP_eq (d : ℕ) (aK : Atom) : powTabP d aK = .seq (.push (.lit 1)) (iterP d aK (powBody d)) := rfl

theorem pow_iter (j : ℕ) : (fun x : ℤ => x * 2)^[j] 1 = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ]

section PowTab

variable {env : List ℤ} {aK : Atom} {K : ℕ}

theorem powBody_run (i : ℕ) (x a1 a2 : ℤ) (m : Mem) :
    (powBody env.length).run (env ++ [(i : ℤ), a1, a2, x]) m = ⟨m.buf, m.heap ++ [x * 2]⟩ := by
  simp only [powBody, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]

theorem powBody_work (i : ℕ) (x a1 a2 : ℤ) (m : Mem) :
    (powBody env.length).work (env ++ [(i : ℤ), a1, a2, x]) m = 3 := by
  simp [powBody, LProg.work]

theorem powBody_ok : BodyOK env (powBody env.length) K (fun _ x => x * 2) (fun i x => x = 2 ^ i)
    (fun _ => True) 3 := by
  intro i _ x a1 a2 m h _ _ hx
  rw [powBody_run, powBody_work]
  refine ⟨rfl, ⟨m.heap, rfl⟩, le_rfl, ?_⟩
  show x * 2 = 2 ^ (i + 1)
  rw [hx, pow_succ]

theorem powTab_run (hK : aK.ev env = (K : ℤ)) (m : Mem) :
    (powTabP env.length aK).run env m =
      ⟨m.buf, m.heap ++ (List.range (K + 1)).map (fun j => (2 : ℤ) ^ j)⟩ := by
  rw [powTabP_eq]
  show (iterP env.length aK (powBody env.length)).run env ⟨m.buf, m.heap ++ [1]⟩ = _
  rw [iterP_tab (K := K) (by rw [hK]; simp) (fun x => x * 2)
    (fun i _ x a1 a2 m' => powBody_run i x a1 a2 m') rfl]
  simp only [pow_iter]

theorem powTab_tab (hK : aK.ev env = (K : ℤ)) (m : Mem) :
    PowTab m.heap.length K ((powTabP env.length aK).run env m).heap := by
  rw [powTab_run hK]
  refine ⟨by simp, fun k hk => ?_⟩
  have := tab_getD m.heap (fun x => x * 2) 1 K k hk []
  simp only [List.append_nil, pow_iter] at this
  exact this

theorem powTab_buf (hK : aK.ev env = (K : ℤ)) (m : Mem) :
    ((powTabP env.length aK).run env m).buf = m.buf := by
  rw [powTab_run hK]

theorem powTab_work (hK : aK.ev env = (K : ℤ)) (m : Mem) : (powTabP env.length aK).work env m ≤ 4 + K * 9 := by
  obtain ⟨-, -, -, -, hw⟩ := iterP_spec (K := K) (by rw [hK]; simp) (fun _ _ _ => trivial) powBody_ok
    (m := ⟨m.buf, m.heap ++ [1]⟩) rfl trivial (by simp)
  rw [powTabP_eq]
  show 2 + (iterP env.length aK (powBody env.length)).work env ⟨m.buf, m.heap ++ [1]⟩ ≤ _
  omega

theorem powTab_fits {Z : ℕ} (hK : aK.ev env = (K : ℤ)) (hKZ : K < Z) (m : Mem)
    (hZ : m.heap.length + (4 + K * 9) < 2 ^ Z) : (powTabP env.length aK).Fits Z env m := by
  rw [powTabP_eq]
  refine ⟨show m.heap.length + 1 < 2 ^ Z by omega, ?_⟩
  refine iterP_fits (K := K) (by rw [hK]; simp) (fun _ _ _ => trivial) powBody_ok ?_
    (m := ⟨m.buf, m.heap ++ [1]⟩) rfl trivial (by simp) (by simp; omega)
  intro i hi x a1 a2 m' h _ _ hx hZ'
  simp only [powBody, LProg.Fits, ev_var, ev_lit, Op.app, getD_append_len, List.getD_cons_succ,
    List.getD_cons_zero]
  refine ⟨?_, by omega⟩
  rw [hx, ← pow_succ]
  exact nab (by positivity) (two_pow_lt (by omega))

end PowTab

/-! ### `Nat.clog 2 x` -/

/-- The body of `clogP`. -/
def clogBody (d : ℕ) (ax aT : Atom) : LProg :=
  .bind .add aT (.var d) <| .hget (.var (d + 4)) <|
    .bind .lt (.var (d + 5)) ax <| .bind .add (.var (d + 3)) (.var (d + 6)) <| .push (.var (d + 7))

theorem clogP_eq (d : ℕ) (ax aK aT : Atom) :
    clogP d ax aK aT = .seq (.push (.lit 0)) (iterP d aK (clogBody d ax aT)) := rfl

/-- The step of the count. -/
def clogG (x : ℕ) (i : ℕ) (s : ℤ) : ℤ := s + if (2 : ℤ) ^ i < (x : ℤ) then 1 else 0

section Clog

variable {env : List ℤ} {ax aK aT : Atom} {x K a T : ℕ}

theorem clogBody_run (hax : ax.WS env.length) (haT : aT.WS env.length) (hx : ax.ev env = (x : ℤ))
    (hT : aT.ev env = (a : ℤ)) {i : ℕ} (hi : i ≤ T) (s a1 a2 : ℤ) {m : Mem} (hq : PowTab a T m.heap) :
    (clogBody env.length ax aT).run (env ++ [(i : ℤ), a1, a2, s]) m = ⟨m.buf, m.heap ++ [clogG x i s]⟩ := by
  have e1 : ((a : ℤ) + (i : ℤ)).toNat = a + i := by omega
  have e2 := hq.2 i hi
  simp only [clogBody, LProg.run, ev_var, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_append_len, getD_append_len0, List.getD_cons_succ, List.getD_cons_zero,
    atom_ev_app hax, atom_ev_app haT, hx, hT, e1, e2]
  rfl

theorem clogBody_work (i : ℕ) (s a1 a2 : ℤ) (m : Mem) :
    (clogBody env.length ax aT).work (env ++ [(i : ℤ), a1, a2, s]) m = 7 := by
  simp [clogBody, LProg.work]

theorem clogBody_ok (hax : ax.WS env.length) (haT : aT.WS env.length) (hx : ax.ev env = (x : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hKT : K ≤ T + 1) :
    BodyOK env (clogBody env.length ax aT) K (clogG x) (fun i s => 0 ≤ s ∧ s ≤ i) (PowTab a T) 7 := by
  intro i hi s a1 a2 m h _ hq hs
  rw [clogBody_run hax haT hx hT (by omega) s a1 a2 hq, clogBody_work]
  refine ⟨rfl, ⟨m.heap, rfl⟩, le_rfl, ?_⟩
  unfold clogG
  split_ifs <;> push_cast <;> omega

theorem clog_spec (hax : ax.WS env.length) (haT : aT.WS env.length) (hx : ax.ev env = (x : ℤ))
    (hK : aK.ev env = (K : ℤ)) (hT : aT.ev env = (a : ℤ)) (hKT : K ≤ T + 1) (hxK : x ≤ 2 ^ K)
    {m : Mem} (hq : PowTab a T m.heap) :
    ((clogP env.length ax aK aT).run env m).buf = m.buf ∧
    (∃ h', ((clogP env.length ax aK aT).run env m).heap = h' ++ [(Nat.clog 2 x : ℤ)]) ∧
    (clogP env.length ax aK aT).work env m ≤ 4 + K * 13 := by
  obtain ⟨c1, c2, -, -, c5⟩ := iterP_spec (K := K) (by rw [hK]; simp) (powTab_mono a T)
    (clogBody_ok hax haT hx hT hKT) (m := ⟨m.buf, m.heap ++ [0]⟩) rfl (powTab_mono a T _ _ hq)
    (by simp)
  have e : itS (clogG x) 0 K 0 = (Nat.clog 2 x : ℤ) := by
    rw [← cnt_clog hxK, ← itS_cnt]
    rfl
  rw [e] at c2
  refine ⟨c1, c2, ?_⟩
  rw [clogP_eq]
  show 2 + (iterP env.length aK (clogBody env.length ax aT)).work env ⟨m.buf, m.heap ++ [0]⟩ ≤ _
  omega

theorem clog_fits {Z : ℕ} (hax : ax.WS env.length) (haT : aT.WS env.length) (hx : ax.ev env = (x : ℤ))
    (hK : aK.ev env = (K : ℤ)) (hT : aT.ev env = (a : ℤ)) (hKT : K ≤ T + 1) (hKZ : K < 2 ^ Z)
    {m : Mem} (hq : PowTab a T m.heap) (hZ : m.heap.length + (4 + K * 13) < 2 ^ Z) :
    (clogP env.length ax aK aT).Fits Z env m := by
  rw [clogP_eq]
  refine ⟨show m.heap.length + 1 < 2 ^ Z by omega, ?_⟩
  refine iterP_fits (K := K) (by rw [hK]; simp) (powTab_mono a T) (clogBody_ok hax haT hx hT hKT) ?_
    (m := ⟨m.buf, m.heap ++ [0]⟩) rfl (powTab_mono a T _ _ hq) (by simp) (by simp; omega)
  intro i hi s a1 a2 m' h _ hq' hs hZ'
  have e1 : ((a : ℤ) + (i : ℤ)).toNat = a + i := by omega
  have e2 := hq'.2 i (by omega)
  have hlen := hq'.1
  have hY := cast_lt_two_pow (show m'.heap.length + 7 < 2 ^ Z by omega)
  have hKY := cast_lt_two_pow hKZ
  simp only [clogBody, LProg.Fits, ev_var, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_append_len, getD_append_len0, List.getD_cons_succ, List.getD_cons_zero,
    atom_ev_app hax, atom_ev_app haT, hx, hT, e1, e2]
  refine ⟨nab (by positivity) (by omega), by omega, ite01_nab (by omega), ?_, by omega⟩
  split_ifs <;> exact nab (by omega) (by omega)

end Clog

/-! ### `Nat.sqrt N`, bit by bit -/

/-- The body of `sqrtP` (at depth `d + 5`; `B + 1` at `d`, the root at `d + 4`). -/
def sqrtBody (d : ℕ) (aN aB aT : Atom) : LProg :=
  .bind .sub aB (.var (d + 1)) <| .bind .add aT (.var (d + 5)) <| .hget (.var (d + 6)) <|
    .bind .add (.var (d + 4)) (.var (d + 7)) <| .bind .mul (.var (d + 8)) (.var (d + 8)) <|
    .bind .le (.var (d + 9)) aN <| .bind .mul (.var (d + 10)) (.var (d + 7)) <|
    .bind .add (.var (d + 4)) (.var (d + 11)) <| .push (.var (d + 12))

theorem sqrtP_eq (d : ℕ) (aN aB aT : Atom) :
    sqrtP d aN aB aT =
      .seq (.push (.lit 0)) (.bind .add aB (.lit 1) (iterP (d + 1) (.var d) (sqrtBody d aN aB aT))) :=
  rfl

section Sqrt

variable {env : List ℤ} {aN aB aT : Atom} {N B a T : ℕ}

theorem sqrtBody_run (haN : aN.WS env.length) (haB : aB.WS env.length) (haT : aT.WS env.length)
    (hN : aN.ev env = (N : ℤ)) (hB : aB.ev env = (B : ℤ)) (hT : aT.ev env = (a : ℤ)) (hBT : B ≤ T)
    (c : ℤ) {i : ℕ} (hi : i < B + 1) (r a1 a2 : ℤ) {m : Mem} (hq : PowTab a T m.heap) :
    (sqrtBody env.length aN aB aT).run (env ++ [c, (i : ℤ), a1, a2, r]) m =
      ⟨m.buf, m.heap ++ [sqG (N : ℤ) B i r]⟩ := by
  have e0 : (B : ℤ) - (i : ℤ) = ((B - i : ℕ) : ℤ) := by omega
  have e1 : ((a : ℤ) + ((B - i : ℕ) : ℤ)).toNat = a + (B - i) := by omega
  have e2 := hq.2 (B - i) (by omega)
  simp only [sqrtBody, LProg.run, ev_var, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero,
    atom_ev_app haN, atom_ev_app haB, atom_ev_app haT, hN, hB, hT, e0, e1, e2]
  rfl

theorem sqrtBody_work (c : ℤ) (i : ℕ) (r a1 a2 : ℤ) (m : Mem) :
    (sqrtBody env.length aN aB aT).work (env ++ [c, (i : ℤ), a1, a2, r]) m = 11 := by
  simp [sqrtBody, LProg.work]

theorem sqrtBody_ok (haN : aN.WS env.length) (haB : aB.WS env.length) (haT : aT.WS env.length)
    (hN : aN.ev env = (N : ℤ)) (hB : aB.ev env = (B : ℤ)) (hT : aT.ev env = (a : ℤ)) (hBT : B ≤ T) (c : ℤ) :
    BodyOK (env ++ [c]) (sqrtBody env.length aN aB aT) (B + 1) (sqG (N : ℤ) B) (sqI (N : ℤ) B)
      (PowTab a T) 11 := by
  intro i hi r a1 a2 m h _ hq hr
  have e : env ++ [c] ++ [(i : ℤ), a1, a2, r] = env ++ [c, (i : ℤ), a1, a2, r] := by simp
  rw [e, sqrtBody_run haN haB haT hN hB hT hBT c hi r a1 a2 hq, sqrtBody_work]
  exact ⟨rfl, ⟨m.heap, rfl⟩, le_rfl, sqI_step hi hr⟩

theorem sqrtP_run (hB : aB.ev env = (B : ℤ)) (m : Mem) :
    (sqrtP env.length aN aB aT).run env m =
      (iterP (env.length + 1) (.var env.length) (sqrtBody env.length aN aB aT)).run (env ++ [(B : ℤ) + 1])
        ⟨m.buf, m.heap ++ [0]⟩ := by
  simp only [sqrtP_eq, LProg.run, ev_lit, Op.app, hB]

theorem sqrtP_work (hB : aB.ev env = (B : ℤ)) (m : Mem) :
    (sqrtP env.length aN aB aT).work env m =
      3 + (iterP (env.length + 1) (.var env.length) (sqrtBody env.length aN aB aT)).work
        (env ++ [(B : ℤ) + 1]) ⟨m.buf, m.heap ++ [0]⟩ := by
  simp only [sqrtP_eq, LProg.work, LProg.run, ev_lit, Op.app, hB]
  omega

theorem sqrt_spec (haN : aN.WS env.length) (haB : aB.WS env.length) (haT : aT.WS env.length)
    (hN : aN.ev env = (N : ℤ)) (hB : aB.ev env = (B : ℤ)) (hT : aT.ev env = (a : ℤ)) (hBT : B ≤ T)
    (hN4 : (N : ℤ) < 4 ^ (B + 1)) {m : Mem} (hq : PowTab a T m.heap) :
    ((sqrtP env.length aN aB aT).run env m).buf = m.buf ∧
    (∃ h', ((sqrtP env.length aN aB aT).run env m).heap = h' ++ [(Nat.sqrt N : ℤ)]) ∧
    (sqrtP env.length aN aB aT).work env m ≤ 5 + (B + 1) * 17 := by
  obtain ⟨c1, c2, -, -, c5⟩ := iterP_spec (env := env ++ [(B : ℤ) + 1]) (K := B + 1)
    (c := .var env.length) (by simp only [ev_var, getD_append_len0, List.getD_cons_zero]; omega)
    (powTab_mono a T) (sqrtBody_ok haN haB haT hN hB hT hBT _)
    (m := ⟨m.buf, m.heap ++ [0]⟩) rfl (powTab_mono a T _ _ hq) (sqI_zero (by positivity) hN4)
  simp only [List.length_append, List.length_singleton] at c1 c2 c5
  rw [itS_sqrt hN4] at c2
  rw [sqrtP_run hB, sqrtP_work hB]
  exact ⟨c1, c2, by omega⟩

theorem sqrt_fits {Z : ℕ} (haN : aN.WS env.length) (haB : aB.WS env.length) (haT : aT.WS env.length)
    (hN : aN.ev env = (N : ℤ)) (hB : aB.ev env = (B : ℤ)) (hT : aT.ev env = (a : ℤ)) (hBT : B ≤ T)
    (hN4 : (N : ℤ) < 4 ^ (B + 1)) (hBZ : 2 * B + 4 ≤ Z) {m : Mem} (hq : PowTab a T m.heap)
    (hZ : m.heap.length + (5 + (B + 1) * 17) < 2 ^ Z) :
    (sqrtP env.length aN aB aT).Fits Z env m := by
  have hW : (2 : ℤ) ^ (2 * B + 4) ≤ 2 ^ Z := two_pow_le hBZ
  have hB2 : (B : ℤ) + 1 < 2 ^ (2 * B + 4) := by
    have := nat_lt_two_pow (2 * B + 4)
    push_cast at this
    omega
  have hf := iterP_fits (env := env ++ [(B : ℤ) + 1]) (K := B + 1) (Z := Z)
    (c := .var env.length) (by simp only [ev_var, getD_append_len0, List.getD_cons_zero]; omega)
    (powTab_mono a T) (sqrtBody_ok haN haB haT hN hB hT hBT _) ?_
    (m := ⟨m.buf, m.heap ++ [0]⟩) rfl (powTab_mono a T _ _ hq) (sqI_zero (by positivity) hN4)
    (by simp; omega)
  · simp only [List.length_append, List.length_singleton] at hf
    simp only [sqrtP_eq, LProg.Fits, ev_lit, Op.app, hB, LProg.run]
    exact ⟨by omega, nab (by positivity) (by omega), hf⟩
  · intro i hi r a1 a2 m' h _ hq' hr hZ'
    have e0 : (B : ℤ) - (i : ℤ) = ((B - i : ℕ) : ℤ) := by omega
    have e1 : ((a : ℤ) + ((B - i : ℕ) : ℤ)).toNat = a + (B - i) := by omega
    have e2 := hq'.2 (B - i) (by omega)
    have hlen := hq'.1
    have hY := cast_lt_two_pow (show m'.heap.length + 11 < 2 ^ Z by omega)
    have hr0 := hr.1
    have hrQ := sqI_lt hr hN4
    have hPQ : (2 : ℤ) ^ (B - i) ≤ 2 ^ (B + 1) := two_pow_le (by omega)
    have hQ4 : (2 : ℤ) ^ (2 * B + 4) = 4 * (2 ^ (B + 1) * 2 ^ (B + 1)) := by
      rw [← pow_add, show 2 * B + 4 = 2 + ((B + 1) + (B + 1)) by omega, pow_add]; norm_num
    have hP0 : (0 : ℤ) < 2 ^ (B - i) := by positivity
    have hBi : ((B - i : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.sub_le B i
    have e3 : env ++ [(B : ℤ) + 1] ++ [(i : ℤ), a1, a2, r] = env ++ [(B : ℤ) + 1, (i : ℤ), a1, a2, r] := by
      simp
    rw [e3]
    simp only [sqrtBody, LProg.Fits, ev_var, Op.app, List.append_assoc, List.cons_append,
      List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero,
      atom_ev_app haN, atom_ev_app haB, atom_ev_app haT, hN, hB, hT, e0, e1, e2]
    generalize (2 : ℤ) ^ (B - i) = P at hPQ hP0 ⊢
    generalize (2 : ℤ) ^ (B + 1) = Q at hrQ hPQ hQ4
    generalize (2 : ℤ) ^ (2 * B + 4) = V at hW hQ4 hB2
    have hc2 : (r + P) * (r + P) < V := by nlinarith
    have hQQ : Q ≤ Q * Q := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ Q by omega) (show (0 : ℤ) ≤ Q by omega)
      linarith
    have hc0 : 0 ≤ (r + P) * (r + P) := by positivity
    refine ⟨nab (by omega) (by omega), nab (by positivity) (by omega), by omega,
      nab (by omega) (by omega), nab hc0 (by omega), ?_, ?_, ?_, by omega⟩
    · exact ite01_nab (by omega)
    · split_ifs <;> exact nab (by omega) (by omega)
    · split_ifs <;> exact nab (by omega) (by omega)

end Sqrt

end TW6

end LP

end IBC

end LinearQuerySynthesis
