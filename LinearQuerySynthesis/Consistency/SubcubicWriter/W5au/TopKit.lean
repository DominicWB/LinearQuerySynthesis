import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.B3SubDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivKit

set_option autoImplicit false

/-!
# Stage-combinator kit for terminal-connector twins

* `pt_count`: count an output at one argument list (`TW5.PT`);
* `bindsP`, `ChainOK`, `pt_chain`: a straight line of binds whose values are known in advance;
* `powP`, `powP_pt`: the powers `2^0, …, 2^e` (state on the heap top);
* arithmetic of bit sizes: `clog_succ`, `two_pow_size_le`, `succ_pow_le`, `size_succ_pow_le`,
  `size_add_le`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5au

open TW5 TW5.ZK

section PT

variable {L : List ℤ} {Q : Mem → Prop}

/-- **Count an output, then continue**, at one argument list. -/
theorem pt_count {p body : LProg} {v o : List ℤ} {Wp Wb Bp Bb : ℕ} (hQ : HMono Q)
    (hp : IsTwin p (L.length + 1) (fun ys m => (∃ t : ℤ, ys = L ++ [t]) ∧ Q m) (fun _ _ => v)
      (fun _ => Wp) (fun _ => Bp))
    (hb : PT body (L ++ [(v.length : ℤ)]) Q o Wb Bb) :
    PT (.count p body) L Q o (4 + Wp + Wb) (max Bp Bb) := by
  unfold PT at hb ⊢
  rw [List.length_append, List.length_singleton] at hb
  refine IsTwin.count hp hb ?_ ?_ _ _ ?_ ?_
  · rintro xs m _ ⟨rfl, hq⟩; exact ⟨⟨_, rfl⟩, hq⟩
  · rintro xs m _ ⟨rfl, hq⟩
    refine ⟨rfl, ?_⟩
    obtain ⟨t, ht⟩ := run_hprefix p (xs ++ [(m.buf.length : ℤ)]) m
    exact hQ m _ hq ⟨t, ht.symm⟩
  · intro _ _ _ _; exact le_refl _
  · intro _ _ _ _; exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- A straight line of binds. -/
def bindsP : List (Op × Atom × Atom) → LProg → LProg
  | [], body => body
  | (o, a, b) :: ops, body => .bind o a b (bindsP ops body)

/-- The binds `ops` bind the values `vs` in turn, starting from the environment `env`. -/
def ChainOK : List (Op × Atom × Atom) → List ℤ → List ℤ → Prop
  | [], [], _ => True
  | (o, a, b) :: ops, x :: vs, env =>
      a.WS env.length ∧ b.WS env.length ∧ o.app (a.ev env) (b.ev env) = x ∧ ChainOK ops vs (env ++ [x])
  | _, _, _ => False

theorem ws_bindsP {body : LProg} : ∀ (ops : List (Op × Atom × Atom)) (vs L : List ℤ), ChainOK ops vs L →
    body.WS (L.length + vs.length) → (bindsP ops body).WS L.length
  | [], [], L, _, h => by simpa [bindsP] using h
  | (_, a, b) :: ops, x :: vs, L, ⟨ha, hb, _, hc⟩, h => by
    refine ⟨ha, hb, ?_⟩
    have := ws_bindsP ops vs (L ++ [x]) hc (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)
    simpa using this
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim

/-- **A straight line of binds** with values known in advance. -/
theorem pt_chain {body : LProg} {o : List ℤ} {Wb Bb : ℕ} :
    ∀ (ops : List (Op × Atom × Atom)) (vs L : List ℤ), ChainOK ops vs L →
    (∀ x ∈ vs, ∀ Z, Bb ≤ Z → x.natAbs < 2 ^ Z) → PT body (L ++ vs) Q o Wb Bb →
    PT (bindsP ops body) L Q o (ops.length + Wb) Bb
  | [], [], L, _, _, h => by simpa [bindsP] using h
  | (o', a, b) :: ops, x :: vs, L, ⟨ha, hb, hx, hc⟩, hv, h => by
    have ih := pt_chain ops vs (L ++ [x]) hc (fun y hy => hv y (List.mem_cons_of_mem _ hy))
      (by simpa using h)
    have := pt_bind o' a b ha hb hx ih (fun Z _ hB _ _ _ _ => hv x List.mem_cons_self Z hB)
    simp only [bindsP, List.length_cons]
    exact pt_mono this (by omega) le_rfl
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim

end PT

/-! ## The powers of two -/

/-- Levels `0` `e`, `1` `e + 1`, `2` counter, `3` `hl`, `4` `hl - 1`, `5` the state `v`, `6` `2v`. -/
def dblBody : LProg := .seq (.out (.var 5)) (.bind .mul (.var 5) (.lit 2) (.push (.var 6)))

/-- `[e]`: the powers `2^0, …, 2^e`. -/
def powP : LProg := .bind .add (.var 0) (.lit 1) (.seq (.push (.lit 1)) (.loop (.var 1) (rdTop 3 dblBody)))

/-- The powers `2^0, …, 2^e` as numbers. -/
def pows (e : ℕ) : List ℤ := (List.range (e + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)

theorem pows_length (e : ℕ) : (pows e).length = e + 1 := by simp [pows]

theorem pows_getD (e i : ℕ) (hi : i ≤ e) : (pows e).getD i 0 = ((2 ^ i : ℕ) : ℤ) := by
  simp [pows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : i < e + 1)]

/-- One step of the doubling loop at the flat environment `E`: output the state, push its double. -/
theorem dbl_pt (e i h : ℕ) (hi : i < e + 1) :
    PT dblBody [(e : ℤ), ((e + 1 : ℕ) : ℤ), (i : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ), ((2 ^ i : ℕ) : ℤ)]
      (fun _ => True) [((2 ^ i : ℕ) : ℤ)] 5 (e + 2) := by
  set E : List ℤ := [(e : ℤ), ((e + 1 : ℕ) : ℤ), (i : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ), ((2 ^ i : ℕ) : ℤ)]
    with hE
  have hS : StableM (fun _ : Mem => True) := fun _ _ _ _ => trivial
  have h1 := pt_out1 (L := E) (Q := fun _ => True) (.var 5) (by simp [hE, Atom.WS])
  have h2 : PT (.bind .mul (.var 5) (.lit 2) (.push (.var 6))) E (fun _ => True) [] (1 + 2) (e + 2) := by
    refine pt_bind (L := E) .mul (.var 5) (.lit 2) (by simp [hE, Atom.WS]) (by simp [Atom.WS])
      (x := ((2 ^ (i + 1) : ℕ) : ℤ)) (Wb := 2) (by simp [hE, Atom.ev, Op.app, pow_succ]) ?_ ?_
    · exact pt_mono (pt_push1 (.var 6) (by simp [hE, Atom.WS])) le_rfl (Nat.zero_le _)
    · intro Z _ hB _ _ _ _
      rw [Int.natAbs_natCast]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have := pt_seq hS h1 h2
  refine pt_mono (pt_eq this ?_) (by norm_num) ?_
  · simp [hE, Atom.ev]
  · simp [Atom.lmax]

theorem dbl_he (e i h : ℕ) :
    HE dblBody [(e : ℤ), ((e + 1 : ℕ) : ℤ), (i : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ), ((2 ^ i : ℕ) : ℤ)]
      (fun _ => True) [((2 ^ (i + 1) : ℕ) : ℤ)] := by
  have hS : StableM (fun _ : Mem => True) := fun _ _ _ _ => trivial
  have := he_seq (L := [(e : ℤ), ((e + 1 : ℕ) : ℤ), (i : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ), ((2 ^ i : ℕ) : ℤ)])
    hS (he_noPush (P := .out (.var 5)) rfl)
    (he_bind .mul (.var 5) (.lit 2) (x := ((2 ^ (i + 1) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, pow_succ])
      (he_push (.var 6)))
  refine he_eq this ?_
  simp [Atom.ev]

theorem powP_pt (e : ℕ) : PT powP [(e : ℤ)] (fun _ => True) (pows e) (1 + (2 + (2 + (e + 1) * (5 + 6)))) (e + 2) := by
  have hS : StableM (fun _ : Mem => True) := fun _ _ _ _ => trivial
  have hL : ([(e : ℤ)] ++ [((e + 1 : ℕ) : ℤ)]).length = 2 := rfl
  have hloop := pt_stLoop (L := [(e : ℤ)] ++ [((e + 1 : ℕ) : ℤ)]) (Q := fun _ => True) hS (.var 1)
    (by simp [Atom.WS]) rfl (C := e + 1) (by simp [Atom.ev]) (body := dblBody)
    (by simp [dblBody, LProg.WS, Atom.WS]) (fun i => ((2 ^ i : ℕ) : ℤ)) (fun i => [((2 ^ i : ℕ) : ℤ)]) 5 (e + 2)
    (fun i hi h => by simpa using dbl_pt e i h hi) (fun i _ h => by simpa using dbl_he e i h)
  rw [hL] at hloop
  have hpush := pt_push1 (L := [(e : ℤ)] ++ [((e + 1 : ℕ) : ℤ)]) (Q := fun _ => True) (.lit 1) (by simp [Atom.WS])
  have hseq := pt_seq' (Q := fun _ => True) hpush hloop (fun m _ => ⟨trivial, trivial, by
    show TopIs ⟨m.buf, m.heap ++ [(Atom.lit 1).ev _]⟩ _
    simpa [Atom.ev] using topIs_push m m.buf 1⟩)
  have hb := pt_bind (L := [(e : ℤ)]) (Q := fun _ => True) .add (.var 0) (.lit 1) (by simp [Atom.WS])
    (by simp [Atom.WS]) (x := ((e + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) hseq
    (fun Z _ hB _ _ _ _ => by
      rw [Int.natAbs_natCast]
      calc e + 1 < 2 ^ (e + 1) := Nat.lt_two_pow_self
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by simp [Atom.lmax] at hB; omega))
  refine pt_mono (pt_eq hb ?_) ?_ ?_
  · simp [pows, List.map_eq_flatMap]
  · simp
  · simp [Atom.lmax]

/-! ## Bit sizes -/

theorem clog_succ (x : ℕ) : Nat.clog 2 (x + 1) = x.size := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact Nat.lt_size_self x
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (b := 2) (by norm_num) (x + 1)
    omega

theorem two_pow_size_le (x : ℕ) : 2 ^ x.size ≤ 2 * x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : 0 < x.size := Nat.size_pos.2 hx
    have h2 : 2 ^ (x.size - 1) ≤ x := Nat.lt_size.1 (by omega)
    have : 2 ^ x.size = 2 * 2 ^ (x.size - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

theorem succ_pow_le (s j : ℕ) : (s + 1) ^ j ≤ j ^ j * 2 ^ s := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using Nat.one_le_two_pow
  · have h1 : s + 1 ≤ j * (s / j + 1) := by
      have := Nat.div_add_mod s j
      have := Nat.mod_lt s hj
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h2 : s / j + 1 ≤ 2 ^ (s / j) := Nat.lt_two_pow_self
    have h3 : s / j * j ≤ s := Nat.div_mul_le_self s j
    calc (s + 1) ^ j ≤ (j * (s / j + 1)) ^ j := Nat.pow_le_pow_left h1 j
      _ = j ^ j * (s / j + 1) ^ j := mul_pow _ _ _
      _ ≤ j ^ j * (2 ^ (s / j)) ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 j)
      _ = j ^ j * 2 ^ (s / j * j) := by rw [← pow_mul]
      _ ≤ j ^ j * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h3)

theorem size_succ_pow_le (x j : ℕ) : (x.size + 1) ^ j ≤ 2 * j ^ j * (x + 1) := by
  calc (x.size + 1) ^ j ≤ j ^ j * 2 ^ x.size := succ_pow_le _ _
    _ ≤ j ^ j * (2 * x + 1) := Nat.mul_le_mul_left _ (two_pow_size_le x)
    _ ≤ 2 * j ^ j * (x + 1) := by nlinarith [Nat.zero_le (j ^ j)]

theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size := by
  rw [Nat.size_le]
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simpa using hy
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simpa using hx
  have a1 : 2 ≤ 2 ^ x.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ x.size := Nat.pow_le_pow_right (by norm_num) (Nat.size_pos.2 hx0)
  have b1 : 2 ≤ 2 ^ y.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ y.size := Nat.pow_le_pow_right (by norm_num) (Nat.size_pos.2 hy0)
  rw [pow_add]
  nlinarith

end W5au

end LP

end IBC

end LinearQuerySynthesis
