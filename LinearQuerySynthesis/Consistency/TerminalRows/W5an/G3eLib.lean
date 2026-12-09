import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eSub
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Lib
set_option autoImplicit false

/-!
Point twins (`TW5.PT`, at one argument list) for the assembly of the terminal twin:
* `len_le_W`: a twin writes at most its work (`run_len_work`);
* `encGtL_length`, `encGtL_append`;
* `size_le_lin`: `x ≤ A t^E → x.size ≤ A + E t` (fit widths stay linear);
* `pt_bindH` (the bound value is at most the heap length), `pt_bindB` (the bound value is below
  `2^B`), `pt_callB` (a call, at a larger fit width), `pt_seqB` (two programs, one fit width).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermAsm

open IBC IBC.LP IBC.LP.TW5 TwinRC GuardTwin

/-- **A twin writes at most its work.** -/
theorem len_le_W {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {o : List ℤ} {W : ℕ}
    {B : List ℤ → ℕ} (h : IsTwin T k pre (fun _ _ => o) (fun _ => W) B) {xs : List ℤ} {m : Mem}
    (hk : xs.length = k) (hp : pre xs m) : o.length ≤ W := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5aeK.outLen, *]

theorem encGtL_length : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGtL :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encGtL

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (encGtL_append)

theorem encL_length : type_of% @_root_.LinearQuerySynthesis.TwinLX.TW9.length_encL :=
  @_root_.LinearQuerySynthesis.TwinLX.TW9.length_encL

/-- **Fit widths stay linear**: a number at most `A t^E` has at most `A + E t` bits. -/
theorem size_le_lin {x A E t : ℕ} (h : x ≤ A * t ^ E) : x.size ≤ A + E * t := by
  rw [Nat.size_le]
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  have ht : t ^ E ≤ 2 ^ (E * t) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le E
  have e : 2 ^ (A + E * t) = 2 ^ A * 2 ^ (E * t) := pow_add 2 A (E * t)
  rw [e]
  rcases Nat.eq_zero_or_pos (t ^ E) with h0 | h0
  · rw [h0, Nat.mul_zero] at h
    have : 0 < 2 ^ A * 2 ^ (E * t) := by positivity
    omega
  · calc x ≤ A * t ^ E := h
      _ < 2 ^ A * t ^ E := Nat.mul_lt_mul_of_pos_right hA h0
      _ ≤ 2 ^ A * 2 ^ (E * t) := Nat.mul_le_mul_left _ ht

export _root_.LinearQuerySynthesis.IBC.LP.W5ag (lt_pow_of_size_le)

section PT

variable {L : List ℤ} {Q : Mem → Prop}

/-- **A bind whose value is at most the heap length.** -/
theorem pt_bindH (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x : ℕ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = (x : ℤ))
    (hle : ∀ m, Q m → x ≤ m.heap.length)
    (hT : PT body (L ++ [(x : ℤ)]) Q ob Wb Bb) :
    PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx hT (fun Z m _ _ hM hq _ => by
    have := hle m hq
    have := hM.2.2.2
    simp only [Int.natAbs_natCast]
    omega)

/-- **A bind whose value is below `2^Bb`.** -/
theorem pt_bindB (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x : ℕ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = (x : ℤ))
    (hlt : x < 2 ^ Bb)
    (hT : PT body (L ++ [(x : ℤ)]) Q ob Wb Bb) :
    PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx hT (fun Z m hB _ _ _ _ => by
    simp only [Int.natAbs_natCast]
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hB))

/-- **A heap read at the address `adr`.** -/
theorem pt_hgetN (a : Atom) (ha : a.WS L.length) {adr : ℕ} (hev : a.ev L = (adr : ℤ)) {body : LProg}
    {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ} (hx : ∀ m, Q m → m.heap.getD adr 0 = x ∧ adr < m.heap.length)
    (hT : PT body (L ++ [x]) Q ob Wb Bb) :
    PT (.hget a body) L Q ob (2 + Wb) Bb :=
  pt_hget a ha (fun m hm => by rw [hev, Int.toNat_natCast]; exact (hx m hm).1)
    (fun m hm => by rw [hev, Int.toNat_natCast]; exact (hx m hm).2) hT

/-- **A call of a twin, at a fit width `B'` above its own and its literals.** -/
theorem pt_callB {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {o : List ℤ} {W W' B B' : ℕ}
    (h : IsTwin T k pre (fun _ _ => o) (fun _ => W) (fun _ => B)) (args : List Atom) {n : ℕ}
    (hk : args.length = k) (hn : L.length = n) (hargs : ∀ a ∈ args, a.WS L.length)
    (hpre : ∀ m, Q m → pre (argVals L args) m)
    (hW : W ≤ W') (hB : B ≤ B') (hl : argsLmax args ≤ B') :
    PT (T.call k n args) L Q o W' B' :=
  hn ▸ pt_mono (pt_call h args hk hargs hpre) hW (max_le hB hl)

/-- **Copy to the heap, then continue**, at a depth `n` given as a number. -/
theorem pt_matN {T body : LProg} {oT ob : List ℤ} {WT BT Wb Bb : ℕ} {n : ℕ} (hn : L.length = n)
    (hQ : HS Q) (hT : PT T L Q oT WT BT)
    (hb : ∀ h : ℕ, PT body (L ++ [(oT.length : ℤ), ((h + oT.length : ℕ) : ℤ), (h : ℤ)])
      (fun m => Q m ∧ HeapAt m h oT) ob Wb Bb) :
    PT (matP n (shiftP T n 1) body) L Q ob (WT + 7 * oT.length + Wb + 10) (max BT Bb) :=
  hn ▸ pt_mat hQ hT hb

/-- `pt_matN` at one fit width. -/
theorem pt_matB {T body : LProg} {oT ob : List ℤ} {WT Wb B : ℕ} {n : ℕ} (hn : L.length = n)
    (hQ : HS Q) (hT : PT T L Q oT WT B)
    (hb : ∀ h : ℕ, PT body (L ++ [(oT.length : ℤ), ((h + oT.length : ℕ) : ℤ), (h : ℤ)])
      (fun m => Q m ∧ HeapAt m h oT) ob Wb B) :
    PT (matP n (shiftP T n 1) body) L Q ob (WT + 7 * oT.length + Wb + 10) B := by
  have := pt_matN hn hQ hT hb
  rwa [max_self] at this

/-- The length of `encWords` when every word has width `w`. -/
theorem encWords_length (n w : ℕ) (f : ℕ → List ℕ) (h : ∀ i < n, (f i).length = w) :
    (TermTwin.encWords n f).length = n * w := by
  unfold TermTwin.encWords
  rw [encL_length, List.length_flatMap]
  have e : (List.range n).map (fun a => (f a).length) = List.replicate n w := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact h a (List.mem_range.1 ha)
  rw [e, List.sum_replicate, smul_eq_mul]

/-- **Two programs at one fit width.** -/
theorem pt_seqB {P P' : LProg} {o₁ o₂ : List ℤ} {W₁ W₂ B : ℕ} (hS : HS Q)
    (h₁ : PT P L Q o₁ W₁ B) (h₂ : PT P' L Q o₂ W₂ B) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) B := by
  have := pt_seq hS.stable h₁ h₂
  rwa [max_self] at this

/-- `argsLmax` of variables and small literals. -/
theorem argsLmax_le (args : List Atom) (c : ℕ) (h : ∀ a ∈ args, a.lmax ≤ c) : argsLmax args ≤ c := by
  induction args with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    simp only [argsLmax, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

end PT

end TermAsm

end RandomSubcubic

end LinearQuerySynthesis
