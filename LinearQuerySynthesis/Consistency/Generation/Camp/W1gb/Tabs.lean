import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Vals

set_option autoImplicit false

/-!
* **`euP_spec`**: `e_{k+1} = ⌈log₂ (L/(k+1) + 1)⌉` into a register (three operations and one `clogS`);
* **`euLoop_spec`**: the widths `e_{u+1}`, `u < L`, into array `g + 5` (`wrLoop_spec`);
* **`roLoop_spec`**: the offsets `regOff u 0`, `u < L`, into array `g + 3`, built incrementally (running sum
 in register `b + 33`; `wrLoopI_spec`), then `g_W = e* + m Σ e` into register `b + 22`;
* **`pwLoop_spec`**: the powers `2^i`, `i < len`, into array `g + 2`, built incrementally (doubling).

Every loop keeps the tape, every array but its own and every register outside its scratch registers, and
has an explicit time: per entry `O(cB Zw + cB D + Wv (cB D + Zr + D))` with `D` the value width of the table.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB Refined Refined.GenS Refined.Bin

/-- Close a side goal of a block without unfolding definitions. -/
macro "blkd" : tactic => `(tactic| first | exact True.intro | omega | (norm_cast; omega) | (simp; omega))

/-! ### One width `e_{k+1}` -/

/-- The three index operations of `euP`. -/
def euL (b : ℕ) : List Ins :=
  [opR .add (b + 37) (.reg (b + 30)) (.imm 1), opR .div (b + 37) (.reg (b + 9)) (.reg (b + 37)),
   opR .add (b + 37) (.reg (b + 37)) (.imm 1)]

theorem euP_eq (b o : ℕ) :
    euP b o = .seq (Prog.block (euL b)) (clogS (b + 37) o (b + 24) (b + 25) (b + 26) (b + 7)) := rfl

/-- The time of one width. -/
def cEu (Zr D Wv : ℕ) : ℕ := 3 * (3 * (Zr + D + 1) + cB D) + (3 * (Zr + D + 3) + Wv * (5 * cB D + 12 * (Zr + D + 1)))

theorem euP_spec (b o Zr DT L Wv k : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (ho : o = b + 31 ∨ o = b + 38)
    (hLD : 2 * L + 4 ≤ 2 ^ DT) (hWD : Wv < 2 ^ DT) (hLW : L + 1 ≤ 2 ^ Wv) (hk : k < L)
    (s : St) (h30 : s.reg (b + 30) = k) (h9 : s.reg (b + 9) = L) (h7 : s.reg (b + 7) = Wv) :
    ((euP b o).run s).val.reg o = (eu L (k + 1) : ℤ) ∧
    (∀ r, r ≠ o → r ≠ b + 37 → r ≠ b + 24 → r ≠ b + 25 → r ≠ b + 26 → ((euP b o).run s).val.reg r = s.reg r) ∧
    ((euP b o).run s).val.arr = s.arr ∧ ((euP b o).run s).val.out = s.out ∧
    ((euP b o).run s).cost ≤ cEu Zr DT Wv := by
  obtain ⟨qd, hqd⟩ : ∃ qd, qd = L / (k + 1) := ⟨_, rfl⟩
  have hq : qd ≤ L := by rw [hqd]; exact Nat.div_le_self _ _
  have hdiv : (L : ℤ) / ((k : ℤ) + 1) = (qd : ℤ) := by rw [hqd]; fcK
  have hB : BlkOK Zr DT (euL b) s.reg := by
    simp (disch := omega) only [euL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h30, h9, Op.app, hdiv]
    repeat' apply And.intro
    all_goals blkd
  obtain ⟨e1, c1⟩ := block_spec _ s hB
  obtain ⟨t, ht⟩ : ∃ t : St, t = { s with reg := regsAfter (euL b) s.reg } := ⟨_, rfl⟩
  have e1' : ((Prog.block (euL b)).run s).val = t := by rw [e1, ht]
  have t37 : t.reg (b + 37) = ((qd + 1 : ℕ) : ℤ) := by
    rw [ht]; show regsAfter (euL b) s.reg (b + 37) = _
    simp (disch := omega) only [euL, regsAfter, insR, aV, Function.update_self, Function.update_of_ne, h30, h9,
      Op.app, hdiv]
    fcK
  have tr : ∀ r, r ≠ b + 37 → t.reg r = s.reg r := by
    intro r h1; rw [ht]; show regsAfter (euL b) s.reg r = _
    simp (disch := omega) only [euL, regsAfter, insR, Function.update_of_ne]
  have t7 : t.reg (b + 7) = Wv := by rw [tr _ (by omega), h7]
  have hcl : Nat.clog 2 (qd + 1) ≤ Wv := Nat.clog_le_of_le_pow (by omega)
  obtain ⟨f1, f2, f3, f4, f5⟩ := clogS_spec (b + 37) o (b + 24) (b + 25) (b + 26) (b + 7) Zr DT
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (qd + 1) Wv (by omega) hWD hcl t t37 t7
  have hval : ((euP b o).run s).val = ((clogS (b + 37) o (b + 24) (b + 25) (b + 26) (b + 7)).run t).val := by
    rw [euP_eq, run_seq_val, e1']
  refine ⟨?_, fun r h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_⟩
  · rw [hval, f1, eu_clog L k hk, ← hqd]
  · rw [hval, f2 r h1 h3 h4 h5, tr r h2]
  · rw [hval, f3, ht]
  · rw [hval, f4, ht]
  · rw [euP_eq, run_seq_cost, e1']
    have c1' : ((Prog.block (euL b)).run s).cost ≤ 3 * (3 * (Zr + DT + 1) + cB DT) := by simpa [euL] using c1
    unfold cEu
    omega

/-! ### The widths -/

/-- The frame of a loop: registers outside `S`, arrays other than `A`, and the tape as in `s0`. -/
def frm (S : ℕ → Prop) (A : ℕ) (s0 s : St) : Prop :=
  (∀ r, ¬ S r → s.reg r = s0.reg r) ∧ (∀ A', A' ≠ A → s.arr A' = s0.arr A') ∧ s.out = s0.out

theorem frm_setArr {S : ℕ → Prop} {A : ℕ} {s0 s : St} (h : frm S A s0 s) (i : ℕ) (x : ℤ) :
    frm S A s0 (s.setArr A i x) :=
  ⟨h.1, fun A' hA => by show Function.update s.arr A _ A' = _; rw [Function.update_of_ne hA]; exact h.2.1 A' hA,
    h.2.2⟩

theorem frm_setReg {S : ℕ → Prop} {A : ℕ} {s0 s : St} (h : frm S A s0 s) (r : ℕ) (hr : S r) (x : ℤ) :
    frm S A s0 (s.setReg r x) :=
  ⟨fun r' hr' => by
    show Function.update s.reg r x r' = _
    rw [Function.update_of_ne (by rintro rfl; exact hr' hr)]; exact h.1 r' hr', h.2.1, h.2.2⟩

/-- The scratch registers of the width loop. -/
def scEu (b : ℕ) (r : ℕ) : Prop := r = b + 30 ∨ r = b + 31 ∨ r = b + 37 ∨ r = b + 24 ∨ r = b + 25 ∨ r = b + 26

theorem euLoop_spec (g b Zr Zw DT L Wv : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hZw : Zr ≤ Zw) (hgZ : g + 5 < 2 ^ Zw)
    (hLZ : L < 2 ^ Zw) (hLD : 2 * L + 4 ≤ 2 ^ DT) (hWD : Wv < 2 ^ DT) (hLW : L + 1 ≤ 2 ^ Wv)
    (s : St) (h9 : s.reg (b + 9) = L) (h7 : s.reg (b + 7) = Wv) (h0 : ∀ i, s.arr (g + 5) i = 0) :
    frm (scEu b) (g + 5) s ((euLoop g b).run s).val ∧
    (∀ i, ((euLoop g b).run s).val.arr (g + 5) i = if i < L then (eu L (i + 1) : ℤ) else 0) ∧
    ((euLoop g b).run s).cost ≤ (3 * Zw + 4) + L * (3 * cB Zw + cEu Zr DT Wv + 10 * Zw + 2 * DT + 8) := by
  have hZ : 2 ^ Zr ≤ 2 ^ Zw := Nat.pow_le_pow_right (by norm_num) hZw
  have hZ1 : 1 ≤ Zw := by
    rcases Nat.eq_zero_or_pos Zw with h | h
    · subst h; simp at hgZ
    · exact h
  have hf : ∀ k < L, ((eu L (k + 1) : ℕ) : ℤ).natAbs < 2 ^ DT := by
    intro k hk
    rw [Int.natAbs_natCast, eu_clog L k hk]
    have := clog_le_self (L / (k + 1) + 1)
    have := Nat.div_le_self L (k + 1)
    omega
  have hbody : ∀ k < L, Triple (fun s' => frm (scEu b) (g + 5) s s' ∧ s'.reg (b + 30) = k) (euP b (b + 31))
      (fun s1 s2 => frm (scEu b) (g + 5) s s2 ∧ s2.reg (b + 30) = k ∧ s2.reg (b + 31) = ((eu L (k + 1) : ℕ) : ℤ) ∧
        s2.arr (g + 5) = s1.arr (g + 5)) (cEu Zr DT Wv) := by
    intro k hk s1 ⟨⟨hr, ha, ho⟩, h30⟩
    have r9 : s1.reg (b + 9) = L := by rw [hr _ (by unfold scEu; omega), h9]
    have r7 : s1.reg (b + 7) = Wv := by rw [hr _ (by unfold scEu; omega), h7]
    obtain ⟨f1, f2, f3, f4, f5⟩ := euP_spec b (b + 31) Zr DT L Wv k hb (Or.inl rfl) hLD hWD hLW hk s1 h30 r9 r7
    refine ⟨⟨⟨fun r hS => ?_, fun A' hA => ?_, ?_⟩, ?_, f1, by rw [f3]⟩, f5⟩
    · unfold scEu at hS
      rw [f2 r (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hr r (by unfold scEu; omega)
    · rw [f3]; exact ha A' hA
    · rw [f4]; exact ho
    · rw [f2 _ (by omega) (by omega) (by omega) (by omega) (by omega), h30]
  have h := wrLoop_spec (g + 5) (b + 30) (b + 31) (b + 9) (euP b (b + 31)) L Zw DT (cEu Zr DT Wv)
    (fun k => ((eu L (k + 1) : ℕ) : ℤ)) (frm (scEu b) (g + 5) s) (by omega) hgZ (by omega) (by omega)
    (by omega) hLZ hZ1 hf (fun _ i x h => frm_setArr h i x) (fun _ x h => frm_setReg h _ (by unfold scEu; omega) x)
    hbody s ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, h9, h0⟩
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ### The offsets -/

/-- The scratch registers of the offset loop. -/
def scRo (b : ℕ) (r : ℕ) : Prop :=
  r = b + 30 ∨ r = b + 31 ∨ r = b + 33 ∨ r = b + 37 ∨ r = b + 38 ∨ r = b + 24 ∨ r = b + 25 ∨ r = b + 26

/-- The running sum `Σ_{v<k} e_{v+1}`. -/
def sEu (L k : ℕ) : ℕ := ∑ v ∈ Finset.range k, eu L (v + 1)

theorem sEu_le (L k : ℕ) (hk : k ≤ L) : sEu L k ≤ L * (L + 1) := by
  unfold sEu
  calc ∑ v ∈ Finset.range k, eu L (v + 1) ≤ ∑ _v ∈ Finset.range k, (L + 1) :=
        Finset.sum_le_sum fun v hv => by
          have hv' : v < L := by simp at hv; omega
          rw [eu_clog L v hv']
          have := clog_le_self (L / (v + 1) + 1)
          have := Nat.div_le_self L (v + 1)
          omega
    _ = k * (L + 1) := by simp
    _ ≤ L * (L + 1) := Nat.mul_le_mul_right _ hk

/-- The two operations before the width in the offset body. -/
def roL (b : ℕ) : List Ins :=
  [opR .mul (b + 31) (.reg (b + 10)) (.reg (b + 33)), opR .add (b + 31) (.reg (b + 31)) (.reg (b + 11))]

theorem roBody_eq (b : ℕ) : roBody b = .seq (Prog.block (roL b))
    (.seq (euP b (b + 38)) (.ins (opR .add (b + 33) (.reg (b + 33)) (.reg (b + 38))))) := rfl

/-- The time of one offset. -/
def cRo (Zr D Wv : ℕ) : ℕ := 3 * (3 * (Zr + D + 1) + cB D) + cEu Zr D Wv

theorem roBody_spec (b Zr DT L Wv m es k : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hLD : 2 * L + 4 ≤ 2 ^ DT)
    (hWD : Wv < 2 ^ DT) (hLW : L + 1 ≤ 2 ^ Wv) (hSD : es + m * (L * (L + 1)) + L * (L + 1) + L + 1 < 2 ^ DT)
    (hmD : m < 2 ^ DT) (hk : k < L) (s : St) (h30 : s.reg (b + 30) = k) (h9 : s.reg (b + 9) = L) (h7 : s.reg (b + 7) = Wv)
    (h10 : s.reg (b + 10) = m) (h11 : s.reg (b + 11) = es) (h33 : s.reg (b + 33) = sEu L k) :
    ((roBody b).run s).val.reg (b + 31) = ((es + m * sEu L k : ℕ) : ℤ) ∧
    ((roBody b).run s).val.reg (b + 33) = sEu L (k + 1) ∧
    (∀ r, ¬ scRo b r → ((roBody b).run s).val.reg r = s.reg r) ∧
    ((roBody b).run s).val.reg (b + 30) = k ∧
    ((roBody b).run s).val.arr = s.arr ∧ ((roBody b).run s).val.out = s.out ∧
    ((roBody b).run s).cost ≤ cRo Zr DT Wv := by
  have hS := sEu_le L k hk.le
  have hS1 := sEu_le L (k + 1) hk
  have hmS : m * sEu L k ≤ m * (L * (L + 1)) := Nat.mul_le_mul_left _ hS
  have heu : eu L (k + 1) ≤ L + 1 := by
    rw [eu_clog L k hk]
    have := clog_le_self (L / (k + 1) + 1)
    have := Nat.div_le_self L (k + 1)
    omega
  have hB : BlkOK Zr DT (roL b) s.reg := by
    simp (disch := omega) only [roL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h10, h11, h33, Op.app]
    repeat' apply And.intro
    all_goals blkd
  obtain ⟨e1, c1⟩ := block_spec _ s hB
  obtain ⟨t, ht⟩ : ∃ t : St, t = { s with reg := regsAfter (roL b) s.reg } := ⟨_, rfl⟩
  have e1' : ((Prog.block (roL b)).run s).val = t := by rw [e1, ht]
  have t31 : t.reg (b + 31) = ((es + m * sEu L k : ℕ) : ℤ) := by
    rw [ht]; show regsAfter (roL b) s.reg (b + 31) = _
    simp (disch := omega) only [roL, regsAfter, insR, aV, Function.update_self, Function.update_of_ne, h10, h11,
      h33, Op.app]
    fcK
  have tr : ∀ r, r ≠ b + 31 → t.reg r = s.reg r := by
    intro r h1; rw [ht]; show regsAfter (roL b) s.reg r = _
    simp (disch := omega) only [roL, regsAfter, insR, Function.update_of_ne]
  obtain ⟨f1, f2, f3, f4, f5⟩ := euP_spec b (b + 38) Zr DT L Wv k hb (Or.inr rfl) hLD hWD hLW hk t
    (by rw [tr _ (by omega), h30]) (by rw [tr _ (by omega), h9]) (by rw [tr _ (by omega), h7])
  obtain ⟨u, hu⟩ : ∃ u : St, u = ((euP b (b + 38)).run t).val := ⟨_, rfl⟩
  rw [← hu] at f1 f2 f3 f4
  have u33 : u.reg (b + 33) = sEu L k := by
    rw [f2 _ (by omega) (by omega) (by omega) (by omega) (by omega), tr _ (by omega), h33]
  have hS' : sEu L (k + 1) = sEu L k + eu L (k + 1) := Finset.sum_range_succ _ _
  have hI : InsOK Zr DT (opR .add (b + 33) (.reg (b + 33)) (.reg (b + 38))) u.reg := by
    simp (disch := omega) only [InsOK, AOK, aV, u33, f1, Op.app]
    repeat' apply And.intro
    all_goals blkd
  obtain ⟨i1, i2⟩ := ins_spec _ u hI
  have hval : ((roBody b).run s).val = { u with reg := insR (opR .add (b + 33) (.reg (b + 33)) (.reg (b + 38))) u.reg } := by
    rw [roBody_eq, run_seq_val, run_seq_val, e1', ← hu]; exact i1
  refine ⟨?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval]; simp only [insR, aV]
    rw [Function.update_of_ne (by omega), f2 _ (by omega) (by omega) (by omega) (by omega) (by omega), t31]
  · rw [hval]; simp only [insR, aV, Function.update_self, u33, f1, Op.app, hS']; fcK
  · unfold scRo at hr
    rw [hval]; simp only [insR, aV]
    rw [Function.update_of_ne (by omega), f2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
      tr _ (by omega)]
  · rw [hval]; simp only [insR, aV]
    rw [Function.update_of_ne (by omega), f2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
      tr _ (by omega), h30]
  · rw [hval]; show u.arr = _; rw [f3, ht]
  · rw [hval]; show u.out = _; rw [f4, ht]
  · rw [roBody_eq, run_seq_cost, run_seq_cost, e1', ← hu]
    have c1' : ((Prog.block (roL b)).run s).cost ≤ 2 * (3 * (Zr + DT + 1) + cB DT) := by simpa [roL] using c1
    unfold cRo
    omega

/-- The time of the offset loop. -/
def cRoL (Zr Zw D Wv L : ℕ) : ℕ :=
  (Zr + 2) + ((3 * Zw + 4) + L * (3 * cB Zw + cRo Zr D Wv + 10 * Zw + 2 * D + 8)) + 2 * (3 * (Zr + D + 1) + cB D)

theorem roLoop_spec (g b Zr Zw DT L Wv m es : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hZw : Zr ≤ Zw)
    (hgZ : g + 3 < 2 ^ Zw) (hLZ : L < 2 ^ Zw) (hLD : 2 * L + 4 ≤ 2 ^ DT) (hWD : Wv < 2 ^ DT)
    (hLW : L + 1 ≤ 2 ^ Wv) (hSD : es + m * (L * (L + 1)) + L * (L + 1) + L + 1 < 2 ^ DT) (hmD : m < 2 ^ DT)
    (s : St) (h9 : s.reg (b + 9) = L) (h7 : s.reg (b + 7) = Wv) (h10 : s.reg (b + 10) = m)
    (h11 : s.reg (b + 11) = es) (h0 : ∀ i, s.arr (g + 3) i = 0) :
    frm (fun r => scRo b r ∨ r = b + 22) (g + 3) s ((roLoop g b).run s).val ∧
    (∀ i, ((roLoop g b).run s).val.arr (g + 3) i =
      if i < L then ((es + m * sEu L i : ℕ) : ℤ) else 0) ∧
    ((roLoop g b).run s).val.reg (b + 22) = ((es + m * sEu L L : ℕ) : ℤ) ∧
    ((roLoop g b).run s).cost ≤ cRoL Zr Zw DT Wv L := by
  have hZ : 2 ^ Zr ≤ 2 ^ Zw := Nat.pow_le_pow_right (by norm_num) hZw
  have hZ1 : 1 ≤ Zw := by
    rcases Nat.eq_zero_or_pos Zw with h | h
    · subst h; simp at hgZ
    · exact h
  have hD1 : 1 < 2 ^ DT := by omega
  -- the initial move
  obtain ⟨s1, hs1⟩ : ∃ s1 : St, s1 = s.setReg (b + 33) 0 := ⟨_, rfl⟩
  have s1r : ∀ r, r ≠ b + 33 → s1.reg r = s.reg r := by
    intro r hr; rw [hs1]; show Function.update s.reg (b + 33) 0 r = _; rw [Function.update_of_ne hr]
  have c0 : ((Prog.ins (.mov (.reg (b + 33)) (.imm 0))).run s).cost ≤ Zr + 2 := by
    show (0 : ℤ).natAbs.size + 1 + acc (b + 33) 0 ≤ _
    have : acc (b + 33) (0 : ℤ) ≤ Zr + 0 + 1 := acc_le (x := 0) (Z := 0) (by omega) (by simp)
    have : (0 : ℤ).natAbs.size + 1 = 1 := by decide
    omega
  let J : ℕ → St → Prop := fun k u => frm (scRo b) (g + 3) s1 u ∧ u.reg (b + 33) = sEu L k
  have hbody : ∀ k < L, Triple (fun u => J k u ∧ u.reg (b + 30) = k) (roBody b)
      (fun u1 u2 => J (k + 1) u2 ∧ u2.reg (b + 30) = k ∧ u2.reg (b + 31) = ((es + m * sEu L k : ℕ) : ℤ) ∧
        u2.arr (g + 3) = u1.arr (g + 3)) (cRo Zr DT Wv) := by
    intro k hk u ⟨⟨⟨hr, ha, ho⟩, h33⟩, h30⟩
    have keep : ∀ r, ¬ scRo b r → r ≠ b + 33 → u.reg r = s.reg r := by
      intro r h1 h2
      rw [hr r h1, s1r r h2]
    have r9 : u.reg (b + 9) = L := by rw [keep _ (by unfold scRo; omega) (by omega), h9]
    have r7 : u.reg (b + 7) = Wv := by rw [keep _ (by unfold scRo; omega) (by omega), h7]
    have r10 : u.reg (b + 10) = m := by rw [keep _ (by unfold scRo; omega) (by omega), h10]
    have r11 : u.reg (b + 11) = es := by rw [keep _ (by unfold scRo; omega) (by omega), h11]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := roBody_spec b Zr DT L Wv m es k hb hLD hWD hLW hSD hmD hk u h30 r9
      r7 r10 r11 h33
    exact ⟨⟨⟨⟨fun r hS => (f3 r hS).trans (hr r hS), fun A' hA => by rw [f5]; exact ha A' hA,
      by rw [f6]; exact ho⟩, f2⟩, f4, f1, by rw [f5]⟩, f7⟩
  have hf : ∀ k < L, ((es + m * sEu L k : ℕ) : ℤ).natAbs < 2 ^ DT := by
    intro k hk
    rw [Int.natAbs_natCast]
    have := Nat.mul_le_mul_left m (sEu_le L k hk.le)
    omega
  have hJa : ∀ k u i x, J k u → J k (u.setArr (g + 3) i x) := fun _ _ i x h => ⟨frm_setArr h.1 i x, h.2⟩
  have hJr : ∀ k u x, J k u → J k (u.setReg (b + 30) x) := fun _ u x h =>
    ⟨frm_setReg h.1 _ (by unfold scRo; omega) x, by
      show Function.update u.reg (b + 30) x (b + 33) = _; rw [Function.update_of_ne (by omega)]; exact h.2⟩
  have h1_9 : s1.reg (b + 9) = L := by rw [s1r _ (by omega), h9]
  have h1_0 : ∀ i, s1.arr (g + 3) i = 0 := by rw [hs1]; exact h0
  have h1_33 : s1.reg (b + 33) = sEu L 0 := by
    rw [hs1]; show Function.update s.reg (b + 33) 0 (b + 33) = _; simp [sEu]
  have hL := wrLoopI_spec (g + 3) (b + 30) (b + 31) (b + 9) (roBody b) L Zw DT (cRo Zr DT Wv)
    (fun k => ((es + m * sEu L k : ℕ) : ℤ)) J (by omega) hgZ (by omega) (by omega) (by omega) hLZ hZ1 hf hJa hJr
    hbody s1 ⟨⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, h1_33⟩, h1_9, h1_0⟩
  obtain ⟨⟨⟨⟨lr, la, lo⟩, l33⟩, larr⟩, lc⟩ := hL
  obtain ⟨s2, hs2⟩ : ∃ s2 : St, s2 = ((wrLoop (g + 3) (b + 30) (b + 31) (b + 9) (roBody b)).run s1).val :=
    ⟨_, rfl⟩
  rw [← hs2] at lr la lo l33 larr
  have r10 : s2.reg (b + 10) = m := by rw [lr _ (by unfold scRo; omega), s1r _ (by omega), h10]
  have r11 : s2.reg (b + 11) = es := by rw [lr _ (by unfold scRo; omega), s1r _ (by omega), h11]
  have hmS : m * sEu L L ≤ m * (L * (L + 1)) := Nat.mul_le_mul_left _ (sEu_le L L le_rfl)
  have hB : BlkOK Zr DT [opR .mul (b + 22) (.reg (b + 10)) (.reg (b + 33)),
      opR .add (b + 22) (.reg (b + 22)) (.reg (b + 11))] s2.reg := by
    simp (disch := omega) only [BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, r10, r11, l33, Op.app]
    have := sEu_le L L le_rfl
    repeat' apply And.intro
    all_goals blkd
  obtain ⟨e3, c3⟩ := block_spec _ s2 hB
  have hval : ((roLoop g b).run s).val = { s2 with reg := regsAfter [opR .mul (b + 22) (.reg (b + 10)) (.reg (b + 33)),
      opR .add (b + 22) (.reg (b + 22)) (.reg (b + 11))] s2.reg } := by
    rw [← e3, hs2, hs1]; rfl
  refine ⟨⟨fun r hS => ?_, fun A' hA => ?_, ?_⟩, fun i => ?_, ?_, ?_⟩
  · have hS1 : ¬ scRo b r := fun h => hS (Or.inl h)
    have hS2 : r ≠ b + 22 := fun h => hS (Or.inr h)
    rw [hval]
    show regsAfter _ s2.reg r = _
    simp (disch := omega) only [regsAfter, insR, Function.update_of_ne]
    rw [lr r hS1]
    unfold scRo at hS1
    exact s1r r (by omega)
  · rw [hval]; show s2.arr A' = _; rw [la A' hA, hs1]; rfl
  · rw [hval]; show s2.out = _; rw [lo, hs1]; rfl
  · rw [hval]; show s2.arr (g + 3) i = _; rw [larr]
  · rw [hval]
    show regsAfter _ s2.reg (b + 22) = _
    simp (disch := omega) only [regsAfter, insR, aV, Function.update_self, Function.update_of_ne, r10, r11,
      l33, Op.app]
    fcK
  · have hc : ((roLoop g b).run s).cost = ((Prog.ins (.mov (.reg (b + 33)) (.imm 0))).run s).cost +
        (((wrLoop (g + 3) (b + 30) (b + 31) (b + 9) (roBody b)).run (s.setReg (b + 33) 0)).cost +
          ((Prog.block [opR .mul (b + 22) (.reg (b + 10)) (.reg (b + 33)),
            opR .add (b + 22) (.reg (b + 22)) (.reg (b + 11))]).run
            ((wrLoop (g + 3) (b + 30) (b + 31) (b + 9) (roBody b)).run (s.setReg (b + 33) 0)).val).cost) := rfl
    rw [hc, ← hs1, ← hs2]
    have c3' : ((Prog.block [opR .mul (b + 22) (.reg (b + 10)) (.reg (b + 33)),
          opR .add (b + 22) (.reg (b + 22)) (.reg (b + 11))]).run s2).cost ≤ 2 * (3 * (Zr + DT + 1) + cB DT) := by
      simpa using c3
    unfold cRoL
    omega

/-! ### The powers -/

/-- The scratch registers of the power loop. -/
def scPw (b : ℕ) (r : ℕ) : Prop := r = b + 30 ∨ r = b + 31 ∨ r = b + 34

/-- The time of the power loop. -/
def cPwL (Zr Zw D len : ℕ) : ℕ :=
  (Zr + 4) + ((3 * Zw + 4) + len * (3 * cB Zw + 2 * (3 * (Zr + D + 1) + cB D) + 10 * Zw + 2 * D + 8))

theorem pwLoop_spec (g b Zr Zw len : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hZw : Zr ≤ Zw) (hgZ : g + 2 < 2 ^ Zw)
    (hlZ : len < 2 ^ Zw) (s : St) (h14 : s.reg (b + 14) = len) (h0 : ∀ i, s.arr (g + 2) i = 0) :
    frm (scPw b) (g + 2) s ((pwLoop g b).run s).val ∧
    (∀ i, ((pwLoop g b).run s).val.arr (g + 2) i = if i < len then (2 : ℤ) ^ i else 0) ∧
    ((pwLoop g b).run s).cost ≤ cPwL Zr Zw (len + 1) len := by
  have hZ : 2 ^ Zr ≤ 2 ^ Zw := Nat.pow_le_pow_right (by norm_num) hZw
  have hZ1 : 1 ≤ Zw := by
    rcases Nat.eq_zero_or_pos Zw with h | h
    · subst h; simp at hgZ
    · exact h
  obtain ⟨s1, hs1⟩ : ∃ s1 : St, s1 = s.setReg (b + 34) 1 := ⟨_, rfl⟩
  have s1r : ∀ r, r ≠ b + 34 → s1.reg r = s.reg r := by
    intro r hr; rw [hs1]; show Function.update s.reg (b + 34) 1 r = _; rw [Function.update_of_ne hr]
  have c0 : ((Prog.ins (.mov (.reg (b + 34)) (.imm 1))).run s).cost ≤ Zr + 4 := by
    show (1 : ℤ).natAbs.size + 1 + acc (b + 34) 1 ≤ _
    have : acc (b + 34) (1 : ℤ) ≤ Zr + 1 + 1 := acc_le (Z := 1) (by omega) (by simp)
    have : (1 : ℤ).natAbs.size + 1 = 2 := by decide
    omega
  let J : ℕ → St → Prop := fun k u => frm (scPw b) (g + 2) s1 u ∧ u.reg (b + 34) = ((2 ^ k : ℕ) : ℤ)
  have hbody : ∀ k < len, Triple (fun u => J k u ∧ u.reg (b + 30) = k) (pwBody b)
      (fun u1 u2 => J (k + 1) u2 ∧ u2.reg (b + 30) = k ∧ u2.reg (b + 31) = ((2 ^ k : ℕ) : ℤ) ∧
        u2.arr (g + 2) = u1.arr (g + 2)) (2 * (3 * (Zr + (len + 1) + 1) + cB (len + 1))) := by
    intro k hk u ⟨⟨⟨hr, ha, ho⟩, h34⟩, h30⟩
    have hk1 : 2 ^ (k + 1) < 2 ^ (len + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hk2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    have hk3 : 0 < 2 ^ k := Nat.two_pow_pos k
    have hk4 : 0 < 2 ^ (len + 1) := Nat.two_pow_pos (len + 1)
    have hB : BlkOK Zr (len + 1) [.mov (.reg (b + 31)) (.reg (b + 34)),
        opR .add (b + 34) (.reg (b + 34)) (.reg (b + 34))] u.reg := by
      simp (disch := omega) only [BlkOK, InsOK, AOK, insR, aV, Function.update_of_ne, h34, Op.app]
      repeat' apply And.intro
      all_goals blkd
    obtain ⟨e1, c1⟩ := block_spec _ u hB
    have hval : ((pwBody b).run u).val = { u with reg := regsAfter [.mov (.reg (b + 31)) (.reg (b + 34)),
        opR .add (b + 34) (.reg (b + 34)) (.reg (b + 34))] u.reg } := e1
    refine ⟨⟨⟨⟨fun r hS => ?_, fun A' hA => by rw [hval]; exact ha A' hA, by rw [hval]; exact ho⟩, ?_⟩, ?_, ?_,
      by rw [hval]⟩, c1.trans (by simp)⟩
    · unfold scPw at hS
      rw [hval]; show regsAfter _ u.reg r = _
      simp (disch := omega) only [regsAfter, insR, Function.update_of_ne]
      exact hr r (by unfold scPw; omega)
    · rw [hval]; show regsAfter _ u.reg (b + 34) = _
      simp (disch := omega) only [regsAfter, insR, aV, Function.update_self, Function.update_of_ne, h34, Op.app]
      rw [hk2]; fcK
    · rw [hval]; show regsAfter _ u.reg (b + 30) = _
      simp (disch := omega) only [regsAfter, insR, aV, Function.update_of_ne, h30]
    · rw [hval]; show regsAfter _ u.reg (b + 31) = _
      simp (disch := omega) only [regsAfter, insR, aV, Function.update_self, Function.update_of_ne, h34]
  have hf : ∀ k < len, ((2 ^ k : ℕ) : ℤ).natAbs < 2 ^ (len + 1) := by
    intro k hk; rw [Int.natAbs_natCast]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hJa : ∀ k u i x, J k u → J k (u.setArr (g + 2) i x) := fun _ _ i x h => ⟨frm_setArr h.1 i x, h.2⟩
  have hJr : ∀ k u x, J k u → J k (u.setReg (b + 30) x) := fun _ u x h =>
    ⟨frm_setReg h.1 _ (by unfold scPw; omega) x, by
      show Function.update u.reg (b + 30) x (b + 34) = _; rw [Function.update_of_ne (by omega)]; exact h.2⟩
  have h1_14 : s1.reg (b + 14) = len := by rw [s1r _ (by omega), h14]
  have h1_0 : ∀ i, s1.arr (g + 2) i = 0 := by rw [hs1]; exact h0
  have h1_34 : s1.reg (b + 34) = ((2 ^ 0 : ℕ) : ℤ) := by
    rw [hs1]; show Function.update s.reg (b + 34) 1 (b + 34) = _; simp
  have hL := wrLoopI_spec (g + 2) (b + 30) (b + 31) (b + 14) (pwBody b) len Zw (len + 1)
    (2 * (3 * (Zr + (len + 1) + 1) + cB (len + 1)))
    (fun k => ((2 ^ k : ℕ) : ℤ)) J (by omega) hgZ (by omega) (by omega) (by omega) hlZ hZ1 hf hJa hJr
    hbody s1 ⟨⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, h1_34⟩, h1_14, h1_0⟩
  obtain ⟨⟨⟨⟨lr, la, lo⟩, _⟩, larr⟩, lc⟩ := hL
  have hval : ((pwLoop g b).run s).val = ((wrLoop (g + 2) (b + 30) (b + 31) (b + 14) (pwBody b)).run s1).val := by
    rw [hs1]; rfl
  refine ⟨⟨fun r hS => ?_, fun A' hA => ?_, ?_⟩, fun i => ?_, ?_⟩
  · rw [hval, lr r hS]; exact s1r r (fun h => hS (by unfold scPw; omega))
  · rw [hval, la A' hA, hs1]; rfl
  · rw [hval, lo, hs1]; rfl
  · rw [hval, larr]; fcK
  · have hc : ((pwLoop g b).run s).cost = ((Prog.ins (.mov (.reg (b + 34)) (.imm 1))).run s).cost +
        ((wrLoop (g + 2) (b + 30) (b + 31) (b + 14) (pwBody b)).run (s.setReg (b + 34) 1)).cost := rfl
    rw [hc, ← hs1]
    unfold cPwL
    omega

end W1gb

end IBC

end LinearQuerySynthesis

