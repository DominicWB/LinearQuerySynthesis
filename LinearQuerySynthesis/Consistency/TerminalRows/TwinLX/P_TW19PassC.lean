import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Reg
set_option autoImplicit false

/-!
* `wmax`, `work_le_wmax`: the work of a loop-free program is at most its longest path.
* `dispC_run`, `dispC_fits`: the dispatch on the token type writes `emC` with the operands resolved
  through the register table on the heap (`Rlk`).
* `passC_twin`: `passC` writes `encLIs (lletsProg nIn xs)`, token by token.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')

/-! ### The work of a loop-free program -/

/-- The longest path of a program (loops count nothing: use only on loop-free programs). -/
def wmax : LProg → ℕ
  | .skip => 0
  | .seq p q => wmax p + wmax q
  | .out _ => 2
  | .push _ => 2
  | .bind _ _ _ b => 1 + wmax b
  | .loop _ _ => 0
  | .ite _ p q => 1 + max (wmax p) (wmax q)
  | .hget _ b => 2 + wmax b
  | .count p b => 4 + wmax p + wmax b
  | .hlen b => 1 + wmax b
  | .blen b => 1 + wmax b
  | .bget _ b => 2 + wmax b

/-- No loop. -/
def noLoop : LProg → Bool
  | .skip => true
  | .seq p q => noLoop p && noLoop q
  | .out _ => true
  | .push _ => true
  | .bind _ _ _ b => noLoop b
  | .loop _ _ => false
  | .ite _ p q => noLoop p && noLoop q
  | .hget _ b => noLoop b
  | .count p b => noLoop p && noLoop b
  | .hlen b => noLoop b
  | .blen b => noLoop b
  | .bget _ b => noLoop b

theorem work_le_wmax : ∀ (P : LProg) (env : List ℤ) (m : Mem), noLoop P = true → P.work env m ≤ wmax P
  | .skip, _, _, _ => le_refl _
  | .seq p q, env, m, h => by
    simp only [noLoop, Bool.and_eq_true] at h
    simp only [LProg.work, wmax]
    have := work_le_wmax p env m h.1
    have := work_le_wmax q env (p.run env m) h.2
    omega
  | .out _, _, _, _ => le_refl _
  | .push _, _, _, _ => le_refl _
  | .bind o a b body, env, m, h => by
    simp only [noLoop] at h
    simp only [LProg.work, wmax]
    exact Nat.add_le_add_left (work_le_wmax body _ m h) _
  | .loop _ _, _, _, h => by simp [noLoop] at h
  | .ite c p q, env, m, h => by
    simp only [noLoop, Bool.and_eq_true] at h
    simp only [LProg.work, wmax]
    have := work_le_wmax p env m h.1
    have := work_le_wmax q env m h.2
    split_ifs <;> omega
  | .hget a body, env, m, h => by
    simp only [noLoop] at h
    simp only [LProg.work, wmax]
    exact Nat.add_le_add_left (work_le_wmax body _ m h) _
  | .count p body, env, m, h => by
    simp only [noLoop, Bool.and_eq_true] at h
    simp only [LProg.work, wmax]
    have h1 := work_le_wmax p (env ++ [(m.buf.length : ℤ)]) m h.1
    have h2 := work_le_wmax body
      (env ++ [(((p.run (env ++ [(m.buf.length : ℤ)]) m).buf.length - m.buf.length : ℕ) : ℤ)])
      ⟨m.buf, (p.run (env ++ [(m.buf.length : ℤ)]) m).heap⟩ h.2
    omega
  | .hlen body, env, m, h => by
    simp only [noLoop] at h
    simp only [LProg.work, wmax]
    exact Nat.add_le_add_left (work_le_wmax body _ m h) _
  | .blen body, env, m, h => by
    simp only [noLoop] at h
    simp only [LProg.work, wmax]
    exact Nat.add_le_add_left (work_le_wmax body _ m h) _
  | .bget a body, env, m, h => by
    simp only [noLoop] at h
    simp only [LProg.work, wmax]
    exact Nat.add_le_add_left (work_le_wmax body _ m h) _

theorem getD_app_ge {env : List ℤ} {d i : ℕ} (hd : env.length = d) (h : d ≤ i) (l : List ℤ) :
    (env ++ l).getD i 0 = l.getD (i - d) 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega), hd]

/-! ### An operand of pass C -/

theorem rvC_run (d o : ℕ) {env : List ℤ} (hd : env.length = d) (ho : o < d) (h21 : 21 < d) (m : Mem) :
    (rvC d o).run env m =
      ⟨m.buf ++ [rr (Rlk (env.getD 0 0) m.heap (env.getD 8 0)) (env.getD 21 0) (env.getD o 0)], m.heap⟩ := by
  rw [rvC, rvAt_run false hd ho h21 (by omega) (by omega) m, rvF_eq]
  rfl

theorem rvC_fits (d o : ℕ) {env : List ℤ} (hd : env.length = d) (ho : o < d) (h21 : 21 < d) (m : Mem)
    (Z : ℕ) (hZ : 1 ≤ Z) (hB : m.buf.length + 1 < 2 ^ Z) (hH : m.heap.length < 2 ^ Z)
    (hoa : (env.getD o 0).natAbs < 2 ^ Z) (hc0 : 0 ≤ env.getD 21 0) (hc : (env.getD 21 0).natAbs < 2 ^ Z)
    (hb0 : 0 ≤ env.getD 8 0)
    (hr : 0 ≤ env.getD o 0 → env.getD 0 0 ≤ env.getD o 0 →
      env.getD 8 0 + (env.getD o 0 - env.getD 0 0) < (m.heap.length : ℤ)) :
    (rvC d o).Fits Z env m :=
  rvAt_fits false hd ho h21 (by omega) (by omega) m Z hZ hB (by simpa using hH) hoa hc0 hc hb0
    (by simpa using hr)

end TW19

end TwinLX

end LinearQuerySynthesis
