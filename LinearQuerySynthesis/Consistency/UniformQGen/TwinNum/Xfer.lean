import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.PrmVal
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.NumsP
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLibA

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
A twin over `[n, p, i]` cannot run the table `prmP` in its own frame (the table is written for
`[n, p]`). `xfer_twin` brings one table entry `gv n p j` into the frame: `count` the output of
`txP j` (the table, then `gv n p j` zeros), called on `[n, p]`; the count is `gv n p j`. Also the
schedule gadget for any number of steps (`schedGK_twin`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

/-! ### The schedule for `K` steps -/

theorem schedGK_twin {k : ℕ} {x0 c : Atom} {T : LProg} (V : List ℤ) (hV : V.length = k) (n K : ℕ)
    (hxv : x0.ev V = ((2 ^ n : ℕ) : ℤ)) (hcv : c.ev V = K) (hx0 : x0.WS k)
    (hx0l : x0.lmax = 0) (hc : c.WS k) (hcl : c.lmax = 0) {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + 2) (fun ys _ => ys = V ++ [((scheduleNext^[K] (2 ^ n) : ℕ) : ℤ),
      ((min K (Prm.J n) : ℕ) : ℤ)]) (fun _ _ => O) (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : 13 + 18 * K + WT ≤ W) (hB : BT ≤ B) (hnB : 2 ^ n < 2 ^ B) (hKB : K < 2 ^ B)
    (hB9 : 9 ≤ B) :
    IsTwin (schedG k x0 c T) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => W) (fun _ => B) := by
  refine stage_twin (x0 := x0) (y0 := .lit 0) (c := c) (L := schedL k) (fA := .var (k + 9))
    (gA := .var (k + 10)) V hV K
    (fun j => (((scheduleNext^[j] (2 ^ n) : ℕ) : ℤ), ((min j (Prm.J n) : ℕ) : ℤ))) B
    hT hx0 trivial hc hcl
    ⟨trivial, show k + 3 < k + 6 by omega, show k + 3 < k + 6 + 1 by omega, trivial,
      show k + 6 < k + 6 + 1 + 1 by omega, show k + 7 < k + 6 + 1 + 1 by omega,
      show k + 3 < k + 6 + 1 + 1 + 1 by omega, show k + 8 < k + 6 + 1 + 1 + 1 by omega,
      show k + 5 < k + 6 + 1 + 1 + 1 + 1 by omega, show k + 6 < k + 6 + 1 + 1 + 1 + 1 by omega, trivial⟩
    (show k + 9 < k + 6 + 5 by omega) (show k + 10 < k + 6 + 5 by omega)
    (by rw [hcv]; simp) (by rw [hxv]; simp [Atom.ev]) (fun i _ h => ?_) (fun i hi h w hw => ?_) ?_ W B
    (by simp only [schedL, List.length_cons, List.length_nil]; omega) ⟨le_rfl, hB⟩
  · obtain ⟨v1, v2⟩ := sched_vals n i
    rw [schedL_env hV]
    simp only [Atom.ev, getD_app hV, List.getD_cons_succ, List.getD_cons_zero, v1, v2]
  · obtain ⟨v1, v2⟩ := sched_vals n i
    rw [schedL_env hV, drop_app hV 6] at hw
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false, v1,
      v2] at hw
    have a1 := TNA.sched_le n i
    have a2 := TNA.sched_le n (i + 1)
    have a3 : min (i + 1) (Prm.J n) ≤ K := le_trans (min_le_left _ _) hi
    have h2B : (1 : ℕ) < 2 ^ B := Nat.one_lt_two_pow (by omega)
    generalize scheduleNext^[i + 1] (2 ^ n) = b at a2 hw
    generalize scheduleNext^[i] (2 ^ n) = a at a1 hw
    generalize 2 ^ n = M at a1 a2 hnB
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · split_ifs
      · exact natAbs_lt_of (M := 1) (by norm_num) (by norm_num) h2B
      · exact natAbs_lt_of (M := 1) (by norm_num) (by norm_num) h2B
    · exact natAbs_lt_of (M := M) (by omega) (by omega) hnB
    · split_ifs
      · exact natAbs_lt_of (M := M) (by omega) (by omega) hnB
      · exact natAbs_lt_of (M := M) (by omega) (by omega) hnB
    · exact natAbs_lt_of (by positivity) (by exact_mod_cast a2) hnB
    · exact natAbs_lt_of (by positivity) (by exact_mod_cast a3) hKB
  · refine ⟨by simp [hx0l], by simp [Atom.lmax], ?_⟩
    have : (stepP k (schedL k) (.var (k + 9)) (.var (k + 10))).lmax = 256 := by
      simp [stepP, schedL, letsP, LProg.lmax, Atom.lmax]
    rw [this]
    have : 2 ^ 8 < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this

/-! ### Transferring a table entry -/

/-- The table, then `gv n p j` zeros. -/
def txP (j : ℕ) : LProg := prmP (.loop (.var j) (.out (.lit 0)))

theorem range_flatMap_zero : ∀ m : ℕ, (List.range m).flatMap (fun _ => [(0 : ℤ)]) = List.replicate m 0
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, range_flatMap_zero m, List.replicate_succ']
    rfl

theorem txP_twin (n p j : ℕ) (hj : j < 152) (B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) :
    IsTwin (txP j) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => List.replicate (gv n p j) 0)
      (fun _ => 2 ^ 16 * (n + p + 1) + (2 + gv n p j * (2 + 2))) (fun _ => B) := by
  have hV : ((W12 n p).map (fun x : ℕ => (x : ℤ))).length = 152 := by simp [W12_len]
  have g : Atom.ev ((W12 n p).map (fun x : ℕ => (x : ℤ))) (.var j) = ((gv n p j : ℕ) : ℤ) :=
    getD_map_cast (W12 n p) j
  have hl := loopG_twin (c := .var j) (body := .out (.lit 0)) ((W12 n p).map (fun x : ℕ => (x : ℤ))) hV
    (gv n p j) g hj rfl (fun _ => [0]) trivial
    (fun u _ => TW5.weaken (TW5.out (.lit 0) trivial _) (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (2 + gv n p j * (2 + 2)) B le_rfl (by simp [Atom.lmax])
  have hp := prmP_twin n p hl _ B le_rfl le_rfl hB
  exact TW5.weaken hp (fun _ _ _ hq => hq) (fun _ _ _ _ => range_flatMap_zero _) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

/-- **Transfer the table entry `j`** into a frame whose first two values are `n, p`. -/
theorem xfer_twin {k : ℕ} (V : List ℤ) (hV : V.length = k) (n p : ℕ) (h0 : V.getD 0 0 = n)
    (h1 : V.getD 1 0 = p) (hk : 2 ≤ k) (j : ℕ) (hj : j < 152) {body : LProg} {O : List ℤ} {WB BB : ℕ}
    (hb : IsTwin body (k + 1) (fun ys _ => ys = V ++ [((gv n p j : ℕ) : ℤ)]) (fun _ _ => O)
      (fun _ => WB) (fun _ => BB))
    (B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) (hBB : BB ≤ B) :
    IsTwin (.count ((txP j).call 2 (k + 1) [.var 0, .var 1]) body) k (fun xs _ => xs = V)
      (fun _ _ => O) (fun _ => 4 + (2 ^ 16 * (n + p + 1) + (2 + gv n p j * (2 + 2))) + WB)
      (fun _ => B) := by
  have hargs : ∀ ys : List ℤ, ys.length = k + 1 → V <+: ys →
      argVals ys [.var 0, .var 1] = [(n : ℤ), (p : ℤ)] := by
    intro ys hl hpre
    obtain ⟨t, rfl⟩ := hpre
    simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), h0, h1]
  have hc := TW5.call (txP_twin n p j hj B hB) [.var 0, .var 1] rfl
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> simp only [Atom.WS] <;> omega)
    (fun ys _ => ∃ b : ℤ, ys = V ++ [b])
    (fun ys m hl ⟨b, hb'⟩ => hargs ys hl ⟨[b], hb'.symm⟩)
  have h := IsTwin.count (pre := fun xs _ => xs = V) (preP := fun ys _ => ∃ b : ℤ, ys = V ++ [b])
    (preB := fun ys _ => ys = V ++ [((gv n p j : ℕ) : ℤ)]) hc hb
    (fun xs m _ hp => ⟨(m.buf.length : ℤ), by rw [hp]⟩)
    (fun xs m _ hp => by
      subst hp
      show _ ++ [((List.replicate (gv n p j) 0).length : ℤ)] = _
      rw [List.length_replicate])
    (fun _ => 4 + (2 ^ 16 * (n + p + 1) + (2 + gv n p j * (2 + 2))) + WB) (fun _ => B)
    (fun xs m _ hp => le_rfl)
    (fun xs m _ hp => ⟨max_le le_rfl (by rw [argsLmax_zero _ (by simp [Atom.lmax])]; omega), hBB⟩)
  exact TW5.weaken h (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

end TN

end LP

end IBC

end LinearQuerySynthesis
