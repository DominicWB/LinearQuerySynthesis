import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapDefs

set_option autoImplicit false

/-!
* `encLEs_zs`: the TwinLX encoding of the zeroed overflow expression, block by block (`blkV`);
* `encL_wbits`: its patch bits `wbits W [expr W (2^(e+1)) n]`, as `bitsP` writes them (`bitsV`);
* `letsOK_zs`: the zeroed expression reads only the `n` inputs;
* `gates_zero`, `flag_zero`: at `W = 0` the test is `[const 0, const 1]` and its flag is wire `0`;
* `srcTab_inWords`: the canonical source table is `range (nW + 2)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP SLC TwinRC
open RowsTwin (zeroCst patch)

/-! ## The encoded expression -/

/-- The value of one block of `exprP`. -/
def blkV (W i : ℕ) : List ℤ :=
  [1, 0, 0, 0, 1, 0, 0, 0, 3, -1, (i : ℤ), 0, 5, -1, ((W - 1 : ℕ) : ℤ), 0, 2, -4, -1, 0,
    1, 0, 0, 0, 1, 0, 0, 0, 2, -1, (i : ℤ), 0, 5, -1, ((W - 1 : ℕ) : ℤ), 0, 2, -4, -1, 0,
    4, -6, -1, 0, 4, -12, -1, 0]

theorem opd_zexpr (W cap n d : ℕ) : TwinLX.opd d (zeroCst (WiredOverflow.expr W cap n)) = -(d : ℤ) := by
  cases n <;> rfl

theorem size_zsingle (W cap i : ℕ) : (zeroCst (WiredOverflow.single W cap i)).size = 11 := by
  simp [WiredOverflow.single, WExp.geZ, zeroCst, WExp.size]

theorem encWE_zsingle (W cap i : ℕ) :
    TwinLX.encWE (zeroCst (WiredOverflow.single W cap i)) ++ [4, -12, -1, 0] = blkV W i := by
  simp [WiredOverflow.single, WExp.geZ, zeroCst, TwinLX.encWE, TwinLX.opd, WExp.size, blkV]

theorem encWE_zexpr (W cap : ℕ) : ∀ n : ℕ, TwinLX.encWE (zeroCst (WiredOverflow.expr W cap n)) =
    [1, 0, 0, 0] ++ (List.range n).flatMap (blkV W)
  | 0 => by simp [WiredOverflow.expr, zeroCst, TwinLX.encWE]
  | n + 1 => by
    have ha : TwinLX.opd (1 + (zeroCst (WiredOverflow.single W cap n)).size)
        (zeroCst (WiredOverflow.expr W cap n)) = -12 := by
      rw [size_zsingle, opd_zexpr]; norm_num
    have hb : TwinLX.opd 1 (zeroCst (WiredOverflow.single W cap n)) = -1 := rfl
    simp only [WiredOverflow.expr, zeroCst, TwinLX.encWE]
    rw [encWE_zexpr W cap n, ha, hb, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ← encWE_zsingle W cap n]
    simp only [List.append_assoc]

/-- **The encoded zeroed expression** (`exprP`'s value). -/
theorem encLEs_zs (W cap n : ℕ) :
    TwinLX.encLEs ([zeroCst (WiredOverflow.expr W cap n)].map Refined.LX.LE.e) =
      [1, 0, 0, 0] ++ ((List.range n).flatMap (blkV W) ++ [6, -1, 0, 0]) := by
  simp only [List.map_cons, List.map_nil, TwinLX.encLEs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, TwinLX.encLE, encWE_zexpr, opd_zexpr]
  simp

theorem encLEs_zs_length (W cap n : ℕ) :
    (TwinLX.encLEs ([zeroCst (WiredOverflow.expr W cap n)].map Refined.LX.LE.e)).length = 48 * n + 8 := by
  rw [encLEs_zs]
  have : ((List.range n).flatMap (blkV W)).length = n * 48 :=
    flatMap_range_length _ 48 n (fun _ _ => rfl)
  simp only [List.length_append, this, List.length_cons, List.length_nil]
  ring

/-! ## The patch bits -/

theorem csts_expr (W cap : ℕ) : ∀ n : ℕ, csts (WiredOverflow.expr W cap n) =
    1 :: (List.range n).flatMap (fun _ => [1, (cap : ℤ), 1, (cap : ℤ)])
  | 0 => by simp [WiredOverflow.expr, csts]
  | n + 1 => by
    simp only [WiredOverflow.expr, WiredOverflow.single, WExp.geZ, csts, csts_expr W cap n,
      List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp

/-- The bits of `1`, as `bitsP` writes them. -/
def onesZ (W : ℕ) : List ℤ := (List.range W).flatMap fun t => [if t = 0 then (1 : ℤ) else 0]

/-- The bits of `2^(e+1)`, as `bitsP` writes them. -/
def capsZ (W e : ℕ) : List ℤ := (List.range W).flatMap fun t => [if t = e + 1 then (1 : ℤ) else 0]

/-- **The value of `bitsP`.** -/
def bitsV (W e n : ℕ) : List ℤ :=
  [0, 1] ++ (onesZ W ++ (List.range n).flatMap fun _ => onesZ W ++ (capsZ W e ++ (onesZ W ++ capsZ W e)))

theorem pow_div_mod_two (b r : ℕ) : 2 ^ b / 2 ^ r % 2 = if r = b then 1 else 0 := by
  rcases lt_trichotomy r b with h | rfl | h
  · have hne : r ≠ b := h.ne
    simp only [hne, ↓reduceIte]
    rw [Nat.pow_div h.le (by norm_num)]
    obtain ⟨k, hk⟩ : ∃ k, b - r = k + 1 := ⟨b - r - 1, by omega⟩
    rw [hk, pow_succ, Nat.mul_mod_left]
  · simp
  · have hne : r ≠ b := h.ne'
    simp only [hne, ↓reduceIte]
    rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

theorem toNat_natCast_mod (x W : ℕ) : (((x : ℕ) : ℤ) % 2 ^ W).toNat = x % 2 ^ W := by
  rw [show ((2 : ℤ) ^ W) = ((2 ^ W : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_mod, Int.toNat_natCast]

theorem flatMap_single {α β : Type} (g : α → β) : ∀ l : List α, l.flatMap (fun x => [g x]) = l.map g
  | [] => rfl
  | x :: l => by simp [flatMap_single g l]

theorem encL_cbits (W : ℕ) (c : ℤ) :
    encL (cbits W c) = (List.range W).flatMap fun t => [(((c % 2 ^ W).toNat / 2 ^ t % 2 : ℕ) : ℤ)] := by
  rw [encL, cbits, List.map_map, flatMap_single]
  rfl

theorem encL_cbits_one (W : ℕ) : encL (cbits W ((1 : ℕ) : ℤ)) = onesZ W := by
  rw [encL_cbits, onesZ]
  refine List.flatMap_congr (fun t ht => ?_)
  have ht' := List.mem_range.mp ht
  rw [toNat_natCast_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  rcases Nat.eq_zero_or_pos t with rfl | h
  · simp
  · rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
    simp [show t ≠ 0 by omega]

theorem encL_cbits_cap (W e : ℕ) : encL (cbits W ((2 ^ (e + 1) : ℕ) : ℤ)) = capsZ W e := by
  rw [encL_cbits, capsZ]
  refine List.flatMap_congr (fun t ht => ?_)
  have ht' := List.mem_range.mp ht
  rw [toNat_natCast_mod]
  rcases Nat.lt_or_ge (e + 1) W with h | h
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h), pow_div_mod_two]
    split_ifs <;> simp
  · have hd : 2 ^ W ∣ 2 ^ (e + 1) := Nat.pow_dvd_pow 2 h
    rw [Nat.mod_eq_zero_of_dvd hd]
    simp [show t ≠ e + 1 by omega]

theorem encL_flatMap {α : Type} (l : List α) (g : α → List ℕ) :
    encL (l.flatMap g) = l.flatMap fun x => encL (g x) := by
  simp [encL, List.map_flatMap]

/-- **The patch bits of the overflow test** (`bitsP`'s value). -/
theorem encL_append (a b : List ℕ) : encL (a ++ b) = encL a ++ encL b := List.map_append

theorem encL_wbits (W e n : ℕ) : encL (wbits W [WiredOverflow.expr W (2 ^ (e + 1)) n]) = bitsV W e n := by
  have h1 : encL (cbits W 1) = onesZ W := by simpa using encL_cbits_one W
  have h2 := encL_cbits_cap W e
  have hw : wbits W [WiredOverflow.expr W (2 ^ (e + 1)) n] = [0, 1] ++ (cbits W 1 ++
      (List.range n).flatMap fun _ => cbits W 1 ++ (cbits W ((2 ^ (e + 1) : ℕ) : ℤ) ++
        (cbits W 1 ++ cbits W ((2 ^ (e + 1) : ℕ) : ℤ)))) := by
    rw [wbits, List.flatMap_cons, List.flatMap_nil, List.append_nil, csts_expr, List.flatMap_cons,
      List.flatMap_assoc]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hw, bitsV, encL_append, encL_append, encL_flatMap, h1]
  simp only [encL_append, h1, h2]
  rfl

/-! ## Inputs, `W = 0`, the source table -/

theorem varsLt_zexpr (W cap t : ℕ) : ∀ n : ℕ, n ≤ t → (zeroCst (WiredOverflow.expr W cap n)).VarsLt t
  | 0, _ => trivial
  | n + 1, h => ⟨varsLt_zexpr W cap t n (by omega), by
      simp [WiredOverflow.single, WExp.geZ, zeroCst, WExp.VarsLt]; omega⟩

theorem letsOK_zs (W cap n : ℕ) : LetsOK [zeroCst (WiredOverflow.expr W cap n)] n := by
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  obtain rfl : j = 0 := by omega
  simpa using varsLt_zexpr W cap n n le_rfl

theorem comp_zero (z0 z1 : ℕ) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ), (∀ i, R i = []) →
    (SLC.comp 0 z0 z1 k R n prog).1 = [] ∧ ∀ i, (SLC.comp 0 z0 z1 k R n prog).2 i = []
  | [], _, _, _, hR => ⟨rfl, hR⟩
  | ins :: is, k, R, n, hR => by
    have hc : compIns 0 z0 z1 k R ins = ([], []) := by
      cases ins <;> simp [compIns, hR, natG, addW, addSum, subG, subOut, notW, mulG, mulAux, sarW]
    have hR' : ∀ i, Function.update R n ([] : List ℕ) i = [] := by
      intro i
      by_cases h : i = n
      · subst h; simp
      · rw [Function.update_of_ne h, hR]
    obtain ⟨h1, h2⟩ := comp_zero z0 z1 is k (Function.update R n []) (n + 1) hR'
    simp only [SLC.comp, hc, List.length_nil, Nat.add_zero, List.nil_append]
    exact ⟨h1, h2⟩

theorem inWords_zero (i : ℕ) : inWords 0 i = [] := by simp [inWords]

/-- At `W = 0` the overflow test is its two constant wires. -/
theorem gates_zero (cap n : ℕ) : encGtL (WiredOverflow.gates 0 cap n) = [0, 0, 0, 0, 1, 0] := by
  have h := (comp_zero (n * 0) (n * 0 + 1) (letsProg n [WiredOverflow.expr 0 cap n]) (n * 0 + 2)
    (inWords 0) n inWords_zero).1
  simp only [WiredOverflow.gates, wcirc, h]
  rfl

/-- At `W = 0` the flag of the overflow test is wire `0`. -/
theorem flag_zero (cap n : ℕ) : WiredOverflow.flag 0 cap n = 0 := by
  have h := (comp_zero (n * 0) (n * 0 + 1) (letsProg n [WiredOverflow.expr 0 cap n]) (n * 0 + 2)
    (inWords 0) n inWords_zero).2 (letsReg n [WiredOverflow.expr 0 cap n] n)
  simp only [WiredOverflow.flag, wout, h]
  rfl

theorem flatMap_inWords (W : ℕ) : ∀ n : ℕ, (List.range n).flatMap (inWords W) = List.range (n * W)
  | 0 => by simp
  | n + 1 => by
    simp [List.range_succ, List.flatMap_append, flatMap_inWords W n, inWords, Nat.succ_mul, List.range_add,
      List.range'_eq_map_range]

/-- The canonical source table. -/
theorem srcTab_inWords (W n : ℕ) :
    GateTwin.srcTab n (inWords W) (n * W) (n * W + 1) = List.range (n * W + 2) := by
  rw [GateTwin.srcTab, flatMap_inWords, show n * W + 2 = n * W + 1 + 1 by omega, List.range_succ,
    List.range_succ, List.append_assoc]
  rfl

/-- The flag through the result word of the zeroed program at the canonical layout. -/
theorem flag_eq (W cap n : ℕ) : WiredOverflow.flag W cap n =
    ([n].flatMap fun u => (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n
      (letsProg n [zeroCst (WiredOverflow.expr W cap n)])).2
      (letsReg n [zeroCst (WiredOverflow.expr W cap n)] u)).getD 0 0 := by
  rw [WiredOverflow.flag, ← wout_zeroCst_pf]
  simp [wout]

end PK

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
