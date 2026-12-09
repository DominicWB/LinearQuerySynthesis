import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Facts
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
set_option autoImplicit false

/-!
`compLetsOut_twin`: the pairs `(u, b)` (`u ∈ us`, `b < W`) to the heap, TwinLX's target `TwinLX.TW9.lprogOut_twin_of`
on them (the canonical output wires) to the heap, then the renumbering `relocPins_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-! ## List facts -/

theorem map_range_getD : ∀ l : List ℕ, (List.range l.length).map (fun j => l.getD j 0) = l
  | [] => rfl
  | x :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
    rw [map_range_getD l]

/-- **Words laid side by side**, read at `j ↦ (j / W, j % W)`. -/
theorem flatMap_range_mul {α : Type} (d : α) (word : α → List ℕ) {W : ℕ} (hW : 0 < W) :
    ∀ l : List α, (∀ x ∈ l, (word x).length = W) →
      (List.range (l.length * W)).map (fun j => (word (l.getD (j / W) d)).getD (j % W) 0) = l.flatMap word
  | [], _ => by simp
  | x :: l, h => by
    have hx := h x (by simp)
    rw [List.length_cons, show (l.length + 1) * W = W + l.length * W by ring, List.range_add,
      List.map_append, List.map_map, List.flatMap_cons]
    congr 1
    · rw [List.map_congr_left (g := fun j => (word x).getD j 0) (fun j hj => by
        rw [List.mem_range] at hj; rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]; rfl)]
      rw [← hx]; exact map_range_getD (word x)
    · rw [← flatMap_range_mul d word hW l (fun y hy => h y (by simp [hy]))]
      refine List.map_congr_left (fun j _ => ?_)
      simp only [Function.comp_apply]
      rw [show W + j = j + W * 1 by ring, Nat.add_mul_div_left _ _ hW, Nat.add_mul_mod_self_left]
      rfl

theorem encPr_length (o : List (ℕ × ℕ)) : (encPr o).length = 2 * o.length := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.length_encPr, *]

/-- **The register words of the word compiler** have width `W`. -/
theorem comp_len {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ j, ((SLC.comp W z0 z1 k R n prog).2 j).length = W
  | [], k, R, n, hR, j => by simpa [SLC.comp] using hR j
  | ins :: is, k, R, n, hR, j => by
    simp only [SLC.comp]
    refine comp_len is _ _ (n + 1) (fun i => ?_) j
    by_cases h : i = n
    · subst h; simpa using compIns_len hR ins
    · rw [Function.update_of_ne h]; exact hR i

theorem wout_len (W n : ℕ) (prog : List WIns) (j : ℕ) : (wout W n prog j).length = W :=
  comp_len prog _ _ n (fun i => by simp [inWords]) j

/-- A bind whose value is a function of a hidden parameter of any type. -/
theorem bindA {α : Type} {k : ℕ} (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {body : LProg}
    {Q : α → Mem → Prop} {e : α → List ℤ} {g : α → ℤ} {out : List ℤ} {WB B : ℕ}
    (hT : IsTwin body (k + 1) (fun ys m => ∃ A, ys = e A ++ [g A] ∧ Q A m) (fun _ _ => out)
      (fun _ => WB) (fun _ => B))
    (hg : ∀ A, o.app (a.ev (e A)) (b.ev (e A)) = g A)
    (hv : ∀ Z A m, Q A m → MemB Z m → (g A).natAbs < 2 ^ Z) :
    IsTwin (.bind o a b body) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => out) (fun _ => WB + 1)
      (fun _ => B) :=
  TW5.bind o a b ha hb hT (fun xs m _ ⟨A, hx, hQ⟩ => ⟨A, by rw [hx, hg], hQ⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_rfl)
    (fun Z xs m _ ⟨A, hx, hQ⟩ _ _ hM _ _ => by rw [hx, hg]; exact hv Z A m hQ hM)

/-! ## Arithmetic -/

theorem natAbs_cast_lt {x Z : ℕ} (h : x < 2 ^ Z) : ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5bc.natAbs_cast_lt, *]

theorem co_arith (CL CP CW N X2 Y : ℕ) (hN : N ≤ Y) (hX : X2 ≤ Y) (hY : 1 ≤ Y) :
    1 + (2 + N * (9 + 2)) + 7 * (2 * N) + (CL * X2 + 1 + 7 * N + (CP * (N + 1) + 1 + 1) + 10) + 10 ≤
      (CL + 2 * CP + CW + 64) * Y := by
  nlinarith [Nat.mul_le_mul_left CL hX, Nat.mul_le_mul_left CP (show N + 1 ≤ 2 * Y by omega),
    Nat.zero_le (CW * Y)]

theorem co_bounds (n e u W : ℕ) :
    u * W ≤ (n + e + u + 1) * (W + 1) ^ 3 ∧
      (n + e + u * W + 1) * (W + 1) ^ 2 ≤ (n + e + u + 1) * (W + 1) ^ 3 ∧
      (n + e + 1) * (W + 1) ^ 2 ≤ (n + e + u + 1) * (W + 1) ^ 3 ∧ 1 ≤ (n + e + u + 1) * (W + 1) ^ 3 := by
  have b1 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have b2 : W * (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by
    rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have b3 : W ≤ (W + 1) ^ 3 := le_trans (by nlinarith) b2
  have hX2 : (n + e + u * W + 1) * (W + 1) ^ 2 ≤ (n + e + u + 1) * (W + 1) ^ 3 :=
    calc (n + e + u * W + 1) * (W + 1) ^ 2 = (n + e + 1) * (W + 1) ^ 2 + u * (W * (W + 1) ^ 2) := by ring
      _ ≤ (n + e + 1) * (W + 1) ^ 3 + u * (W + 1) ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ b1) (Nat.mul_le_mul_left _ b2)
      _ = (n + e + u + 1) * (W + 1) ^ 3 := by ring
  refine ⟨?_, hX2, ?_, Nat.one_le_iff_ne_zero.2 (by positivity)⟩
  · exact Nat.mul_le_mul (by omega) b3
  · exact le_trans (Nat.mul_le_mul_right _ (by omega)) hX2

/-! ## The program -/

/-- Level 12 over `[W, n, k, z0, z1, aE, |E|, aR, aU, |us|, N, j]`: the pair `(us[j / W], j % W)`. -/
def prB : LProg :=
  .bind .div (.var 11) (.var 0) <| .bind .mod (.var 11) (.var 0) <| .bind .add (.var 8) (.var 12) <|
    .hget (.var 14) (TW5.outs [.var 15, .var 13])

def prP : LProg := .bind .mul (.var 9) (.var 0) (.loop (.var 10) prB)

def coT2 (TL : LProg) : LProg :=
  .bind .mul (.var 9) (.var 0) (TL.call 6 14 [.var 0, .var 1, .var 5, .var 6, .var 12, .var 13])

def coB2 (TP : LProg) : LProg :=
  .bind .mul (.var 1) (.var 0) <| .bind .add (.var 16) (.lit 2) <|
    TP.call 5 18 [.var 7, .var 17, .var 2, .var 15, .var 13]

def coP (TL TP : LProg) : LProg := matP 10 (shiftP prP 10 1) (matP 13 (shiftP (coT2 TL) 13 1) (coB2 TP))

/-- The level-13 parameters after the pairs: `[…, aU, |us|, 2N, A + 2N, A]`. -/
abbrev env13 (W n k z0 z1 aE lE aR aU nu N A : ℕ) : List ℤ :=
  [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ), (lE : ℤ), (aR : ℤ), (aU : ℤ), (nu : ℤ),
    ((2 * N : ℕ) : ℤ), ((A + 2 * N : ℕ) : ℤ), (A : ℤ)]

abbrev coQ13 (F : Prop) (aE : ℕ) (E : List ℤ) (aR : ℕ) (tab : List ℕ) (o : List (ℕ × ℕ)) (A : ℕ) (m : Mem) :
    Prop :=
  F ∧ HeapAt m aE E ∧ HeapAt m aR (encL tab) ∧ HeapAt m A (encPr o)

abbrev coQ16 (F : Prop) (aR : ℕ) (tab l : List ℕ) (p : ℕ × ℕ) (m : Mem) : Prop :=
  F ∧ HeapAt m aR (encL tab) ∧ HeapAt m p.2 (encL l)

theorem compLetsOut_twin : ∃ (T : LProg) (C : ℕ), ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ)
    (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
    IsTwin T 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (srcTab n R z0 z1)) ∧
        HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
        ∀ u ∈ us, u < n + es.length)
      (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
      (fun _ => (k + C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
        (W + 1) ^ 3).size + C) := by
  obtain ⟨TC, CW, hC⟩ := wcircLets_twin
  obtain ⟨TL, CL, hL⟩ := TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin
  obtain ⟨TP, CP, hP⟩ := relocPins_twin
  have wsP : TP.WS 5 := (hP [] 0 0 [] 0 0 (by simp)).ws
  refine ⟨coP TL TP, CL + 2 * CP + CW + 64, fun W n k z0 z1 R es us aE aR aU => ?_⟩
  set E := TwinLX.encLEs (es.map Refined.LX.LE.e) with hE
  set cw := wcirc W n (letsProg n es) with hcw
  set gs := cw.drop 2 with hgs
  set tab := srcTab n R z0 z1 with htab
  set o : List (ℕ × ℕ) := (List.range (us.length * W)).map (fun j => (us.getD (j / W) 0, j % W)) with ho
  set l := o.map (TwinLX.lpo W n (es.map Refined.LX.LE.e)) with hl
  obtain ⟨bN, bX2, bX1, bY⟩ := co_bounds n E.length us.length W
  set Y := (n + E.length + us.length + 1) * (W + 1) ^ 3 with hY
  set BF := (k + (CL + 2 * CP + CW + 64) * (n + E.length + us.length + 1) * (W + 1) ^ 3).size +
    (CL + 2 * CP + CW + 64) with hBF
  set F : Prop := 1 ≤ W ∧ LetsOK es n ∧ (∀ i < n, (R i).length = W) ∧ ∀ u ∈ us, u < n + es.length with hF
  have hol : o.length = us.length * W := by simp [ho]
  have hll : l.length = us.length * W := by simp [hl, hol]
  have hCY : (CL + 2 * CP + CW + 64) * (n + E.length + us.length + 1) * (W + 1) ^ 3 =
      (CL + 2 * CP + CW + 64) * Y := by rw [hY, Nat.mul_assoc]
  have hYC : Y ≤ (CL + 2 * CP + CW + 64) * Y := Nat.le_mul_of_pos_left _ (by omega)
  have hBZ : ∀ Z, BF ≤ Z → us.length * W < 2 ^ Z := fun Z hZ => by
    have := lt_of_size_le (x := k + (CL + 2 * CP + CW + 64) * (n + E.length + us.length + 1) * (W + 1) ^ 3)
      (C := CL + 2 * CP + CW + 64) hZ
    rw [hCY] at this; omega
  have hwf : LetsOK es n → WWF n (letsProg n es) := fun hok =>
    (letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun u hu => ⟨hu, rfl⟩)).1
  have hreg : LetsOK es n → ∀ u, u < n + es.length → letsReg n es u < n + (letsProg n es).length :=
    fun hok u hu => ((letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun u hu => ⟨hu, rfl⟩)).2.2.1
      u hu).1
  have hcwle : 1 ≤ W → LetsOK es n → gs.length ≤ CW * Y := by
    intro hW hok
    have := out_le_work (hC W n es 0) (xs := [(W : ℤ), (n : ℤ), (0 : ℤ), (E.length : ℤ)])
      (m := ⟨[], E⟩) rfl ⟨rfl, heapAt_self E, hok, hW⟩
    rw [length_encGtL, ← hE, ← hcw] at this
    have h2 : CW * (n + E.length + 1) * (W + 1) ^ 2 ≤ CW * Y := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ bX1
    have : cw.length = gs.length + 2 := by simp [hgs, hcw, wcirc]
    omega
  have hlpo : ∀ q, TwinLX.lpo W n (es.map Refined.LX.LE.e) q = (wout W n (letsProg n es) (letsReg n es q.1)).getD q.2 0 :=
    fun q => by simp only [TwinLX.lpo, lletsProg_map_e, lwout_map_w, lletsReg_map_e]
  have hleq : 1 ≤ W → l = us.flatMap fun u => wout W n (letsProg n es) (letsReg n es u) := by
    intro hW
    rw [hl, ho, List.map_map]
    rw [← flatMap_range_mul 0 (fun u => wout W n (letsProg n es) (letsReg n es u)) hW us
      (fun u _ => wout_len W n _ _)]
    refine List.map_congr_left (fun j _ => ?_)
    simp only [Function.comp_apply, hlpo]
  -- the pairs
  let f : ℕ → List ℤ := fun j => [((us.getD (j / W) 0 : ℕ) : ℤ), ((j % W : ℕ) : ℤ)]
  have hof : encPr o = (List.range (us.length * W)).flatMap f := by
    simp only [ho, encPr, List.flatMap_map, f]
  have hS : TW5.Stable (fun ys m => ys = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
      (E.length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ), ((us.length * W : ℕ) : ℤ)] ∧ F ∧
      HeapAt m aU (encL us)) :=
    fun _ _ P env h => ⟨h.1, h.2.1, TW5.heapAt_run h.2.2 P env⟩
  have hb : IsTwin prB 12 (fun ys m => ∃ (xs : List ℤ) (j : ℕ), ys = xs ++ [(j : ℤ)] ∧ xs.length = 11 ∧
      j < us.length * W ∧ (xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
      (E.length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ), ((us.length * W : ℕ) : ℤ)] ∧ F ∧
      HeapAt m aU (encL us)))
      (fun ys _ => f (ys.getD 11 0).toNat) (fun _ => 9) (fun _ => BF) := by
    refine TW5.ofFits (by simp [prB, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [prB, TW5.outs, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨xs, j, rfl, -, hj, rfl, hF', hU⟩)
      | (rintro Z ys m - ⟨xs, j, rfl, -, hj, rfl, hF', hU⟩ hB - hM h1 -)
    all_goals
      have hW1 : 0 < W := hF'.1
      have hi : j / W < us.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
      have hh := TW5.heapAt_encL hU hi
      have hlt := TW5.heapAt_encL_lt hU hi
      have e1 : (j : ℤ) / (W : ℤ) = ((j / W : ℕ) : ℤ) := (Int.natCast_div j W).symm
      have e2 : (j : ℤ) % (W : ℤ) = ((j % W : ℕ) : ℤ) := (Int.natCast_mod j W).symm
    · simp only [prB, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, e1, e2, TW5.toNat_cast_add, hh, TW5.outs_run, List.map_cons, List.map_nil,
        Int.toNat_natCast, f]
    · simp [prB, LProg.work, TW5.outs_work]
    · have hZ := hBZ Z hB
      have hd : j / W ≤ j := Nat.div_le_self j W
      have hm : j % W ≤ j := Nat.mod_le j W
      simp only [prB, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, e1, e2, TW5.toNat_cast_add]
      refine ⟨natAbs_cast_lt (by omega), natAbs_cast_lt (by omega),
        by rw [← Nat.cast_add]; exact natAbs_cast_lt (by have := hM.2.2.2; omega), hlt,
        TW5.outs_fits _ _ _ (by simp; omega)⟩
  have hloop := loopF hS (us.length * W) (.var 10) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f 9 BF hb
  have hA : IsTwin prP 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
          (E.length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
        HeapAt m aE E ∧ HeapAt m aR (encL tab) ∧ HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧
        (∀ i < n, (R i).length = W) ∧ ∀ u ∈ us, u < n + es.length)
      (fun _ _ => encPr o) (fun _ => 1 + (2 + us.length * W * (9 + 2))) (fun _ => BF) := by
    refine TW5.bind .mul (.var 9) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) hloop ?_ ?_
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
    · rintro xs m - ⟨rfl, -, -, hU, hok, hW, hRl, hus⟩
      exact ⟨by simp [Atom.ev, Op.app], ⟨hW, hok, hRl, hus⟩, hU⟩
    · intro _ _ _ _; exact hof
    · rintro Z xs m - ⟨rfl, -⟩ hB - - - -
      have := hBZ Z hB
      simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
      rw [← Nat.cast_mul]; omega
  -- the output wires
  have hcallL : IsTwin (TL.call 6 14 [.var 0, .var 1, .var 5, .var 6, .var 12, .var 13]) 14
      (fun ys m => ∃ A, ys = env13 W n k z0 z1 aE E.length aR aU us.length (us.length * W) A ++
          [((us.length * W : ℕ) : ℤ)] ∧ coQ13 F aE E aR tab o A m)
      (fun _ _ => encL l) (fun _ => CL * (n + E.length + o.length + 1) * (W + 1) ^ 2)
      (fun _ => max CL (TW5.argsLmax [.var 0, .var 1, .var 5, .var 6, .var 12, .var 13])) :=
    TW5.call (twin_ex 0 fun aO => hL W n (es.map Refined.LX.LE.e) o aE aO) _ rfl (by simp [Atom.WS]) _ (by
      rintro ys m - ⟨A, rfl, hF', hE', -, hO⟩
      refine ⟨A, ?_, hE', hO, (lletsOK_map_e es n).2 hF'.2.1, hF'.1, ?_⟩
      · simp [argVals, Atom.ev, hE, hol]
      · intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
        rw [List.mem_range] at hj
        have hW1 : 0 < W := hF'.1
        have hi : j / W < us.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
        refine ⟨?_, Nat.mod_lt _ hW1⟩
        have := hF'.2.2.2 (us.getD (j / W) 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        simpa using this)
  have hT2 := bindE .mul (.var 9) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) hcallL
    (fun A => by simp [Atom.ev, Op.app])
    (fun Z A m hQ hM => natAbs_lt_heap hM (by
      have := hQ.2.2.2.1; rw [encPr_length, hol] at this; omega))
  -- the renumbering
  have hPt : IsTwin TP 5 (fun xs m => F ∧ ∃ aL : ℕ, xs = [(aR : ℤ), (tab.length : ℤ), (k : ℤ), (aL : ℤ),
        (l.length : ℤ)] ∧ HeapAt m aR (encL tab) ∧ HeapAt m aL (encL l))
      (fun _ _ => encL (l.map (relocT tab k))) (fun _ => CP * (l.length + 1))
      (fun _ => (k + gs.length).size + CP) :=
    twin_imp wsP fun hF' => twin_ex 0 fun aL => hP tab k gs.length l aR aL (by
      intro t ht
      rw [hleq hF'.1, List.mem_flatMap] at ht
      obtain ⟨u, hu, ht⟩ := ht
      rw [htab, srcTab_length hF'.2.2.1]
      exact (wcirc_drop_WF hF'.1 (hwf hF'.2.1)).2 _ (hreg hF'.2.1 u (hF'.2.2.2 u hu)) t ht)
  have hcallP : IsTwin (TP.call 5 18 [.var 7, .var 17, .var 2, .var 15, .var 13]) 18
      (fun ys m => ∃ p : ℕ × ℕ, ys = env13 W n k z0 z1 aE E.length aR aU us.length (us.length * W) p.1 ++
          [((us.length * W : ℕ) : ℤ), ((p.2 + us.length * W : ℕ) : ℤ), (p.2 : ℤ)] ++ [((n * W : ℕ) : ℤ)] ++
          [((n * W + 2 : ℕ) : ℤ)] ∧ coQ16 F aR tab l p m)
      (fun _ _ => encL (l.map (relocT tab k))) (fun _ => CP * (l.length + 1))
      (fun _ => max ((k + gs.length).size + CP) (TW5.argsLmax [.var 7, .var 17, .var 2, .var 15, .var 13])) :=
    TW5.call hPt _ rfl (by simp [Atom.WS]) _ (by
      rintro ys m - ⟨p, rfl, hF', hT, hLp⟩
      refine ⟨hF', p.2, ?_, hT, hLp⟩
      simp [argVals, Atom.ev, htab, srcTab_length hF'.2.2.1, hll])
  have h17 := bindA .add (.var 16) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) hcallP
    (fun A => by simp [Atom.ev, Op.app])
    (fun Z A m hQ hM => natAbs_lt_heap hM (by
      have := hQ.2.1.1; rw [htab, encL, List.length_map, srcTab_length hQ.1.2.2.1] at this; omega))
  have h16 := bindA .mul (.var 1) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) h17
    (fun A => by simp [Atom.ev, Op.app])
    (fun Z A m hQ hM => natAbs_lt_heap hM (by
      have := hQ.2.1.1; rw [htab, encL, List.length_map, srcTab_length hQ.1.2.2.1] at this; omega))
  have hM2 := IsTwin.mat hT2 h16
    (fun ys m _ hp => by
      obtain ⟨A, hy, hF', -, hT, -⟩ := hp
      refine ⟨(A, ((coT2 TL).run ys m).heap.length), ?_, hF', heapAt_matMem (TW5.heapAt_run hT _ _) _,
        heapAt_matMem_new _ _ _⟩
      subst hy; simp [matEnv, encL, hll, coT2])
    (fun _ => CL * (n + E.length + o.length + 1) * (W + 1) ^ 2 + 1 + 7 * l.length +
      (CP * (l.length + 1) + 1 + 1) + 10) (fun _ => BF)
    (fun _ _ _ _ => by simp [encL])
    (fun ys m _ hp => by
      obtain ⟨A, -, hF', -⟩ := hp
      have hg := hcwle hF'.1 hF'.2.1
      have hs := Nat.size_le_size (Nat.add_le_add_left (show gs.length ≤
        (CL + 2 * CP + CW + 64) * (n + E.length + us.length + 1) * (W + 1) ^ 3 by
          rw [hCY]; exact le_trans hg (Nat.mul_le_mul_right _ (by omega))) k)
      refine ⟨max_le (by omega) (by simp [TW5.argsLmax, Atom.lmax]),
        max_le (by omega) (by simp [TW5.argsLmax, Atom.lmax])⟩)
  have hM1 := IsTwin.mat hA hM2
    (fun xs m _ hp => by
      obtain ⟨hx, hE', hT, -, hok, hW, hRl, hus⟩ := hp
      refine ⟨(prP.run xs m).heap.length, ?_, ⟨hW, hok, hRl, hus⟩, heapAt_matMem (TW5.heapAt_run hE' _ _) _,
        heapAt_matMem (TW5.heapAt_run hT _ _) _, heapAt_matMem_new _ _ _⟩
      subst hx; simp [matEnv, encPr_length, hol])
    (fun _ => (CL + 2 * CP + CW + 64) * (n + E.length + us.length + 1) * (W + 1) ^ 3) (fun _ => BF)
    (fun _ _ _ _ => by
      rw [encPr_length, hol, hll, hCY]
      have := co_arith CL CP CW (us.length * W) ((n + E.length + us.length * W + 1) * (W + 1) ^ 2) Y bN bX2 bY
      linarith)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  refine TW5.weaken hM1 (fun _ _ _ hp => hp) (fun xs m _ hp => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  obtain ⟨-, -, -, -, hok, hW, hRl, hus⟩ := hp
  show encL (l.map (relocT tab k)) = _
  rw [hleq hW, List.map_flatMap]
  congr 1
  refine List.flatMap_congr (fun u hu => ?_)
  rw [(comp_eq_reloc hRl (hwf hok)).2 _ (hreg hok u (hus u hu))]

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
