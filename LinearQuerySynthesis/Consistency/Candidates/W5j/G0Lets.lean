import LinearQuerySynthesis.Consistency.Candidates.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Mux
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0WF
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinIfaceDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinMat
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
set_option autoImplicit false

/-! Supporting definitions and lemmas (`env11`, `clQ`, `clB`, `clP`, `compLets_twin`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC





/-! ## The compiled let-program at a free wire -/

/-- The level-11 parameters after the copy: `[W, n, k, z0, z1, aE, |E|, aR, L, A + L, A]`, `L = 3c`. -/
abbrev env11 (W n k z0 z1 aE lE aR c A : ℕ) : List ℤ :=
  [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ), (lE : ℤ), (aR : ℤ), ((3 * c : ℕ) : ℤ),
    ((A + 3 * c : ℕ) : ℤ), (A : ℤ)]

/-- What the copy leaves: the facts, the heap length, the copy at `A` and the table at `aR`. -/
abbrev clQ (F : Prop) (aR : ℕ) (cw : List Gt) (tab : List ℕ) (A : ℕ) (m : Mem) : Prop :=
  F ∧ m.heap.length = A + 3 * cw.length ∧ HeapAt m A (encGtL cw) ∧ HeapAt m aR (encL tab)

/-- After the copy: `n W`, `n W + 2`, `A + 6`, `L / 3`, `L / 3 - 2`, then the renumbering. -/
def clB (TR : LProg) : LProg :=
  .bind .mul (.var 1) (.var 0) <| .bind .add (.var 11) (.lit 2) <| .bind .add (.var 10) (.lit 6) <|
    .bind .div (.var 8) (.lit 3) <| .bind .sub (.var 14) (.lit 2) <|
      TR.call 5 16 [.var 7, .var 12, .var 2, .var 13, .var 15]

def clP (TC TR : LProg) : LProg :=
  matP 8 (shiftP (TC.call 4 8 [.var 0, .var 1, .var 5, .var 6]) 8 1) (clB TR)


theorem compLets_twin : ∃ (T : LProg) (C : ℕ), ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp)
    (aE aR : ℕ),
    IsTwin T 8 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (srcTab n R z0 z1)) ∧
        LetsOK es n ∧ 1 ≤ W ∧ ∀ i < n, (R i).length = W)
      (fun _ _ => encGtL (SLC.comp W z0 z1 k R n (letsProg n es)).1)
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
      (fun _ => (k + C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2).size + C) := by
  obtain ⟨TC, CW, hC⟩ := wcircLets_twin
  obtain ⟨TR, CR, hR⟩ := reloc_twin
  have wsR : TR.WS 5 := (hR [] 0 0 [] 0 0 (by simp)).ws
  refine ⟨clP TC TR, 8 * CW + CR * CW + CR + 16, fun W n k z0 z1 R es aE aR => ?_⟩
  set E := TwinLX.encLEs (es.map Refined.LX.LE.e) with hE
  set cw := wcirc W n (letsProg n es) with hcw
  set gs := cw.drop 2 with hgs
  set tab := srcTab n R z0 z1 with htab
  have hcw2 : cw = Gt.const 0 :: Gt.const 1 :: gs := by simp [hgs, hcw, wcirc]
  have hcwl : cw.length = gs.length + 2 := by rw [hcw2]; rfl
  have hv : encGtL cw = [0, 0, 0, 0, 1, 0] ++ encGtL gs := by rw [hcw2]; rfl
  have hwf : LetsOK es n → WWF n (letsProg n es) := fun hok =>
    (letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun u hu => ⟨hu, rfl⟩)).1
  have hcwle : 1 ≤ W → LetsOK es n → 3 * cw.length ≤ CW * (n + E.length + 1) * (W + 1) ^ 2 := by
    intro hW hok
    have := out_le_work (hC W n es 0) (xs := [(W : ℤ), (n : ℤ), (0 : ℤ), (E.length : ℤ)])
      (m := ⟨[], E⟩) rfl ⟨rfl, heapAt_self E, hok, hW⟩
    rwa [length_encGtL] at this
  -- the renumbering of the copy, under the facts
  have hRt : IsTwin TR 5 (fun xs m => (1 ≤ W ∧ LetsOK es n ∧ ∀ i < n, (R i).length = W) ∧
        ∃ aG : ℕ, xs = [(aR : ℤ), (tab.length : ℤ), (k : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aR (encL tab) ∧ HeapAt m aG (encGtL gs))
      (fun _ _ => encGtL (gs.map (Gt.reloc (relocT tab k)))) (fun _ => CR * (gs.length + 1))
      (fun _ => (k + gs.length).size + CR) :=
    twin_imp wsR fun hF => twin_ex 0 fun aG => hR tab k gs.length gs aR aG (by
      rw [htab, srcTab_length hF.2.2]; exact (wcirc_drop_WF hF.1 (hwf hF.2.1)).1)
  have hcall : IsTwin (TR.call 5 16 [.var 7, .var 12, .var 2, .var 13, .var 15]) 16
      (fun ys m => ∃ A, ys = env11 W n k z0 z1 aE E.length aR cw.length A ++ [((n * W : ℕ) : ℤ)] ++
          [((n * W + 2 : ℕ) : ℤ)] ++ [((A + 6 : ℕ) : ℤ)] ++ [(cw.length : ℤ)] ++ [(gs.length : ℤ)] ∧
        clQ (1 ≤ W ∧ LetsOK es n ∧ ∀ i < n, (R i).length = W) aR cw tab A m)
      (fun _ _ => encGtL (gs.map (Gt.reloc (relocT tab k)))) (fun _ => CR * (gs.length + 1))
      (fun _ => max ((k + gs.length).size + CR) (TW5.argsLmax [.var 7, .var 12, .var 2, .var 13, .var 15])) :=
    TW5.call hRt _ rfl (by simp [Atom.WS]) _ (by
      rintro ys m - ⟨A, rfl, hF, -, hA, hT⟩
      refine ⟨hF, A + 6, ?_, hT, ?_⟩
      · simp [argVals, Atom.ev, htab, srcTab_length hF.2.2]
      · rw [hv] at hA; exact TW5.heapAt_drop hA)
  have h15 := bindE .sub (.var 14) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) hcall
    (fun A => by simp [Atom.ev, Op.app]; omega)
    (fun Z A m hQ hM => natAbs_lt_heap hM (by rw [hQ.2.1]; omega))
  have h14 := bindE .div (.var 8) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) h15
    (fun A => by simp [Atom.ev, Op.app])
    (fun Z A m hQ hM => natAbs_lt_heap hM (by rw [hQ.2.1]; omega))
  have h13 := bindE .add (.var 10) (.lit 6) (by simp [Atom.WS]) (by simp [Atom.WS]) h14
    (fun A => by simp [Atom.ev, Op.app])
    (fun Z A m hQ hM => natAbs_lt_heap hM (by rw [hQ.2.1]; omega))
  have h12 := bindE .add (.var 11) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) h13
    (fun A => by simp [Atom.ev, Op.app])
    (fun Z A m hQ hM => natAbs_lt_heap hM (by
      have := hQ.2.2.2.1; rw [htab, encL, List.length_map, srcTab_length hQ.1.2.2] at this; omega))
  have h11 := bindE .mul (.var 1) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) h12
    (fun A => by simp [Atom.ev, Op.app])
    (fun Z A m hQ hM => natAbs_lt_heap hM (by
      have := hQ.2.2.2.1; rw [htab, encL, List.length_map, srcTab_length hQ.1.2.2] at this; omega))
  have hT1 : IsTwin (TC.call 4 8 [.var 0, .var 1, .var 5, .var 6]) 8
      (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ), (E.length : ℤ), (aR : ℤ)] ∧
        HeapAt m aE E ∧ HeapAt m aR (encL tab) ∧ LetsOK es n ∧ 1 ≤ W ∧ ∀ i < n, (R i).length = W)
      (fun _ _ => encGtL cw) (fun _ => CW * (n + E.length + 1) * (W + 1) ^ 2)
      (fun _ => max CW (TW5.argsLmax [.var 0, .var 1, .var 5, .var 6])) :=
    TW5.call (hC W n es aE) _ rfl (by simp [Atom.WS]) _ (by
      rintro xs m - ⟨rfl, hE', -, hok, hW, -⟩
      exact ⟨by simp [argVals, Atom.ev, hE], hE', hok, hW⟩)
  have hM := IsTwin.mat hT1 h11
    (fun xs m _ hp => by
      obtain ⟨hx, -, hT, hok, hW, hRl⟩ := hp
      refine ⟨((TC.call 4 8 [.var 0, .var 1, .var 5, .var 6]).run xs m).heap.length, ?_, ⟨hW, hok, hRl⟩, ?_,
        heapAt_matMem_new _ _ _, heapAt_matMem (TW5.heapAt_run hT _ _) _⟩
      · subst hx; simp [matEnv, length_encGtL]
      · simp [matMem, length_encGtL])
    (fun _ => (8 * CW + CR * CW + CR + 16) * (n + E.length + 1) * (W + 1) ^ 2)
    (fun _ => (k + (8 * CW + CR * CW + CR + 16) * (n + E.length + 1) * (W + 1) ^ 2).size +
      (8 * CW + CR * CW + CR + 16))
    (fun xs m _ hp => by
      obtain ⟨-, -, -, hok, hW, -⟩ := hp
      have h3 := hcwle hW hok
      have hX : 1 ≤ (n + E.length + 1) * (W + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      simp only [length_encGtL]
      simp only [Nat.mul_assoc] at h3 ⊢
      generalize (n + E.length + 1) * (W + 1) ^ 2 = X at h3 hX ⊢
      have h4 : CR * (gs.length + 1) ≤ CR * (CW * X) := Nat.mul_le_mul_left _ (by omega)
      nlinarith [Nat.zero_le (CR * X)])
    (fun xs m _ hp => by
      obtain ⟨-, -, -, hok, hW, -⟩ := hp
      have h3 := hcwle hW hok
      have hg : gs.length ≤ (8 * CW + CR * CW + CR + 16) * (n + E.length + 1) * (W + 1) ^ 2 := by
        simp only [Nat.mul_assoc] at h3 ⊢
        generalize (n + E.length + 1) * (W + 1) ^ 2 = X at h3 ⊢
        nlinarith
      have hs := Nat.size_le_size (Nat.add_le_add_left hg k)
      refine ⟨max_le (by omega) (by simp [TW5.argsLmax, Atom.lmax]),
        max_le (by omega) (by simp [TW5.argsLmax, Atom.lmax])⟩)
  refine TW5.weaken hM (fun _ _ _ hp => hp) (fun xs m _ hp => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  obtain ⟨-, -, -, hok, -, hRl⟩ := hp
  rw [(comp_eq_reloc hRl (hwf hok)).1]

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
