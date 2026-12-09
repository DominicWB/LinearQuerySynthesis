import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bs.LayerProg
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.Kit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivMain

set_option autoImplicit false

/-!
# B3L: proof of `layer_twin`

* `rangeP_pt`, `repP_pt`, `resizeP_twin`: the three wire-list primitives.
* `pinsP_pt`: emits `encL (flat (width a) 3 (data d a z b0 F A k))` for every `k ≤ d` from `TabHeap`.
* `layer_core`: generic proof for any gate list `gs` with `g.Reads (3 * width a + gs.length)`.
* `layer_twin_of`: instantiates `layer_core` at `RecordTerminalPayload.code a Q B`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bs

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5al SLC TwinRC
open FrontTwin.DivZ RecordTerminalPayload RecordTerminalBatch RecordTerminalPort

/-! ## Wire-list primitives -/

theorem rangeP_pt {Q : Mem → Prop} (hS : StableM Q) (b0 W : ℕ) :
    PT rangeP [(b0 : ℤ), (W : ℤ)] Q (encL (List.range' b0 W)) (2 + 5 * W) (b0 + W).size := by
  unfold rangeP
  have hbody : ∀ l < W, PT (.bind .add (.var 0) (.var 2) (.out (.var 3)))
      ([(b0 : ℤ), (W : ℤ)] ++ [(l : ℤ)]) Q [((b0 + l : ℕ) : ℤ)] 3 (b0 + W).size := fun l hl =>
    pt_bind .add (.var 0) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((b0 + l : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
      (pt_mono (pt_eq (pt_out1 (.var 3) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl
        (by simp [Atom.lmax]))
      (fun Z _ hB _ _ _ _ => natAbs_size (B := b0 + W) (by omega) hB)
  have hloop := pt_loop (L := [(b0 : ℤ), (W : ℤ)]) (Q := Q) (.var 1) (by simp [Atom.WS]) rfl
    (C := W) (by simp [Atom.ev]) hS (body := .bind .add (.var 0) (.var 2) (.out (.var 3)))
    (by simp [LProg.WS, Atom.WS]) (fun l => [((b0 + l : ℕ) : ℤ)]) (fun _ => 3) (b0 + W).size hbody
  refine pt_mono (pt_eq hloop ?_) ?_ le_rfl
  · rw [flatMap_single, range'_eq_map]; simp [encL]
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

theorem repP_pt {Q : Mem → Prop} (hS : StableM Q) (z W : ℕ) :
    PT repP [(z : ℤ), (W : ℤ)] Q (encL (List.replicate W z)) (2 + 4 * W) 0 := by
  unfold repP
  have hloop := pt_loop (L := [(z : ℤ), (W : ℤ)]) (Q := Q) (.var 1) (by simp [Atom.WS]) rfl
    (C := W) (by simp [Atom.ev]) hS (body := .out (.var 0)) (by simp [LProg.WS, Atom.WS])
    (fun _ => [(z : ℤ)]) (fun _ => 2) 0
    (fun _ _ => pt_mono (pt_eq (pt_out1 (.var 0) (by simp [Atom.WS])) (by simp [Atom.ev]))
      le_rfl (by simp [Atom.lmax]))
  refine pt_mono (pt_eq hloop ?_) ?_ le_rfl
  · rw [flatMap_single]
    refine List.ext_getElem (by simp [encL]) fun i h1 h2 => ?_
    simp [encL]
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

theorem resizeP_twin (ws : List ℕ) (V a : ℕ) :
    IsTwin resizeP 3 (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => 12 * (V + 1)) (fun _ => 12) := by
  refine (IsTwin.loop (Kit.resizeStep_twin ws V a) (.var 2) (by simp [Atom.WS]) (fun _ => V) (fun _ => 10)
    ?_ ?_ ?_ ?_ (fun _ => 1) ?_).mono (fun _ _ _ h => h) ?_ ?_ ?_
  · rintro xs m _ ⟨rfl, -⟩; simp [Atom.ev]
  · rintro xs m i _ ⟨rfl, hH⟩ _; exact ⟨i, rfl, hH⟩
  · rintro xs m i _ ⟨rfl, hH⟩ _; exact ⟨rfl, TW5.heapAt_run hH _ _⟩
  · intro _ _ _ _ _ _; exact le_rfl
  · intro _ _ _ _ _ _; exact le_rfl
  · rintro xs m _ ⟨rfl, -⟩
    rw [Kit.resize_eq, Kit.flatMap_single]
    simp [encL]
  · intro _; show 2 + V * (10 + 2) ≤ 12 * (V + 1); omega
  · intro _; show 1 ≤ 12; omega

theorem ws_call_of_twin {T : LProg} {k' k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k' pre out W B) (args : List Atom) (hk : args.length = k')
    (hargs : ∀ a ∈ args, a.WS k) : (T.call k' k args).WS k :=
  (TW5.call h args hk hargs (fun _ _ => False) (fun _ _ _ hF => hF.elim)).ws

theorem pt_mat_k {k : ℕ} {L : List ℤ} (hk : L.length = k) {Q : Mem → Prop} {T body : LProg}
    {v o : List ℤ} {WT BT WB BB : ℕ} (hQ : HMono Q) (hT : PT T L Q v WT BT)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB BB) :
    PT (matP k (shiftP T k 1) body) L Q o (WT + 7 * v.length + WB + 10) (max BT BB) := by
  subst hk; exact pt_mat hQ hT hb

theorem pt_callP_k {k' k : ℕ} {T : LProg} {L L' : List ℤ} (hk' : L'.length = k') (hk : L.length = k)
    {Q Q' : Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT T L' Q' o W B) (args : List Atom) (ha : args.length = k')
    (hargs : ∀ a ∈ args, a.WS k) (hv : argVals L args = L') (hq : ∀ m, Q m → Q' m) :
    PT (T.call k' k args) L Q o W (max B (argsLmax args)) := by
  subst hk'; subst hk; exact pt_callP h args ha hargs hv hq

/-! ## Field pins for one label -/

/-- Argument list of `pinsP`. -/
abbrev pinEnv (d z b0 aF wF aA wA W k : ℕ) : List ℤ :=
  [(d : ℤ), (z : ℤ), (b0 : ℤ), (aF : ℤ), (wF : ℤ), (aA : ℤ), (wA : ℤ), (W : ℤ), (k : ℤ)]

theorem lt_cast_eq (k d : ℕ) :
    Op.lt.app (k : ℤ) (d : ℤ) = ((if k < d then 1 else 0 : ℕ) : ℤ) := by
  simp only [Op.app]; split_ifs with h1 h2 h2 <;> push_cast at * <;> omega

theorem pin0P_pt (a d z b0 aF wF aA wA k : ℕ) (F A : ℕ → List ℕ) (hk : k ≤ d) :
    PT pin0P (pinEnv d z b0 aF wF aA wA (width a) k) (TabHeap d F A aF wF aA wA)
      (encL (data d a z b0 F A k 0)) (12 * width a + 14) 12 := by
  unfold pin0P
  have h1 : PT (resizeP.call 3 11 [.var 10, .var 4, .var 7])
      (pinEnv d z b0 aF wF aA wA (width a) k ++ [((k * wF : ℕ) : ℤ)] ++ [((aF + k * wF : ℕ) : ℤ)])
      (TabHeap d F A aF wF aA wA) (encL (data d a z b0 F A k 0)) (12 * (width a + 1)) 12 := by
    refine pt_mono (pt_call
      (L := pinEnv d z b0 aF wF aA wA (width a) k ++ [((k * wF : ℕ) : ℤ)] ++ [((aF + k * wF : ℕ) : ℤ)])
      (Q := TabHeap d F A aF wF aA wA) (resizeP_twin (F k) (width a) (aF + k * wF))
      [.var 10, .var 4, .var 7] rfl (by simp [Atom.WS])
      (fun m hT => ⟨by simp [argVals, Atom.ev, hT.2.2.1 k hk], heapAt_encFT_row hT hk⟩)
      (fun _ _ => by simp [data])) le_rfl ?_
    simp [argsLmax, Atom.lmax]
  have h2 := pt_bind .add (.var 3) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((aF + k * wF : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) h1
    (fun Z m _ _ hM hT _ => by
      have hF := tabHeap_F_le hT
      have hkw : k * wF ≤ (d + 1) * wF := Nat.mul_le_mul_right wF (by omega)
      have hlen := hM.2.2.2
      simp only [Int.natAbs_natCast]; omega)
  have h3 := pt_bind .mul (.var 8) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((k * wF : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) h2
    (fun Z m _ _ hM hT _ => by
      have hF := tabHeap_F_le hT
      have hkw : k * wF ≤ (d + 1) * wF := Nat.mul_le_mul_right wF (by omega)
      have hlen := hM.2.2.2
      simp only [Int.natAbs_natCast]; omega)
  exact pt_mono h3 (by omega) le_rfl

theorem pin1P_pt (a d z b0 aF wF aA wA k : ℕ) (F A : ℕ → List ℕ) :
    PT pin1P (pinEnv d z b0 aF wF aA wA (width a) k) (TabHeap d F A aF wF aA wA)
      (encL (data d a z b0 F A k 1)) (12 * width a + 17) ((b0 + width a).size + 12) := by
  unfold pin1P
  have hS := (hmono_tabHeap d F A aF wF aA wA).stableM
  have hwsT : (LProg.bind .add (.var 8) (.lit 1) (.bind .mul (.var 10) (.var 4)
      (.bind .add (.var 3) (.var 11) (resizeP.call 3 13 [.var 12, .var 4, .var 7])))).WS 10 := by
    refine ⟨by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS],
      by simp [Atom.WS], by simp [Atom.WS], ?_⟩
    exact ws_call_of_twin (resizeP_twin [] 0 0) _ rfl (by simp [Atom.WS])
  have hwsF : (rangeP.call 2 10 [.var 2, .var 7]).WS 10 :=
    ws_call_of_twin (rangeP_pt hS 0 0) _ rfl (by simp [Atom.WS])
  have hite : PT (.ite (.var 9)
        (.bind .add (.var 8) (.lit 1) (.bind .mul (.var 10) (.var 4)
          (.bind .add (.var 3) (.var 11) (resizeP.call 3 13 [.var 12, .var 4, .var 7]))))
        (rangeP.call 2 10 [.var 2, .var 7]))
      (pinEnv d z b0 aF wF aA wA (width a) k ++ [((if k < d then 1 else 0 : ℕ) : ℤ)])
      (TabHeap d F A aF wF aA wA) (encL (data d a z b0 F A k 1))
      (12 * width a + 16) ((b0 + width a).size + 12) := by
    by_cases hlt : k < d
    · have h1 : PT (resizeP.call 3 13 [.var 12, .var 4, .var 7])
          (pinEnv d z b0 aF wF aA wA (width a) k ++ [((if k < d then 1 else 0 : ℕ) : ℤ)] ++
            [((k + 1 : ℕ) : ℤ)] ++ [(((k + 1) * wF : ℕ) : ℤ)] ++ [((aF + (k + 1) * wF : ℕ) : ℤ)])
          (TabHeap d F A aF wF aA wA) (encL (data d a z b0 F A k 1)) (12 * (width a + 1)) 12 := by
        refine pt_mono (pt_call
          (L := pinEnv d z b0 aF wF aA wA (width a) k ++ [((if k < d then 1 else 0 : ℕ) : ℤ)] ++
            [((k + 1 : ℕ) : ℤ)] ++ [(((k + 1) * wF : ℕ) : ℤ)] ++ [((aF + (k + 1) * wF : ℕ) : ℤ)])
          (Q := TabHeap d F A aF wF aA wA) (resizeP_twin (F (k + 1)) (width a) (aF + (k + 1) * wF))
          [.var 12, .var 4, .var 7] rfl (by simp [Atom.WS])
          (fun m hT => ⟨by simp [argVals, Atom.ev, hT.2.2.1 (k + 1) (by omega)],
            heapAt_encFT_row hT (by omega)⟩)
          (fun _ _ => by simp [data, hlt])) le_rfl ?_
        simp [argsLmax, Atom.lmax]
      have h2 := pt_bind .add (.var 3) (.var 11) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((aF + (k + 1) * wF : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) h1
        (fun Z m _ _ hM hT _ => by
          have hF := tabHeap_F_le hT
          have hkw : (k + 1) * wF ≤ (d + 1) * wF := Nat.mul_le_mul_right wF (by omega)
          have hlen := hM.2.2.2
          simp only [Int.natAbs_natCast]; omega)
      have h3 := pt_bind .mul (.var 10) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (((k + 1) * wF : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) h2
        (fun Z m _ _ hM hT _ => by
          have hF := tabHeap_F_le hT
          have hkw : (k + 1) * wF ≤ (d + 1) * wF := Nat.mul_le_mul_right wF (by omega)
          have hlen := hM.2.2.2
          simp only [Int.natAbs_natCast]; omega)
      have h4 := pt_bind .add (.var 8) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((k + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) h3
        (fun Z _ _ hE _ _ _ => natAbs_le_env hE (x := d) (by simp) (by omega))
      refine pt_mono (pt_iteT (.var 9) (by simp [Atom.WS]) (by simp [Atom.ev, hlt]) h4 hwsF)
        (by omega) (by omega)
    · have hf := pt_callP
        (L := pinEnv d z b0 aF wF aA wA (width a) k ++ [((if k < d then 1 else 0 : ℕ) : ℤ)])
        (rangeP_pt hS b0 (width a)) [.var 2, .var 7] rfl (by simp [Atom.WS])
        (by simp [argVals, Atom.ev]) (fun _ h => h)
      refine pt_mono (pt_iteF (.var 9) (by simp [Atom.WS]) (by simp [Atom.ev, hlt])
        (pt_eq hf (by simp [data, hlt])) hwsT) (by omega) ?_
      simp [argsLmax, Atom.lmax]
  refine pt_mono (pt_bind .lt (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((if k < d then 1 else 0 : ℕ) : ℤ)) (by simpa [Atom.ev] using lt_cast_eq k d) hite
    (fun Z _ hB _ _ _ _ => by
      split_ifs
      · simp; omega
      · simp)) (by omega) le_rfl

theorem pin2P_pt (a d z b0 aF wF aA wA k : ℕ) (F A : ℕ → List ℕ) :
    PT pin2P (pinEnv d z b0 aF wF aA wA (width a) k) (TabHeap d F A aF wF aA wA)
      (encL (data d a z b0 F A k 2)) (12 * width a + 16) 12 := by
  unfold pin2P
  have hS := (hmono_tabHeap d F A aF wF aA wA).stableM
  have hwsT : (LProg.bind .mul (.var 8) (.var 6)
      (.bind .add (.var 5) (.var 10) (resizeP.call 3 12 [.var 11, .var 6, .var 7]))).WS 10 := by
    refine ⟨by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS], ?_⟩
    exact ws_call_of_twin (resizeP_twin [] 0 0) _ rfl (by simp [Atom.WS])
  have hwsF : (repP.call 2 10 [.var 1, .var 7]).WS 10 :=
    ws_call_of_twin (repP_pt hS 0 0) _ rfl (by simp [Atom.WS])
  have hite : PT (.ite (.var 9)
        (.bind .mul (.var 8) (.var 6)
          (.bind .add (.var 5) (.var 10) (resizeP.call 3 12 [.var 11, .var 6, .var 7])))
        (repP.call 2 10 [.var 1, .var 7]))
      (pinEnv d z b0 aF wF aA wA (width a) k ++ [((if k < d then 1 else 0 : ℕ) : ℤ)])
      (TabHeap d F A aF wF aA wA) (encL (data d a z b0 F A k 2))
      (12 * width a + 15) 12 := by
    by_cases hlt : k < d
    · have h1 : PT (resizeP.call 3 12 [.var 11, .var 6, .var 7])
          (pinEnv d z b0 aF wF aA wA (width a) k ++ [((if k < d then 1 else 0 : ℕ) : ℤ)] ++
            [((k * wA : ℕ) : ℤ)] ++ [((aA + k * wA : ℕ) : ℤ)])
          (TabHeap d F A aF wF aA wA) (encL (data d a z b0 F A k 2)) (12 * (width a + 1)) 12 := by
        refine pt_mono (pt_call
          (L := pinEnv d z b0 aF wF aA wA (width a) k ++ [((if k < d then 1 else 0 : ℕ) : ℤ)] ++
            [((k * wA : ℕ) : ℤ)] ++ [((aA + k * wA : ℕ) : ℤ)])
          (Q := TabHeap d F A aF wF aA wA) (resizeP_twin (A k) (width a) (aA + k * wA))
          [.var 11, .var 6, .var 7] rfl (by simp [Atom.WS])
          (fun m hT => ⟨by simp [argVals, Atom.ev, hT.2.2.2 k hlt], heapAt_encAT_row hT hlt⟩)
          (fun _ _ => by simp [data, hlt])) le_rfl ?_
        simp [argsLmax, Atom.lmax]
      have h2 := pt_bind .add (.var 5) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((aA + k * wA : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) h1
        (fun Z m _ _ hM hT _ => by
          have hA := tabHeap_A_le hT
          have hkw : k * wA ≤ d * wA := Nat.mul_le_mul_right wA (by omega)
          have hlen := hM.2.2.2
          simp only [Int.natAbs_natCast]; omega)
      have h3 := pt_bind .mul (.var 8) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((k * wA : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) h2
        (fun Z m _ _ hM hT _ => by
          have hA := tabHeap_A_le hT
          have hkw : k * wA ≤ d * wA := Nat.mul_le_mul_right wA (by omega)
          have hlen := hM.2.2.2
          simp only [Int.natAbs_natCast]; omega)
      refine pt_mono (pt_iteT (.var 9) (by simp [Atom.WS]) (by simp [Atom.ev, hlt]) h3 hwsF)
        (by omega) le_rfl
    · have hf := pt_callP
        (L := pinEnv d z b0 aF wF aA wA (width a) k ++ [((if k < d then 1 else 0 : ℕ) : ℤ)])
        (repP_pt hS z (width a)) [.var 1, .var 7] rfl (by simp [Atom.WS])
        (by simp [argVals, Atom.ev]) (fun _ h => h)
      refine pt_mono (pt_iteF (.var 9) (by simp [Atom.WS]) (by simp [Atom.ev, hlt])
        (pt_eq hf (by simp [data, hlt])) hwsT) (by omega) ?_
      simp [argsLmax, Atom.lmax]
  refine pt_mono (pt_bind .lt (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((if k < d then 1 else 0 : ℕ) : ℤ)) (by simpa [Atom.ev] using lt_cast_eq k d) hite
    (fun Z _ hB _ _ _ _ => by
      split_ifs
      · simp; omega
      · simp)) (by omega) le_rfl

theorem pinsP_pt (a d z b0 aF wF aA wA k : ℕ) (F A : ℕ → List ℕ) (hk : k ≤ d) :
    PT pinsP (pinEnv d z b0 aF wF aA wA (width a) k) (TabHeap d F A aF wF aA wA)
      (encL (flat (width a) 3 (data d a z b0 F A k))) (36 * width a + 47) ((b0 + width a).size + 12) := by
  have hS := (hmono_tabHeap d F A aF wF aA wA).stableM
  have h0 := pin0P_pt a d z b0 aF wF aA wA k F A hk
  have h1 := pin1P_pt a d z b0 aF wF aA wA k F A
  have h2 := pin2P_pt a d z b0 aF wF aA wA k F A
  refine pt_mono (pt_eq (pt_seq hS h0 (pt_seq hS h1 h2)) ?_) (by omega) (by omega)
  rw [flat_three_eq (width a) (data d a z b0 F A k) (data_length ..) (data_length ..) (data_length ..)]
  simp [encL, List.append_assoc]

/-! ## Environment evaluation lemmas (on plain `ℕ` values) -/

/-- Transparent 11-element list equal to `layArgs` so `.length` reduces to `11` instantly. -/
abbrev layL (a d Q B z b b0 aF wF aA wA : ℕ) : List ℤ :=
  [(a : ℤ), (d : ℤ), (Q : ℤ), (B : ℤ), (z : ℤ), (b : ℤ), (b0 : ℤ), (aF : ℤ), (wF : ℤ), (aA : ℤ), (wA : ℤ)]

/-- Environment after the four preamble binds of `layerP` (length 15). -/
abbrev lPre (a d Q B z b b0 aF wF aA wA W : ℕ) : List ℤ :=
  layL a d Q B z b b0 aF wF aA wA ++ [((1000 * a : ℕ) : ℤ)] ++ [(W : ℤ)] ++
    [((3 * W : ℕ) : ℤ)] ++ [((d + 1 : ℕ) : ℤ)]

/-- Environment right before the loop of `layerP` (length 21). -/
abbrev lLoopEnv (a d Q B z b b0 aF wF aA wA W nG aG : ℕ) : List ℤ :=
  eMat (lPre a d Q B z b b0 aF wF aA wA W) (nG * 3) aG ++ [(nG : ℤ)] ++
    [((3 * W + nG : ℕ) : ℤ)] ++ [((3 * W + nG + 1 : ℕ) : ℤ)]

theorem argVals_pay (a d Q B z b b0 aF wF aA wA W : ℕ) :
    argVals (lPre a d Q B z b b0 aF wF aA wA W) [.var 0, .var 2, .var 3] =
      [(a : ℤ), (Q : ℤ), (B : ℤ)] := by
  simp [argVals, Atom.ev, lPre]

theorem argVals_pins (a d Q B z b b0 aF wF aA wA W nG aG k kc bk : ℕ) :
    argVals (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)] ++ [(kc : ℤ)] ++ [(bk : ℤ)])
      [.var 1, .var 4, .var 6, .var 7, .var 8, .var 9, .var 10, .var 12, .var 21] =
      pinEnv d z b0 aF wF aA wA W k := by
  simp [argVals, Atom.ev, lLoopEnv, eMat, lPre, pinEnv]

theorem argVals_lk (a d Q B z b b0 aF wF aA wA W nG aG k kc bk pLen aP : ℕ) :
    argVals (eMat (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)] ++ [(kc : ℤ)] ++ [(bk : ℤ)]) pLen aP)
      [.var 23, .var 26, .var 24, .var 17, .var 18] =
      [(bk : ℤ), (aP : ℤ), (pLen : ℤ), (aG : ℤ), (nG : ℤ)] := by
  simp [argVals, Atom.ev, eMat, lLoopEnv, lPre]

theorem ev_step_mul (a d Q B z b b0 aF wF aA wA W nG aG k : ℕ) :
    Op.mul.app ((Atom.var 21).ev (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)]))
      ((Atom.var 20).ev (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)])) =
      ((k * (3 * W + nG + 1) : ℕ) : ℤ) := by
  simp [Atom.ev, Op.app, lLoopEnv, eMat, lPre]

theorem ev_step_add (a d Q B z b b0 aF wF aA wA W nG aG k kc : ℕ) :
    Op.add.app ((Atom.var 5).ev (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)] ++ [(kc : ℤ)]))
      ((Atom.var 22).ev (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)] ++ [(kc : ℤ)])) =
      ((b + kc : ℕ) : ℤ) := by
  simp [Atom.ev, Op.app, lLoopEnv, eMat, lPre]

theorem ev_loop_cnt (a d Q B z b b0 aF wF aA wA W nG aG : ℕ) :
    ((Atom.var 14).ev (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG)).toNat = d + 1 := by
  simp [Atom.ev, lLoopEnv, eMat, lPre]

theorem ev_after_div (a d Q B z b b0 aF wF aA wA W nG aG : ℕ) :
    Op.div.app ((Atom.var 15).ev (eMat (lPre a d Q B z b b0 aF wF aA wA W) (nG * 3) aG))
      ((Atom.lit 3).ev (eMat (lPre a d Q B z b b0 aF wF aA wA W) (nG * 3) aG)) = (nG : ℤ) := by
  simp [Atom.ev, Op.app, eMat, lPre]

theorem ev_after_add1 (a d Q B z b b0 aF wF aA wA W nG aG : ℕ) :
    Op.add.app ((Atom.var 13).ev (eMat (lPre a d Q B z b b0 aF wF aA wA W) (nG * 3) aG ++ [(nG : ℤ)]))
      ((Atom.var 18).ev (eMat (lPre a d Q B z b b0 aF wF aA wA W) (nG * 3) aG ++ [(nG : ℤ)])) =
      ((3 * W + nG : ℕ) : ℤ) := by
  simp [Atom.ev, Op.app, eMat, lPre]

theorem ev_after_add2 (a d Q B z b b0 aF wF aA wA W nG aG : ℕ) :
    Op.add.app ((Atom.var 19).ev (eMat (lPre a d Q B z b b0 aF wF aA wA W) (nG * 3) aG ++ [(nG : ℤ)] ++
        [((3 * W + nG : ℕ) : ℤ)]))
      ((Atom.lit 1).ev (eMat (lPre a d Q B z b b0 aF wF aA wA W) (nG * 3) aG ++ [(nG : ℤ)] ++
        [((3 * W + nG : ℕ) : ℤ)])) = ((3 * W + nG + 1 : ℕ) : ℤ) := by
  simp [Atom.ev, Op.app, eMat, lPre]

/-! ## One step of the layer loop -/

theorem layerStep_pt {TLK : LProg} {C1 C2 : ℕ}
    (a d Q B z b b0 aF wF aA wA : ℕ) (F A : ℕ → List ℕ) (gs : List Gt)
    (hLK : ∀ (bk top : ℕ) (pins : List ℕ) (aP aG : ℕ), (∀ g ∈ gs, g.Reads top) →
      IsTwin TLK 5 (fun xs m => xs = [(bk : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link bk pins gs))
        (fun _ => C2 * (pins.length + gs.length + 1)) (fun _ => (bk + top).size + C2))
    (hreads : ∀ g ∈ gs, g.Reads (3 * width a + gs.length))
    (hnG_le : gs.length ≤ C1 * (a + 1) ^ 2)
    (aG k : ℕ) (hk : k < d + 1) :
    let c := 70000 + 25 * C1 + C2 * (3001 + C1) + C1 + C2 + 20
    let W := width a
    let nG := gs.length
    let cst := 3 * W + nG + 1
    let M := b + b0 + Q + B + c * (d + 1) * (a + 1) ^ 2
    PT (layerStepP TLK)
      (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)])
      (fun m => TabHeap d F A aF wF aA wA m ∧ HeapAt m aG (encGtL gs))
      (encGtL (WiredProduct.link (b + k * cst) (flat W 3 (data d a z b0 F A k)) gs))
      (60000 * (a + 1) + C2 * (3 * W + nG + 1)) (M.size + c) := by
  intro c W nG cst M
  have hc : c = 70000 + 25 * C1 + C2 * (3001 + C1) + C1 + C2 + 20 := rfl
  let Bl := M.size + c
  let TH := TabHeap d F A aF wF aA wA
  let G := encGtL gs
  have hWle : W ≤ 1000 * (a + 1) := by dsimp only [W]; rw [W5bq.width_eq]; omega
  have hA2 : a + 1 ≤ (a + 1) ^ 2 := by nlinarith
  have h1A2 : 1 ≤ (a + 1) ^ 2 := by nlinarith
  have h3W_le : 3 * W ≤ 3000 * (a + 1) ^ 2 := by nlinarith
  have hcost_le : cst ≤ (3001 + C1) * (a + 1) ^ 2 := by dsimp only [cst]; nlinarith
  have hdcost_le : (d + 1) * cst ≤ (3001 + C1) * (d + 1) * (a + 1) ^ 2 := by
    calc (d + 1) * cst ≤ (d + 1) * ((3001 + C1) * (a + 1) ^ 2) := Nat.mul_le_mul_left _ hcost_le
      _ = (3001 + C1) * (d + 1) * (a + 1) ^ 2 := by ring
  have hc_ge : 3001 + C1 ≤ c := by rw [hc]; omega
  have hfit_le : ∀ {y : ℕ}, y ≤ M → ∀ Z, Bl ≤ Z → ((y : ℕ) : ℤ).natAbs < 2 ^ Z := fun hy Z hZ =>
    natAbs_size hy (by dsimp only [Bl] at hZ; omega)
  let bk := b + k * cst
  let pins := flat W 3 (data d a z b0 F A k)
  have hplen : pins.length = 3 * W := List.length_ofFn
  have hpl : (encL pins).length = 3 * W := by simp only [encL, List.length_map, hplen]
  have hlk_pt : ∀ aP : ℕ,
      PT (TLK.call 5 27 [.var 23, .var 26, .var 24, .var 17, .var 18])
        (eMat (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)] ++
          [((k * cst : ℕ) : ℤ)] ++ [(bk : ℤ)]) (encL pins).length aP)
        (fun m => (TH m ∧ HeapAt m aG G) ∧ HeapAt m aP (encL pins))
        (encGtL (WiredProduct.link bk pins gs))
        (C2 * (pins.length + nG + 1)) Bl := fun aP => by
    refine pt_mono (pt_call
      (L := eMat (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)] ++
        [((k * cst : ℕ) : ℤ)] ++ [(bk : ℤ)]) (encL pins).length aP)
      (Q := fun m => (TH m ∧ HeapAt m aG G) ∧ HeapAt m aP (encL pins))
      (hLK bk (3 * W + nG) pins aP aG hreads)
      [.var 23, .var 26, .var 24, .var 17, .var 18] rfl (by simp [Atom.WS])
      (fun m hq => ⟨by rw [argVals_lk, hpl, hplen], hq.2, hq.1.2⟩)
      (fun _ _ => rfl)) le_rfl ?_
    have hsz : (bk + (3 * W + nG)).size ≤ M.size := by
      apply Nat.size_le_size
      have hkc : (k + 1) * cst ≤ (d + 1) * cst := Nat.mul_le_mul_right cst hk
      have hkc' : k * cst + cst ≤ (d + 1) * cst := by rwa [Nat.add_mul, one_mul] at hkc
      have h3le : 3 * W + nG ≤ cst := by dsimp only [cst]; omega
      have h2 : (3001 + C1) * (d + 1) * (a + 1) ^ 2 ≤ c * (d + 1) * (a + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc_ge)
      have hbk1 : bk + (3 * W + nG) ≤ b + (d + 1) * cst := by dsimp only [bk]; omega
      dsimp only [M]; omega
    simp only [argsLmax, Atom.lmax, List.map, List.foldr, Nat.max_zero]
    dsimp only [Bl]; rw [hc]; omega
  have hcall_p :
      PT (pinsP.call 9 24 [.var 1, .var 4, .var 6, .var 7, .var 8, .var 9, .var 10, .var 12, .var 21])
        (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)] ++
          [((k * cst : ℕ) : ℤ)] ++ [(bk : ℤ)])
        (fun m => TH m ∧ HeapAt m aG G)
        (encL pins) (36 * W + 47) (max ((b0 + W).size + 12) (argsLmax [.var 1, .var 4, .var 6, .var 7, .var 8, .var 9, .var 10, .var 12, .var 21])) :=
    pt_callP_k (k' := 9) (k := 24) rfl rfl
      (pinsP_pt a d z b0 aF wF aA wA k F A (by omega))
      [.var 1, .var 4, .var 6, .var 7, .var 8, .var 9, .var 10, .var 12, .var 21] rfl
      (by simp [Atom.WS])
      (argVals_pins a d Q B z b b0 aF wF aA wA W nG aG k (k * cst) bk)
      (fun _ h => h.1)
  have hmat_p :
      PT (matP 24 (shiftP (pinsP.call 9 24 [.var 1, .var 4, .var 6, .var 7, .var 8, .var 9, .var 10, .var 12, .var 21]) 24 1)
          (TLK.call 5 27 [.var 23, .var 26, .var 24, .var 17, .var 18]))
        (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)] ++
          [((k * cst : ℕ) : ℤ)] ++ [(bk : ℤ)])
        (fun m => TH m ∧ HeapAt m aG G)
        (encGtL (WiredProduct.link bk pins gs))
        (36 * W + 47 + 7 * (encL pins).length + C2 * (pins.length + nG + 1) + 10) Bl := by
    refine pt_mono (pt_mat_k (k := 24) rfl
      (hmono_and (hmono_tabHeap d F A aF wF aA wA) (hmono_heapAt aG G))
      hcall_p hlk_pt) le_rfl ?_
    have hsz : (b0 + W).size ≤ M.size := by
      apply Nat.size_le_size
      have hDA2 : (a + 1) ^ 2 ≤ (d + 1) * (a + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      have hW_da : W ≤ 1000 * ((d + 1) * (a + 1) ^ 2) := by
        calc W ≤ 1000 * (a + 1) := hWle
          _ ≤ 1000 * (a + 1) ^ 2 := Nat.mul_le_mul_left _ hA2
          _ ≤ 1000 * ((d + 1) * (a + 1) ^ 2) := Nat.mul_le_mul_left _ hDA2
      have h70 : 70000 * ((d + 1) * (a + 1) ^ 2) ≤ c * (d + 1) * (a + 1) ^ 2 := by
        have : 70000 ≤ c := by rw [hc]; omega
        calc 70000 * ((d + 1) * (a + 1) ^ 2) = 70000 * (d + 1) * (a + 1) ^ 2 := by ring
          _ ≤ c * (d + 1) * (a + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      dsimp only [M]; omega
    simp only [argsLmax, Atom.lmax, List.map, List.foldr, Nat.max_zero]
    dsimp only [Bl]; rw [hc]; omega
  have hbk_le : bk ≤ M := by
    have hkc : k * cst ≤ (d + 1) * cst := Nat.mul_le_mul_right cst (by omega)
    have h2 : (3001 + C1) * (d + 1) * (a + 1) ^ 2 ≤ c * (d + 1) * (a + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc_ge)
    dsimp only [bk, M]; omega
  have hbind : PT (layerStepP TLK)
      (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)])
      (fun m => TH m ∧ HeapAt m aG G)
      (encGtL (WiredProduct.link bk pins gs))
      (1 + (1 + (36 * W + 47 + 7 * (encL pins).length + C2 * (pins.length + nG + 1) + 10))) Bl := by
    unfold layerStepP
    exact pt_bind .mul (.var 21) (.var 20) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((k * cst : ℕ) : ℤ))
      (ev_step_mul a d Q B z b b0 aF wF aA wA W nG aG k)
      (pt_bind .add (.var 5) (.var 22) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (bk : ℤ))
        (ev_step_add a d Q B z b b0 aF wF aA wA W nG aG k (k * cst))
        hmat_p
        (fun Z _ hB _ _ _ _ => hfit_le hbk_le Z hB))
      (fun Z _ hB _ _ _ _ => hfit_le (by dsimp only [bk] at hbk_le; omega) Z hB)
  exact pt_mono hbind (by rw [hpl, hplen]; omega) le_rfl

/-! ## Generic layer core (abstract `gs : List Gt`, no `code` unfolding) -/

theorem layer_core {TPAY TLK : LProg} {C1 C2 : ℕ}
    (a d Q B z b b0 aF wF aA wA : ℕ) (F A : ℕ → List ℕ)
    (gs : List Gt)
    (hPAY : IsTwin TPAY 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
      (fun _ _ => encGtL gs) (fun _ => C1 * (a + 1) ^ 2) (fun _ => (Q + B + a + 2).size + C1))
    (hLK : ∀ (bk top : ℕ) (pins : List ℕ) (aP aG : ℕ), (∀ g ∈ gs, g.Reads top) →
      IsTwin TLK 5 (fun xs m => xs = [(bk : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link bk pins gs))
        (fun _ => C2 * (pins.length + gs.length + 1)) (fun _ => (bk + top).size + C2))
    (hreads : ∀ g ∈ gs, g.Reads (3 * width a + gs.length)) :
    let c := 70000 + 25 * C1 + C2 * (3001 + C1) + C1 + C2 + 20
    IsTwin (layerP TPAY TLK) 11
      (fun xs m => xs = layArgs a d Q B z b b0 aF wF aA wA ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => (List.range (d + 1)).flatMap fun k =>
        encGtL (WiredProduct.link (b + k * (3 * width a + gs.length + 1))
          (flat (width a) 3 (data d a z b0 F A k)) gs))
      (fun _ => c * (d + 1) * (a + 1) ^ 2)
      (fun _ => (b + b0 + Q + B + c * (d + 1) * (a + 1) ^ 2).size + c) := by
  intro c
  have hc : c = 70000 + 25 * C1 + C2 * (3001 + C1) + C1 + C2 + 20 := rfl
  let W := width a
  let nG := gs.length
  let G := encGtL gs
  let cst := 3 * W + nG + 1
  let M := b + b0 + Q + B + c * (d + 1) * (a + 1) ^ 2
  let Bl := M.size + c
  let TH := TabHeap d F A aF wF aA wA
  have hGl : G.length = nG * 3 := encGtL_length gs
  have hWle : W ≤ 1000 * (a + 1) := by dsimp only [W]; rw [W5bq.width_eq]; omega
  have hA1 : 1 ≤ a + 1 := by omega
  have hA2 : a + 1 ≤ (a + 1) ^ 2 := by nlinarith
  have h1A2 : 1 ≤ (a + 1) ^ 2 := by nlinarith
  have hDA2 : (a + 1) ^ 2 ≤ (d + 1) * (a + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hGw : G.length ≤ C1 * (a + 1) ^ 2 :=
    out_le_work hPAY (xs := [(a : ℤ), (Q : ℤ), (B : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  have hnG_le : nG ≤ C1 * (a + 1) ^ 2 := by omega
  have h3W_le : 3 * W ≤ 3000 * (a + 1) ^ 2 := by nlinarith
  have hcost_le : cst ≤ (3001 + C1) * (a + 1) ^ 2 := by dsimp only [cst]; nlinarith
  have hdcost_le : (d + 1) * cst ≤ (3001 + C1) * (d + 1) * (a + 1) ^ 2 := by
    calc (d + 1) * cst ≤ (d + 1) * ((3001 + C1) * (a + 1) ^ 2) := Nat.mul_le_mul_left _ hcost_le
      _ = (3001 + C1) * (d + 1) * (a + 1) ^ 2 := by ring
  have hc_ge : 3001 + C1 ≤ c := by rw [hc]; omega
  have hfit_le : ∀ {y : ℕ}, y ≤ M → ∀ Z, Bl ≤ Z → ((y : ℕ) : ℤ).natAbs < 2 ^ Z := fun hy Z hZ =>
    natAbs_size hy (by dsimp only [Bl] at hZ; omega)
  have hstep : ∀ aG k : ℕ, k < d + 1 →
      PT (layerStepP TLK)
        (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG ++ [(k : ℤ)])
        (fun m => TH m ∧ HeapAt m aG G)
        (encGtL (WiredProduct.link (b + k * cst) (flat W 3 (data d a z b0 F A k)) gs))
        (60000 * (a + 1) + C2 * (3 * W + nG + 1)) Bl :=
    fun aG k hk => layerStep_pt (C1 := C1) a d Q B z b b0 aF wF aA wA F A gs hLK hreads hnG_le aG k hk
  have hWS_step : (layerStepP TLK).WS 22 := (hstep 0 0 (Nat.succ_pos d)).ws
  -- loop over k = 0..d
  have hloop : ∀ aG : ℕ,
      PT (.loop (.var 14) (layerStepP TLK))
        (lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG)
        (fun m => TH m ∧ HeapAt m aG G)
        ((List.range (d + 1)).flatMap fun k =>
          encGtL (WiredProduct.link (b + k * cst) (flat W 3 (data d a z b0 F A k)) gs))
        (2 + (d + 1) * (60000 * (a + 1) + C2 * (3 * W + nG + 1) + 2)) Bl := fun aG => by
    have hl := pt_loop (L := lLoopEnv a d Q B z b b0 aF wF aA wA W nG aG)
      (Q := fun m => TH m ∧ HeapAt m aG G) (.var 14) (by simp [Atom.WS]) rfl (C := d + 1)
      (ev_loop_cnt a d Q B z b b0 aF wF aA wA W nG aG)
      (hmono_and (hmono_tabHeap d F A aF wF aA wA) (hmono_heapAt aG G)).stableM
      hWS_step
      (fun k => encGtL (WiredProduct.link (b + k * cst) (flat W 3 (data d a z b0 F A k)) gs))
      (fun _ => 60000 * (a + 1) + C2 * (3 * W + nG + 1)) Bl (hstep aG)
    refine pt_mono hl ?_ le_rfl
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- 3 binds after mat of payload code
  have hafter : ∀ aG : ℕ,
      PT (.bind .div (.var 15) (.lit 3) (.bind .add (.var 13) (.var 18)
          (.bind .add (.var 19) (.lit 1) (.loop (.var 14) (layerStepP TLK)))))
        (eMat (lPre a d Q B z b b0 aF wF aA wA W) G.length aG)
        (fun m => TH m ∧ HeapAt m aG G)
        ((List.range (d + 1)).flatMap fun k =>
          encGtL (WiredProduct.link (b + k * cst) (flat W 3 (data d a z b0 F A k)) gs))
        (3 + (2 + (d + 1) * (60000 * (a + 1) + C2 * (3 * W + nG + 1) + 2))) Bl := fun aG => by
    have hc_M : cst ≤ M := by
      have h2 : (3001 + C1) * (d + 1) * (a + 1) ^ 2 ≤ c * (d + 1) * (a + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc_ge)
      have : cst ≤ (d + 1) * cst := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [M]; omega
    rw [hGl]
    have h1 := pt_bind .add (.var 19) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((3 * W + nG + 1 : ℕ) : ℤ))
      (ev_after_add2 a d Q B z b b0 aF wF aA wA W nG aG)
      (hloop aG)
      (fun Z _ hB _ _ _ _ => hfit_le (by dsimp only [cst] at hc_M; omega) Z hB)
    have h2 := pt_bind .add (.var 13) (.var 18) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((3 * W + nG : ℕ) : ℤ))
      (ev_after_add1 a d Q B z b b0 aF wF aA wA W nG aG) h1
      (fun Z _ hB _ _ _ _ => hfit_le (by dsimp only [cst] at hc_M; omega) Z hB)
    have h3 := pt_bind .div (.var 15) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (nG : ℤ))
      (ev_after_div a d Q B z b b0 aF wF aA wA W nG aG) h2
      (fun Z _ hB _ _ _ _ => hfit_le (by dsimp only [cst] at hc_M; omega) Z hB)
    exact pt_mono h3 (by omega) le_rfl
  -- mat of payCode
  have hmatG : PT (matP 15 (shiftP (TPAY.call 3 15 [.var 0, .var 2, .var 3]) 15 1)
      (.bind .div (.var 15) (.lit 3) (.bind .add (.var 13) (.var 18)
        (.bind .add (.var 19) (.lit 1) (.loop (.var 14) (layerStepP TLK))))))
      (lPre a d Q B z b b0 aF wF aA wA W) TH
      ((List.range (d + 1)).flatMap fun k =>
        encGtL (WiredProduct.link (b + k * cst) (flat W 3 (data d a z b0 F A k)) gs))
      (C1 * (a + 1) ^ 2 + 7 * G.length +
        (3 + (2 + (d + 1) * (60000 * (a + 1) + C2 * (3 * W + nG + 1) + 2))) + 10) Bl := by
    refine pt_mono (pt_mat_k (k := 15) rfl
      (hmono_tabHeap d F A aF wF aA wA)
      (pt_call (L := lPre a d Q B z b b0 aF wF aA wA W) (Q := TH) hPAY
        [.var 0, .var 2, .var 3] rfl (by simp [Atom.WS])
        (fun _ _ => argVals_pay a d Q B z b b0 aF wF aA wA W) (fun _ _ => rfl))
      hafter) le_rfl ?_
    have hsz : (Q + B + a + 2).size ≤ M.size := by
      apply Nat.size_le_size
      have : a + 2 ≤ c * (d + 1) * (a + 1) ^ 2 := by rw [hc]; nlinarith
      dsimp only [M]; omega
    simp only [argsLmax, Atom.lmax, List.map, List.foldr, Nat.max_zero]
    dsimp only [Bl]; rw [hc]; omega
  -- 4 preamble binds
  have h1DA2 : 1 ≤ (d + 1) * (a + 1) ^ 2 := h1A2.trans hDA2
  have hc_70k : 70000 * ((d + 1) * (a + 1) ^ 2) ≤ c * (d + 1) * (a + 1) ^ 2 := by
    have : 70000 ≤ c := by rw [hc]; omega
    calc 70000 * ((d + 1) * (a + 1) ^ 2) = 70000 * (d + 1) * (a + 1) ^ 2 := by ring
      _ ≤ c * (d + 1) * (a + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  have hd_le_DA2 : d + 1 ≤ (d + 1) * (a + 1) ^ 2 := Nat.le_mul_of_pos_right _ h1A2
  have hW_le_DA2 : W ≤ 1000 * ((d + 1) * (a + 1) ^ 2) := by
    calc W ≤ 1000 * (a + 1) := hWle
      _ ≤ 1000 * (a + 1) ^ 2 := Nat.mul_le_mul_left _ hA2
      _ ≤ 1000 * ((d + 1) * (a + 1) ^ 2) := Nat.mul_le_mul_left _ hDA2
  have htop : PT (layerP TPAY TLK) (layL a d Q B z b b0 aF wF aA wA) TH
      ((List.range (d + 1)).flatMap fun k =>
        encGtL (WiredProduct.link (b + k * cst) (flat W 3 (data d a z b0 F A k)) gs))
      (4 + (C1 * (a + 1) ^ 2 + 7 * G.length +
        (3 + (2 + (d + 1) * (60000 * (a + 1) + C2 * (3 * W + nG + 1) + 2))) + 10)) Bl := by
    unfold layerP
    have b4 := pt_bind .add (.var 1) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((d + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) hmatG
      (fun Z _ hB _ _ _ _ => hfit_le (by dsimp only [M]; omega) Z hB)
    have b3 := pt_bind .mul (.var 12) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((3 * W : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) b4
      (fun Z _ hB _ _ _ _ => hfit_le (by dsimp only [M]; omega) Z hB)
    have b2 := pt_bind .add (.var 11) (.lit 604) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (W : ℤ)) (by simp [Atom.ev, Op.app, W, W5bq.width_eq]) b3
      (fun Z _ hB _ _ _ _ => hfit_le (by dsimp only [M]; omega) Z hB)
    have b1 := pt_bind .mul (.var 0) (.lit 1000) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((1000 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) b2
      (fun Z _ hB _ _ _ _ => hfit_le (by
        dsimp only [M]
        have h1000 : 1000 * a ≤ W := by dsimp only [W]; rw [W5bq.width_eq]; omega
        omega) Z hB)
    exact pt_mono b1 (by omega) le_rfl
  -- final work bound
  refine pt_mono htop ?_ le_rfl
  have hst : 60000 * (a + 1) + C2 * (3 * W + nG + 1) + 2 ≤
      (60002 + C2 * (3001 + C1)) * (a + 1) ^ 2 := by
    have h1 : C2 * (3 * W + nG + 1) ≤ C2 * ((3001 + C1) * (a + 1) ^ 2) :=
      Nat.mul_le_mul_left C2 (by dsimp only [cst] at hcost_le; omega)
    have h2 : 60000 * (a + 1) + 2 ≤ 60002 * (a + 1) ^ 2 := by omega
    have h3 : (60002 + C2 * (3001 + C1)) * (a + 1) ^ 2 =
        60002 * (a + 1) ^ 2 + C2 * ((3001 + C1) * (a + 1) ^ 2) := by ring
    omega
  have hd_st : (d + 1) * (60000 * (a + 1) + C2 * (3 * W + nG + 1) + 2) ≤
      60002 * ((d + 1) * (a + 1) ^ 2) + C2 * (3001 + C1) * (d + 1) * (a + 1) ^ 2 := by
    calc (d + 1) * (60000 * (a + 1) + C2 * (3 * W + nG + 1) + 2)
        ≤ (d + 1) * ((60002 + C2 * (3001 + C1)) * (a + 1) ^ 2) := Nat.mul_le_mul_left _ hst
      _ = 60002 * ((d + 1) * (a + 1) ^ 2) + C2 * (3001 + C1) * (d + 1) * (a + 1) ^ 2 := by ring
  have h8C1 : C1 * (a + 1) ^ 2 + 7 * G.length ≤ 25 * C1 * (d + 1) * (a + 1) ^ 2 := by
    have h1 : 8 * C1 * (a + 1) ^ 2 ≤ 8 * C1 * ((d + 1) * (a + 1) ^ 2) := Nat.mul_le_mul_left _ hDA2
    have h2 : 8 * C1 * ((d + 1) * (a + 1) ^ 2) = 8 * (C1 * (d + 1) * (a + 1) ^ 2) := by ring
    have h3 : 25 * C1 * (d + 1) * (a + 1) ^ 2 = 25 * (C1 * (d + 1) * (a + 1) ^ 2) := by ring
    have h4 : 8 * C1 * (a + 1) ^ 2 = 8 * (C1 * (a + 1) ^ 2) := by ring
    omega
  have htot : c * (d + 1) * (a + 1) ^ 2 =
      70000 * ((d + 1) * (a + 1) ^ 2) + 25 * C1 * (d + 1) * (a + 1) ^ 2 +
        C2 * (3001 + C1) * (d + 1) * (a + 1) ^ 2 + (C1 + C2 + 20) * ((d + 1) * (a + 1) ^ 2) := by
    rw [hc]; ring
  rw [htot]
  omega

/-! ## `layer_twin` -/

theorem layer_twin_of
    (hpay : ∃ (T : LProg) (c : ℕ), ∀ (a Q B : ℕ),
      IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
        (fun _ _ => encGtL (RecordTerminalPayload.code a Q B))
        (fun _ => c * (a + 1) ^ 2) (fun _ => (Q + B + a + 2).size + c))
    (hlk : type_of% @GateTwin.link_twin) :
    ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B z b b0 aF wF aA wA : ℕ) (F A : ℕ → List ℕ),
      IsTwin T 11 (fun xs m => xs = layArgs a d Q B z b b0 aF wF aA wA ∧ TabHeap d F A aF wF aA wA m)
        (fun _ _ => encGtL (RecordTerminalBatch.layer a Q B b (RecordTerminalPort.data d a z b0 F A) (d + 1)))
        (fun _ => c * (d + 1) * (a + 1) ^ j)
        (fun _ => (b + b0 + Q + B + c * (d + 1) * (a + 1) ^ j).size + c) := by
  obtain ⟨TPAY, C1, hPAY⟩ := hpay
  obtain ⟨TLK, C2, hLK⟩ := hlk
  refine ⟨layerP TPAY TLK, 70000 + 25 * C1 + C2 * (3001 + C1) + C1 + C2 + 20, 2,
    fun a d Q B z b b0 aF wF aA wA F A => ?_⟩
  have hcore := layer_core a d Q B z b b0 aF wF aA wA F A (RecordTerminalPayload.code a Q B)
    (hPAY a Q B) (fun bk top pins aP aG hr => hLK bk top pins _ aP aG hr) (payCode_reads a Q B)
  refine hcore.mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  rw [layer_eq_flatMap, encGtL_flatMap]
  rfl

end W5bs

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
