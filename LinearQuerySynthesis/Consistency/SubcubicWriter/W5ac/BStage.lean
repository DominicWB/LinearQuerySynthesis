import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BPre

set_option autoImplicit false

/-! `s5_pt` … `s1_pt` follow the program `preP` from its end; `pre_pt` is the whole prefix. -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace BuildB

open IBC IBC.LP IBC.LP.BuildB IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

theorem len_snoc {L : List ℤ} {d : ℕ} (h : L.length = d) (x : ℤ) : (L ++ [x]).length = d + 1 := by
  rw [List.length_append, h]; rfl

noncomputable section

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b j : ℕ)

/--  `K₀ · candW` covers the constants of the twins. -/
theorem Kcw {Cd Ca Cp K₀ : ℕ} (hK : 128 * (Cd + Ca + Cp + 1) ≤ K₀) :
    128 * (Cd * candW H) + 128 * (Ca * candW H) + 128 * (Cp * candW H) + 128 * candW H ≤ K₀ * candW H :=
  calc _ = 128 * (Cd + Ca + Cp + 1) * candW H := by ring
    _ ≤ K₀ * candW H := Nat.mul_le_mul_right _ hK

theorem mul32 (c : ℕ) {x : ℕ} (h : x ≤ 32 * candW H) : c * x ≤ 32 * (c * candW H) :=
  calc c * x ≤ c * (32 * candW H) := Nat.mul_le_mul_left _ h
    _ = 32 * (c * candW H) := by ring

theorem argsLmax_candA : argsLmax candA = 1 := rfl

theorem decV_length (b j : ℕ) : (decV H j).length = 3 * nr H b j := by
  rw [decV, encGs_length, nr, (candOK H b j).rows, List.length_map]
  rfl

theorem candA_ws (d : ℕ) (hd : 47 ≤ d) : ∀ a ∈ candA, a.WS d := by
  intro a ha
  simp only [candA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [Atom.WS] <;> omega

section Stages

variable {Tdec Tfront Tport : LProg} {Cd Ca Cp K₀ : ℕ}

theorem s5_pt (aR aA : ℕ) (hfr : fr H b j ≤ K₀ * candW H) {tail : LProg} {o : List ℤ} {Wt : ℕ}
    (htail : PT tail (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA) o Wt (Btot H b K₀)) :
    PT (p5 tail)
      (L5 H aK aU aS b j aR ++ [((portV H b j).length : ℤ), ((aA + (portV H b j).length : ℕ) : ℤ), (aA : ℤ)])
      (fun m => Q1 H aK aU aS aR m ∧ HeapAt m aA (portV H b j)) o (1 + (1 + (1 + (1 + Wt)))) (Btot H b K₀) := by
  have hl : (L5 H aK aU aS b j aR ++ [((portV H b j).length : ℤ), ((aA + (portV H b j).length : ℕ) : ℤ),
      (aA : ℤ)]).length = 57 := by rw [List.length_append, L5_length]; rfl
  refine pt_bind' .div (.var 53) (.lit 3) hl (show 53 < 57 by omega) trivial
    (x := ((fr H b j : ℕ) : ℤ)) ?_ ?_ ?_
  · evalL
    simp only [fr, frV, encGtL_length]; push_cast; omega
  · have hl1 := len_snoc hl ((fr H b j : ℕ) : ℤ)
    refine pt_bind' .add (.var 39) (.var 57) hl1 (show 39 < 57 + 1 by omega) (show 57 < 57 + 1 by omega)
      (x := ((b + fr H b j : ℕ) : ℤ)) ?_ ?_ ?_
    · evalL; push_cast; ring
    · have hl2 := len_snoc hl1 ((b + fr H b j : ℕ) : ℤ)
      refine pt_bind' .mul (.var 30) (.lit 3) hl2 (show 30 < 57 + 1 + 1 by omega) trivial
        (x := ((H.F.K.gs.length * 3 : ℕ) : ℤ)) ?_ ?_ ?_
      · evalL; push_cast; ring
      · have hl3 := len_snoc hl2 ((H.F.K.gs.length * 3 : ℕ) : ℤ)
        refine pt_bind' .add (.var 36) (.var 59) hl3 (show 36 < 57 + 1 + 1 + 1 by omega)
          (show 59 < 57 + 1 + 1 + 1 by omega) (x := ((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)) ?_ htail ?_
        · evalL; push_cast; ring
        · intro Z m _ _ _ hq h2; exact natAbs_heap (q0_kern H aK aU aS hq.1.1) h2
      · intro Z m _ _ _ hq h2
        exact natAbs_heap (le_trans (by omega) (q0_kern H aK aU aS hq.1.1)) h2
    · intro Z m hZ _ _ _ _; exact natAbs_N H b (by omega) hZ
  · intro Z m hZ _ _ _ _; exact natAbs_N H b (by omega) hZ

theorem s4_pt (aR : ℕ) (hok : FrontOK H) (hj : j < H.ds.length) (hport : PortH Tport Cp)
    (hK : 128 * (Cd + Ca + Cp + 1) ≤ K₀) (hfr : fr H b j ≤ K₀ * candW H) {tail : LProg} {o : List ℤ} {Wt : ℕ}
    (htail : ∀ aA, PT tail (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA) o Wt (Btot H b K₀)) :
    PT (p4 Tport tail) (L5 H aK aU aS b j aR) (Q1 H aK aU aS aR) o
      (Cp * RowsTwin.candWork (LL H b j) (stp H) + 7 * (portV H b j).length + (1 + (1 + (1 + (1 + Wt)))) + 10)
      (Btot H b K₀) := by
  have k0 := Kcw H hK
  have c1 := candNums_le H b j
  have c2 := mul32 H Cp (candWork_le H b j)
  have cw1 := (candW_ge H).2.1
  have hT : PT (Tport.call 18 54 candA) (L5 H aK aU aS b j aR) (Q1 H aK aU aS aR) (portV H b j)
      (Cp * RowsTwin.candWork (LL H b j) (stp H)) (Btot H b K₀) :=
    pt_call (hport _ (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) H.F.layout.source
        (aU + j * KK H) aS aR (candOK H b j)) (L5_length H aK aU aS b j aR) candA rfl (candA_ws 54 (by omega))
      (by simp only [candA]; evalL; simp only [RowsTwin.candArgs]; rfl)
      (fun m hq => ⟨rfl, candHeap H aK aU aS b j hok hj hq⟩) (fun _ _ => rfl) le_rfl
      (max_le (size_Btot H b (by omega) (by omega)) (by rw [argsLmax_candA]; unfold Btot; omega))
  have h := pt_mat (L5_length H aK aU aS b j aR) hT (hm_Q1 H aK aU aS aR)
    (fun aA => s5_pt H aK aU aS b j aR aA hfr (htail aA))
  exact pt_mono h le_rfl (by simp)

theorem fr_K (hfront : FrontH Tfront Ca) (hK : 128 * (Cd + Ca + Cp + 1) ≤ K₀) : fr H b j ≤ K₀ * candW H := by
  have h1 := fr_le H b j hfront
  have h2 := mul32 H Ca (candWork_le H b j)
  have k0 := Kcw H hK
  omega

theorem s3_pt (aR : ℕ) (hok : FrontOK H) (hj : j < H.ds.length) (hfront : FrontH Tfront Ca)
    (hport : PortH Tport Cp) (hK : 128 * (Cd + Ca + Cp + 1) ≤ K₀) {tail : LProg} {o : List ℤ} {Wt : ℕ}
    (htail : ∀ aA, PT tail (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA) o Wt (Btot H b K₀)) :
    PT (p3 Tfront Tport tail) (L4 H aK aU aS b j aR) (Q1 H aK aU aS aR) o
      (4 + Ca * RowsTwin.candWork (LL H b j) (stp H) + (Cp * RowsTwin.candWork (LL H b j) (stp H) +
        7 * (portV H b j).length + (1 + (1 + (1 + (1 + Wt)))) + 10)) (Btot H b K₀) := by
  have k0 := Kcw H hK
  have c1 := candNums_le H b j
  have c2 := mul32 H Ca (candWork_le H b j)
  have cw1 := (candW_ge H).2.1
  have hp : ∀ t : ℕ, PT (Tfront.call 18 54 candA) (L4 H aK aU aS b j aR ++ [(t : ℤ)]) (Q1 H aK aU aS aR)
      (frV H b j) (Ca * RowsTwin.candWork (LL H b j) (stp H)) (Btot H b K₀) := fun t =>
    pt_call (hfront _ (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) H.F.layout.source
        (aU + j * KK H) aS aR (candOK H b j)) (len_snoc (L4_length H aK aU aS b j aR) _) candA rfl
      (candA_ws 54 (by omega))
      (by simp only [candA]; evalL; simp only [RowsTwin.candArgs]; rfl)
      (fun m hq => ⟨rfl, candHeap H aK aU aS b j hok hj hq⟩) (fun _ _ => rfl) le_rfl
      (max_le (size_Btot H b (by omega) (by omega)) (by rw [argsLmax_candA]; unfold Btot; omega))
  have h := pt_count hp (hm_Q1 H aK aU aS aR)
    (s4_pt H aK aU aS b j aR hok hj hport hK (fr_K H b j hfront hK) htail)
  exact pt_mono h le_rfl (by simp)

theorem s2_pt (aR : ℕ) (hK : 128 * (Cd + Ca + Cp + 1) ≤ K₀) {P : LProg} {o : List ℤ} {W : ℕ}
    (h3 : PT P (L4 H aK aU aS b j aR) (Q1 H aK aU aS aR) o W (Btot H b K₀)) :
    PT (.bind .div (.var 47) (.lit 3) <| .bind .add (.var 48) (.var 48) <| .bind .add (.var 19) (.var 16) <|
      .bind .add (.var 50) (.var 49) <| .bind .add (.var 51) (.lit 4) P)
      (L3 H aK aU aS b j aR) (Q1 H aK aU aS aR) o (1 + (1 + (1 + (1 + (1 + W))))) (Btot H b K₀) := by
  have k0 := Kcw H hK
  have cw1 := (candW_ge H).2.1
  have cw2 := (candW_ge H).1
  have hc := (cnt_ge H).1
  have hn := nr_le H b j
  have hw := wid_ge H
  have hw2 := work_le H b j
  have hf := fw_le H
  have hl := L3_length H aK aU aS b j aR
  refine pt_bind' .div (.var 47) (.lit 3) hl (show 47 < 48 by omega) trivial (x := ((nr H b j : ℕ) : ℤ))
    ?_ ?_ ?_
  · evalL; rw [decV_length H b j]; push_cast; omega
  · have hl1 := len_snoc hl ((nr H b j : ℕ) : ℤ)
    refine pt_bind' .add (.var 48) (.var 48) hl1 (show 48 < 48 + 1 by omega) (show 48 < 48 + 1 by omega)
      (x := ((nr H b j + nr H b j : ℕ) : ℤ)) ?_ ?_ ?_
    · evalL; push_cast; ring
    · have hl2 := len_snoc hl1 ((nr H b j + nr H b j : ℕ) : ℤ)
      refine pt_bind' .add (.var 19) (.var 16) hl2 (show 19 < 48 + 1 + 1 by omega)
        (show 16 < 48 + 1 + 1 by omega) (x := ((H.F.layout.w + H.C.mixBits i : ℕ) : ℤ)) ?_ ?_ ?_
      · evalL; push_cast; ring
      · have hl3 := len_snoc hl2 ((H.F.layout.w + H.C.mixBits i : ℕ) : ℤ)
        refine pt_bind' .add (.var 50) (.var 49) hl3 (show 50 < 48 + 1 + 1 + 1 by omega)
          (show 49 < 48 + 1 + 1 + 1 by omega)
          (x := ((H.F.layout.w + H.C.mixBits i + (nr H b j + nr H b j) : ℕ) : ℤ)) ?_ ?_ ?_
        · evalL; push_cast; ring
        · have hl4 := len_snoc hl3 ((H.F.layout.w + H.C.mixBits i + (nr H b j + nr H b j) : ℕ) : ℤ)
          refine pt_bind' .add (.var 51) (.lit 4) hl4 (show 51 < 48 + 1 + 1 + 1 + 1 by omega) trivial
            (x := ((H.F.layout.work (cu H j) : ℕ) : ℤ)) ?_ h3 ?_
          · evalL; rw [work_eq H b j]; push_cast; ring
          · intro Z m hZ _ _ _ _; exact natAbs_N H b (by omega) hZ
        · intro Z m hZ _ _ _ _; exact natAbs_N H b (by omega) hZ
      · intro Z m hZ _ _ _ _; exact natAbs_N H b (by omega) hZ
    · intro Z m hZ _ _ _ _; exact natAbs_N H b (by omega) hZ
  · intro Z m hZ _ _ _ _; exact natAbs_N H b (by omega) hZ

theorem s1c_pt (aR : ℕ) (hj : j < H.ds.length) (hdec : DecH Tdec Cd) (hK : 128 * (Cd + Ca + Cp + 1) ≤ K₀)
    {P : LProg} {o : List ℤ} {W : ℕ} (h2 : PT P (L3 H aK aU aS b j aR) (Q1 H aK aU aS aR) o W (Btot H b K₀)) :
    PT (.count (Tdec.call 4 48 [.var 24, .var 23, .var 25, .var 45]) P) (L2 H aK aU aS b j aR)
      (Q1 H aK aU aS aR) o (4 + Cd * (stp H + 1) * (KK H + 1) + W) (Btot H b K₀) := by
  have k0 := Kcw H hK
  have cw1 := (candW_ge H).2.1
  have hwi := wires_le H
  have hd := (dim_ge H).1
  have hfd := fd_le H
  have hp : ∀ t : ℕ, PT (Tdec.call 4 48 [.var 24, .var 23, .var 25, .var 45]) (L2 H aK aU aS b j aR ++ [(t : ℤ)])
      (Q1 H aK aU aS aR) (decV H j) (Cd * (stp H + 1) * (KK H + 1)) (Btot H b K₀) := fun t =>
    pt_call (hdec (GateBank.wires H.C i) (stp H) (KK H) (cu H j) (aU + j * KK H))
      (len_snoc (L2_length H aK aU aS b j aR) _) _ rfl
      (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h | h | h | h <;> subst h <;> simp only [Atom.WS] <;> omega)
      (by evalL)
      (fun m hq => ⟨rfl, q0_code H aK aU aS j hq.1 hj⟩) (fun _ _ => rfl) le_rfl
      (max_le (size_Btot H b (by omega) (by omega)) (by simp [argsLmax, Atom.lmax]))
  have h := pt_count hp (hm_Q1 H aK aU aS aR) h2
  exact pt_mono h le_rfl (by simp)

theorem s1_pt (aR : ℕ) (hj : j < H.ds.length) (hK : 128 * (Cd + Ca + Cp + 1) ≤ K₀) {P : LProg} {o : List ℤ}
    {W : ℕ} (h1 : PT P (L2 H aK aU aS b j aR) (Q1 H aK aU aS aR) o W (Btot H b K₀)) :
    PT (.bind .mul (.var 40) (.var 25) <| .bind .add (.var 37) (.var 44) <| .bind .add (.var 19) (.lit 2) P)
      (L1 H aK aU aS b j aR) (fun m => Q0 H aK aU aS m ∧ HeapAt m aR (rowV H)) o (1 + (1 + (1 + W)))
      (Btot H b K₀) := by
  have k0 := Kcw H hK
  have cw1 := (candW_ge H).2.1
  have hw := wid_ge H
  have hf := fw_le H
  have hl := L1_length H aK aU aS b j aR
  refine pt_bind' .mul (.var 40) (.var 25) hl (show 40 < 44 by omega) (show 25 < 44 by omega)
    (x := ((j * KK H : ℕ) : ℤ)) ?_ ?_ ?_
  · evalL; push_cast; ring
  · have hl1 := len_snoc hl ((j * KK H : ℕ) : ℤ)
    refine pt_bind' .add (.var 37) (.var 44) hl1 (show 37 < 44 + 1 by omega) (show 44 < 44 + 1 by omega)
      (x := ((aU + j * KK H : ℕ) : ℤ)) ?_ ?_ ?_
    · evalL; push_cast; ring
    · have hl2 := len_snoc hl1 ((aU + j * KK H : ℕ) : ℤ)
      refine pt_bind' .add (.var 19) (.lit 2) hl2 (show 19 < 44 + 1 + 1 by omega) trivial
        (x := ((H.F.layout.w + 2 : ℕ) : ℤ)) ?_ h1 ?_
      · evalL; push_cast; ring
      · intro Z m hZ _ _ _ _; exact natAbs_N H b (by omega) hZ
    · intro Z m _ _ _ hq h2
      exact natAbs_heap (by have := q0_codes H aK aU aS j hq.1 hj; omega) h2
  · intro Z m _ _ _ hq h2
    exact natAbs_heap (by have := q0_codes H aK aU aS j hq.1 hj; omega) h2

/--
 **The common prefix**: the row table, the code address, the decoded word and front (counted),
the coarse port (copied), the screen base and the kernel output table; then `tail`.
-/
theorem pre_pt (hok : FrontOK H) (hj : j < H.ds.length) (hdec : DecH Tdec Cd) (hfront : FrontH Tfront Ca)
    (hport : PortH Tport Cp) (hK : 128 * (Cd + Ca + Cp + 1) ≤ K₀) {tail : LProg} {o : List ℤ} {Wt : ℕ}
    (htail : ∀ aR aA, PT tail (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA) o Wt (Btot H b K₀)) :
    PT (preP Tdec Tfront Tport tail) (X0 H aK aU aS b j) (Q0 H aK aU aS) o
      (42 + 11 * H.C.drop (i + 1) + Cd * (stp H + 1) * (KK H + 1) + Ca * RowsTwin.candWork (LL H b j) (stp H) +
        Cp * RowsTwin.candWork (LL H b j) (stp H) + 7 * (portV H b j).length + Wt) (Btot H b K₀) := by
  have hX := X0_length H aK aU aS b j
  have hrow : PT rowT (X0 H aK aU aS b j) (Q0 H aK aU aS) (rowV H) (2 + 4 * H.C.drop (i + 1))
      (Btot H b K₀) := by
    have hb : ∀ t < H.C.drop (i + 1), PT (.out (.var 41)) (X0 H aK aU aS b j ++ [(t : ℤ)]) (Q0 H aK aU aS)
        [(t : ℤ)] 2 0 := by
      intro t _
      have hw : (Atom.var 41).WS (X0 H aK aU aS b j ++ [(t : ℤ)]).length := by
        rw [List.length_append, hX]; show 41 < 41 + 1; omega
      refine TW5.weaken (TW5.out (.var 41) hw (fun xs m => xs = X0 H aK aU aS b j ++ [(t : ℤ)] ∧ Q0 H aK aU aS m))
        (fun _ _ _ hp => hp) (fun xs m _ hp => ?_) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      rw [hp.1]
      have e := getD_snoc_eq (X0 H aK aU aS b j) (t : ℤ)
      rw [hX] at e
      simp only [Atom.ev, e]
    have h := pt_loop (L := X0 H aK aU aS b j) (Q := Q0 H aK aU aS) (.var 3) (by rw [hX]; show 3 < 41; omega)
      rfl (C := H.C.drop (i + 1)) (by evalL; simp) (hm_Q0 H aK aU aS).stable
      (by rw [hX]; show 41 < 41 + 1; omega) (fun t => [(t : ℤ)]) (fun _ => 2) 0 hb
    refine pt_mono (pt_eq h ?_) (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega)
      (Nat.zero_le _)
    rw [flatMap_single']; rfl
  have h := pt_mat hX hrow (hm_Q0 H aK aU aS) fun aR =>
    s1_pt H aK aU aS b j aR hj hK <| s1c_pt H aK aU aS b j aR hj hdec hK <| s2_pt H aK aU aS b j aR hK <|
      s3_pt H aK aU aS b j aR hok hj hfront hport hK (htail aR)
  rw [preP_eq]
  have e : (rowV H).length = H.C.drop (i + 1) := by simp [rowV, encL]
  refine pt_mono h ?_ (by simp)
  rw [e]
  omega

end Stages

end

end BuildB

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
