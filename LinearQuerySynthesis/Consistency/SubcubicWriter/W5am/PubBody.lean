import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubE
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Select

namespace LinearQuerySynthesis.RandomSubcubic.KeptTwin
open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordTerminalRead WExp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem pubBody_twin (K : IdxK) (P : PayK) : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow nPow
    aI0 aI2 aC aF : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ),
    1 ≤ d → K₁ ≤ nPow → Idx.h d < nPow → K₂ ≤ wa a → Idx.h d ≤ iw a →
    IsTwin T 27 (Pin (pubBodyArgs d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow w p aI0 aI2 aC aF)
        (PubHeap d a Q B K₁ K₂ base z o q₂ aP aJ aPow nPow w p aI0 aI2 aC aF))
      (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
      (fun _ => C * ((d + 1) * (wa a + (K₁ + K₂) + 1) ^ 3))
      (fun _ => (2 * (base + z + o + q₁ + q₂) + C * ((d + 1) * (wa a + (K₁ + K₂) + 1) ^ 3)).size +
        (payCap (wa a) a Q B).size + C) := by
  obtain ⟨T1, C1, h1⟩ := gIdx_twin K
  obtain ⟨T3, C3, h3⟩ := layer_twin K P
  obtain ⟨T4, C4, h4⟩ := tree_twin K P
  obtain ⟨TS, CS, hS⟩ := GateTwin.select_twin
  refine ⟨pubBodyP T1 T3 T4 TS, 100 * (C1+C3+C4+CS+1),
    fun d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow nPow aI0 aI2 aC aF w p hd hK₁ hhn hK₂ hhi => ?_⟩
  set h := Idx.h d with hh
  set wd := K₁ + K₂ with hwd
  set Y := (d + 1) * (wa a + wd + 1) ^ 3 with hY
  set CC := 100 * (C1+C3+C4+CS+1) with hCC
  set cap := 2 * (base + z + o + q₁ + q₂) + CC * Y with hcap
  obtain ⟨y1, _, y3, y4, y5, y6, y7, y8, y9, y10, y11⟩ := Y_bounds d a wd h hd hhi (pow_h_le d hd)
  simp only [←hY] at y1 y3 y4 y5 y6 y7 y8 y9 y10 y11
  set E := pubBodyArgs d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow w p aI0 aI2 aC aF with hE
  set H := PubHeap d a Q B K₁ K₂ base z o q₂ aP aJ aPow nPow w p aI0 aI2 aC aF with hH
  have hHM : HM H := hm_pubHeap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have e1 := Nat.mul_le_mul_left C1 y1
  rw [←Nat.mul_assoc] at e1
  have e3 := Nat.mul_le_mul_left C3 y3
  have e4 := Nat.mul_le_mul_left C4 y4
  have e5 := Nat.mul_le_mul_left C4 y5
  have e6 := Nat.mul_le_mul_left C4 y6
  rw [←Nat.mul_assoc C4, Nat.mul_left_comm C4 3] at e6
  have eS := Nat.mul_le_mul_left CS y8
  have ccY : CC*Y = 100*(C1*Y+C3*Y+C4*Y+CS*Y+Y) := by rw [hCC];ring
  have eG := outLen (h1 d a Q base 0 w) (xs := [(d : ℤ),(a : ℤ),(Q : ℤ),(base : ℤ),(0 : ℤ)])
    (m:=⟨[],encL (Idx.P d a w)⟩) rfl ⟨rfl,⟨by simp,fun j hj => by simp⟩⟩
  rw [encGtL_len] at eG
  have gL : lG d a Q ≤ (Idx.G d a Q base w).length := by
    unfold Idx.G lG; rw [WiredProduct.length]; omega
  let fJ := TermTwin.encWords (d+1) (fun k => RecordTerminalBatch.flat (wa a) 3 (p k))
  have eL := outLen (h3 d a Q B (bL d a Q base w) 0 p) (m:=⟨[],fJ⟩) rfl
    ⟨rfl,⟨by simp [fJ],fun j hj => by simp [fJ]⟩⟩
  rw [encGtL_len] at eL
  have iLen (j : ℕ) : (Idx.idword d a Q base j).length=h := idword_len d a Q base j hhi
  let l := tL d a Q B K₁ K₂ base z o w p
  let rt := tR d a Q B K₁ K₂ base z o w p
  have tl := emit_len wd (Idx.idword d a Q base 0) (bM d a Q B base w p)
    (RecordTerminalWriter.row true a d Q B K₁ K₂ (bL d a Q base w) z o) (fun k _ => row_len d a Q B K₁ K₂ z o true _ hK₂ k)
  have tr := emit_len wd (Idx.idword d a Q base 2) (bM d a Q B base w p+l.code.length)
    (RecordTerminalWriter.row false a d Q B K₁ K₂ (bL d a Q base w) z o) (fun k _ => row_len d a Q B K₁ K₂ z o false _ hK₂ k)
  change l.code.length = _ ∧ l.out.length = wd at tl
  change rt.code.length = _ ∧ rt.out.length = wd at tr
  rw [iLen] at tl tr
  have tSize : 3*wd*(2^h-1) ≤ 6*Y := by
    have a1 := Nat.mul_le_mul_left wd (Nat.sub_le (2^h) 1)
    have a2 : 3*wd*(2^h-1)=3*(wd*(2^h-1)) := by ring
    omega
  let cs : List SelectArray.Candidate := [⟨nP d a Q base w,l.out⟩,⟨q₂,rt.out⟩]
  let fb := List.replicate wd z
  have sc := hS (bS d a Q B K₁ K₂ base z o w p) wd fb cs aF aC (by simp [fb])
    (by intro c hc; simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc;rcases hc with rfl|rfl;exact tl.2;exact tr.2)
  have aa := callP (k:=27) (E:=E) (H:=H) (h1 d a Q base aP w) [av 0,av 1,av 2,av 6,av 11] rfl (by simp [Atom.WS]) (fun m hm => ⟨rfl,hm.1⟩)
  have ab := ConnTwin.outsP (k:=27) (E:=E) (H:=H) [al 2,av 9,av 18] (by simp [Atom.WS])
  have ac := callP (k:=27) (E:=E) (H:=H) (h3 d a Q B (bL d a Q base w) aJ p)
    [av 0,av 1,av 2,av 3,av 15,av 16,av 21,av 12] rfl (by simp [Atom.WS]) (fun m hm => ⟨rfl,hm.2.1⟩)
  have h4L := h4 true d a Q B K₁ K₂ (bL d a Q base w) z o (bM d a Q B base w p) aI0 aPow nPow
    (Idx.idword d a Q base 0) hK₁ (by rw [iLen];exact hhn) hK₂
  have h4R := h4 false d a Q B K₁ K₂ (bL d a Q base w) z o (bM d a Q B base w p+l.code.length) aI2 aPow nPow
    (Idx.idword d a Q base 2) hK₁ (by rw [iLen];exact hhn) hK₂
  rw [iLen] at h4L h4R
  have ad := callP (k:=27) (E:=E) (H:=H) h4L [al 1,av 0,av 1,av 2,av 3,av 4,av 5,av 21,av 7,av 8,av 22,av 19,av 14,av 13,av 15,av 16]
    rfl (by simp [Atom.WS]) (fun m hm => ⟨rfl,hm.2.2.2.1,hm.2.2.1⟩)
  have ae := callP (k:=27) (E:=E) (H:=H) h4R [al 0,av 0,av 1,av 2,av 3,av 4,av 5,av 21,av 7,av 8,av 23,av 20,av 14,av 13,av 15,av 16]
    rfl (by simp [Atom.WS]) (fun m hm => ⟨rfl,hm.2.2.2.2.1,hm.2.2.1⟩)
  have af := callP (k:=27) (E:=E) (H:=H) sc [av 24,av 17,av 26,av 25,al 2] rfl (by simp [Atom.WS])
    (fun m hm => ⟨rfl,hm.2.2.2.2.2.2,hm.2.2.2.2.2.1⟩)
  have x := seqC (hHM.pin E) aa (seqC (hHM.pin E) ab (seqC (hHM.pin E) ac (seqC (hHM.pin E) ad (seqC (hHM.pin E) ae af))))
  refine weakC x (fun xs m _ h => h) ?_ ?_ ?_
  · rw [pub_code]; simp only [encGtL_append]; rfl
  · change _ + (6 + (_ + (_ + (_ + CS*(2*(wd+1)+wd+1))))) ≤ CC*Y
    have ec : CS*(2*(wd+1)+wd+1) = 3*(CS*(wd+1)) := by ring
    rw [ec,ccY];simp only [←hwd];omega
  · have bl : bL d a Q base w ≤ base+C1*Y+1 := by unfold bL nP;omega
    have bm : bM d a Q B base w p ≤ base+C1*Y+C3*Y+1 := by unfold bM;omega
    have bs : bS d a Q B K₁ K₂ base z o w p ≤ base+C1*Y+C3*Y+1+12*Y := by
      change bM d a Q B base w p + l.code.length + rt.code.length ≤ _
      omega
    have s1 : base+(d+3)*iw a+lG d a Q ≤ cap := by rw [hcap,ccY];omega
    have s3 : bL d a Q base w+C3*((d+1)*(wa a+1)^2) ≤ cap := by rw [hcap,ccY];omega
    have s4 : bM d a Q B base w p + l.code.length + bL d a Q base w + z + o +
        C4*((d+1)*(wa a+1)^3)+C4*(2^h+1)*(K₁+K₂+h+1) ≤ cap := by rw [←hwd,hcap,ccY];omega
    have s4a : bM d a Q B base w p + bL d a Q base w + z + o +
        C4*((d+1)*(wa a+1)^3)+C4*(2^h+1)*(K₁+K₂+h+1) ≤ cap := by omega
    have s6 : bS d a Q B K₁ K₂ base z o w p+3*wd*2 ≤ cap := by rw [hcap,ccY];omega
    have t1 := Nat.size_le_size s1
    have t3 := Nat.size_le_size s3
    have t4 := Nat.size_le_size s4
    have t4a := Nat.size_le_size s4a
    have t6 := Nat.size_le_size s6
    simp only [argsLmax,List.map_cons,List.map_nil,Atom.lmax,List.foldr_cons,List.foldr_nil,max_le_iff,max_self] 
    simp only [cs,List.length_cons,List.length_nil,Nat.reduceAdd] at *
    have hco : C1+C3+C4+CS+2 ≤ CC := by rw [hCC];omega
    norm_num only
    repeat' constructor <;> omega
end LinearQuerySynthesis.RandomSubcubic.KeptTwin
