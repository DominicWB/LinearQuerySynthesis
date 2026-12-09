import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.ReadCode

set_option autoImplicit false
set_option maxRecDepth 8192
namespace LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds W5akF W5akR W5akC W5akP W5akA W5akM
open OracleRecords RecursiveSchedule BodyTwin RecordRoot
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ
noncomputable section

set_option maxHeartbeats 1200000 in
theorem clamp_part {Tq Tr Tp Tw Tl : LProg} {Cq Cr Cp Cw Cl : ℕ}
    (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hp : RemPT Tp Cp) (hw : W5akC.WcT Tw Cw) (hl : LkT Tl Cl)
    (C₀ n p i b aR B : ℕ) (hi : i < (final C₀ n p).J)
    (fp : fpB Cq Cr Cp (pos₁ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
      (FieldRead.Div.target (final C₀ n p) i) (Enum.card (TgtT (final C₀ n p) i)) ≤ B)
    (fc : (pos₄ (final C₀ n p) (exponent C₀ n p) i b + KC Cw Cl*(selM (final C₀ n p) i+3)^2).size + KC Cw Cl ≤ B) :
    PT (clampP (fpP Tq Tr Tp) (W5akC.clP Tw Tl)) (E62 C₀ n p i b aR) (QR aR (regW C₀ n p i))
      (encGtL (clG (final C₀ n p) (exponent C₀ n p) i b))
      (KP Cq Cr Cp*(AssembledBit.W (final C₀ n p)+1)^3+17*(selM (final C₀ n p) i+2)+KC Cw Cl*(selM (final C₀ n p) i+3)^2+10) B := by
  let C := final C₀ n p
  let es := exponent C₀ n p
  let Q := QR aR (regW C₀ n p i)
  let E := E62 C₀ n p i b aR
  have w : (regW C₀ n p i).length=AssembledBit.W C := cRegP_length _ _ _
  obtain ⟨_,m1,_,_,_,_⟩ := reads_le C i
  have hs : Enum.card (TgtT C i) = dim C (i+1)+C.L := tgt_eq _ _
  have modBound : Enum.card (TgtT C i)≤card C (i+1) := by rw [hs];exact m1
  have modPos : 0<Enum.card (TgtT C i) := by rw [hs];have := dim_pos C (i+1);omega
  have ev : argVals E pinsA = [(pos₁ C es i b:ℤ),(AssembledBit.W C:ℤ),(FieldRead.Div.target C i:ℤ),
        (Enum.card (TgtT C i):ℤ),((selM C i+2:ℕ):ℤ),(aR:ℤ)] := by rw [hs,target_div];rfl
  have pin := W5ak.pt_call (L:=E) (Q:=Q)
    (fp_pt hq hr hp (pos₁ C es i b) _ (FieldRead.Div.target C i) _ (selM C i+2) aR (regW C₀ n p i) w W_pos modPos
      (le_of_lt (lt_W C hi modBound))) pinsA rfl (by change ∀ a∈pinsA,a.WS (E62 C₀ n p i b aR).length;rw [E62_len];simp [pinsA,Atom.WS])
    (fun _ h=>⟨ev,h.2⟩) (fun _ _=>rfl)
  obtain ⟨bt,_,_⟩ := bits_reads C i hi
  have pe : fpV (pos₁ C es i b) (AssembledBit.W C) (FieldRead.Div.target C i) (Enum.card (TgtT C i))
        (selM C i+2) (regW C₀ n p i) = pinT C es i b := by
    show _ = FieldRead.pins _ _ _ _ _ _;rw [fr_pins bt];rfl
  rw [pe] at pin
  have pin' := pt_mono pin le_rfl (max_le fp (by show 0≤B;omega))
  have hQ : W5ak.HMono Q := W5ak.hmono_and W5ak.hmono_true (W5ak.hmono_heapAt _ _)
  have hpLen := pinT_length C es i b
  have len : E.length=62 := E62_len _ _ _ _ _ _
  have hp2 := W5ak.pt_mat hQ pin' (body:=(W5akC.clP Tw Tl).call 5 65 clampA) (fun aT=>by
    let V := encL (pinT C es i b)
    let E' := E++[(V.length:ℤ),((aT+V.length:ℕ):ℤ),(aT:ℤ)]
    have ev' : argVals E' clampA = [(pos₄ C es i b:ℤ),(dim C i:ℤ),(C.drop (i+1):ℤ),(selM C i:ℤ),(aT:ℤ)] := by rfl
    have le' : E'.length=65 := by simp [E',len]
    have cp := W5ak.pt_call (L:=E') (Q:=fun m=>Q m ∧ HeapAt m aT V)
      (cl_pt hw hl (pos₄ C es i b) (dim C i) (C.drop (i+1)) (selM C i) aT (pinT C es i b) hpLen (ks_le C i))
      clampA rfl (by rw [le'];simp [clampA,Atom.WS]) (fun _ h=>⟨ev',h.2⟩) (fun _ _=>rfl)
    exact pt_mono cp le_rfl (max_le fc (by show 0≤B;omega)))
  rw [len] at hp2
  have vl : (encL (pinT C es i b)).length = selM C i+2 := by simp [encL,hpLen]
  rw [vl] at hp2
  dsimp only [C,es] at hp2 vl
  apply pt_eq (pt_mono hp2 (by omega) (max_le le_rfl le_rfl))
  rw [clG_eq]

end
end LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
