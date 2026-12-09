import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualHeader
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualPrepared
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualRange
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Macro
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

def fillRegs (Y : Lay) (d : ℕ) : List (ℕ × Option ℕ) := [(9,some (Y.SL d)),(12,none),(13,none)]
def blockRegs (Y : Lay) (d : ℕ) : List (ℕ × Option ℕ) :=
  [(0,some Y.b),(1,some (Y.b+1)),(2,some (Y.b+2)),(5,some (Y.b+6)),(9,some (Y.SR d)),(10,none),(11,some (Y.SL d))]

def rawHeader (Y : Lay) (d : ℕ) : Prog :=
  .seq (header Y.BB (fillRegs Y d)) (.seq (B1b.fillL Y.BB (Y.AA+4) 1) (header Y.BB (blockRegs Y d)))

set_option maxHeartbeats 1500000 in
theorem raw_header {Y : Lay} {F : Fx} {y : CSY} {s : St} {L d K₁ K₂ k : ℕ} {args : List (ℕ × ℕ)}
    (H : HypB Y F K₁ K₂) (room : CacheRoom Y) (hd : d < Y.D) (hL : L ≤ Y.D)
    (fr : FitY F y) (hy : GoodY F y) (hr : RelY Y F (BCYc.crY Y F) y s)
    (argData : BCY.LSt s Y.AA 0 (ATY.awOf F y.cs args))
    (na : s.reg (Y.SR d) = (args.length : ℤ)) (no : s.reg (Y.SL d) = k) (hk : args.length + k < 2^F.Z) :
    let s' := ((rawHeader Y d).run s).val
    Prepared Y F y s' args [] (List.range k) ∧ RelY Y F (BCYc.crY Y F) y s' ∧
    FrY Y L d s s' ∧ s'.arr 1 = s.arr 1 ∧ s'.out = s.out ∧
    ((rawHeader Y d).run s).cost ≤ 80*cB F.Z+(k+1)*(4*W11aeT.U (F.Z+2) F.v) := by
  have BB : Y.BB = Y.b+8+5*Y.D := rfl
  have CB : Y.CB = Y.b+8 := rfl
  have SB : Y.SB = Y.b+8+Y.D := rfl
  have SR : Y.SR d = Y.SB+4*d := rfl
  have SL : Y.SL d = Y.SB+4*d+1 := rfl
  have AA : Y.AA = Y.a+Y.D := rfl
  have z := H.fr
  have g := H.g3
  have hb8 := H.b8
  have hroom : Y.g+2+2*Y.T+6 ≤ Y.a := room
  have pw : 2^(F.Z+1) = 2^F.Z * 2 := pow_succ _ _
  have pw' : 2^(F.Z+2) = 2^(F.Z+1) * 2 := pow_succ _ _
  have fit : y.k+(y.nv+2)*(F.W+1) < 2^F.Z := fr.1
  have zn : y.nv+2 ≤ (y.nv+2)*(F.W+1) := Nat.le_mul_of_pos_right _ (by omega)
  have zw : F.W+1 ≤ (y.nv+2)*(F.W+1) := Nat.le_mul_of_pos_left _ (by omega)
  have z0 : F.z0 < y.k := hy.good.z0
  have rn : s.reg (Y.b+6) = (y.nv : ℤ) := hr.rel.rnv
  have rk : s.reg Y.b = (y.k : ℤ) := hr.rel.rk
  obtain ⟨fill, keep₁, ar₁, out₁, tc₁⟩ := header_spec (Z := F.Z) (b := Y.BB) (by omega) (fillRegs Y d) s
    (by simp [fillRegs]) (by
      intro i j hm
      simp only [fillRegs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with he | he | he <;> cases he <;> simp [source, no] <;> omega)
  let s₁ := ((header Y.BB (fillRegs Y d)).run s).val
  have low₁ (i : ℕ) (hi : i < Y.BB) : s₁.reg i = s.reg i := keep₁ i (fun _ _ _ => by omega)
  obtain ⟨s₂, ⟨eq₂, tc₂⟩, range, ar₂, reg₂, out₂⟩ := range_output (s := s₁) (Z := F.Z+1) (v := F.v)
    (a := Y.AA+4) (b := Y.BB) (k := k) (by omega) (by omega) (by omega)
    ((fill 9 (some (Y.SL d)) (by simp [fillRegs])).trans no)
    (fill 12 none (by simp [fillRegs])) (fill 13 none (by simp [fillRegs]))
  have low₂ (i : ℕ) (hi : i < Y.BB) : s₂.reg i = s.reg i := (reg₂ _ (by omega) (by omega)).trans (low₁ _ hi)
  obtain ⟨reg₃, keep₃, ar₃, out₃, tc₃⟩ := header_spec (Z := F.Z) (b := Y.BB) (by omega) (blockRegs Y d) s₂
    (by simp [blockRegs]) (by
      intro i j hm
      simp only [blockRegs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with he | he | he | he | he | he | he <;> cases he <;>
        simp [source, low₂ _ (by omega : Y.b < Y.BB), low₂ _ (by omega : Y.b+1 < Y.BB),
          low₂ _ (by omega : Y.b+2 < Y.BB), low₂ _ (by omega : Y.b+6 < Y.BB),
          low₂ _ (by omega : Y.SR d < Y.BB), low₂ _ (by omega : Y.SL d < Y.BB),
          rk, rn, hr.rel.rW, hr.rel.rz0, na, no] <;> omega)
  let s₃ := ((header Y.BB (blockRegs Y d)).run s₂).val
  have e : ((rawHeader Y d).run s).val = s₃ := by
    change ((header Y.BB (blockRegs Y d)).run ((B1b.fillL Y.BB (Y.AA+4) 1).run s₁).val).val = s₃
    rw [eq₂]
  have low₃ (i : ℕ) (hi : i < Y.BB) : s₃.reg i = s.reg i :=
    (keep₃ i (fun _ _ _ => by omega)).trans (low₂ _ hi)
  have arr₃ (A : ℕ) (hA : A ≠ Y.AA+4) : s₃.arr A = s.arr A :=
    (congrFun ar₃ A).trans ((ar₂ _ hA).trans (congrFun ar₁ A))
  dsimp only
  rw [e]
  refine ⟨?_, ⟨GY.relV_of_low hr.rel low₃ (fun A hA => arr₃ A (by omega)) g hb8, ?_⟩, ?_,
    arr₃ 1 (by omega), out₃.trans (out₂.trans out₁), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => by simp at hj, ?_⟩
    · exact (reg₃ 0 (some Y.b) (by simp [blockRegs])).trans ((low₂ _ (by omega)).trans rk)
    · exact (reg₃ 1 (some (Y.b+1)) (by simp [blockRegs])).trans ((low₂ _ (by omega)).trans hr.rel.rW)
    · exact (reg₃ 2 (some (Y.b+2)) (by simp [blockRegs])).trans ((low₂ _ (by omega)).trans hr.rel.rz0)
    · exact (reg₃ 5 (some (Y.b+6)) (by simp [blockRegs])).trans ((low₂ _ (by omega)).trans rn)
    · exact (reg₃ 9 (some (Y.SR d)) (by simp [blockRegs])).trans ((low₂ _ (by omega)).trans na)
    · exact reg₃ 10 none (by simp [blockRegs])
    · simpa using (reg₃ 11 (some (Y.SL d)) (by simp [blockRegs])).trans ((low₂ _ (by omega)).trans no)
    · intro j hj; rw [arr₃ _ (by omega)]; exact argData j hj
    · intro j hj; rw [congrFun ar₃ (Y.AA+4)]; exact range j hj
  · have c : cArr Y s₃ = cArr Y s := by
      funext i j; unfold cArr; have hi := i.isLt; rw [arr₃ _ (by omega)]
    rw [c]; exact hr.cache
  · exact ⟨fun j hj => low₃ _ (by omega), fun j hj => low₃ _ (by omega), fun j hj => low₃ _ (by omega),
      fun A ha _ _ _ => arr₃ _ (by omega)⟩
  · change ((header Y.BB (fillRegs Y d)).run s).cost + (((B1b.fillL Y.BB (Y.AA+4) 1).run s₁).cost +
      ((header Y.BB (blockRegs Y d)).run ((B1b.fillL Y.BB (Y.AA+4) 1).run s₁).val).cost) ≤ _
    rw [eq₂]
    simp only [fillRegs, blockRegs, List.length_cons, List.length_nil] at tc₁ tc₃
    exact (Nat.add_le_add tc₁ (Nat.add_le_add tc₂ tc₃)).trans_eq (by ring)

end LinearQuerySynthesis.IBC.D11G.GY.Block
