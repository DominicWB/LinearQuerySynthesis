import LinearQuerySynthesis.Consistency.RowLayout.W5bg.NumsBudget
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.Scheduled13
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.CoreFamily
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 TwinRC SLC RowTwin RecordWordRowJoined W5bf
open IBC.LP.TN IBC.LP.W5bc RowTwin.RowNumbers

theorem numsCore_pt {TW TC : LProg} {CW g : ℕ}
    (hTW : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TW 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CW * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CW))
    (core : ∀ (S : Layout) (aP aM : ℕ), S.P.Prime → S.P≤2^(S.KM+S.A) → 1≤S.R.W →
      PT TC (W5bf.eC S aP aM) (Tables S aP aM) (encGtL S.gs) (Wlayout g S) (BLayout g S))
    (S : Layout) (aP aM : ℕ) (hp : S.P.Prime) (hk : S.P≤2^(S.KM+S.A)) (hW : 1≤S.R.W) :
    PT (prefixCtx TW (numsCont TC)) (e13 S aP aM) (Tables S aP aM) (numsOut S)
      (Wlayout (cNums CW g) S) (BLayout (cNums CW g) S) := by
  let pm : Mem := ⟨[],encL (preListS S) ++ encL (Gen.RowT.mgL S.R)⟩
  have hm : Tables S 0 47 pm := by
    have h0 := heapAt_self (encL (preListS S) ++ encL (Gen.RowT.mgL S.R))
    have ln : (encL (preListS S)).length=47 := by simp [encL,preListS]
    refine ⟨heapAt_take h0,?_⟩
    have t := heapAt_drop h0
    rwa [ln] at t
  have jl := W5bf.out_le_work (core S 0 47 hp hk hW) (m:=pm) rfl ⟨rfl,hm⟩
  rw [W5bf.encGtL_length] at jl
  obtain ⟨w,cap,mono,pre,cw⟩ := numsBudget CW g S (by omega)
  have ca := pt_mono (core S aP aM hp hk hW) le_rfl mono
  have h := prefixCtx_pt hTW S aP aM hW (fun aE=>numsCont_pt S aP aM aE ca cap)
  exact pt_mono h w (max_le pre (max_le cw le_rfl))

theorem layNums_of {TW TC : LProg} {CW g : ℕ}
    (hTW : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TW 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CW * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CW))
    (core : ∀ (S : Layout) (aP aM : ℕ), S.P.Prime → S.P≤2^(S.KM+S.A) → 1≤S.R.W →
      PT TC (W5bf.eC S aP aM) (Tables S aP aM) (encGtL S.gs) (Wlayout g S) (BLayout g S)) :
    RowTwin.layNums_twinJ_statement := by
  let T := prefixCtx TW (numsCont TC)
  refine ⟨(derP (letsP W5bc.L4 (tableProg (T.call 13 118 args13)))).call 12 27 takeArgs,liftC (cNums CW g),15,?_⟩
  exact scheduled13 T (cNums CW g) numsOut (fun S aP aM hp hk hW _ _=>numsCore_pt hTW core S aP aM hp hk hW)

end LinearQuerySynthesis.RandomSubcubic.W5bgF
