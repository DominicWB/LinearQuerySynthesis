import LinearQuerySynthesis.RandomSubcubic.RecordColumnPrefix
/-! Interface between the amplitude cache and the record reader: all
floor ports at once, with width logarithmic in each count and linear
in the amplitude bit bound. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumnPrefix
open SLC SLC.WExp Exec TermS
variable (α : ℕ → ℕ)
def width (d Q A m : ℕ) := Nat.clog 2 (d+1)+Nat.clog 2 (Q+1)+Nat.clog 2 (A+1)+2*m+8
theorem sufficient (d Q A m : ℕ) :
    2^m<2^(width d Q A m-1) ∧ Q<2^(width d Q A m-1) ∧
      RecordColumnFloor.cap d Q A (2^m)<2^(width d Q A m-1) := by
  have b (k) := Nat.le_pow_clog (by decide : 1<2) (k+1)
  let a := Nat.clog 2 (d+1)
  let bq := Nat.clog 2 (Q+1)
  let c := Nat.clog 2 (A+1)
  have small : 2^m*2^m+2^m*2^m+1≤(2:ℕ)^(2*m+2) := by
    rw [show 2*m=m+m by ring,pow_add,pow_add]
    have h := Nat.one_le_two_pow (n:=m)
    have hh := Nat.mul_pos h h
    omega
  have cap : RecordColumnFloor.cap d Q A (2^m)≤2^(bq+a+(c+(2*m+2))) := by
    rw [pow_add (2:ℕ) (bq+a) (c+(2*m+2)),pow_add (2:ℕ) bq a,pow_add (2:ℕ) c (2*m+2)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (b Q) (b d)) (Nat.mul_le_mul (b A) small)
  refine ⟨Nat.pow_lt_pow_right (by decide) (by unfold width; omega),?_,?_⟩
  · exact (Nat.lt_of_lt_of_le (Nat.lt_succ_self Q) (b Q)).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold width;omega))
  · exact cap.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold bq a c width;omega))

def emit (d Q E w base z o : ℕ) (pins : ℕ → List ℕ) :=
  SLC.comp w z o base pins (2*d) (letsProg (2*d) (es α d Q E))
def out (d Q E w base z o : ℕ) (pins : ℕ → List ℕ) (j : ℕ) :=
  (emit α d Q E w base z o pins).2 (letsReg (2*d) (es α d Q E) (2*d+(d+1+j)))

theorem physical {d Q E A m base z o : ℕ} {x : ℕ → ZMod 2} {v : ℕ → ℤ}
    (hz : z<base) (ho : o<base) (z0 : x z=0) (o1 : x o=1)
    (pins : ℕ → List ℕ) (ha : ∀ i<d,α i≤A) (hv : ∀ u<2*d,(v u).natAbs≤2^m)
    (h : ∀ u<2*d,Holds x (pins u) (width d Q A m) (v u) ∧ Below base (pins u)) :
    let w := width d Q A m
    let gs := (emit α d Q E w base z o pins).1
    WF base gs ∧ gs.length≤6*w^2*(2*(d+1)*7) ∧
    ∀ j≤d,let y := ((cumF Q (RecordColumnFloor.signal α d E v) j:ℕ):ℤ)
          let p := out α d Q E w base z o pins j
          Holds (run x base gs) p w y ∧ Below (base+gs.length) p ∧ InRange w y := by
  let w := width d Q A m
  let prog := letsProg (2*d) (es α d Q E)
  have en : EnvOK id (2*d) (2*d) v v := fun _ hj => ⟨hj,rfl⟩
  obtain ⟨ow,ls,vs,rs⟩ := letsComp_spec _ id _ _ v v (ok α d Q E) en
  obtain ⟨hm,hq,c⟩ := sufficient d Q A m
  have ab (u) (hu : u<2*d) : |v u|≤((2^m:ℕ):ℤ) := by rw [Int.abs_eq_natAbs];exact_mod_cast hv u hu
  have sf := safe α (E:=E) ha v ab hm hq c
  have all (u) (hu : u<2*d+prog.length) : InRange w (wexec v (2*d) prog u) := by
    by_cases hi : u<2*d
    · rw [wexec_lt _ _ _ hi];exact inRange_of_abs (ab _ hi) hm
    · exact rs w sf _ (by omega) hu
  obtain ⟨wf,r,hg⟩ := comp_spec (by unfold w width;omega : 1≤w) prog x base pins _ v ow hz ho z0 o1 h all
  refine ⟨wf,hg.trans (Nat.mul_le_mul_left _ (ls ▸ size_bound α d Q E)),?_⟩
  intro j hj
  obtain ⟨idx,eq⟩ := vs (2*d+(d+1+j)) (by rw [len];omega)
  have h' := eq.trans (fval α d Q E v j hj)
  exact ⟨h' ▸ (r _ idx).1,(r _ idx).2,h' ▸ all _ idx⟩

end LinearQuerySynthesis.RandomSubcubic.RecordColumnPrefix
