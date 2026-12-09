import LinearQuerySynthesis.RandomSubcubic.RecordColumnMass
/-! Physical cumulative floors of the internal records, including the entire
degree-zero slice. Wire selection and sign extension are aliases, not gates. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumnMass
open SLC Exec FbC TermS RecordColumn

def wide (L k Q w : ℕ) := RecordColumnPrefix.width (dim L k) Q L w
def inputs (L k Q w z : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) (u : ℕ) :=
  WiredScreen.resize (ports L k w z r u) (wide L k Q w)
def code (L k Q b w base z o : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) :=
  (RecordColumnPrefix.emit (degree L k) (dim L k) Q b (wide L k Q w) base z o (inputs L k Q w z r)).1
def out (L k Q b w base z o : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) :=
  RecordColumnPrefix.out (degree L k) (dim L k) Q b (wide L k Q w) base z o (inputs L k Q w z r)

theorem floors {s k Q L b w base z o : ℕ} {x : ℕ → ZMod 2} {Z X : QArr s s}
    {C : QArr s k} {i : Fin s} (hw : 1≤w) (hz : z<base) (ho : o<base) (z0 : x z=0) (o1 : x o=1)
    (r : ℕ → Fin k → ℕ → List ℕ)
    (H : ∀ j<L,∀ a q,q<2 → Holds x (r j a q) w (partZ b Z X C i j a q) ∧
      Below base (r j a q) ∧ InRange w (partZ b Z X C i j a q)) :
    let w' := wide L k Q w
    let gs := code L k Q b w base z o r
    WF base gs ∧ gs.length ≤ 84*w'^2*(dim L k+1) ∧ ∀ j≤dim L k,
      let v := ((cumF Q (fun t => colMassQ b Z X C i (atLabel L k t)) j:ℕ):ℤ)
      let ws := out L k Q b w base z o r j
      Holds (run x base gs) ws w' v ∧ Below (base+gs.length) ws ∧ InRange w' v := by
  let v := values L b Z X C i
  let ps := inputs L k Q w z r
  have h := spec hz z0 r H
  have bound (u) (hu : u<2*dim L k) : (v u).natAbs ≤ 2^w := by
    obtain ⟨lo,hi⟩ := (h u hu).2.2
    have a : |v u|≤(2:ℤ)^(w-1) := abs_le.mpr ⟨lo,hi.le⟩
    rw [Int.abs_eq_natAbs] at a
    exact (show (v u).natAbs ≤ 2^(w-1) by exact_mod_cast a).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hp (u) (hu : u<2*dim L k) := WiredScreen.resize_port x ⟨(h u hu).1,(h u hu).2.1⟩ hw
    (h u hu).2.2 (wide L k Q w)
  have ha (u) (hu : u<dim L k) : degree L k u≤L := by
    unfold degree
    rw [dite_eq_left hu]
    exact Nat.le_of_lt_succ (atLabel L k ⟨u,hu⟩).1.isLt
  obtain ⟨wf,len,hs⟩ := RecordColumnPrefix.physical (degree L k) (E:=b)
    hz ho z0 o1 ps ha bound hp
  rw [mass] at hs
  exact ⟨wf,len.trans_eq (by unfold wide; ring),hs⟩

end LinearQuerySynthesis.RandomSubcubic.RecordColumnMass
