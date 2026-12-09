import LinearQuerySynthesis.RandomSubcubic.RecordColumnArrays
/-! At a selected stage the source matrix and phase grid may have different
binary precisions and wire widths. Align them by wire aliases and consume
them together with an actual signed register holding the live row index. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Arrays.Route
open SLC SLC.WExp Exec FbC Matrix ComplexFeedbackInput
open Seed
variable {P : Shape} {d : ℕ} (R : Route P d)
def E (ea ez br : ℕ) := max ea (max ez br)
def M (n e va vz : ℕ) := n+e+va+vz+1
def wide (n e va vz L : ℕ) := Shape.W n (outBits (M n e va vz) n e) L
def portInputs (n e ea ez va vz L z₀ : ℕ) (a : ArrayPins d) (ph : ArrayPins P.s) (r : List ℕ) :=
  let w := wide n e va vz L
  R.pins (WiredScreen.resize r w) (aligned ea e w z₀ a) (aligned ez e w z₀ ph)

theorem live {n L base ea ez va vz wr wa wz zp op : ℕ} (hs : P.s≤2^n)
    {x : ℕ → ZMod 2} (zlt : zp<base) (olt : op<base) (z0 : x zp=0) (o1 : x op=1)
    {A : QArr d d} {Z : QArr P.s P.s} {a : ArrayPins d} {z : ArrayPins P.s}
    (hA : ArrayAtPins wa base ea va A a x) (hZ : ArrayAtPins wz base ez vz Z z x)
    (diagonal : Z.get=Matrix.diagonal fun l => Z.get l l)
    {reg : List ℕ} {i : Fin P.s} (hr : Holds x reg wr (i.val:ℤ)) (ir : Below base reg)
    (hw : 1≤wr) (signed : InRange wr (i.val:ℤ)) (hE : P.E=E ea ez P.b+E ea ez P.b) :
    let e := E ea ez P.b
    let w := wide n e va vz L
    let pins := R.portInputs n e ea ez va vz L zp a z reg
    let gs := Seed.code P w e L base zp op pins
    WF base gs ∧ gs.length≤6*w^2*(P.n*16+L*P.stride*(4*P.s+2)) ∧
    ∀ j<L,∀ c : Fin P.k,∀ q<2,
      let ws := Seed.port P w e L base zp op pins j c.val q
      let v := DyadicM10b.word P.b (part q ((colRow P.b Z (QArr.ofMat ((R.D A)*Z.get)) (R.C A) i (j+1)).get 0 c))
      Holds (run x base gs) ws w v ∧ Below (base+gs.length) ws ∧ InRange w v := by
  let e := E ea ez P.b
  let m := M n e va vz
  let w := wide n e va vz L
  have gea : ea≤e := Nat.le_max_left ..
  have gez : ez≤e := (Nat.le_max_left ..).trans (Nat.le_max_right ..)
  have gb : P.b≤e := (Nat.le_max_right ..).trans (Nat.le_max_right ..)
  have ma : e+va≤m := by unfold m M;omega
  have mz : e+vz≤m := by unfold m M;omega
  have mw : m+2≤w := by unfold w wide Shape.W Shape.expN m M outBits; omega
  have ha := aligned_spec hA gea (show e+va+2≤w by omega) zlt z0
  have hz := aligned_spec hZ gez (show e+vz+2≤w by omega) zlt z0
  have outI := WiredScreen.resize_port x ⟨hr,ir⟩ hw signed w
  have hi : i.val≤2^m := i.isLt.le.trans (hs.trans (Nat.pow_le_pow_right (by decide) (by unfold m M;omega)))
  have all := R.wires ha hz outI.1 outI.2 hi ma mz
  exact numerical P zlt olt z0 o1 _ hs (fun j hj => (all j hj).1) (fun j hj => (all j hj).2)
    hE (by omega) (R.values i diagonal ha.fits hz.fits)

end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Arrays.Route
