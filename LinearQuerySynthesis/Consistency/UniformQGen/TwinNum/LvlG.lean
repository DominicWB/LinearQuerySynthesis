import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Lvl
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.GVal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`xfers_twin`: several table entries brought into the frame (`xfer_twin` in a row). `lvlNPI`: the
frame `[n, p, i]`, the entries `js`, binders `Lb`, then `T`: an `NPITwin`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open IBC IBC.LP IBC.LP.TN Elem Elem.GenQ

attribute [local irreducible] gv

/-- Bring the entries `js` into the frame, then `T`. -/
def xfersP : ℕ → List ℕ → LProg → LProg
  | _, [], T => T
  | k, j :: js, T => .count ((txP j).call 2 (k + 1) [.var 0, .var 1]) (xfersP (k + 1) js T)

/-- The work of the transfers. -/
def costX (n p : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js => 4 + (2 ^ 16 * (n + p + 1) + (2 + gv n p j * (2 + 2))) + costX n p js

theorem xfers_twin (n p B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) :
    ∀ (js : List ℕ) (V : List ℕ), V.getD 0 0 = n → V.getD 1 0 = p → 2 ≤ V.length → (∀ j ∈ js, j < 152) →
    ∀ {T : LProg} {O : List ℤ} {WT : ℕ},
    IsTwin T (V.length + js.length) (fun ys _ => ys = (V ++ js.map (gv n p)).map (fun x : ℕ => (x : ℤ)))
      (fun _ _ => O) (fun _ => WT) (fun _ => B) →
    IsTwin (xfersP V.length js T) V.length (fun xs _ => xs = V.map (fun x : ℕ => (x : ℤ))) (fun _ _ => O)
      (fun _ => costX n p js + WT) (fun _ => B)
  | [], V, _, _, _, _, T, O, WT, hT => by
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] at hT
    simp only [xfersP, costX, Nat.zero_add]
    exact hT
  | j :: js, V, h0, h1, hk, hjs, T, O, WT, hT => by
    have ih := xfers_twin n p B hB js (V ++ [gv n p j])
      (by rw [List.getD_append _ _ _ _ (by omega)]; exact h0)
      (by rw [List.getD_append _ _ _ _ (by omega)]; exact h1) (by simp; omega)
      (fun x hx => hjs x (by simp [hx]))
      (T := T) (O := O) (WT := WT)
      (by
        have e : (V ++ [gv n p j]).length + js.length = V.length + (j :: js).length := by simp; omega
        rw [e]
        refine TW5.weaken hT (fun _ _ _ hp => by rw [hp]; simp) (fun _ _ _ _ => rfl)
          (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    have e2 : (V ++ [gv n p j]).length = V.length + 1 := by simp
    rw [e2] at ih
    have hx := xfer_twin (V.map (fun x : ℕ => (x : ℤ))) (by simp) n p (by rw [getD_map_cast, h0])
      (by rw [getD_map_cast, h1]) hk j (hjs j (by simp))
      (TW5.weaken ih (fun _ _ _ hp => by rw [hp]; simp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl)) B hB le_rfl
    refine TW5.weaken hx (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
      (fun _ _ _ _ => le_rfl)
    simp only [costX]
    omega

/-- **A level table**: the entries `js`, the binders `Lb`, then `T`. -/
theorem lvlNPI (js : List ℕ) (hjs : ∀ j ∈ js, j < 152) (Lb : List Stp) (hok : Lb.all stpOK = true)
    (hws : LetsWS (3 + js.length) Lb) {T : LProg} (v : (n p i : ℕ) → i ≤ Prm.J n → List ℤ)
    (WT : ℕ → ℕ → ℕ → ℕ) (C : ℕ) (hC : 1024 ≤ C)
    (hvals : ∀ n p i, i ≤ Prm.J n → ∀ B, 1024 * (n + p + 1) ≤ B →
      ∀ x ∈ nLets Lb ([n, p, i] ++ js.map (gv n p)), x < 2 ^ B)
    (hT : ∀ n p i (hi : i ≤ Prm.J n) B, 1024 * (n + p + 1) ≤ B →
      IsTwin T (3 + js.length + Lb.length)
        (fun ys _ => ys = (nLets Lb ([n, p, i] ++ js.map (gv n p))).map (fun x : ℕ => (x : ℤ)))
        (fun _ _ => v n p i hi) (fun _ => WT n p i) (fun _ => B))
    (hW : ∀ n p i, i ≤ Prm.J n → costX n p js + (Lb.length + WT n p i) ≤ C * (n + p + 1) ^ 2) :
    NPITwin v := by
  refine ⟨xfersP 3 js (letsP Lb T), C, 2, fun n p i hi => ?_⟩
  have hs : 1 ≤ n + p + 1 := by omega
  have hB : 1024 * (n + p + 1) ≤ C * (n + p + 1) := Nat.mul_le_mul_right _ hC
  have hl := tbl_twin Lb ([n, p, i] ++ js.map (gv n p)) (by simp; omega) hok hws (hT n p i hi _ hB)
    (Lb.length + WT n p i) (C * (n + p + 1)) le_rfl le_rfl (hvals n p i hi _ hB)
  have hx := xfers_twin n p (C * (n + p + 1)) hB js [n, p, i] rfl rfl (by simp) hjs (T := letsP Lb T)
    (O := v n p i hi) (WT := Lb.length + WT n p i)
    (by simpa using hl)
  exact TW5.weaken hx (fun _ _ _ hq => by rw [hq]; rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => hW n p i hi) (fun _ _ _ _ => le_rfl)

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
