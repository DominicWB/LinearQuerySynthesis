import LinearQuerySynthesis.RandomSubcubic.WiredRowsCandidate

/-! Load a matrix already represented by **two** signed fields per entry.
The two algebraic extension fields start at zero and alias one pre-existing
constant. The public candidate work width may differ from the input width.
No entry or computed wire layout depends on whether the candidate passes. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredRowsInput
open SLC Exec WiredRows WordNumerics ComplexWire
set_option maxHeartbeats 1200000

def lane {d k : ℕ} (X : Gaussian d k) (i : Fin d) (j : Fin k) : Fin 2 → ℤ :=
  ![X.re i j,X.im i j]

def inject4 {α : Type} {d k : ℕ} (R : Fin d → Fin k → Fin 2 → α) (z : α) (u : ℕ) : α :=
  if h : u<cells d k then
    let p := (pos d k).symm ⟨u,h⟩
    if h' : p.2.2.val<2 then R p.1 p.2.1 ⟨_,h'⟩ else z
  else z

def source {d k : ℕ} (e : ℕ) (X : QArr d k) := inject4 (lane (encode e X.get)) 0

theorem initial {d k e m : ℕ} (X : QArr d k) (h : StageWidths.Fits e m X.get) (i : Fin d) (j : Fin k) :
    atEntry (X,QArr.ofMat 0) i j = atEntry (decoded e (read (source e X) 0)) i j := by
  have he := congrFun (congrFun (decode_encode h) i) j
  change _ = X.get i j at he
  rw [decoded_at]
  simp [atEntry, WiredRows.decode, WiredRows.read, source, inject4, lane, ←he,ComplexWire.decode]
  rfl

theorem bounds {d k e m w : ℕ} (X : QArr d k) (h : StageWidths.Fits e m X.get)
    (hw : e+m≤w) : ∀ u<cells d k, |source e X u| ≤ (2^w:ℕ) := by
  intro u hu
  have hG := bounded_mono (encode_bound h) hw
  obtain ⟨⟨i,j,a⟩,ha⟩ := (pos d k).surjective (⟨u,hu⟩:Fin (cells d k))
  simp only [source,inject4,dite_eq_left hu,←ha,Equiv.symm_apply_apply]
  have absBound {x : ℤ} (hh : x.natAbs ≤ 2^w) : |x| ≤ (2^w:ℕ) := by
    rw [←Int.natCast_natAbs]; exact (show (x.natAbs:ℤ) ≤ ((2^w:ℕ):ℤ) by exact_mod_cast hh)
  fin_cases a
  · exact absBound (hG i j).1
  · exact absBound (hG i j).2
  · simp
  · simp

def pins {d k : ℕ} (W z₀ : ℕ) (R : Fin d → Fin k → Fin 2 → List ℕ) :=
  inject4 (fun i j a => WiredScreen.resize (R i j a) W) (List.replicate W z₀)

theorem pins_spec {d k e w W base z₀ : ℕ} (X : QArr d k) (mem : ℕ → ZMod 2)
    (R : Fin d → Fin k → Fin 2 → List ℕ) (hw : 1≤w) (hz : mem z₀=0) (hb : z₀<base)
    (data : ∀ i j a, let x := lane (encode e X.get) i j a
      Holds mem (R i j a) w x ∧ Below base (R i j a) ∧ InRange w x) :
    ∀ u<cells d k, Holds mem (pins W z₀ R u) W (source e X u) ∧ Below base (pins W z₀ R u) := by
  intro u hu
  unfold pins source inject4
  simp only [dite_eq_left hu]
  split
  · rename_i h
    let t := (pos d k).symm ⟨u,hu⟩
    have H := data t.1 t.2.1 ⟨_,h⟩
    exact WiredScreen.resize_port mem ⟨H.1,H.2.1⟩ hw H.2.2 W
  · have hh := numW_replicate mem z₀ W
    simp only [hz,ZMod.val_zero,Nat.add_zero,Nat.zero_mul] at hh
    exact ⟨⟨List.length_replicate,by simp [hh]⟩,fun a ha => (List.mem_replicate.mp ha).2 ▸ hb⟩

end LinearQuerySynthesis.RandomSubcubic.WiredRowsInput
