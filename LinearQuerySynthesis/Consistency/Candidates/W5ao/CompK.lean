import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPBase
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CompPfx
set_option autoImplicit false

/-! Supporting definitions and lemmas (`getD_ext_lt`, `getD_ext_ge`, `EnvK`, `EnvK.at`, `frontK_pt`, `portK_pt`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5

theorem getD_ext_lt {Lx e : List ℤ} {i : ℕ} (h : i < Lx.length) : (Lx ++ e).getD i 0 = Lx.getD i 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.getD_append_lt, *]

theorem getD_ext_ge {Lx e : List ℤ} {i : ℕ} (h : Lx.length ≤ i) : (Lx ++ e).getD i 0 = e.getD (i - Lx.length) 0 :=
  List.getD_append_right _ _ _ _ h

section K

variable {d m g K s dimL b e E w V base z0 z1 w0 aU aP aR : ℕ} {W nZ N C : ℕ}
  {Lx : List ℤ} {Qx : Mem → Prop} {aZ aC : ℕ} {vZ vC : List ℤ}

/-- The facts of the environment a continuation reads. -/
structure EnvK (Lx : List ℤ) (d m g K s dimL b e E w V base z0 z1 w0 aU aP aR W nZ aZ aC : ℕ) : Prop where
  len : Lx.length = 55
  args : ∀ i < 18, Lx.getD i 0 = (L0 d m g K s dimL b e E w V base z0 z1 w0 aU aP aR).getD i 0
  hW : Lx.getD 25 0 = (W : ℤ)
  hZ : Lx.getD 40 0 = (aZ : ℤ)
  hnZ : Lx.getD 41 0 = (nZ : ℤ)
  hC : Lx.getD 53 0 = (aC : ℤ)
  hb : Lx.getD 54 0 = ((base + nZ : ℕ) : ℤ)

theorem EnvK.at {h : EnvK Lx d m g K s dimL b e E w V base z0 z1 w0 aU aP aR W nZ aZ aC} :
    Lx.getD 4 0 = (s : ℤ) ∧ Lx.getD 6 0 = (b : ℤ) ∧ Lx.getD 10 0 = (V : ℤ) ∧ Lx.getD 12 0 = (z0 : ℤ) ∧
      Lx.getD 13 0 = (z1 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [h.args _ (by norm_num)] <;> rfl

/-- **The gates after the prefix**: the bits of `rho b`, the patch, the realification gates. -/
theorem frontK_pt {rhoT patchT gaussT : LProg} {vR vPa vGa : List ℤ} {Wr Wpa Wga : ℕ}
    (hE : EnvK Lx d m g K s dimL b e E w V base z0 z1 w0 aU aP aR W nZ aZ aC) (hQ : HMono Qx)
    (hH : ∀ mm, Qx mm → HeapAt mm aZ vZ ∧ HeapAt mm aC vC)
    (hR : ∀ Q : Mem → Prop, PT rhoT [(b : ℤ), (W : ℤ)] Q vR Wr ((N + 64).size + C))
    (hPa : ∀ (aRho : ℕ) (Q : Mem → Prop), (∀ mm, Q mm → HeapAt mm aZ vZ ∧ HeapAt mm aRho vR) →
      PT patchT [(W : ℤ), (b : ℤ), (aZ : ℤ), (nZ : ℤ), (aRho : ℤ)] Q vPa Wpa ((N + 64).size + C))
    (hGa : ∀ Q : Mem → Prop, (∀ mm, Q mm → HeapAt mm aC vC) →
      PT gaussT [(s : ℤ), (W : ℤ), (V : ℤ), ((base + nZ : ℕ) : ℤ), (z0 : ℤ), (z1 : ℤ), (aC : ℤ)] Q vGa Wga
        ((N + 64).size + C)) :
    PT (frontK rhoT patchT gaussT) Lx Qx (vPa ++ vGa) (8 * Wr + (Wpa + Wga) + 10) ((N + 64).size + C) := by
  obtain ⟨h4, h6, h10, h12, h13⟩ := hE.at
  have hl := hE.len
  refine pt_matB hl hQ (pt_callW (hR Qx) [.var 6, .var 25] rfl rfl hl (by simp [Atom.WS]) ?_ (fun _ h => h)
    (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (fun aRho => ?_)
  · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
    rw [h6, hE.hW]
  refine pt_seqB (hmono_ext hQ aRho vR) (pt_callW (hPa aRho _ (fun mm hq => ⟨(hH mm hq.1).1, hq.2⟩))
    [.var 25, .var 6, .var 40, .var 41, .var 57] rfl rfl (by simp [hl]) (by simp [Atom.WS]) ?_ (fun _ h => h)
    (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl) (pt_callW (hGa _ (fun mm hq => (hH mm hq.1).2))
    [.var 4, .var 25, .var 10, .var 54, .var 12, .var 13, .var 53] rfl rfl (by simp [hl]) (by simp [Atom.WS]) ?_
    (fun _ h => h) (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl)
  · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
    rw [getD_ext_lt (by omega), getD_ext_lt (by omega), getD_ext_lt (by omega), getD_ext_lt (by omega),
      getD_ext_ge (by omega), hE.hW, h6, hE.hZ, hE.hnZ, hl]
    rfl
  · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
    rw [getD_ext_lt (by omega), getD_ext_lt (by omega), getD_ext_lt (by omega), getD_ext_lt (by omega),
      getD_ext_lt (by omega), getD_ext_lt (by omega), getD_ext_lt (by omega), h4, hE.hW, h10, hE.hb, h12, h13,
      hE.hC]

/-- **The port after the prefix.** -/
theorem portK_pt {gportT : LProg} {vGp : List ℤ} {Wgp : ℕ}
    (hE : EnvK Lx d m g K s dimL b e E w V base z0 z1 w0 aU aP aR W nZ aZ aC)
    (hH : ∀ mm, Qx mm → HeapAt mm aZ vZ ∧ HeapAt mm aC vC)
    (hGp : ∀ Q : Mem → Prop, (∀ mm, Q mm → HeapAt mm aC vC) →
      PT gportT [(s : ℤ), (W : ℤ), (V : ℤ), ((base + nZ : ℕ) : ℤ), (z0 : ℤ), (z1 : ℤ), (aC : ℤ)] Q vGp Wgp
        ((N + 64).size + C)) :
    PT (portK gportT) Lx Qx vGp Wgp ((N + 64).size + C) := by
  obtain ⟨h4, h6, h10, h12, h13⟩ := hE.at
  refine pt_callW (hGp _ (fun mm hq => (hH mm hq).2)) [.var 4, .var 25, .var 10, .var 54, .var 12, .var 13, .var 53]
    rfl rfl hE.len (by simp [Atom.WS]) ?_ (fun _ h => h) (by simp [argsLmax, Atom.lmax]) le_rfl le_rfl
  simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
  rw [h4, hE.hW, h10, hE.hb, h12, h13, hE.hC]

end K

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
