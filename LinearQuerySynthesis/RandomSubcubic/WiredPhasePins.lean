import LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid

/-! Zero-extend each K-bit address coordinate into the arithmetic input width,
using an existing zero pin for all upper bits, and transport a standalone word
through the shared-wiring wrapper. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid
open SLC WiredProduct Exec

def pack (K L W zeroPin : ℕ) (pin : ℕ → ℕ → ℕ) : List ℕ :=
  List.ofFn fun j : Fin ((L+1)*W) => if j.val%W<K then pin (j.val/W) (j.val%W) else zeroPin

theorem pack_spec {K L W base zeroPin : ℕ} (z : Grid (2^K) L) (pin : ℕ → ℕ → ℕ)
    (mem : Mem) (hK : K≤W) (hW : 0<W) (hz : mem zeroPin=0) (hb : zeroPin<base)
    (hp : ∀ i<L+1, ∀ t<K, pin i t<base ∧ mem (pin i t) = ((data z i / 2^t % 2 : ℕ):ZMod 2)) :
    let ps := pack K L W zeroPin pin
    ps.length=(L+1)*W ∧ Below base ps ∧ input mem ps = inBits W (L+1) (grid z) := by
  let ps := pack K L W zeroPin pin
  have hl : ps.length=(L+1)*W := List.length_ofFn
  have rowLt (j : ℕ) (hj : j<(L+1)*W) : j/W<L+1 := (Nat.div_lt_iff_lt_mul hW).2 hj
  have eq (j : ℕ) (hj : j<(L+1)*W) :
      ps[j]'(hl ▸ hj) = if j%W<K then pin (j/W) (j%W) else zeroPin := List.getElem_ofFn ..
  refine ⟨hl,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ha
    rw [eq _ (hl ▸ hj)]
    split
    · rename_i hi; exact (hp _ (rowLt j (hl ▸ hj)) _ hi).1
    · exact hb
  · funext j
    change input mem ps j = _
    by_cases hj : j<(L+1)*W
    · simp only [input,dite_eq_left (hl ▸ hj),inBits,ite_eq_left hj]
      rw [eq j hj]
      have powlt : (data z (j/W):ℤ)<2^W := by
        exact_mod_cast (lt_mod z (j/W)).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hK)
      have modv := Int.emod_eq_of_lt (show 0≤(data z (j/W):ℤ) by positivity) powlt
      simp only [grid,modv,Int.toNat_natCast]
      split
      · rename_i ht; exact (hp _ (rowLt j hj) _ ht).2
      · rename_i hn
        have hdiv : data z (j/W) / 2^(j%W)=0 := Nat.div_eq_of_lt
          ((lt_mod z _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hz,hdiv]
    · simp [input,hl,hj,inBits]

theorem linked_word {base W : ℕ} (mem : Mem) (ps : List ℕ) (gs : List Gt) (ws : List ℕ)
    (hp : Below base ps) (wf : WF ps.length gs) {v : ℤ} (H : Holds (run (input mem ps) ps.length gs) ws W v) :
    let rs := ws.map (port base (ps.length+gs.length))
    Holds (run mem base (link base ps gs)) rs W v ∧ Below (base+(link base ps gs).length) rs := by
  refine ⟨⟨by simpa using H.1,?_⟩,?_⟩
  · rw [port_word base ps gs mem hp wf]; exact H.2
  · intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    rw [WiredProduct.length]
    have := port_lt base (ps.length+gs.length) x; omega
end LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid
