import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

private theorem mat_keptR {Y : GLay} {n j d r Lr Q : ℕ}
    (hn : n+1 ≤ Y.D) (hj : j ≤ Y.D) (hd : d ≤ Y.D)
    (hL : Lr = Y.OL d ∨ Lr = Y.LL j ∨ Lr = Y.S d 11 ∨ Lr = Y.S d 12)
    (hQ : Q = Y.S d 13 ∨ Q = Y.S d 14) (hr : KeptR Y n j 0 r) :
    ¬WM Y n d Lr Q r := by
  simp only [KeptR, WM, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at *
  omega

private theorem mat_keptA {Y : GLay} {j d A B : ℕ} (hj : j ≤ Y.D) (hd : d ≤ Y.D)
    (hA : A = Y.OA d ∨ A = Y.XA d ∨ A = Y.YA d ∨ A = Y.LA j) (hb : KeptA Y j 0 B) : B ≠ A := by
  simp only [KeptA, GLay.LA, GLay.OA, GLay.XA, GLay.YA] at *
  omega

theorem matP_app {Y : GLay} {G : GPar} (H : GHyp Y G) {n j d A Lr Q : ℕ} (a b : GlW)
    (ha : MatOk Y G n j d A Lr Q a) (hb : MatOk Y G n j d A Lr Q b) :
    MatOk Y G n j d A Lr Q (.app a b) := by
  intro c₀ ns ls s q acc hn hj hnD hjD hdD h0 hL hQ hA hc hok hsz hvb hq hqZ hlen hacc hfit
  let xs := a.eval G.E c₀ ns ls
  let ys := b.eval G.E c₀ ns ls
  change acc.length + min q (xs ++ ys).length < _ at hfit
  simp only [List.length_append] at hfit
  change wOk G c₀ ns a ∧ wOk G c₀ ns b at hok
  change a.sz+b.sz+1 ≤ Y.D at hsz
  obtain ⟨a1,a2,a3,a4,a5⟩ := ha c₀ ns ls s q acc hn hj hnD hjD hdD h0 hL hQ hA hc hok.1
    (by omega) hvb hq hqZ hlen hacc (show acc.length + min q xs.length < _ by omega)
  let t := ((Y.matP n j d A Lr Q a).run s).val
  change LStore t A 0 (acc ++ xs.take q) at a1
  change t.reg Lr = (acc.length + min q xs.length : ℕ) at a2
  change t.reg Q = (q - min q xs.length : ℕ) at a3
  have ht : GCtx Y G c₀ ns ls t := hc.of_only a4 H.ga h0
    (fun r hr => mat_keptR hnD hjD hdD hL hQ (by simpa only [hn,hj] using hr))
    (fun B hB => mat_keptA hjD hdD hA (by simpa only [hj] using hB))
  let rest := q-xs.length
  have hr : q-min q xs.length = rest := by dsimp [rest]; omega
  have hsz' : (acc ++ xs.take q).length = acc.length + min q xs.length := by simp
  have htlen : t.reg Lr = (acc ++ xs.take q).length := hsz' ▸ a2
  have hsum : min q xs.length + min rest ys.length = min q (xs.length+ys.length) := by dsimp [rest]; omega
  obtain ⟨b1,b2,b3,b4,b5⟩ := hb c₀ ns ls t rest (acc ++ xs.take q) hn hj hnD hjD hdD h0 hL hQ hA ht
    hok.2 (by omega) hvb (hr ▸ a3) (by dsimp [rest]; omega) htlen a1
    (by rw [hsz']; change acc.length+min q xs.length+min rest ys.length < _; omega)
  change LStore _ A 0 (acc ++ (xs++ys).take q) ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.take_append, List.append_assoc, rest, xs, ys, GLay.matP, Prog.run, t] using b1
  · have heq : (acc ++ xs.take q).length+min rest ys.length = acc.length+min q (xs++ys).length := by
      rw [hsz', List.length_append]; omega
    exact heq ▸ b2
  · have heq : rest-min rest ys.length = q-min q (xs++ys).length := by
      dsimp [rest]; rw [List.length_append]; omega
    exact heq ▸ b3
  · exact (a4.trans b4).mono (fun r h => h.elim id id) (fun B h => h.elim id id)
  · exact Nat.add_le_add a5 b5

end LinearQuerySynthesis.IBC.D11G.GLM
