import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def mapR (Y : GLay) (n d r : ℕ) : Prop := r=Y.ns n ∨ r=Y.ns (n+1) ∨ r=Y.OL d ∨ r=Y.S d 8 ∨ r=Y.S d 9 ∨ Y.BB≤r

theorem map_keep {Y : GLay} {n j d r : ℕ} (hn : n+1≤Y.D) (hj : j≤Y.D) (hd : d≤Y.D) :
    (KeptR Y n j d r → ¬ mapR Y n d r) ∧ (KeptA Y j d r → r≠Y.OA d) := by
  simp only [KeptR,KeptA,mapR,GLay.ns,GLay.LL,GLay.OL,GLay.WR,GLay.S,GLay.tb,GLay.BB,
    GLay.LA,GLay.OA,GLay.XA,GLay.YA]
  exact ⟨by omega,by omega⟩

theorem map_inv {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k : ℕ} {gs : List Gt} {s t : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (fr : Only (mapR Y n d) (·=Y.OA d) s t) : GInv Y G c₀ ns ls k gs t := by
  apply inv.of_scratch H hc hn hj fr (fun r=>(map_keep (r:=r) hnd hjd hdd).1) (fun r=>(map_keep (r:=r) hnd hjd hdd).2)
  · simp only [mapR,GLay.RK,GLay.ns,GLay.OL,GLay.S,GLay.BB]; omega
  · intro A ha h; simp only [GLay.GA,GLay.OA] at *; omega

theorem map_gfr {Y : GLay} {n j d : ℕ} {s t : St} (hn : n+1≤Y.D) (hj : j≤Y.D) (hd : d≤Y.D)
    (fr : Only (mapR Y n d) (·=Y.OA d) s t) : GFr Y n j d s t :=
  fr.gfr (fun r=>(map_keep (r:=r) hn hj hd).1) (fun r=>(map_keep (r:=r) hn hj hd).2)

theorem map_counter (Y : GLay) (n d : ℕ) (t : St) (v : ℤ) :
    Only (mapR Y n d) (·=Y.OA d) t (t.setReg (Y.ns n) v) :=
  (Only.setReg ..).mono (fun _ e=>Or.inl e) (fun _ h=>h.elim)

set_option maxHeartbeats 600000 in
theorem map_append {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k x u : ℕ} {gs : List Gt} {os : List ℕ} {s : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d+1≤Y.D)
    (store : LStore s (Y.OA d) 0 os) (len : s.reg (Y.OL d)=os.length) (cnt : s.reg (Y.ns n)=u)
    (wv : s.reg (Y.WR (d+1))=x) (zx : x<2^G.Z) (zu : os.length+1<2^G.Z) :
    let p := Y.appendP d
    let t := (p.run s).val
    GInv Y G c₀ ns ls k gs t ∧ LStore t (Y.OA d) 0 (os++[x]) ∧ t.reg (Y.OL d)=(os.length+1:ℕ) ∧
    t.reg (Y.ns n)=u ∧ t.reg (Y.S d 9)=s.reg (Y.S d 9) ∧ GFr Y n j d s t ∧ (p.run s).cost≤8*cB G.Z := by
  have run := pushA_run (Y.OA d) (Y.OL d) (Y.WR (d+1)) s os.length len
  rw [wv] at run
  let t := (s.setArr (Y.OA d) os.length x).setReg (Y.OL d) ((os.length:ℤ)+1)
  have fr : Only (mapR Y n d) (·=Y.OA d) s t :=
    ((Only.setArr s (Y.OA d) os.length x).trans (Only.setReg _ (Y.OL d) ((os.length:ℤ)+1))).mono
      (fun _ h=>h.elim False.elim (fun e=>Or.inr (Or.inr (Or.inl e)))) (fun _ h=>h.elim id False.elim)
  have tc := pushA_cost (Z:=G.Z) (A:=Y.OA d) (Lr:=Y.OL d) (x:=Y.WR (d+1)) (t:=s)
    (by have h:=H.fit; simp only [GLay.OA,GLay.AA] at *; omega) (lt_Z_of_BB H (OL_lt_BB (by omega)).le)
    (lt_Z_of_BB H (WR_lt_BB hdd).le) len zu (by rw [wv,Int.natAbs_natCast]; exact zx)
  have eq : ((Y.appendP d).run s).val=t := run
  have st := store.snoc x; rw [Nat.zero_add] at st
  dsimp only; rw [eq]
  refine ⟨map_inv H inv hc hn hj hnd hjd (by omega) fr,(fun i hi=>st i hi),by dsimp [t]; simp,
    ?_,?_,map_gfr hnd hjd (by omega) fr,tc⟩
  · dsimp only [t]; rw [sR_ne _ _ (by simp only [GLay.ns,GLay.OL]; omega)]; exact cnt
  · dsimp only [t]; rw [sR_ne _ _ (by simp only [GLay.S,GLay.OL]; omega)]; rfl

end LinearQuerySynthesis.IBC.D11G.GLM
