import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackNumerics

/-! Reset a failed path to zero before the next layer, so the *same small
input width* is justified whether or not this candidate bank found a valid
child. Only the low e+4 bits of each signed word are masked. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenReset
open SLC Exec OracleRecords ComplexWireChain ComplexFeedbackInput
def N (d : ℕ) := d*(d*2)
def enum (d : ℕ) : (Fin d × Fin d × Fin 2) ≃ Fin (N d) :=
  ((Equiv.refl (Fin d)).prodCongr finProdFinEquiv).trans finProdFinEquiv
set_option maxHeartbeats 1000000

def inref {d : ℕ} (V : ℕ) (P : ArrayPins d) (t : Fin (N d*V)) :=
  let a := (enum d).symm ⟨t.val/V,Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm V] using t.isLt)⟩
  (WiredScreen.resize (P a.1 a.2.1 a.2.2) V).getD (t.val%V) 0

def gates {d : ℕ} (e live : ℕ) (P : ArrayPins d) :=
  List.ofFn (fun t : Fin (N d*(e+4)) => Gt.and live (inref (e+4) P t))

def out {d : ℕ} (base e : ℕ) (i j : Fin d) (a : Fin 2) :=
  WiredScreen.wordPins (e+4) (fun t => base+(enum d (i,j,a)).val*(e+4)+t)

def data {d : ℕ} (ok : Bool) (X : QArr d d) := if ok then X else QArr.ofMat 0

theorem reset {d w e v base live : ℕ} (X : QArr d d) (P : ArrayPins d) (src : ℕ → ZMod 2)
    (ok : Bool) (h : ArrayAtPins w base e v X P src) (hb : live<base)
    (flag : src live=if ok then 1 else 0) (safe : ok=true → fits X=true) :
    let gs := gates e live P
    WF base gs ∧ gs.length=N d*(e+4) ∧
    ArrayAtPins (e+4) (base+gs.length) e 2 (data ok X) (out base e) (run src base gs) := by
  let V := e+4
  let gs := gates e live P
  have sz : gs.length=N d*V := List.length_ofFn
  have pos : 0<V := by dsimp [V];omega
  have inp (t : Fin (N d*V)) : inref V P t < base := by
    let a := (enum d).symm ⟨t.val/V,Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm V] using t.isLt)⟩
    have b := WiredScreen.resize_port src ⟨(h.words a.1 a.2.1 a.2.2).1,(h.words a.1 a.2.1 a.2.2).2.1⟩
       h.pos (h.words a.1 a.2.1 a.2.2).2.2 V
    apply b.2
    change (WiredScreen.resize (P a.1 a.2.1 a.2.2) V).getD (t.val%V) 0 ∈ _
    rw [List.getD_eq_getElem _ _ (by rw [b.1.1];exact Nat.mod_lt _ pos)]
    exact List.getElem_mem ..
  have wf : WF base gs := by
    intro i hi
    have he : gs[i] = Gt.and live (inref V P ⟨i,sz ▸ hi⟩) := List.getElem_ofFn ..
    rw [he]
    exact ⟨hb.trans_le (Nat.le_add_right ..),(inp ⟨i,sz ▸ hi⟩).trans_le (Nat.le_add_right ..)⟩
  have coord (i j : Fin d) (a : Fin 2) (t : ℕ) (ht : t<V) :
      let ix := (enum d (i,j,a)).val
      ix*V+t<N d*V := by
    let ix := (enum d (i,j,a)).val
    change ix*V+t<N d*V
    calc
      _ < (ix+1)*V := by rw [Nat.add_mul,Nat.one_mul];omega
      _ ≤ _ := Nat.mul_le_mul_right _ (enum d (i,j,a)).isLt
  have bit (i j : Fin d) (a : Fin 2) (t : ℕ) (ht : t<V) :
      let p := (enum d (i,j,a)).val
      run src base gs (base+p*V+t) = src live * digit V (DyadicM10b.word e (coordQ (X.get i j) a)) t := by
    let p := (enum d (i,j,a)).val
    have hh := coord i j a t ht
    have hh' : p*V+t <gs.length := sz.symm ▸ hh
    have z := run_spec src base gs wf (p*V+t) hh'
    rw [show gs[p*V+t]'hh' = Gt.and live (inref V P ⟨p*V+t,hh⟩) from List.getElem_ofFn ..] at z
    have R := WiredScreen.resize_port src ⟨(h.words i j a).1,(h.words i j a).2.1⟩ h.pos (h.words i j a).2.2 V
    have div : (p*V+t)/V=p := by rw [Nat.mul_comm p V,Nat.mul_add_div pos,Nat.div_eq_of_lt ht,Nat.add_zero]
    have mod : (p*V+t)%V=t := by simp [Nat.mod_eq_of_lt ht]
    have id : inref V P ⟨p*V+t,hh⟩=(WiredScreen.resize (P i j a) V).getD t 0 := by
      unfold inref; simp only [div,mod,p,Fin.eta,Equiv.symm_apply_apply]
    rw [Gt.val,run_lt _ _ _ hb,run_lt _ _ _ (inp ⟨p*V+t,hh⟩),id,word_digit R.1 t ht] at z
    simpa only [Nat.add_assoc] using z
  have fit : StageWidths.Fits e 2 (data ok X).get := by
    cases ok with
    | true => exact (ComplexFeedbackNumerics.small h (safe rfl)).fits
    | false => exact fun i j => ⟨by simp [data,DenC],by simp [data,QC.toC_zero]⟩
  refine ⟨wf,sz,⟨pos,fit,?_⟩⟩
  intro i j a
  have hs : Holds (run src base gs) (out base e i j a) V (DyadicM10b.word e (coordQ ((data ok X).get i j) a)) := by
    apply WiredScreen.holds_of_digits
    intro t ht
    rw [bit i j a t ht,flag]
    cases ok with
    | true => simp [data,V]
    | false => fin_cases a <;> simp [data,coordQ,DyadicM10b.word,digit]
  refine ⟨hs,WiredScreen.wordPins_below _ ?_,ComplexFeedbackNumerics.signed fit (by omega) i j a⟩
  intro t ht
  have hh := coord i j a t ht
  change base+(enum d (i,j,a)).val*V+t<base+gs.length
  rw [sz,Nat.add_assoc]; exact Nat.add_lt_add_left hh _

end LinearQuerySynthesis.RandomSubcubic.WiredScreenReset
