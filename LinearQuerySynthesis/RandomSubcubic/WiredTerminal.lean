import LinearQuerySynthesis.RandomSubcubic.WiredChainOracle
import LinearQuerySynthesis.FbCirc.TermSpec

/-! Total terminal-word arithmetic, also on failed tapes. The entry guard
alone does not imply a bound on a column's total mass. In that case lookup
one yields all zeros and lookup two uses residues modulo Q+1 for the left
endpoint and length. No unitarity or success promise is used here. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredTerminal
open OracleRecords Exec TermS
set_option maxHeartbeats 900000

/-- The familiar terminal identity also *characterises* the overflow test. -/
theorem total_len {d Q : ℕ} (ms : Fin d → ℚ) (hm : ∀ i, 0≤ms i) (ph : Fin d → ℕ) :
    (∑ x, (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).len x) = max (cumF Q ms d) Q := by
  rw [Fintype.sum_sum_type]
  simp only [ampRecs_len,lenOf,Finset.univ_unique,Finset.sum_singleton]
  rw [Fin.sum_univ_eq_sum_range (fun j => cumF Q ms (j + 1) - cumF Q ms j) d,
    Finset.sum_range_tsub (cumF_mono Q hm) d,cumF_zero,Nat.sub_zero]
  omega

def label {d : ℕ} (k : ℕ) : Fin d ⊕ Unit := if h : k<d then .inl ⟨k,h⟩ else .inr ()

def pick (d t : ℕ) (f : ℕ → ℕ) := Nat.findGreatest (fun k => f k≤t) d

/-- `pick` searches d+1 indices even when the offset register has Q states. -/
theorem pick_interval {d Q : ℕ} (ms : Fin d → ℚ) (hm : ∀ i, 0≤ms i) (t : Fin Q) :
    let x := label (d:=d) (pick d t (cumF Q ms))
    leftOf Q ms x≤t ∧ (t:ℕ)<leftOf Q ms x+lenOf Q ms x := by
  let k := pick d t (cumF Q ms)
  have hk : k≤d := Nat.findGreatest_le _
  have hl : cumF Q ms k≤t := Nat.findGreatest_spec (P := fun j => cumF Q ms j≤t) (m:=0)
    (Nat.zero_le d) (by simp [cumF_zero])
  change leftOf Q ms (label k)≤t ∧ _ < leftOf Q ms (label k)+lenOf Q ms (label k)
  by_cases h : k<d
  · have hn := Nat.findGreatest_is_greatest (P := fun j => cumF Q ms j ≤ t) (Nat.lt_succ_self k) h
    change ¬ cumF Q ms (k+1)≤t at hn
    have hm' := cumF_mono Q hm (Nat.le_succ k)
    simp only [label,dite_eq_left h,leftOf,lenOf]
    omega
  · have e : k=d := by omega
    simp only [label,dite_eq_right h,leftOf,lenOf]
    rw [e] at hl
    have ht := t.isLt
    omega

/-- The modular record even if a column has excessive mass. -/
def digits {d : ℕ} (Q B : ℕ) (ms : Fin d → ℚ) (ph : Fin d → ℕ) (x : Fin d ⊕ Unit) : ℕ :=
  recIdx Q B (leftOf Q ms x % (Q+1)) (lenOf Q ms x % (Q+1)) (phOf ph x % B)

theorem rec_mod {d Q B K : ℕ} [NeZero B] (ms : Fin d → ℚ) (hm : ∀ i, 0≤ms i)
    (ph : Fin d → ℕ) (x : Fin d ⊕ Unit) :
    recCode K Q B (recOfR Q B (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) x)=
      natBits K (digits Q B ms ph x) := by
  rw [recCode,enumCode,index_recT]
  simp only [recOfR,Fin.val_ofNat,ampRecs_left Q hm,ampRecs_len,ampRecs_ph]
  rfl

/-- Select the first record, including all-zero on an overfull column. -/
def first {d : ℕ} (K₁ K₂ Q B : ℕ) (ms : Fin d → ℚ) (ph : Fin d → ℕ) (t : ℕ) :=
  if cumF Q ms d≤Q then
    let x := label (d:=d) (pick d t (cumF Q ms))
    Fin.append (natBits K₁ (codeOf x)) (natBits K₂ (digits Q B ms ph x))
  else 0

theorem first_spec {d K₁ K₂ Q B : ℕ} [NeZero d] [NeZero B] (ms : Fin d → ℚ)
    (hm : ∀ i, 0≤ms i) (ph : Fin d → ℕ) (t : Fin Q) :
    wordR₁ K₁ K₂ Q B codeT (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) lgT t =
      first K₁ K₂ Q B ms ph t := by
  let r := ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph
  let x := label (d:=d) (pick d t (cumF Q ms))
  by_cases ok : cumF Q ms d≤Q
  · have eq := ampRecs_sum Q hm ph ok
    have h := pick_interval ms hm t
    have hit : ivLabel Enum.equiv r.len eq t=x := ivLabel_eq _ _ _ t x
      (by rw [show ivLeft Enum.equiv r.len (Enum.equiv x)=_ from ampRecs_left Q hm ph x]; exact h.1)
      (by rw [show ivLeft Enum.equiv r.len (Enum.equiv x)=_ from ampRecs_left Q hm ph x,
              show r.len x=_ from ampRecs_len Q ms ph x]; exact h.2)
    unfold wordR₁ first
    rw [dite_eq_left eq,ite_eq_left ok,hit,codeT_lgT,rec_mod ms hm]
  · have bad : (∑ x, r.len x)≠Q := by rw [show (∑ x,r.len x)=_ from total_len ms hm ph]; omega
    unfold wordR₁ first
    rw [dite_eq_right bad,ite_eq_right ok]

/-- Second lookup decodes a label even when the first lookup rejected. -/
def second {d : ℕ} (K₁ K₂ Q B : ℕ) (ms : Fin d → ℚ) (ph : Fin d → ℕ) (bits : ℕ) :=
  let x : Fin d ⊕ Unit := if h : bits<2*d ∧ bits%2=0 then .inl ⟨bits/2, by omega⟩ else .inr ()
  Fin.append (0 : Fin K₁ → ZMod 2) (natBits K₂ (digits Q B ms ph x))

theorem second_spec {d K₁ K₂ Q B : ℕ} [NeZero d] [NeZero B] (ms : Fin d → ℚ)
    (hm : ∀ i, 0≤ms i) (ph : Fin d → ℕ) (lb : Fin K₁ → ZMod 2) :
    wordR₂ K₁ K₂ Q B decT (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) lb =
      second K₁ K₂ Q B ms ph (bitsNat lb) := by
  unfold wordR₂ second
  rw [rec_mod ms hm,decT_eq]

/-- Total arithmetic at a public terminal dimension. Column, offset and
label fields come from explicit mixed-radix division, not enumeration
of the terminal register. Only the numbered register and tag are dynamic. -/
def dense {d L K₁ K₂ Q : ℕ} {T : Type} [DecidableEq T]
    (prec b : ℕ) (X : Matrix (Fin d) (Fin d) QC) (t₁ t₂ tag : T) (v : ℕ) : Fin (K₁+K₂) → ZMod 2 :=
  let j := v / Enum.card (TW d K₁ K₂ Q)
  let lo := v % Enum.card (Scr K₁ K₂ Q)
  let ms : Fin d → ℚ := fun i => if h:j<d then QC.normSq (X i ⟨j,h⟩)/4 else 0
  let ph : Fin d → ℕ := fun i => if h:j<d then angleIdx prec b (X i ⟨j,h⟩) else 0
  if v<Enum.card (TReg d L K₁ K₂ Q) then
    if tag=t₁ then first K₁ K₂ Q (2^b) ms ph (lo%Q)
    else if tag=t₂ then second K₁ K₂ Q (2^b) ms ph (lo/Q/(2^K₂*2^K₁)) else 0
  else 0

private theorem column {d L : ℕ} (X : Matrix (Fin d) (Fin d) QC) (c : Fin d ⊕ Fin L)
    (prec b j : ℕ) (e : (Enum.equiv c).val=j) :
    colMs X c=(fun i => if h:j<d then QC.normSq (X i ⟨j,h⟩)/4 else 0) ∧
    colPh prec b X c=(fun i => if h:j<d then angleIdx prec b (X i ⟨j,h⟩) else 0) := by
  cases c with
  | inl i =>
    change i.val=j at e
    subst j
    simp only [i.isLt,dite_true]
    exact ⟨rfl,rfl⟩
  | inr k =>
    change d+k.val=j at e
    have hn : ¬j<d := by omega
    simp only [hn,dite_false]
    exact ⟨rfl,rfl⟩

theorem dense_eq {d L K₁ K₂ Q : ℕ} [NeZero d] [NeZero Q] {T : Type} [DecidableEq T]
    (prec b : ℕ) (X : Matrix (Fin d) (Fin d) QC) (t₁ t₂ tag : T) (v : ℕ) :
    dense (L:=L) (K₁:=K₁) (K₂:=K₂) (Q:=Q) prec b X t₁ t₂ tag v =
      termWordN d L K₁ K₂ Q (2^b) t₁ t₂ (termRecsQ Q prec b X) tag v := by
  by_cases hr : v<Enum.card (TReg d L K₁ K₂ Q)
  · let y : TReg d L K₁ K₂ Q := Enum.equiv.symm ⟨v,hr⟩
    obtain ⟨cj,ct,cb⟩ := dec_treg hr
    obtain ⟨ms,ph⟩ := column X y.1 prec b _ cj
    have hn := colMs_nonneg X y.1
    simp only [dense,ite_eq_left hr,termWordN,dite_eq_left hr]
    change _ = termWordR _ _ _ _ _ y
    unfold termWordR
    rw [termRecsQ_col Q prec b X y.1]
    by_cases a : tag=t₁
    · rw [ite_eq_left a,ite_eq_left a,first_spec _ hn,ms,ph,ct]
    · rw [ite_eq_right a,ite_eq_right a]
      by_cases a' : tag=t₂
      · rw [ite_eq_left a',ite_eq_left a',second_spec _ hn,ms,ph,cb]
      · simp [a']
  · simp [dense,termWordN,hr]

def numeric {C : Config} (X : ArrayAt C 0) (tag : Tag C) (v : ℕ) : Code C :=
  if fits X then dense (d:=C.d₀) (L:=C.L) (Q:=C.Q) C.prec C.Bbits X.get
    (recordTag C 0 0) (recordTag C 0 1) tag v else 0

theorem numeric_eq {C : Config} [NeZero C.Q] (b : Bank C) (E : Engine C) (X : ArrayAt C 0)
    (tag : Tag C) (v : ℕ) : numeric X tag v=readWord b E 0 X tag v := by
  let _ : NeZero C.d₀ := ⟨Nat.ne_of_gt C.positive⟩
  by_cases hx : fits X=true
  · simp only [readWord,numeric,hx,ite_true]
    exact dense_eq ..
  · simp [numeric,readWord,hx]

end LinearQuerySynthesis.RandomSubcubic.WiredTerminal
