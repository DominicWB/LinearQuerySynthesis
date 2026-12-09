import LinearQuerySynthesis.RandomSubcubic.RecordTerminalFront

/-! Fixed-size interface from the signed floor and angle output pins to the
record reader. Resize and padding are pin aliases; Q is generated once. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalPort
open SLC Exec TermS WiredProduct WiredChain RecordTerminalRead
set_option maxHeartbeats 1000000

def index (d a : ℕ) (T N : List ℕ) (F : ℕ → List ℕ) (i : ℕ) :=
  if i=0 then T else if i=1 then N else WiredScreen.resize (F (i-2)) (Idx.W d a)
def data (d a z base : ℕ) (F A : ℕ→List ℕ) (k j : ℕ) :=
  let W:=RecordTerminalPayload.width a
  if j=0 then WiredScreen.resize (F k) W else if j=1 then
    if k<d then WiredScreen.resize (F (k+1)) W else List.range' base W
  else if k<d then WiredScreen.resize (A k) W else List.replicate W z

def connector (d a Q B K₁ K₂ base z o q₁ q₂ : ℕ) (T N : List ℕ) (F A : ℕ→List ℕ) : Circuit :=
  let W:=RecordTerminalPayload.width a
  let c:=published d a Q B K₁ K₂ (base+W) z o q₁ q₂ (index d a T N F) (data d a z base F A)
  ⟨natG W Q++c.code,c.out⟩
def bound (d a K₁ K₂ : ℕ) :=
  let W:=RecordTerminalPayload.width a
  let w:=Idx.W d a
  W+(RecordTerminalIndex.source d*w+(2+6*w^2*(7*d+56))+1)+1+
      (d+1)*(3*W+(2+6*W^2*120)+1)+12*(K₁+K₂)*(d+1)

theorem publish {a d Q B K₁ K₂ base z o q₁ q₂ t N tag : ℕ}
    (x : Mem) (ms : Fin d → ℚ) (ph : Fin d→ℕ) (F A : ℕ→List ℕ) (T lb : List ℕ)
    {wf wp : ℕ} (sF:0<wf) (sP:0<wp)
    (Fv:∀ k≤d, let v:ℤ:=cumF Q ms k; Holds x (F k) wf v ∧ Below base (F k) ∧ InRange wf v)
    (Av:∀ k:Fin d, let v:ℤ:=ph k; Holds x (A k) wp v ∧ Below base (A k) ∧ InRange wp v)
    (Tv:Holds x T (Idx.W d a) (t:ℤ) ∧ Below base T)
    (Lv:Holds x lb (Idx.W d a) (N:ℤ) ∧ Below base lb)
    (ha:0<a) (hq:Q+1≤2^a) (hB:0<B) (hb:B≤2^a) (hw:K₂≤RecordTerminalPayload.width a)
    (hW:0<Idx.W d a) (hzW:Idx.h d≤Idx.W d a) (hm:∀ i,0≤ms i)
    (ht:t≤2^a) (hN:N≤2^a) (hd:2*d≤2^a) (hF:∀ k≤d,cumF Q ms k≤2^a) (hP:∀ k,ph k≤2^a)
    (hz:z<base) (ho:o<base) (h0:x z=0) (h1:x o=1) (hf:q₁<base) (hg:q₂<base)
    (fok:x q₁=1 ↔ tag=1) (gok:x q₂=1 ↔ tag=2) :
    let C:=connector d a Q B K₁ K₂ base z o q₁ q₂ T lb F A
    CircuitOK base (K₁+K₂) C ∧ C.code.length≤bound d a K₁ K₂ ∧
    evaluate base C x=List.ofFn (if tag=1 then WiredTerminal.first K₁ K₂ Q B ms ph t
        else if tag=2 then WiredTerminal.second K₁ K₂ Q B ms ph N else 0) := by
  let W:=RecordTerminalPayload.width a
  let gs:=natG W Q
  let n:=base+W
  let y:=run x base gs
  let pin:=index d a T lb F
  let dp:=data d a z base F A
  let C:=published d a Q B K₁ K₂ n z o q₁ q₂ pin dp
  have gl:gs.length=W:=natG_length ..
  have bb:base≤n:=Nat.le_add_right ..
  have keep (i) (hi:i<base) : y i=x i:=run_lt _ _ _ hi
  have hold {p w v} (H:Holds x p w v ∧ Below base p) : Holds y p w v ∧ Below n p:=
    ⟨H.1.run H.2 gs,H.2.mono bb⟩
  have fd (k) (hk:k≤d) (V) : Holds y (WiredScreen.resize (F k) V) V (cumF Q ms k:ℤ) ∧ Below n (WiredScreen.resize (F k) V) :=
    hold (WiredScreen.resize_port x ⟨(Fv k hk).1,(Fv k hk).2.1⟩ sF (Fv k hk).2.2 V)
  have pA (k : Fin d) : Holds y (WiredScreen.resize (A k) W) W (ph k:ℤ) ∧ Below n (WiredScreen.resize (A k) W) :=
    hold (WiredScreen.resize_port x ⟨(Av k).1,(Av k).2.1⟩ sP (Av k).2.2 W)
  have qC : Holds y (List.range' base W) W (Q:ℤ) ∧ Below n (List.range' base W) := by
    refine ⟨⟨List.length_range',?_⟩,fun i hi=>by obtain ⟨k,hk,e⟩ := List.mem_range'.mp hi; change i<base+W;omega⟩
    rw [show numW y _=Q%2^W from natG_spec ..];push_cast;rfl
  have zero : Holds y (List.replicate W z) W 0 ∧ Below n (List.replicate W z) := by
    have zval: y z=0 := (keep _ hz).trans h0
    have eq:=numW_replicate y z W
    simp only [zval,ZMod.val_zero,Nat.add_zero,Nat.zero_mul] at eq
    exact ⟨⟨List.length_replicate,by simp [eq]⟩,fun i hi=>(List.mem_replicate.mp hi).2 ▸ hz.trans_le bb⟩
  have idc (j) (hj:j<RecordTerminalIndex.source d) :
      Holds y (pin j) (Idx.W d a) (RecordTerminalIndex.numerals (cumF Q ms) t N j) ∧ Below n (pin j) := by
    unfold pin index RecordTerminalIndex.numerals
    split
    · exact hold Tv
    split
    · exact hold Lv
    · exact fd _ (by unfold RecordTerminalIndex.source at hj;omega) _
  have dc (k) (hk:k≤d) (j) (_:j<3) : let v:=RecordTerminalBatch.fields Q ms ph k j
      v≤2^a ∧ Holds y (dp k j) W (v:ℤ) ∧ Below n (dp k j) := by
    dsimp only [dp,data,RecordTerminalBatch.fields]
    split
    · exact ⟨hF k hk,fd k hk W⟩
    split
    · split
      · rename_i hi;exact ⟨hF _ hi,fd _ hi W⟩
      · exact ⟨(Nat.le_succ Q).trans hq,qC⟩
    split
    · rename_i hi;exact ⟨hP ⟨k,hi⟩,pA ⟨k,hi⟩⟩
    · exact ⟨Nat.zero_le _,zero⟩
  obtain ⟨cc,sz,val⟩ := complete y ms ph pin dp ha hq hB hb hw hW hzW hm ht hN hd hF idc
    (fun k hk j hj=>(dc k hk j hj).1) (fun k hk j hj=>(dc k hk j hj).2)
    (hz.trans_le bb) (ho.trans_le bb) ((keep _ hz).trans h0) ((keep _ ho).trans h1)
    (hf.trans_le bb) (hg.trans_le bb) ((keep _ hf) ▸ fok) ((keep _ hg) ▸ gok)
  refine ⟨⟨WF_append (natG_WF base W Q) (gl.symm ▸ cc.wf),?_,cc.width⟩,?_,?_⟩
  · change Below (base+(gs++C.code).length) C.out;rw [List.length_append,gl,←Nat.add_assoc];exact cc.live
  · change (gs++C.code).length≤_
    rw [List.length_append,gl];change C.code.length≤_ at sz; apply (Nat.add_le_add_left sz W).trans_eq;dsimp [bound,W];ring
  · change C.out.map (run x base (gs++C.code))=_
    rw [run_append,gl]; exact val
end LinearQuerySynthesis.RandomSubcubic.RecordTerminalPort
