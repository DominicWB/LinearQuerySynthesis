import LinearQuerySynthesis.RandomSubcubic.RecordTerminalPort

/-! One terminal circuit from the live dyadic column, the offset and label
address fields, and two tag enables. All floors, angles, boundary tests and
payloads are written on this very circuit. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalStack
open SLC Exec TermS WiredProduct WiredChain RecordTerminalJobs RecordTerminalFront
set_option maxHeartbeats 1200000

def circuit (s : Params) (a K₁ K₂ base z o q₁ q₂ : ℕ) (ps : ℕ→List ℕ) (T lb : List ℕ) : Circuit :=
  let G:=s.gates base ps
  let c:=RecordTerminalPort.connector s.d a s.Q (2^s.b) K₁ K₂ (base+G.length) z o q₁ q₂ T lb
    (s.F base) (s.A base)
  ⟨G++c.code,c.out⟩

theorem complete (s : Params) {a U K₁ K₂ base z o q₁ q₂ t N tag : ℕ}
    (x : Mem) (ps : ℕ→List ℕ) (T lb : List ℕ) (v : ℕ→ℤ) (hU:0<U)
    (V:∀ i<2*s.d,Holds x (ps i) U (v i) ∧ Below base (ps i) ∧ InRange U (v i))
    (hw:0<s.wf) (hp:7≤s.prec) (hb:1≤s.b) (hv:∀ i<2*s.d,(v i).natAbs≤2^s.M)
    (hM:2^s.M<2^(s.wf-1)) (hQ:s.Q<2^(s.wf-1))
    (hc:(s.Q+1)*((s.d+1)*(2^s.M*2^s.M+2^s.M*2^s.M))<2^(s.wf-1))
    (hF:∀ k≤s.d,cumF s.Q (s.mass v) k≤2^a) (fa:2^a<2^(s.wf-1))
    (Tv:Holds x T (RecordTerminalRead.Idx.W s.d a) (t:ℤ) ∧ Below base T)
    (Lv:Holds x lb (RecordTerminalRead.Idx.W s.d a) (N:ℤ) ∧ Below base lb)
    (ha:0<a) (hq:s.Q+1≤2^a) (hB:2^s.b≤2^a) (hw₂:K₂≤RecordTerminalPayload.width a)
    (iw:0<RecordTerminalRead.Idx.W s.d a) (iz:RecordTerminalRead.Idx.h s.d≤RecordTerminalRead.Idx.W s.d a)
    (ht:t≤2^a) (hN:N≤2^a) (hd:2*s.d≤2^a)
    (hz:z<base) (ho:o<base) (h0:x z=0) (h1:x o=1) (hf:q₁<base) (hg:q₂<base)
    (fok:x q₁=1 ↔ tag=1) (gok:x q₂=1 ↔ tag=2) :
    let c:=circuit s a K₁ K₂ base z o q₁ q₂ ps T lb
    CircuitOK base (K₁+K₂) c ∧ c.code.length≤s.cap+RecordTerminalPort.bound s.d a K₁ K₂ ∧
    evaluate base c x=List.ofFn (if tag=1 then WiredTerminal.first K₁ K₂ s.Q (2^s.b) (s.mass v) (s.phase v) t
        else if tag=2 then WiredTerminal.second K₁ K₂ s.Q (2^s.b) (s.mass v) (s.phase v) N else 0) := by
  let G:=s.gates base ps
  let n:=base+G.length
  let y:=run x base G
  let c:=RecordTerminalPort.connector s.d a s.Q (2^s.b) K₁ K₂ n z o q₁ q₂ T lb (s.F base) (s.A base)
  have bn : base≤n:=Nat.le_add_right ..
  have phlt (k) : s.phase v k<2^s.b := Nat.mod_lt _ (Nat.two_pow_pos _)
  have wph : 0<s.phaseOp.w := by dsimp [Params.phaseOp,phases,WiredTerminalPhase.width];omega
  have wp : 2^s.b≤2^(s.phaseOp.w-1) := Nat.pow_le_pow_right (by decide)
    (by dsimp [Params.phaseOp,phases,WiredTerminalPhase.width];nlinarith)
  have pos (i) : 0≤s.mass v i := by
    change (0:ℚ)≤((v (2*i.val):ℚ)^2+(v (2*i.val+1):ℚ)^2)/2^(2*s.E+2);positivity
  obtain ⟨wfc,sz,F,A⟩:=s.numeric x ps v hU V hw hp hb hv hM hQ hc
  have keep k (hk:k<base) : y k=x k := run_lt _ _ _ hk
  obtain ⟨done,count,out⟩:=RecordTerminalPort.publish (base:=n) y (s.mass v) (s.phase v) (s.F base) (s.A base) T lb hw wph
    (fun k hk=>⟨(F k hk).1,(F k hk).2,WExp.inRange_of_abs (m:=cumF s.Q (s.mass v) k) (by simp) ((hF k hk).trans_lt fa)⟩)
    (fun k=>⟨(A k).1,(A k).2,WExp.inRange_of_abs (m:=s.phase v k) (by simp) ((phlt k).trans_le wp)⟩)
    ⟨Tv.1.run Tv.2 G,Tv.2.mono bn⟩ ⟨Lv.1.run Lv.2 G,Lv.2.mono bn⟩
    ha hq (Nat.two_pow_pos _) hB hw₂ iw iz pos ht hN hd hF (fun k=>(phlt k).le.trans hB)
    (hz.trans_le bn) (ho.trans_le bn) ((keep _ hz).trans h0) ((keep _ ho).trans h1)
    (hf.trans_le bn) (hg.trans_le bn) ((keep _ hf) ▸ fok) ((keep _ hg) ▸ gok)
  refine ⟨⟨WF_append wfc done.wf,?_,done.width⟩,?_,?_⟩
  · change Below (base+(G++c.code).length) c.out;rw [List.length_append,←Nat.add_assoc];exact done.live
  · change (G++c.code).length≤_;rw [List.length_append];exact Nat.add_le_add sz count
  · change c.out.map (run x base (G++c.code))=_;rw [run_append];exact out
end LinearQuerySynthesis.RandomSubcubic.RecordTerminalStack
