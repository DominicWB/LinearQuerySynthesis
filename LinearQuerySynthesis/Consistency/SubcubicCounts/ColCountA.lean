import LinearQuerySynthesis.Elem.CountE
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColKinds

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.ColCountA` (`clog_succ_le`, `sq_le`, `w_le`, `w'_le`, `aw_le`, `dimLk_le`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.ColCount
open SLC Exec OracleRecords WiredProduct RecordDispatchStage WiredChain ComplexFeedbackInput
open RecordColumn RecordColumn.Arrays ColumnWords ColumnSelect ColumnAdjoint RecordTerminalJobs
open ColumnKinds
set_option synthInstance.maxSize 8192
attribute [-instance] Refined.instEnumPiFin

theorem clog_succ_le (L : ℕ) : Nat.clog 2 (L+1) ≤ L  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Elem.clog_two_le, *]

theorem sq_le {T : ℕ} : T ≤ T^2 := Nat.le_self_pow (by norm_num) T

/-! ### One internal-column block (`Plan.size`) -/

section Plans
variable {P : Shape} {d : ℕ} (G : Plan P d) {T N : ℕ}

theorem w_le (hT : 1 ≤ T) (hn : G.n ≤ T) (hL : G.L ≤ T) (hea : G.ea ≤ T) (hez : G.ez ≤ T)
    (hb : P.b ≤ T) (hva : G.va ≤ T) (hvz : G.vz ≤ T) : G.w ≤ 300*T^2 := by
  unfold Plan.w Plan.e Route.wide Route.E Route.M Shape.W Shape.expN Seed.outBits
  have he : max G.ea (max G.ez P.b) ≤ T := max_le hea (max_le hez hb)
  generalize max G.ea (max G.ez P.b) = e at he ⊢
  have m2 : G.L*(G.n+17*(G.n+e+G.va+G.vz+1+G.n+e+1)+2) ≤ T*(139*T) :=
    Nat.mul_le_mul hL (by omega)
  have e2 : T*(139*T)=139*T^2 := by ring
  have hT2 : T ≤ T^2 := sq_le
  omega

theorem w'_le (hT : 1 ≤ T) (hw : G.w ≤ 300*T^2) (hL : G.L ≤ T) (hcQ : Nat.clog 2 (G.Q+1) ≤ T)
    (hcD : Nat.clog 2 (RecordColumnMass.dim G.L P.k+1) ≤ T) : G.w' ≤ 700*T^2 := by
  have hl := clog_succ_le G.L
  have hT2 : T ≤ T^2 := sq_le
  have h1 : 1 ≤ T^2 := Nat.one_le_pow _ _ hT
  unfold Plan.w' RecordColumnMass.wide RecordColumnPrefix.width
  omega

theorem aw_le (hT : 1 ≤ T) (hw' : G.w' ≤ 700*T^2) (hbB : G.bB ≤ T) (h1 : G.K₁ ≤ T) (h2 : G.K₂ ≤ T)
    (hQ : G.Q.size ≤ T) (hsD : (RecordColumnMass.dim G.L P.k).size ≤ T) : G.aw ≤ 710*T^2 := by
  have hT2 : T ≤ T^2 := sq_le
  have h1 : 1 ≤ T^2 := Nat.one_le_pow _ _ hT
  unfold Plan.aw Plan.D
  omega

theorem dimLk_le (hT : 1 ≤ T) (hL : G.L ≤ T) (hk : P.k ≤ N) :
    RecordColumnMass.dim G.L P.k ≤ 2*(T*N) := by
  have a : (G.L+1)*P.k ≤ (2*T)*N := Nat.mul_le_mul (by omega) hk
  have e : (2*T)*N=2*(T*N) := by ring
  show (G.L+1)*P.k ≤ _
  omega

theorem fl_le (hT : 1 ≤ T) (hN : 1 ≤ N) (hw : G.w ≤ 300*T^2) (hw' : G.w' ≤ 700*T^2) (hL : G.L ≤ T)
    (hs : P.s ≤ N) (hk : P.k ≤ N) : G.flBound ≤ 200000000*(T^5*N^2) := by
  have hN2 : N ≤ N^2 := sq_le
  have hD := dimLk_le G hT hL hk
  unfold Plan.flBound Shape.n Shape.stride Shape.cols Plan.D
  have a1 : P.s*(2*(P.s+P.k)) ≤ N*(4*N) := Nat.mul_le_mul hs (by omega)
  have a2 : G.L*(2*(P.s+P.k))*(4*P.s+2) ≤ T*(4*N)*(6*N) :=
    Nat.mul_le_mul (Nat.mul_le_mul hL (by omega)) (by omega)
  have e1 : N*(4*N)=4*N^2 := by ring
  have e2 : T*(4*N)*(6*N)=24*(T*N^2) := by ring
  have tn : N^2 ≤ T*N^2 := Nat.le_mul_of_pos_left _ hT
  have tN : N ≤ T*N := Nat.le_mul_of_pos_left _ hT
  have tN1 : 1*1 ≤ T*N := Nat.mul_le_mul hT hN
  have X : (2*P.s+P.s*(2*(P.s+P.k)))*16+G.L*(2*(P.s+P.k))*(4*P.s+2) ≤ 120*(T*N^2) := by omega
  have Y : RecordColumnMass.dim G.L P.k+1 ≤ 3*(T*N) := by omega
  have b1 : 6*G.w^2*((2*P.s+P.s*(2*(P.s+P.k)))*16+G.L*(2*(P.s+P.k))*(4*P.s+2)) ≤
      6*(300*T^2)^2*(120*(T*N^2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hw 2)) X
  have b2 : 84*G.w'^2*(RecordColumnMass.dim G.L P.k+1) ≤ 84*(700*T^2)^2*(3*(T*N)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 84 (Nat.pow_le_pow_left hw' 2)) Y
  have c1 : 6*(300*T^2)^2*(120*(T*N^2))=64800000*(T^5*N^2) := by ring
  have c2 : 84*(700*T^2)^2*(3*(T*N))=123480000*(T^5*N) := by ring
  have t5 : T^5*N ≤ T^5*N^2 := Nat.mul_le_mul_left _ hN2
  omega

theorem phases_le (hT : 1 ≤ T) (hw : G.w ≤ 300*T^2) (hp : G.prec ≤ T) (hbB : G.bB ≤ T)
    (hL : G.L ≤ T) (hk : P.k ≤ N) :
    ColumnWords.cost G.L P.k G.w G.prec G.bB ≤ 1500000000*(T^7*N) := by
  have hT2 : T ≤ T^2 := sq_le
  have hWp : Wp G.w G.prec G.bB ≤ 700*T^2 := by
    have a : (G.prec+3)*(G.bB+1) ≤ (4*T)*(2*T) := Nat.mul_le_mul (by omega) (by omega)
    have e : (4*T)*(2*T)=8*T^2 := by ring
    unfold Wp WiredTerminalPhase.width
    omega
  have hnA : AngC.nA G.bB*(3*G.bB+20) ≤ (11*T)*(23*T) :=
    Nat.mul_le_mul (show 8+3*(G.bB-1) ≤ 11*T by omega) (by omega)
  have hD := dimLk_le G hT hL hk
  unfold ColumnWords.cost
  generalize Wp G.w G.prec G.bB = W at hWp ⊢
  generalize AngC.nA G.bB*(3*G.bB+20) = A at hnA ⊢
  generalize RecordColumnMass.dim G.L P.k = D at hD ⊢
  have T4 : 1 ≤ T^4 := Nat.one_le_pow _ _ hT
  have T24 : T^2 ≤ T^4 := Nat.pow_le_pow_right hT (by norm_num)
  have T6 : 1 ≤ T^6 := Nat.one_le_pow _ _ hT
  have T26 : T^2 ≤ T^6 := Nat.pow_le_pow_right hT (by norm_num)
  have W2 : W^2 ≤ 490000*T^4 := by
    have h := Nat.pow_le_pow_left hWp 2
    have e : (700*T^2)^2=490000*T^4 := by ring
    omega
  have WA : 6*W^2*A ≤ 6*((700*T^2)^2*((11*T)*(23*T))) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul (Nat.pow_le_pow_left hWp 2) hnA)
  have eA : 6*((700*T^2)^2*((11*T)*(23*T)))=743820000*T^6 := by ring
  have i1 : W+(2+6*W^2*2)+1 ≤ 5881000*T^4 := by omega
  have i2 : 2*W+(2+6*W^2*A)+1 ≤ 743830000*T^6 := by omega
  have j1 : D*(W+(2+6*W^2*2)+1) ≤ (2*(T*N))*(5881000*T^4) := Nat.mul_le_mul hD i1
  have j2 : D*(2*W+(2+6*W^2*A)+1) ≤ (2*(T*N))*(743830000*T^6) := Nat.mul_le_mul hD i2
  have f1 : (2*(T*N))*(5881000*T^4)=11762000*(T^5*N) := by ring
  have f2 : (2*(T*N))*(743830000*T^6)=1487660000*(T^7*N) := by ring
  have g : T^5*N ≤ T^7*N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hT (by norm_num))
  omega

end Plans

/-! ### The two-lookup record writer (`RecordTerminalPort.bound`) -/

theorem port_le {T N d a K₁ K₂ : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N) (ha : a ≤ 710*T^2)
    (hd : d ≤ 2*(T*N)) (h1 : K₁ ≤ T) (h2 : K₂ ≤ T) :
    RecordTerminalPort.bound d a K₁ K₂ ≤ 1100000000000000*(T^5*N) := by
  unfold RecordTerminalPort.bound RecordTerminalPayload.width RecordTerminalRead.Idx.W
    RecordTerminalIndex.width RecordTerminalIndex.source
  dsimp only
  have hT2 : T ≤ T^2 := sq_le
  have hW : (5*a+3)*200+4 ≤ 711000*T^2 := by omega
  have hw : (a+2)*40+2 ≤ 28500*T^2 := by omega
  generalize (5*a+3)*200+4 = W at hW ⊢
  generalize (a+2)*40+2 = w at hw ⊢
  have tN : 1 ≤ T*N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p1 : (d+3)*w ≤ (5*(T*N))*(28500*T^2) := Nat.mul_le_mul (by omega) hw
  have p2 : 6*w^2*(7*d+56) ≤ 6*(28500*T^2)^2*(70*(T*N)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hw 2)) (by omega)
  have p3 : (d+1)*(3*W+(2+6*W^2*120)+1) ≤
      (3*(T*N))*(3*(711000*T^2)+(2+6*(711000*T^2)^2*120)+1) := by
    apply Nat.mul_le_mul (by omega)
    have := Nat.pow_le_pow_left hW 2
    have : 6*W^2*120 ≤ 6*(711000*T^2)^2*120 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    omega
  have p4 : 12*(K₁+K₂)*(d+1) ≤ 12*(2*T)*(3*(T*N)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega)) (by omega)
  have q1 : (5*(T*N))*(28500*T^2)=142500*(T^3*N) := by ring
  have q2 : 6*(28500*T^2)^2*(70*(T*N))=341145000000*(T^5*N) := by ring
  have q3 : (3*(T*N))*(3*(711000*T^2)+(2+6*(711000*T^2)^2*120)+1)=
      6399000*(T^3*N)+9*(T*N)+1091925360000000*(T^5*N) := by ring
  have q4 : 12*(2*T)*(3*(T*N))=72*(T^2*N) := by ring
  have m1 : T*N ≤ T^5*N := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) T)
  have m2 : T^2*N ≤ T^5*N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hT (by norm_num))
  have m3 : T^3*N ≤ T^5*N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hT (by norm_num))
  have m4 : T^2 ≤ T^5*N := (Nat.pow_le_pow_right hT (by norm_num)).trans (Nat.le_mul_of_pos_right _ hN)
  omega

/-- Auxiliary specification `pub_le_port`. -/
theorem pub_le_port (d a K₁ K₂ : ℕ) :
    RecordColumnKept.pubCost d a (K₁+K₂) ≤ RecordTerminalPort.bound d a K₁ K₂ := by
  unfold RecordColumnKept.pubCost RecordTerminalPort.bound
  dsimp only
  omega

section Plans
variable {P : Shape} {d : ℕ} (G : Plan P d) {T N : ℕ}

/-- **One internal-column block is `N^2 poly`.** -/
theorem size_le (hT : 1 ≤ T) (hN : 1 ≤ N) (hn : G.n ≤ T) (hL : G.L ≤ T) (hea : G.ea ≤ T)
    (hez : G.ez ≤ T) (hb : P.b ≤ T) (hva : G.va ≤ T) (hvz : G.vz ≤ T) (hp : G.prec ≤ T)
    (hbB : G.bB ≤ T) (h1 : G.K₁ ≤ T) (h2 : G.K₂ ≤ T) (hQ : G.Q.size ≤ T)
    (hcQ : Nat.clog 2 (G.Q+1) ≤ T) (hcD : Nat.clog 2 (RecordColumnMass.dim G.L P.k+1) ≤ T)
    (hsD : (RecordColumnMass.dim G.L P.k).size ≤ T) (hs : P.s ≤ N) (hk : P.k ≤ N) :
    G.size ≤ 2300000000000000*(T^7*N^2) := by
  have hw := w_le G hT hn hL hea hez hb hva hvz
  have hw' := w'_le G hT hw hL hcQ hcD
  have haw := aw_le G hT hw' hbB h1 h2 hQ hsD
  have a := fl_le G hT hN hw hw' hL hs hk
  have b := phases_le G hT hw hp hbB hL hk
  have c := port_le hT hN haw (dimLk_le G hT hL hk) h1 h2
  have hN2 : N ≤ N^2 := sq_le
  have g1 : T^7*N ≤ T^7*N^2 := Nat.mul_le_mul_left _ hN2
  have g2 : T^5*N ≤ T^7*N^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hT (by norm_num)) hN2
  have g3 : T^5*N^2 ≤ T^7*N^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hT (by norm_num))
  show G.flBound+ColumnWords.cost G.L P.k G.w G.prec G.bB+
    2*RecordTerminalPort.bound (RecordColumnMass.dim G.L P.k) G.aw G.K₁ G.K₂ ≤ _
  omega

end Plans

/-! ### The negation layer and the clamp -/

/-- The negation module has at most `W + 3 + 12 W^2` gates. -/
theorem negOp_size {W : ℕ} (hW : 1 ≤ W) : (negOp W).size ≤ W+3+12*W^2 := by
  have zr : InRange W ((fun _ => (0:ℤ)) 0) := by
    have : (0:ℤ)<2^(W-1) := by positivity
    unfold InRange; dsimp only; omega
  have zr' : InRange W (-(fun _ => (0:ℤ)) 0) := by simpa using zr
  have h := (neg_circuit hW (fun _ => 0) zr zr').2.1
  show 1*W+(negOp W).code.length+1 ≤ _
  omega

theorem negCost_le {T N d W : ℕ} (hT : 1 ≤ T) (hd : d ≤ N) (hW : W ≤ T) :
    negCost d W ≤ 53*(T^2*N^2) := by
  have h := negOp_size (W:=W+1) (by omega)
  have a : (W+1)+3+12*(W+1)^2 ≤ 53*T^2 := by
    have := Nat.pow_le_pow_left (show W+1 ≤ 2*T by omega) 2
    have e : (2*T)^2=4*T^2 := by ring
    have hT2 : T ≤ T^2 := sq_le
    have h1 : 1 ≤ T^2 := Nat.one_le_pow _ _ hT
    omega
  have b : d*d*(negOp (W+1)).size ≤ (N*N)*(53*T^2) := Nat.mul_le_mul (Nat.mul_le_mul hd hd) (h.trans a)
  have e : (N*N)*(53*T^2)=53*(T^2*N^2) := by ring
  unfold negCost
  omega

theorem prog_size (k s M : ℕ) : letsSize (prog k s M) ≤ 40 := by
  simp [letsSize,prog,fE,rE,aE,WExp.size]

/-- The clamp has at most `(M+2) + 3 + 6 (M+2)^2 · 40` gates. -/
theorem clamp_size (k s M : ℕ) (hks : k+s≤2^M) :
    (clampOp k s M (M+2)).size ≤ (M+2)+3+240*(M+2)^2 := by
  have hP : (0:ℤ)<2^M := by positivity
  have hks' : (k:ℤ)+s≤2^M := by exact_mod_cast hks
  have hW : (2:ℤ)^(M+2-1)=2*2^M := by rw [show M+2-1=M+1 by omega,pow_succ]; ring
  let v : ℕ → ℤ := fun _ => 0
  have ok : LetsOK (prog k s M) 1 := by
    intro j hj
    have : j=0 ∨ j=1 := by simp [prog] at hj; omega
    rcases this with rfl|rfl <;> simp [prog,fE,rE,aE,WExp.VarsLt]
  have hin : LetsIn (M+2) (prog k s M) v 1 := by
    have s1 : ((0:ℤ)-k)/2^M=if 0<k then -1 else 0 := by
      split_ifs with h
      · exact sar_neg hP (by omega) (by omega)
      · exact sar_nonneg (by omega) (by omega)
    have s2 : ((0:ℤ)-k-s)/2^M=if 0<k+s then -1 else 0 := by
      split_ifs with h
      · exact sar_neg hP (by omega) (by omega)
      · exact sar_nonneg (by omega) (by omega)
    have up (y : ℤ) : Function.update v 1 y 0=(0:ℤ) := by
      rw [Function.update_of_ne (by omega)]
    have v0 : v 0=(0:ℤ) := rfl
    by_cases h1 : 0<k <;> by_cases h2 : 0<k+s <;>
      simp only [prog,LetsIn,fE,rE,aE,WExp.AllIn,WExp.eval,up,v0,and_true,s1,s2,h1,h2,ite_true,
        ite_false] <;> norm_num <;> (repeat' constructor) <;> (try rw [hW]) <;> omega
  obtain ⟨-,-,clen⟩ := letCirc_spec (W:=M+2) (by omega) ok v
    (fun j hj => by
      obtain rfl : j=0 := by omega
      unfold InRange; rw [hW]; constructor <;> simp [v]) hin
  have ps := prog_size k s M
  have m : 6*(M+2)^2*letsSize (prog k s M) ≤ 6*(M+2)^2*40 := Nat.mul_le_mul_left _ ps
  show 1*(M+2)+(wcirc (M+2) 1 (letsProg 1 (prog k s M))).length+1 ≤ _
  omega

end LinearQuerySynthesis.RandomSubcubic.ColCount
