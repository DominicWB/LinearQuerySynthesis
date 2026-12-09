import LinearQuerySynthesis.RandomSubcubic.RecordRootReg
/-! Upper bounds on all mixed-radix live registers of the fast appendix.
The gate estimates use the *logarithm* of the number of reachable addresses.
Bounding that number by a polynomial itself would be false. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
noncomputable section
open OracleRecords RecursiveSchedule WiredPhaseAddressIndex AssembledBit
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

/-- A polynomial in n,p for fixed C₀. V avoids any dependence on a
matrix entry, tape value or candidate count; its deliberately loose
coefficients include the huge absolute terminal cutoff constant. -/
def V (n p : ℕ) := n+p+Nat.clog 2 (RecursiveAccuracy.lipBound
  (FixedTerminal.rounds PublicDepth.cutoff)+33)+131072*n+8
def Gbit (C₀ n : ℕ) := (11*C₀*(4^12*27))*(n+1)^16
def Gscr (C₀ n p : ℕ) :=
  2*(2*V n p+2) + (5*(4*V n p+16)+2+Gbit C₀ n) + 2*(4*V n p+16)
def Ground (C₀ n p : ℕ) :=
  3*V n p+3+(2*V n p+3)*(V n p+1)+2*Gscr C₀ n p
def Acap (C₀ n p : ℕ) :=
  (2*(131072*n)+2)*8+1+n+(131072*n+1)*Ground C₀ n p

theorem sched_address (C₀ n p : ℕ) :
    AssembledBit.A (final C₀ n p)≤Acap C₀ n p ∧ AssembledBit.W (final C₀ n p)≤11*(Acap C₀ n p+1)+1 := by
  let C := final C₀ n p
  let a := precision n p
  let q := 2*RecordPrecision.bits a
  have hj : C.J≤131072*n := PublicDepth.linear n
  have ht := input_width n p
  have he : Nat.clog 2 (PublicDepth.levels n+1) ≤ PublicDepth.levels n+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have aa : a≤V n p := by
    change n+trunc n p≤_
    unfold V
    change PublicDepth.levels n ≤ 131072*n at hj
    omega
  have hn : n≤a := Nat.le_add_right _ _
  have ha : 2^n≤2^a := Nat.pow_le_pow_right (by decide) hn
  have d0 : C.d₀≤2^a := (PublicDepth.bounded n (PublicDepth.levels n-0)).trans ha
  have hL : C.L+1≤2^a := (Nat.succ_le_succ (Nat.le_add_left _ n)).trans Nat.lt_two_pow_self
  have hq : C.Q≤2^q := by rfl
  have sc (i : ℕ) (hi : i<C.J) : dim C i+C.drop (i+1)≤2^a :=
    (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).1.trans ha
  have regcap := space (C:=C) (j:=C.J) (a:=a) (q:=q) d0 hL hq sc
  have nt := PublicDepth.top (ScheduledBank.pad (config n p) C₀ n) n
  have raw : AssembledBit.A C≤Nat.clog 2 ((AssembledBit.Jt C+1)*8+1)+n+(C.J+1)*levelExp C a q := by
    change addrW (AssembledBit.Jt C) (dim C C.J) (card C C.J)≤_
    change dim C C.J=2^n at nt
    rw [nt];exact addrW_le (J:=AssembledBit.Jt C) (m:=n) regcap
  clear regcap nt sc hq hL d0 ha hn ht he
  have bw := ScheduledBank.wordBits_bound C₀ n
  change ScheduledBank.wordBits C₀ n≤Gbit C₀ n at bw
  have bnd : RecordPrecision.bits a≤4*V n p+16 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 aa) 16
  have g1 : C.K₁≤2*V n p+2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 aa) 2
  have g2 : C.K₂≤5*(4*V n p+16)+2+Gbit C₀ n := by
    change max (5*RecordPrecision.bits a+2) (ScheduledBank.wordBits C₀ n)≤_
    exact max_le ((Nat.add_le_add_right (Nat.mul_le_mul_left 5 bnd) 2).trans (Nat.le_add_right ..))
      (bw.trans (Nat.le_add_left ..))
  have gc : scratchExp C q≤Gscr C₀ n p := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 g1) g2)
                                    (Nat.mul_le_mul_left 2 bnd)
  have k : C.K≤2*V n p+3 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 aa) 3
  have l : C.L+1≤V n p+1 := Nat.succ_le_succ ((Nat.le_add_left _ n).trans aa)
  have gl : levelExp C a q ≤ Ground C₀ n p := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 3 aa) 3) (Nat.mul_le_mul k l)) (Nat.mul_le_mul_left 2 gc)
  have tags : Nat.clog 2 ((AssembledBit.Jt C+1)*8+1)≤(2*(131072*n)+2)*8+1 :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right 8 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hj) 2)) 1)
  have m := Nat.mul_le_mul (Nat.succ_le_succ hj) gl
  have A : AssembledBit.A C≤Acap C₀ n p := raw.trans (Nat.add_le_add (Nat.add_le_add_right tags n) m)
  exact ⟨A,Nat.add_le_add_right (Nat.mul_le_mul_left 11 (Nat.succ_le_succ A)) 1⟩

end
end LinearQuerySynthesis.RandomSubcubic.RecordRoot
