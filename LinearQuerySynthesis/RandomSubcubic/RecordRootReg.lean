import LinearQuerySynthesis.RandomSubcubic.RecordRootSchedule
/-! Upper bounds on all mixed-radix live registers of the fast appendix.
The gate estimates use the *logarithm* of the number of reachable addresses.
Bounding that number by a polynomial itself would be false. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
noncomputable section
open OracleRecords RecursiveSchedule WiredPhaseAddressIndex AssembledBit
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

def scratchExp (C : Config) (q : ℕ) := 2*C.K₁+C.K₂+q
def levelExp (C : Config) (a q : ℕ) := 3*a+3+C.K*(C.L+1)+2*scratchExp C q

def scrVal (C : Config) := 2^C.K₁*(2^C.K₂*2^C.K₁)*C.Q

private theorem scr_size (C : Config) (q : ℕ) (hq : C.Q≤2^q) :
    scrVal C≤2^scratchExp C q := by
  change 2^C.K₁*(2^C.K₂*2^C.K₁)*C.Q≤_
  calc
    _ ≤ 2^C.K₁*(2^C.K₂*2^C.K₁)*2^q := Nat.mul_le_mul_left _ hq
    _ = _ := by rw [←pow_add,←pow_add,←pow_add];congr 1;unfold scratchExp; omega

private theorem sumCap {x y a : ℕ} (hx : x≤2^a) (hy : y≤2^a) : x+y≤2^(a+1) := by rw [pow_succ];omega

theorem term_size (C : Config) (a q : ℕ) (hd : C.d₀≤2^a) (hL : C.L+1≤2^a) (hq : C.Q≤2^q) :
    card C 0≤2^levelExp C a q := by
  let s := scrVal C
  let g := scratchExp C q
  have hs : s≤2^g := scr_size C q hq
  change (C.d₀+C.L)*(C.d₀*2*2*s)≤_
  have v := Nat.mul_le_mul (sumCap hd (Nat.le_of_succ_le hL))
    (Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2 hd)) hs)
  refine v.trans ?_
  have e : 2^(a+1)*(2^a*2*2*2^g)=2^(a+1+(a+2)+g) := by rw [pow_add (2:ℕ) (a+1+(a+2)) g,pow_add (2:ℕ) (a+1) (a+2),pow_add (2:ℕ) a 2]; ring
  rw [e]; apply Nat.pow_le_pow_right (by decide)
  dsimp [levelExp,g];omega

theorem enc_size (C : Config) (i a q : ℕ) (hd : dim C i+C.drop (i+1)≤2^a) (hL : C.L+1≤2^a)
    (hq : C.Q≤2^q) : count C i≤2^levelExp C a q := by
  let d := dim C i
  let s := scrVal C
  let g := scratchExp C q
  let t := C.drop (i+1)
  have hs : s≤2^g := scr_size C q hq
  have dd : d≤2^a := (Nat.le_add_right _ _).trans hd
  have twice : 2*s≤2^(g+1) := by rw [pow_succ];omega
  have twice' : s*2≤2^(g+1) := by rw [Nat.mul_comm];exact twice
  have grid : 2^C.K*(2^C.K)^C.L=2^(C.K*(C.L+1)) := by rw [pow_mul,pow_succ];ring
  change (d+t+C.L) * (2^C.K*(2^C.K)^C.L * ((C.L+1)*d) * (2*s) * (s*2))≤_
  rw [grid]
  have v := Nat.mul_le_mul (sumCap hd (Nat.le_of_succ_le hL))
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2^(C.K*(C.L+1))) (Nat.mul_le_mul hL dd)) twice) twice')
  refine v.trans_eq ?_
  rw [←pow_add (2:ℕ) a a,←pow_add,←pow_add,←pow_add,←pow_add]
  congr 1;unfold levelExp;dsimp only [g];omega

theorem space {C : Config} {j a q : ℕ} (hd : C.d₀≤2^a) (hL : C.L+1≤2^a) (hq : C.Q≤2^q)
    (hs : ∀ i<j, dim C i+C.drop (i+1)≤2^a) :
    card C j≤2^((j+1)*levelExp C a q) := by
  induction j with
  | zero => simpa using term_size C a q hd hL hq
  | succ j ih =>
    change count C j*card C j≤_
    have hh := Nat.mul_le_mul (enc_size C j a q (hs _ (by omega)) hL hq) (ih (fun i hi => hs _ (by omega)))
    refine hh.trans_eq ?_
    rw [←pow_add];congr 1;ring

end
end LinearQuerySynthesis.RandomSubcubic.RecordRoot
