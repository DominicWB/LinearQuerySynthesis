import LinearQuerySynthesis.RandomSubcubic.BooleanLower
import LinearQuerySynthesis.RandomSubcubic.SignedDivision

/-! # A single Boolean circuit for the ordinary integer matrix product
The let-program appends a block of constant divisions, one per matrix
entry, to the shared bilinear instruction list. Both portions use the
same signed word width. The output words hold the unscaled answers. -/

namespace LinearQuerySynthesis.RandomSubcubic.ExactProduct
open Bilinear BilinearEmit BooleanLower SLC

def denominator {k r : ℕ} (q : Scheme k r) (h : ℕ) := q.den^(3*h)

def divideBits {k r : ℕ} (q : Scheme k r) (C w s h : ℕ) :=
  bitWidth k r C w s h + 3*h*q.den + 1

def divs (d m first len : ℕ) := List.ofFn (fun j : Fin len =>
  SignedDivision.divExpr d m (first+j.val))

def program {k r : ℕ} (q : Scheme k r) (h base w C s : ℕ) (a b : Refs k h) :=
  expressions (generate q h base a b) ++
    divs (divideBits q C w s h) (denominator q h) (outBase k r h base) (cells k h)

private theorem grow_mag (B : ℕ → ℕ) {W V : ℕ} (h : W ≤ V) (e : WExp)
    (he : e.MagOK B W) : e.MagOK B V := by
  have hp : 2^(W-1) ≤ (2:ℕ)^(V-1) := Nat.pow_le_pow_right (by decide) (by omega)
  induction e with
  | var => exact he.trans_le hp
  | cst => exact he.trans_le hp
  | add x y ix iy => exact ⟨ix he.1,iy he.2.1,he.2.2.trans_le hp⟩
  | sub x y ix iy => exact ⟨ix he.1,iy he.2.1,he.2.2.trans_le hp⟩
  | mul x y ix iy => exact ⟨ix he.1,iy he.2.1,he.2.2.trans_le hp⟩
  | sar x n ih => exact ih he

theorem boundPrefix {k r C m h base : ℕ} (q : Scheme k r) (hc : CoeffBound q C m)
    (a b : Refs k h) : letsSize (expressions (generate q h base a b)) ≤
      count k r h * schemeWeight k r := by
  have aux (ls : List Line) (hc' : ∀ l ∈ ls, shape k r C l.op) :
      letsSize (expressions ls) ≤ ls.length * schemeWeight k r := by
    induction ls with
    | nil => simp [letsSize,expressions]
    | cons l ls ih =>
      have h := hc' l (by simp)
      have hl : weight l.op ≤ schemeWeight k r := by
        cases hh : l.op with
        | mul => dsimp [weight,schemeWeight]; omega
        | dot n w x => rw [hh] at h; obtain ⟨rfl,_⟩ := h; dsimp [weight,schemeWeight]; omega
        | form n w x => rw [hh] at h; obtain ⟨rfl,_⟩ := h; dsimp [weight,schemeWeight]; omega
      have ht := ih (fun z hz => hc' _ (by simp [hz]))
      simp only [expressions,letsSize,List.map_cons,List.sum_cons,expr_size,
       List.length_cons,Nat.add_mul,Nat.one_mul] at *
      omega
  simpa [generate_length] using aux (generate q h base a b) (generate_shape q hc h base a b)

theorem divs_size (d m first len : ℕ) : letsSize (divs d m first len) = len*7 := by
  have h (j : Fin len) : (SignedDivision.divExpr d m (first+j.val)).size = 7 := by
    simp [SignedDivision.divExpr, WExp.size_divE, WExp.size]
  simp [letsSize,divs,List.map_ofFn,Function.comp_def,h]

private theorem out_end (k r h base : ℕ) : outBase k r h base + cells k h ≤ base + count k r h := by
  cases h <;> simp [outBase,cells,count]
  omega

theorem circuit {k r : ℕ} (q : Scheme k r) (cert : TensorCertificate q)
    (h base w C m s : ℕ) (hc : CoeffBound q C m) (hm : 1 ≤ m) (hs : m ≤ 2^s)
    (a b : Refs k h) (ha : Smaller a base) (hb : Smaller b base)
    (v : ℕ → ℤ) (hin : ∀ u < base, (v u).natAbs ≤ 2^w) :
    let es := program q h base w C s a b
    let W := SignedDivision.width (divideBits q C w s h)
    let p := letsProg base es
    WF (base*W) (wcirc W base p) ∧
      (wcirc W base p).length ≤ 2+6*W^2*(count k r h*schemeWeight k r + cells k h*7) ∧
      ∀ i j : Digits k h,
        Holds (run (inBits W base v) (base*W) (wcirc W base p))
          (wout W base p (letsReg base es (base+count k r h+xy k h i j))) W
          (mul k h (fun u z => v (a u z)) (fun u z => v (b u z)) i j) := by
  let t := 2*w+3*s*h
  let d := divideBits q C w s h
  let W := SignedDivision.width d
  let den := denominator q h
  let ls := generate q h base a b
  let pre := expressions ls
  let first := outBase k r h base
  let len := cells k h
  let tail := divs d den first len
  let post := letsEval pre v base
  have ht : t ≤ d := by dsimp [t,d,divideBits,bitWidth]; omega
  have hw : bitWidth k r C w s h ≤ W := by dsimp [W,d,SignedDivision.width,divideBits]; omega
  have hd : 0 < d := by dsimp [d,divideBits]; omega
  have hW : 1 ≤ W := by dsimp [W,SignedDivision.width]; omega
  have hU : (2:ℕ)^t < 2^(W-1) := Nat.pow_lt_pow_right (by decide) (by
    dsimp [W,SignedDivision.width]; omega)
  have hden : 0 < den := Nat.pow_pos q.den_pos
  have hden' : den ≤ 2^d := by
    calc
      den ≤ (2^q.den)^(3*h) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
      _ = 2^(3*h*q.den) := by rw [← pow_mul,Nat.mul_comm q.den]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [d,divideBits]; omega)
  have castden : (den : ℤ) = q.factor^h := by
    simp only [den,denominator,Nat.cast_pow,Scheme.factor,pow_mul]
  have hcodes : ls.map Line.dst = List.range' base ls.length := by
    dsimp [ls]; rw [generate_length,generate_codes]
  have htop : ∀ l ∈ ls, Earlier l := fun l hl => (generate_topological q h base a b ha hb l hl).1
  have hPre : LetsOK pre base := expressions_ok ls base hcodes htop
  have hlen : pre.length = count k r h := by simp [pre,expressions,ls,generate_length]
  have htail : tail.length = len := by simp [tail,divs]
  have heq : post = execute ls v := lets_eq_execute ls base v hcodes
  have hbits (u : ℕ) (hu : u < base+pre.length) : (post u).natAbs ≤ 2^t := by
    rw [heq]
    exact execute_bits_total q h base w C m s hc hm hs a b ha hb v hin u (hlen ▸ hu)
  have hpreIn : LetsIn W pre v base := by
    apply LetsIn_of_fix _ _ _ _ hPre
    intro j hj
    refine WExp.allIn_of_magOK (t := base+j) (B := fun _ => 2^t) ?_ (hPre j hj) ?_
    · intro u hu; rw [Int.abs_eq_natAbs]; exact_mod_cast hbits u (by omega)
    · simp only [pre,expressions,List.getElem_map]
      exact grow_mag _ hw _ (op_safe _ (generate_shape q hc h base a b _ (List.getElem_mem _)))
  have inIdx (j : Fin len) : first+j.val < base+pre.length := by
    have he := out_end k r h base; have hj := j.isLt; dsimp [first,len] at *; omega
  have tailOK : BlkOK tail (base+pre.length) := by
    intro e he; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    exact WExp.varsLt_divE (e := .var _) (inIdx j) _ _ _
  have divAt (j : Fin len) := SignedDivision.local_spec hd hden hden' post (first+j.val)
    ((hbits _ (inIdx j)).trans (Nat.pow_le_pow_right (by decide) ht))
  have htailIn : LetsIn W tail post (base+pre.length) := by
    apply LetsIn_block _ _ _ _ tailOK
    intro e he; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    exact (divAt j).1
  have hin' : ∀ u < base, InRange W (v u) := by
    intro u hu; apply WExp.inRange_of_abs (m := 2^t) _ hU
    rw [Int.abs_eq_natAbs]; apply Int.ofNat_le.mpr
    exact (hin u hu).trans (Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega))
  obtain ⟨hwf,hval,hnum⟩ := letCirc_spec hW (LetsOK_append hPre tailOK.letsOK) v hin'
    ((LetsIn_append W pre tail v base).mpr ⟨hpreIn,htailIn⟩)
  refine ⟨hwf, hnum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _), ?_⟩
  · rw [letsSize_append,divs_size]
    exact Nat.add_le_add_right (boundPrefix q hc a b) _
  · intro i j
    let ij : Fin len := ⟨xy k h i j, xy_lt k h i j⟩
    have hpos : base+pre.length+ij.val < base+(pre++tail).length := by
      rw [List.length_append]; have := ij.isLt; omega
    have hv := hval _ hpos
    have hij : ij.val < tail.length := by rw [htail]; exact ij.isLt
    rw [letsEval_append,letsEval_block _ _ _ tailOK, bEnv_at _ _ _ _ hij] at hv
    have he : tail[ij.val]'hij = SignedDivision.divExpr d den (first+ij.val) := by
      simp [tail,divs]
    rw [he,(divAt ij).2,heq,castden] at hv
    have hu := execute_unscale q cert h base a b ha hb v i j
    change execute ls v (first+ij.val) / q.factor^h = _ at hu
    rw [hu] at hv
    rw [hlen] at hv
    exact hv

end LinearQuerySynthesis.RandomSubcubic.ExactProduct
