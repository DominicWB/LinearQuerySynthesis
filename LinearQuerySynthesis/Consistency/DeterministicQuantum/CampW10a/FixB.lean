import LinearQuerySynthesis.Consistency.Generation.AFExtra.OkB
import LinearQuerySynthesis.Refined.DecLev
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampI10.KillB
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

/-!
# A fixed point of `Lev` is a fixed point of `LevB`

**`LIn.LevB_fix`**: for the inputs `LIn` of the package's decoder `Lev` (whose fixed point is
`S.fix`), the values `G` are also a fixed point of the bit-level decoder `LevB`.

Proof: `LevB` and `Lev` have the same block structure; every changed word has, at `G`, the value of the
old word (`EqEv`, word by word). The operands of every `andB`, `selB`, `mulEB`, `addMulEB` are bits:
they are matrix entries, candidate flags, pivot rows, inverse chains, normalised rows, source rows and
eliminated rows of the column block (the package's `CIn` value lemmas `hM`, `fs01`, `isr01`, `fd01`,
`pr_val`, `rr_val`, `iv_val`, `nr_val`, `sr_val`, `el_val`), power sums of the round (`RIn.s_val`), the
final Hankel matrix (`RIn.col_val`), and the constants `rt`, `cm` (bits by `LOK`). The column, round and
level inputs `CIn`, `RIn` are built exactly as in the package's `RIn.col_val` and `LIn.pd_val`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC Gauss GaussO Decoder

/-! ### Lists of words with the same values -/

/-- Two lists of words with the same values at `G` (word by word). -/
def EqEv (G : ℕ → ℤ) (l' l : List WExp) : Prop := l'.map (WExp.eval G) = l.map (WExp.eval G)

theorem EqEv.rfl' (G : ℕ → ℤ) (l : List WExp) : EqEv G l l := rfl

theorem EqEv.append {G : ℕ → ℤ} {a' a b' b : List WExp} (ha : EqEv G a' a) (hb : EqEv G b' b) :
    EqEv G (a' ++ b') (a ++ b) := by
  unfold EqEv at *
  rw [List.map_append, List.map_append, ha, hb]

theorem EqEv.ofFn {G : ℕ → ℤ} {N : ℕ} {f' f : Fin N → WExp}
    (h : ∀ u, (f' u).eval G = (f u).eval G) : EqEv G (List.ofFn f') (List.ofFn f) := by
  unfold EqEv
  rw [List.map_ofFn, List.map_ofFn]
  congr 1
  funext u
  exact h u

/-- **A fixed point transfers to a list of words with the same values.** -/
theorem IsFix.of_eqEv {l' l : List WExp} {G : ℕ → ℤ} {t : ℕ} (h : IsFix l G t) (e : EqEv G l' l) :
    IsFix l' G t := by
  intro j hj
  have hl : l'.length = l.length := by
    have := congrArg List.length e
    simpa using this
  have hj2 : j < l.length := hl ▸ hj
  have h1 := congrArg (fun L => L[j]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj2,
    Option.map_some, Option.some.injEq] at h1
  rw [h1]
  exact h j hj2

/-! ### Values of the gadgets on bits -/

theorem bitE_bit (x : WExp) (G : ℕ → ℤ) (b : ℕ) : (bitE x b).eval G = 0 ∨ (bitE x b).eval G = 1 := by
  rw [bitE_val]
  exact Int.emod_two_eq_zero_or_one _

theorem bitE_congr {x' x : WExp} {G : ℕ → ℤ} (b : ℕ) (h : x'.eval G = x.eval G) :
    (bitE x' b).eval G = (bitE x b).eval G := by
  rw [bitE_val, bitE_val, h]

theorem sumF_evalCongr {G : ℕ → ℤ} (k : ℕ) {f g : ℕ → WExp} (h : ∀ i < k, (f i).eval G = (g i).eval G) :
    (sumF k f).eval G = (sumF k g).eval G := by
  rw [sumF_eval, sumF_eval]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)

theorem andB_var {a b : ℕ} {G : ℕ → ℤ} (ha : G a = 0 ∨ G a = 1) (hb : G b = 0 ∨ G b = 1) :
    (andB (var a) (var b)).eval G = G a * G b :=
  andB_eval ha hb

theorem andB_cvar {r : ℤ} {b : ℕ} {G : ℕ → ℤ} (hr : r = 0 ∨ r = 1) (hb : G b = 0 ∨ G b = 1) :
    (andB (cst r) (var b)).eval G = r * G b :=
  andB_eval hr hb

theorem selB_bit {f a b : WExp} {G : ℕ → ℤ} (hf : f.eval G = 0 ∨ f.eval G = 1)
    (ha : a.eval G = 0 ∨ a.eval G = 1) (hb : b.eval G = 0 ∨ b.eval G = 1) :
    (selB f a b).eval G = 0 ∨ (selB f a b).eval G = 1 := by
  rw [selB_eval hf ha hb]
  simp only [DPar.selX, WExp.eval]
  rcases hf with h | h <;> rcases ha with h' | h' <;> rcases hb with h'' | h'' <;> rw [h, h', h''] <;>
    norm_num

theorem selB_var3 {pf pa pb : ℕ} {G : ℕ → ℤ} (hf : G pf = 0 ∨ G pf = 1) (ha : G pa = 0 ∨ G pa = 1)
    (hb : G pb = 0 ∨ G pb = 1) :
    (selB (var pf) (var pa) (var pb)).eval G = (DPar.selX (var pf) (var pa) (var pb)).eval G :=
  selB_eval hf ha hb

theorem selB_nest {pf pg pa pe pb : ℕ} {G : ℕ → ℤ} (hf : G pf = 0 ∨ G pf = 1)
    (hg : G pg = 0 ∨ G pg = 1) (ha : G pa = 0 ∨ G pa = 1) (he : G pe = 0 ∨ G pe = 1)
    (hb : G pb = 0 ∨ G pb = 1) :
    (selB (var pf) (selB (var pg) (var pa) (var pe)) (var pb)).eval G =
      (DPar.selX (var pf) (DPar.selX (var pg) (var pa) (var pe)) (var pb)).eval G := by
  have hi : (selB (var pg) (var pa) (var pe)).eval G = (DPar.selX (var pg) (var pa) (var pe)).eval G :=
    selB_var3 hg ha he
  have hib : (selB (var pg) (var pa) (var pe)).eval G = 0 ∨
      (selB (var pg) (var pa) (var pe)).eval G = 1 := selB_bit hg ha he
  rw [selB_eval (f := var pf) (a := selB (var pg) (var pa) (var pe)) (b := var pb) hf hib hb]
  simp only [DPar.selX, WExp.eval] at hi ⊢
  rw [hi]

theorem mpos3 {k a b m : ℕ} (h : k < a * (b * m)) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h

theorem decIdx {k T m : ℕ} (hk : k < T * m) : 0 < m ∧ k / m < T ∧ k % m < m ∧ k / m * m + k % m = k :=
  ⟨mpos hk, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk), Nat.mod_lt _ (mpos hk),
    Nat.div_add_mod' k m⟩

namespace DPar

variable {D : DPar} {n : ℕ}

theorem addMulE_bit (D : DPar) (pa : ℕ) (pb pc : ℕ → ℕ) (h : ℕ) (G : ℕ → ℤ) :
    (D.addMulE pa pb pc h).eval G = 0 ∨ (D.addMulE pa pb pc h).eval G = 1 :=
  bitE_bit _ _ _

theorem rt01' (hD : D.FOK n) (h : ℕ) : ∀ u v, D.rt u v h = 0 ∨ D.rt u v h = 1 := fun u v => by
  rw [hD.hrt]; exact GFB.rt01 u v h

/-! ### The column block -/

namespace CIn

variable {t : ℕ} {pM : ℕ → ℕ → ℕ → ℕ} {pr c o : ℕ} {G : ℕ → ℤ} {st : RState t (t + 1) (Fld n)}
  (S : D.CIn n t pM pr c o G st)
include S

theorem M01 {x y h : ℕ} (hx : x < t) (hy : y < t + 1) (hh : h < D.m) :
    G (pM x y h) = 0 ∨ G (pM x y h) = 1 := by
  have := S.hM ⟨x, hx⟩ ⟨y, hy⟩ h hh
  simp only at this
  rw [this]; exact GFB.bz01 _ _

theorem fs01' {x : ℕ} (hx : x < t) : G (oFs t o + x) = 0 ∨ G (oFs t o + x) = 1 := S.fs01 ⟨x, hx⟩

theorem isr01' {x : ℕ} (hx : x < t) : G (o + x) = 0 ∨ G (o + x) = 1 := S.isr01 ⟨x, hx⟩

theorem prRow01 {y v : ℕ} (hy : y < t + 1) (hv : v < D.m) :
    G (oPR t o + y * D.m + v) = 0 ∨ G (oPR t o + y * D.m + v) = 1 := by
  have := S.pr_val ⟨y, hy⟩ hv
  simp only at this
  rw [show oPR t o + y * D.m + v = oPR t o + (y * D.m + v) from Nat.add_assoc _ _ _, this]
  exact GFB.bz01 _ _

theorem rr01 {k : ℕ} (hk : k < D.nM t) : G (D.oRR t o + k) = 0 ∨ G (D.oRR t o + k) = 1 := by
  have hd := decIdx (T := t + 1) (m := D.m) hk
  have h1 := hd.2.1
  have h3 := hd.2.2.2
  have := S.rr_val ⟨k / D.m, h1⟩ hd.2.2.1
  simp only at this
  rw [h3] at this
  rw [this]; exact GFB.bz01 _ _

theorem iv01 {w v : ℕ} (hw : w < 2 * D.m) (hv : v < D.m) :
    G (D.oIv t o + w * D.m + v) = 0 ∨ G (D.oIv t o + w * D.m + v) = 1 := by
  rw [show D.oIv t o + w * D.m + v = D.oIv t o + (w * D.m + v) from Nat.add_assoc _ _ _,
    S.iv_val w hw hv]
  exact GFB.bz01 _ _

theorem nrRow01 {y v : ℕ} (hy : y < t + 1) (hv : v < D.m) :
    G (D.oNR t o + y * D.m + v) = 0 ∨ G (D.oNR t o + y * D.m + v) = 1 := by
  have := S.nr_val ⟨y, hy⟩ hv
  simp only at this
  rw [show D.oNR t o + y * D.m + v = D.oNR t o + (y * D.m + v) from Nat.add_assoc _ _ _, this]
  exact GFB.bz01 _ _

theorem nr01 {k : ℕ} (hk : k < D.nM t) : G (D.oNR t o + k) = 0 ∨ G (D.oNR t o + k) = 1 := by
  have hd := decIdx (T := t + 1) (m := D.m) hk
  have := S.nrRow01 hd.2.1 hd.2.2.1
  rw [Nat.add_assoc, hd.2.2.2] at this
  exact this

theorem el01 (w : Fin (D.nX t)) : G (D.oEl t o + w) = 0 ∨ G (D.oEl t o + w) = 1 := by
  rw [S.fEl.ofFn w]
  exact D.addMulE_bit _ _ _ _ _

/-! #### The changed blocks have the values of the old ones -/

theorem prBB_eq : EqEv G (D.prBB t pM o) (D.prB t pM o) := by
  unfold prBB prB
  refine EqEv.ofFn fun w => ?_
  have hd := decIdx (T := t + 1) (m := D.m) w.2
  have h1 := hd.2.1
  have h2 := hd.2.2.1
  refine sumF_evalCongr t fun x hx => ?_
  rw [andB_var (S.fs01' hx) (S.M01 hx h1 h2)]
  rfl

theorem rrBB_eq : EqEv G (D.rrBB t pM o) (D.rrB t pM o) := by
  unfold rrBB rrB
  refine EqEv.ofFn fun w => ?_
  have hd := decIdx (T := t + 1) (m := D.m) w.2
  have h1 := hd.2.1
  have h2 := hd.2.2.1
  refine sumF_evalCongr t fun x hx => ?_
  rw [andB_var (S.isr01' hx) (S.M01 hx h1 h2)]
  rfl

theorem ivBB_eq : EqEv G (D.ivBB t c o) (D.ivB t c o) := by
  unfold ivBB ivB
  refine EqEv.ofFn fun w => ?_
  have hw : (w : ℕ) < (2 * D.m) * D.m := by have := w.2; rw [Nat.mul_assoc]; exact this
  have hlt : (w : ℕ) / D.m < 2 * D.m := (decIdx hw).2.1
  split_ifs <;> first
    | rfl
    | exact D.mulEB_eval (rt01' S.fok _) (fun v hv => S.iv01 (by omega) hv)
        (fun v hv => S.iv01 (by omega) hv)
    | exact D.mulEB_eval (rt01' S.fok _) (fun v hv => S.iv01 (by omega) hv)
        (fun v hv => S.prRow01 S.hc hv)

theorem nrBB_eq : EqEv G (D.nrBB t o) (D.nrB t o) := by
  unfold nrBB nrB
  refine EqEv.ofFn fun w => ?_
  have hd := decIdx (T := t + 1) (m := D.m) w.2
  have hm := hd.1
  have h1 := hd.2.1
  exact D.mulEB_eval (rt01' S.fok _) (fun v hv => S.prRow01 h1 hv) (fun v hv => S.iv01 (by omega) hv)

theorem srBB_eq : EqEv G (D.srBB t pM o) (D.srB t pM o) := by
  unfold srBB srB
  refine EqEv.ofFn fun w => ?_
  have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
  have hm : 0 < D.m := mpos3 hw
  have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw)
  have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
  have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
  have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by simp only [nM]; positivity)
  exact selB_var3 (S.fs01' h1) (S.rr01 h4) (S.M01 h1 h2 h3)

theorem elBB_eq : EqEv G (D.elBB t c o) (D.elB t c o) := by
  unfold elBB elB
  refine EqEv.ofFn fun w => ?_
  have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
  have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw)
  have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
  refine D.addMulEB_eval (rt01' S.fok _) (fun u hu => ?_) (fun v hv => S.nrRow01 h2 hv)
  have := S.sr_val ⟨(w : ℕ) / D.nM t, h1⟩ ⟨c, S.hc⟩ hu
  simp only at this
  rw [show D.oSr t o + (w : ℕ) / D.nM t * D.nM t + c * D.m + u =
    D.oSr t o + ((w : ℕ) / D.nM t * D.nM t + c * D.m + u) by ring, this]
  exact GFB.bz01 _ _

theorem nwBB_eq : EqEv G (D.nwBB t pM o) (D.nwB t pM o) := by
  unfold nwBB nwB
  refine EqEv.ofFn fun w => ?_
  have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
  have hm : 0 < D.m := mpos3 hw
  have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw)
  have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
  have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
  have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by simp only [nM]; positivity)
  exact selB_nest S.fd01 (S.isr01' h1) (S.nr01 h4) (S.el01 w) (S.M01 h1 h2 h3)

/-- **The column block at bit level has the values of `colB`.** -/
theorem colBB_eq : EqEv G (D.colBB t pM pr c o) (D.colB t pM pr c o) := by
  unfold colBB colB
  exact EqEv.append (EqEv.append (EqEv.append (EqEv.append (EqEv.append (EqEv.append
    (EqEv.append (EqEv.append (EqEv.append (EqEv.append (EqEv.append (EqEv.append
    (EqEv.append (EqEv.rfl' _ _) (EqEv.rfl' _ _)) (EqEv.rfl' _ _)) (EqEv.rfl' _ _))
    (EqEv.rfl' _ _)) (EqEv.rfl' _ _)) S.prBB_eq) S.rrBB_eq) S.ivBB_eq) S.nrBB_eq) S.srBB_eq)
    S.elBB_eq) S.nwBB_eq) (EqEv.rfl' _ _)

end CIn

/-! ### A round -/

namespace RIn

variable {j pw pd o : ℕ} {G : ℕ → ℤ} {w : BGrid D.L (fieldDeg n)} {d : VArr D.s}
  (S : D.RIn n j pw pd o G w d)
include S

theorem s01 {k v : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 * D.tt j) (hv : v < D.m) :
    G (o + (k - 1) * D.m + v) = 0 ∨ G (o + (k - 1) * D.m + v) = 1 := by
  rw [show o + (k - 1) * D.m + v = o + ((k - 1) * D.m + v) from Nat.add_assoc _ _ _,
    S.s_val k hk1 hk v hv]
  exact GFB.bz01 _ _

theorem sBB_eq : EqEv G (D.sBB j pw pd o) (D.sB j pw pd o) := by
  unfold sBB sB
  refine EqEv.ofFn fun q => ?_
  split_ifs with h0
  · rfl
  · have hq : (q : ℕ) < 2 * D.tt j * D.m := q.2
    have h1 : (q : ℕ) / D.m < 2 * D.tt j := (decIdx hq).2.1
    have hk : 1 ≤ (q : ℕ) / D.m := Nat.pos_of_ne_zero fun h => h0 (by rw [h])
    have hp : ∀ v < D.m, G (o + (((q : ℕ) / D.m + 1) / 2 - 1) * D.m + v) = 0 ∨
        G (o + (((q : ℕ) / D.m + 1) / 2 - 1) * D.m + v) = 1 :=
      fun v hv => S.s01 (by omega) (by omega) hv
    exact D.mulEB_eval (rt01' S.lok.fok _) hp hp

theorem e2BB_eq : EqEv G (D.e2BB j o) (D.e2B j o) := by
  unfold e2BB e2B
  refine EqEv.ofFn fun q => ?_
  obtain ⟨hM, -⟩ := S.col_val (D.tt j + 1) le_rfl
  have hq : (q : ℕ) < D.s * ((D.tt j + 1) * D.m) := q.2
  have h2 : (q : ℕ) / D.m % (D.tt j + 1) < D.tt j + 1 := Nat.mod_lt _ (by omega)
  rw [parB_eval]
  apply bitE_congr
  simp only [WExp.eval]
  congr 1
  refine sumF_evalCongr _ fun b hb => sumF_evalCongr _ fun v hv => ?_
  have hb' : b < D.tt j := by omega
  have hG := hM ⟨b, hb'⟩ ⟨(q : ℕ) / D.m % (D.tt j + 1), h2⟩ v hv
  simp only at hG
  rw [andB_cvar (by rw [S.lok.hcm]; exact GFB.bz01 _ _) (by rw [hG]; exact GFB.bz01 _ _)]
  rfl

theorem colsBB_eq : ∀ c, c ≤ D.tt j + 1 → EqEv G (D.colsBB j o c) (D.colsB j o c)
  | 0, _ => by rw [colsBB, colsB]; exact EqEv.rfl' _ _
  | c + 1, hc => by
    obtain ⟨hM, hr⟩ := S.col_val c (by omega)
    have C : D.CIn n (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c) G (stc (D.HR n w d j) c) :=
      { fok := S.lok.fok
        fix := S.fCol (by omega)
        hc := by omega
        hM := hM
        hr := hr
        hrt := stc_len _ c
        hW := S.hW }
    rw [colsBB, colsB]
    exact EqEv.append (colsBB_eq c (by omega)) C.colBB_eq

/-- **A round at bit level has the values of `rdB`.** -/
theorem rdBB_eq : EqEv G (D.rdBB j pw pd o) (D.rdB j pw pd o) := by
  unfold rdBB rdB
  exact EqEv.append (EqEv.append (EqEv.append (EqEv.append (EqEv.append (EqEv.append (EqEv.append
    (EqEv.append S.sBB_eq (EqEv.rfl' _ _)) (S.colsBB_eq _ le_rfl)) (EqEv.rfl' _ _)) (EqEv.rfl' _ _))
    S.e2BB_eq) (EqEv.rfl' _ _)) (EqEv.rfl' _ _)) (EqEv.rfl' _ _)

end RIn

/-! ### The decoder of a grid point -/

namespace LIn

section Rounds

variable {pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)} (S : D.LIn n pg o G z)
include S

/-- The inputs of round `j` (as in the package's `LIn.pd_val`). -/
theorem rInB {j : ℕ} (hj : j < D.L + 1) :
    D.RIn n j o (D.pdR o j) (D.oR0 o + D.oRd j) G (-z) (D.Dj n (-z) j) :=
  { lok := S.lok
    fix := S.fRd hj
    hw := fun u hu h => by
      rw [Nat.add_assoc]; exact S.wv_val ⟨u, hu⟩ h
    hd := S.pd_val j (by omega)
    hW := S.sq_le (by
      have h1 : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)
      have h2 : D.L + 1 + D.m ≤ D.XL := by have := XL_L (D := D); omega
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 1) _) h2) }

theorem rdsBB_eq : ∀ j, j ≤ D.L + 1 → EqEv G (D.rdsBB o j) (D.rdsB o j)
  | 0, _ => by rw [rdsBB, rdsB]; exact EqEv.rfl' _ _
  | j + 1, hj => by
    rw [rdsBB, rdsB]
    exact EqEv.append (rdsBB_eq j (by omega)) (S.rInB (by omega)).rdBB_eq

/-- **The bit-level decoder has the values of `Lev`** at a fixed point of `Lev` with its inputs. -/
theorem LevB_eq : EqEv G (D.LevB pg o) (D.Lev pg o) := by
  unfold LevB Lev
  exact EqEv.append (EqEv.append (EqEv.append (EqEv.rfl' _ _) (EqEv.rfl' _ _)) (S.rdsBB_eq _ le_rfl))
    (EqEv.rfl' _ _)

end Rounds

end LIn

end DPar

/-! ## Section definitions (`LevB_fix`) -/

namespace DPar

variable (D : DPar)

namespace LIn

variable {D} {n pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)}

/--
 INTERFACE: **a fixed point of the decoder `Lev` with its inputs (`LIn`) is a fixed point
of `LevB`**: every new word has the value of the old word (the operands of every `andB`, `selB`, `mulEB`,
`addMulEB` are bits by `CIn.fs01`, `isr01`, `fd01`, `hM`, `pr_val`, `iv_val`, `rr_val`, `sr_val`, `nr_val`,
`el_val`, the power-sum values of `RIn`, `RIn.col_val`, and the constants `rt, cm, ca` are bits by `LOK`), so
all value lemmas of `Lev` hold for the values of the new circuit.
-/
theorem LevB_fix (S : D.LIn n pg o G z) : IsFix (D.LevB pg o) G o := by
  exact IsFix.of_eqEv S.fix S.LevB_eq

end LIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
