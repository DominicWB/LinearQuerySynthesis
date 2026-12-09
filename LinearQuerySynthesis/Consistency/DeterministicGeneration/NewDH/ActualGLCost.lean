import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen IBC.F1bW1i

/-- `A + B o ≤ 64 (S + 1) o` for `A ≤ 64 S`, `B ≤ 64`, `o ≥ 1`. -/
theorem lin64 {A S B o : ℕ} (hA : A ≤ 64 * S) (hB : B ≤ 64) (ho : 1 ≤ o) : A + B * o ≤ 64 * (S + 1) * o := by
  have h1 : S ≤ S * o := Nat.le_mul_of_pos_right S ho
  have h2 : B * o ≤ 64 * o := Nat.mul_le_mul_right o hB
  have e : 64 * (S + 1) * o = 64 * (S * o) + 64 * o := by ring
  omega

/-- Two products under one. -/
theorem two_prod (K a b x y c : ℕ) (hc : c ≤ K) :
    K * a * x + K * b * y + c ≤ K * (a + b + 1) * (x + y + 1) := by
  have e : K * (a + b + 1) * (x + y + 1) = K * a * x + K * b * y + K * (a * y + b * x + a + b + x + y + 1) := by ring
  have : K ≤ K * (a * y + b * x + a + b + x + y + 1) := Nat.le_mul_of_pos_right K (by omega)
  omega

/-- One product and a step. -/
theorem one_prod (K s a x c : ℕ) (hc : c ≤ K * (s + 1)) : c + K * a * x ≤ K * (s + a + 1) * (x + 1) := by
  have e : K * (s + a + 1) * (x + 1) = K * a * x + K * (s * x + s + a + x + 1) := by ring
  have : K * (s + 1) ≤ K * (s * x + s + a + x + 1) := Nat.mul_le_mul_left K (by omega)
  omega

/-- A loop body bound in the form of the iteration lemmas. -/
theorem body_le {X s o c u : ℕ} (hX : X ≤ 256 * s * o * u) (hc : c ≤ 57) (hu : 1 ≤ u) :
    X + c * u + 1 ≤ (256 * s + 58) * u * (o + 1) := by
  have e : (256 * s + 58) * u * (o + 1) = 256 * s * o * u + 256 * s * u + 58 * u * o + 58 * u := by ring
  have : c * u ≤ 57 * u := Nat.mul_le_mul_right u hc
  omega

variable {G : GPar} (hN : ∀ e, G.cN e ≤ 25 * szNE e * cB G.Z) (hT : ∀ z, G.cT z ≤ 29 * szZE z * cB G.Z)

include hN in
theorem emc_le : ∀ e : GlE, emc G e ≤ 41 * GlE.sz e * cB G.Z
  | .num e => by
    have := hN e
    simp only [emc, GlE.sz]
    have h : 41 * (szNE e + 1) * cB G.Z = 25 * szNE e * cB G.Z + (16 * szNE e * cB G.Z + 41 * cB G.Z) := by ring
    omega
  | .get j i => by
    have := hN i
    simp only [emc, GlE.sz]
    have h : 41 * (j.size + szNE i + 1) * cB G.Z =
        25 * szNE i * cB G.Z + (41 * j.size * cB G.Z + 16 * szNE i * cB G.Z + 41 * cB G.Z) := by ring
    omega

include hN in
theorem sum_cN_le : ∀ es : List NE,
    (es.map fun e => G.cN e + 4 * cB G.Z).sum ≤ (25 * (es.map szNE).sum + 4 * es.length) * cB G.Z
  | [] => by simp
  | e :: es => by
    have h1 := hN e
    have h2 := sum_cN_le es
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h : (25 * (szNE e + (es.map szNE).sum) + 4 * (es.length + 1)) * cB G.Z =
        25 * szNE e * cB G.Z + 4 * cB G.Z + (25 * (es.map szNE).sum + 4 * es.length) * cB G.Z := by ring
    omega

include hN hT in
theorem bmc_le : ∀ b : GlB, bmc G b ≤ 41 * GlB.sz b * cB G.Z
  | .cmp _ x y => by
    have := hN x
    have := hN y
    simp only [bmc, GlB.sz]
    have h : 41 * (szNE x + szNE y + 1) * cB G.Z = 25 * szNE x * cB G.Z + 25 * szNE y * cB G.Z +
        (16 * szNE x * cB G.Z + 16 * szNE y * cB G.Z + 41 * cB G.Z) := by ring
    omega
  | .tab z es => by
    have h1 := sum_cN_le hN es
    have h2 := hT z
    simp only [bmc, GlB.sz]
    have h : 41 * (szZE z + (es.map szNE).sum + es.length + 1) * cB G.Z =
        (25 * (es.map szNE).sum + 4 * es.length) * cB G.Z + 29 * szZE z * cB G.Z +
          (12 * szZE z * cB G.Z + 16 * (es.map szNE).sum * cB G.Z + 37 * es.length * cB G.Z + 41 * cB G.Z) := by ring
    omega
  | .and a c => by
    have ha := bmc_le a
    have hc := bmc_le c
    simp only [bmc, GlB.sz]
    have h : 41 * (a.sz + c.sz + 1) * cB G.Z = 41 * a.sz * cB G.Z + 41 * c.sz * cB G.Z + 41 * cB G.Z := by ring
    omega

include hN in
theorem gmc_le : ∀ g : GlG, gmc G g ≤ 41 * GlG.sz g * cB G.Z
  | .cst _ => by simp only [gmc, GlG.sz]; omega
  | .cstN e => by
    have := hN e
    simp only [gmc, GlG.sz]
    have h : 41 * (szNE e + 1) * cB G.Z = 25 * szNE e * cB G.Z + (16 * szNE e * cB G.Z + 41 * cB G.Z) := by ring
    omega
  | .not a => by
    have ha := emc_le hN a
    simp only [gmc, GlG.sz]
    have h : 41 * (a.sz + 1) * cB G.Z = 41 * a.sz * cB G.Z + 41 * cB G.Z := by ring
    omega
  | .and a c => by
    have ha := emc_le hN a
    have hc := emc_le hN c
    simp only [gmc, GlG.sz]
    have h : 41 * (a.sz + c.sz + 1) * cB G.Z = 41 * a.sz * cB G.Z + 41 * c.sz * cB G.Z + 41 * cB G.Z := by ring
    omega
  | .xor a c => by
    have ha := emc_le hN a
    have hc := emc_le hN c
    simp only [gmc, GlG.sz]
    have h : 41 * (a.sz + c.sz + 1) * cB G.Z = 41 * a.sz * cB G.Z + 41 * c.sz * cB G.Z + 41 * cB G.Z := by ring
    omega

theorem one_le_opsP (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) (w : GlW) (q : ℕ) :
    1 ≤ w.opsP E c₀ ns ls q := by
  have := GlW.length_le_opsP E c₀ ns ls w q
  omega

include hN hT in
theorem wmcL_le (c₀ ns : List ℕ) (ls : List (List ℕ)) :
    ∀ (w : GlW) (q : ℕ), wmcL G ns w ≤ 64 * w.sz * w.opsP G.E c₀ ns ls q * cB G.Z
  | .var j, q => by
    have ho := one_le_opsP G.E c₀ ns ls (.var j) q
    simp only [wmcL, GlW.sz]
    set o := (GlW.var j).opsP G.E c₀ ns ls q
    have hc : 0 + 4 * o ≤ 64 * (j.size + 1) * o := lin64 (by omega) (by omega) ho
    have h1 := Nat.mul_le_mul_right (cB G.Z) hc
    have h2 : 4 * cB G.Z ≤ 4 * o * cB G.Z := Nat.mul_le_mul_right _ (by omega)
    have e : (0 + 4 * o) * cB G.Z = 4 * o * cB G.Z := by ring
    omega
  | .rng m, q => by
    have ho := one_le_opsP G.E c₀ ns ls (.rng m) q
    have := hN m
    simp only [wmcL, GlW.sz]
    set o := (GlW.rng m).opsP G.E c₀ ns ls q
    have hc : 25 * szNE m + 8 * o ≤ 64 * (szNE m + 1) * o := lin64 (by omega) (by omega) ho
    have h1 := Nat.mul_le_mul_right (cB G.Z) hc
    have h2 : 8 * cB G.Z ≤ 8 * o * cB G.Z := Nat.mul_le_mul_right _ (by omega)
    have e : (25 * szNE m + 8 * o) * cB G.Z = 25 * szNE m * cB G.Z + 8 * o * cB G.Z := by ring
    omega
  | .rng' s m, q => by
    have ho := one_le_opsP G.E c₀ ns ls (.rng' s m) q
    have := hN m
    simp only [wmcL, GlW.sz]
    set o := (GlW.rng' s m).opsP G.E c₀ ns ls q
    have hc : 25 * szNE m + 8 * o ≤ 64 * (szNE s + szNE m + 1) * o := lin64 (by omega) (by omega) ho
    have h1 := Nat.mul_le_mul_right (cB G.Z) hc
    have h2 : 8 * cB G.Z ≤ 8 * o * cB G.Z := Nat.mul_le_mul_right _ (by omega)
    have e : (25 * szNE m + 8 * o) * cB G.Z = 25 * szNE m * cB G.Z + 8 * o * cB G.Z := by ring
    omega
  | .rep m x, q => by
    have ho := one_le_opsP G.E c₀ ns ls (.rep m x) q
    have := hN m
    simp only [wmcL, GlW.sz]
    set o := (GlW.rep m x).opsP G.E c₀ ns ls q
    have hc : 25 * szNE m + 8 * o ≤ 64 * (szNE m + x.sz + 1) * o := lin64 (by omega) (by omega) ho
    have h1 := Nat.mul_le_mul_right (cB G.Z) hc
    have h2 : 8 * cB G.Z ≤ 8 * o * cB G.Z := Nat.mul_le_mul_right _ (by omega)
    have e : (25 * szNE m + 8 * o) * cB G.Z = 25 * szNE m * cB G.Z + 8 * o * cB G.Z := by ring
    omega
  | .app a c, q => by
    have ha := wmcL_le c₀ ns ls a q
    have hc := wmcL_le c₀ ns ls c (q - (a.eval G.E c₀ ns ls).length)
    simp only [wmcL, GlW.sz, GlW.opsP]
    set oa := a.opsP G.E c₀ ns ls q
    set oc := c.opsP G.E c₀ ns ls (q - (a.eval G.E c₀ ns ls).length)
    have h1 := Nat.mul_le_mul_right (cB G.Z) (two_prod 64 a.sz c.sz oa oc 0 (by omega))
    have e : (64 * a.sz * oa + 64 * c.sz * oc + 0) * cB G.Z = 64 * a.sz * oa * cB G.Z + 64 * c.sz * oc * cB G.Z := by
      ring
    omega
  | .fmap m c x, q => by
    have hb := bmc_le hN hT c
    have hm := hN m
    simp only [wmcL, GlW.sz, GlW.opsP]
    set n := m.eval G.E ns
    have h1 : n * (bmc G c + 16 * cB G.Z) ≤ n * (41 * c.sz + 16) * cB G.Z := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by
        have : (41 * c.sz + 16) * cB G.Z = 41 * c.sz * cB G.Z + 16 * cB G.Z := by ring
        omega)
    have hcoef : 25 * szNE m + 16 + n * (41 * c.sz + 16) ≤ 64 * (szNE m + c.sz + x.sz + 1) * (n + 1) := by
      have e : 64 * (szNE m + c.sz + x.sz + 1) * (n + 1) =
          64 * (n * c.sz) + 64 * n + 64 * szNE m + 64 * (n * szNE m + c.sz + x.sz + n * x.sz + 1) := by ring
      have e2 : n * (41 * c.sz + 16) = 41 * (n * c.sz) + 16 * n := by ring
      omega
    have h2 := Nat.mul_le_mul_right (cB G.Z) hcoef
    have e : (25 * szNE m + 16 + n * (41 * c.sz + 16)) * cB G.Z =
        25 * szNE m * cB G.Z + 16 * cB G.Z + n * (41 * c.sz + 16) * cB G.Z := by ring
    omega

include hN hT in
theorem wmcP_le (c₀ ns : List ℕ) (ls : List (List ℕ)) :
    ∀ (w : GlW) (q : ℕ), wmcP G c₀ ns ls w q ≤ 64 * w.sz * w.opsP G.E c₀ ns ls q * cB G.Z
  | .var j, q => by
    simp only [wmcP, GlW.sz, GlW.opsP]
    set t := min q (ls.getD j []).length
    have hc : 0 + 24 * (t + 1) ≤ 64 * (j.size + 1) * (t + 1) := lin64 (by omega) (by omega) (by omega)
    have h1 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (0 + 24 * (t + 1)) * cB G.Z = 24 * cB G.Z * (t + 1) := by ring
    omega
  | .rng m, q => by
    have := hN m
    simp only [wmcP, GlW.sz, GlW.opsP]
    set t := min q (m.eval G.E ns)
    have hc : 25 * szNE m + 24 * (t + 1) ≤ 64 * (szNE m + 1) * (t + 1) := lin64 (by omega) (by omega) (by omega)
    have h1 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (25 * szNE m + 24 * (t + 1)) * cB G.Z = 25 * szNE m * cB G.Z + 24 * cB G.Z * (t + 1) := by ring
    omega
  | .rng' s m, q => by
    have := hN s
    have := hN m
    simp only [wmcP, GlW.sz, GlW.opsP]
    set t := min q (m.eval G.E ns)
    have hc : (25 * szNE s + 25 * szNE m) + 32 * (t + 1) ≤ 64 * (szNE s + szNE m + 1) * (t + 1) :=
      lin64 (by omega) (by omega) (by omega)
    have h1 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : ((25 * szNE s + 25 * szNE m) + 32 * (t + 1)) * cB G.Z =
        25 * szNE s * cB G.Z + 25 * szNE m * cB G.Z + 32 * cB G.Z * (t + 1) := by ring
    omega
  | .rep m x, q => by
    have := hN m
    have hx := emc_le hN x
    simp only [wmcP, GlW.sz, GlW.opsP]
    set t := min q (m.eval G.E ns)
    have hc : (25 * szNE m + 41 * x.sz) + 32 * (t + 1) ≤ 64 * (szNE m + x.sz + 1) * (t + 1) :=
      lin64 (by omega) (by omega) (by omega)
    have h1 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : ((25 * szNE m + 41 * x.sz) + 32 * (t + 1)) * cB G.Z =
        25 * szNE m * cB G.Z + 41 * x.sz * cB G.Z + 32 * cB G.Z * (t + 1) := by ring
    omega
  | .app a c, q => by
    have ha := wmcP_le c₀ ns ls a q
    have hc := wmcP_le c₀ ns ls c (q - (a.eval G.E c₀ ns ls).length)
    simp only [wmcP, GlW.sz, GlW.opsP]
    set oa := a.opsP G.E c₀ ns ls q
    set oc := c.opsP G.E c₀ ns ls (q - (a.eval G.E c₀ ns ls).length)
    have h1 := Nat.mul_le_mul_right (cB G.Z) (two_prod 64 a.sz c.sz oa oc 0 (by omega))
    have e : (64 * a.sz * oa + 64 * c.sz * oc + 0) * cB G.Z = 64 * a.sz * oa * cB G.Z + 64 * c.sz * oc * cB G.Z := by
      ring
    omega
  | .fmap m c x, q => by
    have hb := bmc_le hN hT c
    have hx := emc_le hN x
    have hm := hN m
    simp only [wmcP, GlW.sz, GlW.opsP]
    set n := m.eval G.E ns
    have h1 : n * (bmc G c + emc G x + 32 * cB G.Z) ≤ n * (41 * c.sz + 41 * x.sz + 32) * cB G.Z := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by
        have : (41 * c.sz + 41 * x.sz + 32) * cB G.Z = 41 * c.sz * cB G.Z + 41 * x.sz * cB G.Z + 32 * cB G.Z := by
          ring
        omega)
    have hcoef : 25 * szNE m + 16 + n * (41 * c.sz + 41 * x.sz + 32) ≤ 64 * (szNE m + c.sz + x.sz + 1) * (n + 1) := by
      have e : 64 * (szNE m + c.sz + x.sz + 1) * (n + 1) =
          64 * (n * c.sz) + 64 * (n * x.sz) + 64 * n + 64 * szNE m + 64 * (n * szNE m + c.sz + x.sz + 1) := by ring
      have e2 : n * (41 * c.sz + 41 * x.sz + 32) = 41 * (n * c.sz) + 41 * (n * x.sz) + 32 * n := by ring
      omega
    have h2 := Nat.mul_le_mul_right (cB G.Z) hcoef
    have e : (25 * szNE m + 16 + n * (41 * c.sz + 41 * x.sz + 32)) * cB G.Z =
        25 * szNE m * cB G.Z + 16 * cB G.Z + n * (41 * c.sz + 41 * x.sz + 32) * cB G.Z := by ring
    omega

include hN hT in
/-- **`fullP`'s charge.** -/
theorem wmcF_le (c₀ ns : List ℕ) (ls : List (List ℕ)) (w : GlW) :
    wmcF G c₀ ns ls w ≤ (128 * w.sz * w.ops G.E c₀ ns ls + 8) * cB G.Z := by
  have h1 := wmcL_le hN hT c₀ ns ls w (w.eval G.E c₀ ns ls).length
  have h2 := wmcP_le hN hT c₀ ns ls w (w.eval G.E c₀ ns ls).length
  simp only [wmcF, GlW.ops]
  have e : (128 * w.sz * w.opsP G.E c₀ ns ls (w.eval G.E c₀ ns ls).length + 8) * cB G.Z =
      64 * w.sz * w.opsP G.E c₀ ns ls (w.eval G.E c₀ ns ls).length * cB G.Z +
        64 * w.sz * w.opsP G.E c₀ ns ls (w.eval G.E c₀ ns ls).length * cB G.Z + 8 * cB G.Z := by ring
  omega

theorem glIterOps_le_mul {α : Type} (b : ℕ → YC.Bld α) (f o : ℕ → ℕ → ℕ) (A : ℕ)
    (h : ∀ u k, f u k + 1 ≤ A * (o u k + 1)) : ∀ (l : List ℕ) (k : ℕ), glIterOps b f l k ≤ A * glIterOps b o l k
  | [], _ => by simp [glIterOps]
  | u :: us, k => by
    have h1 := h u k
    have h2 := glIterOps_le_mul b f o A h us (k + ((b u).run k).1.length)
    simp only [glIterOps]
    have e : A * (o u k + 1 + glIterOps b o us (k + ((b u).run k).1.length)) =
        A * (o u k + 1) + A * glIterOps b o us (k + ((b u).run k).1.length) := by ring
    omega

theorem glFoldOps_le_mul (b : List ℕ → ℕ → YC.Bld (List ℕ)) (f o : List ℕ → ℕ → ℕ → ℕ) (A : ℕ)
    (h : ∀ acc u k, f acc u k + 1 ≤ A * (o acc u k + 1)) :
    ∀ (l acc : List ℕ) (k : ℕ), glFoldOps b f l acc k ≤ A * glFoldOps b o l acc k
  | [], _, _ => by simp [glFoldOps]
  | u :: us, acc, k => by
    have h1 := h acc u k
    have h2 := glFoldOps_le_mul b f o A h us ((b acc u).run k).2 (k + ((b acc u).run k).1.length)
    simp only [glFoldOps]
    have e : A * (o acc u k + 1 + glFoldOps b o us ((b acc u).run k).2 (k + ((b acc u).run k).1.length)) =
        A * (o acc u k + 1) + A * glFoldOps b o us ((b acc u).run k).2 (k + ((b acc u).run k).1.length) := by ring
    omega

include hN hT in
/-- **The machine charge of a run is at most `256 · size · operations · cB Z`.** -/
theorem glmc_le (c₀ : List ℕ) {τ : GlTy} (p : Gl τ) :
    ∀ (ns : List ℕ) (ls : List (List ℕ)) (k : ℕ),
      glmc G c₀ ns ls p k ≤ 256 * p.sz * Gl.opc G.E c₀ ns ls p k * cB G.Z := by
  have hu : 1 ≤ cB G.Z := one_le_cB G.Z
  induction p with
  | gate g =>
    intro ns ls k
    have := gmc_le hN g
    simp only [glmc, Gl.sz, Gl.opc]
    have e : 256 * (g.sz + 1) * 1 * cB G.Z = 41 * g.sz * cB G.Z + (215 * g.sz * cB G.Z + 256 * cB G.Z) := by ring
    omega
  | pw e =>
    intro ns ls k
    have := emc_le hN e
    simp only [glmc, Gl.sz, Gl.opc]
    have e' : 256 * (e.sz + 1) * 1 * cB G.Z = 41 * e.sz * cB G.Z + (215 * e.sz * cB G.Z + 256 * cB G.Z) := by ring
    omega
  | pl w =>
    intro ns ls k
    have h1 := wmcF_le hN hT c₀ ns ls w
    simp only [glmc, Gl.sz, Gl.opc]
    set o := w.ops G.E c₀ ns ls
    have hc : 128 * w.sz * o + 8 ≤ 256 * (w.sz + 1) * (o + 1) := by
      have e : 256 * (w.sz + 1) * (o + 1) = 128 * (w.sz * o) + (128 * (w.sz * o) + 256 * w.sz + 256 * o + 256) := by
        ring
      have e2 : 128 * w.sz * o = 128 * (w.sz * o) := by ring
      omega
    exact h1.trans (Nat.mul_le_mul_right _ hc)
  | bw p q ihp ihq =>
    intro ns ls k
    have h1 := ihp ns ls k
    have h2 := ihq (ns ++ [((Gl.den G.E c₀ ns ls p).run k).2]) ls (k + ((Gl.den G.E c₀ ns ls p).run k).1.length)
    simp only [glmc, Gl.sz, Gl.opc]
    set op := Gl.opc G.E c₀ ns ls p k
    set oq := Gl.opc G.E c₀ (ns ++ [((Gl.den G.E c₀ ns ls p).run k).2]) ls q
      (k + ((Gl.den G.E c₀ ns ls p).run k).1.length)
    have h3 := Nat.mul_le_mul_right (cB G.Z) (two_prod 256 p.sz q.sz op oq 4 (by omega))
    have e : (256 * p.sz * op + 256 * q.sz * oq + 4) * cB G.Z =
        256 * p.sz * op * cB G.Z + 256 * q.sz * oq * cB G.Z + 4 * cB G.Z := by ring
    omega
  | bl p q ihp ihq =>
    intro ns ls k
    have h1 := ihp ns ls k
    have h2 := ihq ns (ls ++ [((Gl.den G.E c₀ ns ls p).run k).2]) (k + ((Gl.den G.E c₀ ns ls p).run k).1.length)
    have hr := Gl.res_le_opc G.E c₀ p ns ls k
    simp only [glmc, Gl.sz, Gl.opc]
    set op := Gl.opc G.E c₀ ns ls p k
    set oq := Gl.opc G.E c₀ ns (ls ++ [((Gl.den G.E c₀ ns ls p).run k).2]) q
      (k + ((Gl.den G.E c₀ ns ls p).run k).1.length)
    set r := ((Gl.den G.E c₀ ns ls p).run k).2.length
    have hc : 256 * p.sz * op + 256 * q.sz * oq + 24 * (r + 1) ≤ 256 * (p.sz + q.sz + 1) * (op + oq + 1) := by
      have e : 256 * (p.sz + q.sz + 1) * (op + oq + 1) = 256 * p.sz * op + 256 * q.sz * oq +
          256 * (p.sz * oq + q.sz * op + p.sz + q.sz + op + oq + 1) := by ring
      have : 256 * (op + 1) ≤ 256 * (p.sz * oq + q.sz * op + p.sz + q.sz + op + oq + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h3 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (256 * p.sz * op + 256 * q.sz * oq + 24 * (r + 1)) * cB G.Z =
        256 * p.sz * op * cB G.Z + 256 * q.sz * oq * cB G.Z + 24 * cB G.Z * (r + 1) := by ring
    omega
  | imp e q ih =>
    intro ns ls k
    have h1 := ih (ns ++ [e.eval G.E c₀]) ls k
    have he := hN e
    simp only [glmc, Gl.sz, Gl.opc]
    set oq := Gl.opc G.E c₀ (ns ++ [e.eval G.E c₀]) ls q k
    have h3 := Nat.mul_le_mul_right (cB G.Z) (one_prod 256 (szNE e) q.sz oq (25 * szNE e + 4) (by omega))
    have e' : (25 * szNE e + 4 + 256 * q.sz * oq) * cB G.Z =
        25 * szNE e * cB G.Z + 4 * cB G.Z + 256 * q.sz * oq * cB G.Z := by ring
    omega
  | cnt m c q ih =>
    intro ns ls k
    have h1 := ih (ns ++ [c.cnt G.E c₀ ns (m.eval G.E ns)]) ls k
    have hb := bmc_le hN hT c
    have hm := hN m
    simp only [glmc, Gl.sz, Gl.opc]
    set oq := Gl.opc G.E c₀ (ns ++ [c.cnt G.E c₀ ns (m.eval G.E ns)]) ls q k
    set n := m.eval G.E ns
    have h2 : n * (bmc G c + 16 * cB G.Z) ≤ n * (41 * c.sz + 16) * cB G.Z := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by
        have : (41 * c.sz + 16) * cB G.Z = 41 * c.sz * cB G.Z + 16 * cB G.Z := by ring
        omega)
    have hc : 25 * szNE m + 24 + n * (41 * c.sz + 16) + 256 * q.sz * oq ≤
        256 * (szNE m + c.sz + q.sz + 1) * (n + 1 + oq) := by
      have e : 256 * (szNE m + c.sz + q.sz + 1) * (n + 1 + oq) = 256 * (n * c.sz) + 256 * q.sz * oq + 256 * n +
          256 * szNE m + 256 * (n * szNE m + c.sz + n * q.sz + q.sz + szNE m * oq + c.sz * oq + oq + 1) := by ring
      have e2 : n * (41 * c.sz + 16) = 41 * (n * c.sz) + 16 * n := by ring
      omega
    have h3 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (25 * szNE m + 24 + n * (41 * c.sz + 16) + 256 * q.sz * oq) * cB G.Z =
        25 * szNE m * cB G.Z + 24 * cB G.Z + n * (41 * c.sz + 16) * cB G.Z + 256 * q.sz * oq * cB G.Z := by ring
    omega
  | ite c p q ihp ihq =>
    intro ns ls k
    have h1 := ihp ns ls k
    have h2 := ihq ns ls k
    have hb := bmc_le hN hT c
    simp only [glmc, Gl.sz, Gl.opc]
    split
    · set op := Gl.opc G.E c₀ ns ls p k
      have h3 := Nat.mul_le_mul_right (cB G.Z) (one_prod 256 c.sz (p.sz + q.sz) op (41 * c.sz + 2) (by omega))
      have e : (41 * c.sz + 2 + 256 * (p.sz + q.sz) * op) * cB G.Z =
          41 * c.sz * cB G.Z + 2 * cB G.Z + 256 * (p.sz + q.sz) * op * cB G.Z := by ring
      have e2 : 256 * (c.sz + (p.sz + q.sz) + 1) * (op + 1) = 256 * (c.sz + p.sz + q.sz + 1) * (op + 1) := by ring
      have h4 : 256 * p.sz * op * cB G.Z ≤ 256 * (p.sz + q.sz) * op * cB G.Z :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      rw [e2] at h3
      omega
    · set oq := Gl.opc G.E c₀ ns ls q k
      have h3 := Nat.mul_le_mul_right (cB G.Z) (one_prod 256 c.sz (p.sz + q.sz) oq (41 * c.sz + 2) (by omega))
      have e : (41 * c.sz + 2 + 256 * (p.sz + q.sz) * oq) * cB G.Z =
          41 * c.sz * cB G.Z + 2 * cB G.Z + 256 * (p.sz + q.sz) * oq * cB G.Z := by ring
      have e2 : 256 * (c.sz + (p.sz + q.sz) + 1) * (oq + 1) = 256 * (c.sz + p.sz + q.sz + 1) * (oq + 1) := by ring
      have h4 : 256 * q.sz * oq * cB G.Z ≤ 256 * (p.sz + q.sz) * oq * cB G.Z :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      rw [e2] at h3
      omega
  | mapM m b ih =>
    intro ns ls k
    have hm := hN m
    have hit := glIterOps_le_mul (fun u => Gl.den G.E c₀ (ns ++ [u]) ls b)
      (fun u k' => glmc G c₀ (ns ++ [u]) ls b k' + 16 * cB G.Z) (fun u => Gl.opc G.E c₀ (ns ++ [u]) ls b)
      ((256 * b.sz + 58) * cB G.Z) (fun u k' => body_le (ih (ns ++ [u]) ls k') (by omega) hu)
      (List.range (m.eval G.E ns)) k
    simp only [glmc, Gl.sz, Gl.opc]
    set F := glIterOps (fun u => Gl.den G.E c₀ (ns ++ [u]) ls b) (fun u => Gl.opc G.E c₀ (ns ++ [u]) ls b)
      (List.range (m.eval G.E ns)) k
    have hc : 25 * szNE m + 16 + (256 * b.sz + 58) * F ≤ 256 * (szNE m + b.sz + 1) * (F + 1) := by
      have e : 256 * (szNE m + b.sz + 1) * (F + 1) = 256 * (b.sz * F) + 256 * F + 256 * szNE m +
          256 * (szNE m * F + b.sz + 1) := by ring
      have e2 : (256 * b.sz + 58) * F = 256 * (b.sz * F) + 58 * F := by ring
      omega
    have h3 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (25 * szNE m + 16 + (256 * b.sz + 58) * F) * cB G.Z =
        25 * szNE m * cB G.Z + 16 * cB G.Z + (256 * b.sz + 58) * cB G.Z * F := by ring
    omega
  | mapB m x b ih =>
    intro ns ls k
    have hm := hN m
    have hx := hN x
    have hit := glIterOps_le_mul (fun q => Gl.den G.E c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b)
      (fun q k' => glmc G c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b k' + 24 * cB G.Z)
      (fun q => Gl.opc G.E c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b)
      ((256 * b.sz + 58) * cB G.Z) (fun q k' => body_le (ih (ns ++ [q, glBit (x.eval G.E ns) q]) ls k') (by omega) hu)
      (List.range (m.eval G.E ns)) k
    simp only [glmc, Gl.sz, Gl.opc]
    set F := glIterOps (fun q => Gl.den G.E c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b)
      (fun q => Gl.opc G.E c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b) (List.range (m.eval G.E ns)) k
    have hc : 25 * szNE m + 25 * szNE x + 24 + (256 * b.sz + 58) * F ≤
        256 * (szNE m + szNE x + b.sz + 1) * (F + 1) := by
      have e : 256 * (szNE m + szNE x + b.sz + 1) * (F + 1) = 256 * (b.sz * F) + 256 * F + 256 * szNE m +
          256 * szNE x + 256 * (szNE m * F + szNE x * F + b.sz + 1) := by ring
      have e2 : (256 * b.sz + 58) * F = 256 * (b.sz * F) + 58 * F := by ring
      omega
    have h3 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (25 * szNE m + 25 * szNE x + 24 + (256 * b.sz + 58) * F) * cB G.Z =
        25 * szNE m * cB G.Z + 25 * szNE x * cB G.Z + 24 * cB G.Z + (256 * b.sz + 58) * cB G.Z * F := by ring
    omega
  | foldM m i b ih =>
    intro ns ls k
    have hm := hN m
    have hit := glFoldOps_le_mul (fun acc u => Gl.den G.E c₀ (ns ++ [u]) (ls ++ [acc]) b)
      (fun acc u k' => glmc G c₀ (ns ++ [u]) (ls ++ [acc]) b k' +
          24 * cB G.Z * (((Gl.den G.E c₀ (ns ++ [u]) (ls ++ [acc]) b).run k').2.length + 1) + 8 * cB G.Z)
      (fun acc u => Gl.opc G.E c₀ (ns ++ [u]) (ls ++ [acc]) b)
      ((256 * b.sz + 58) * cB G.Z) (fun acc u k' => by
        have h0 := ih (ns ++ [u]) (ls ++ [acc]) k'
        have hr := Gl.res_le_opc G.E c₀ b (ns ++ [u]) (ls ++ [acc]) k'
        set o := Gl.opc G.E c₀ (ns ++ [u]) (ls ++ [acc]) b k'
        set r := ((Gl.den G.E c₀ (ns ++ [u]) (ls ++ [acc]) b).run k').2.length
        have h1 : 24 * cB G.Z * (r + 1) ≤ 24 * cB G.Z * o + 24 * cB G.Z := by
          have := Nat.mul_le_mul_left (24 * cB G.Z) (show r + 1 ≤ o + 1 by omega)
          have e : 24 * cB G.Z * (o + 1) = 24 * cB G.Z * o + 24 * cB G.Z := by ring
          omega
        have e : (256 * b.sz + 58) * cB G.Z * (o + 1) =
            256 * b.sz * o * cB G.Z + 256 * b.sz * cB G.Z + 24 * cB G.Z * o + 34 * cB G.Z * o + 58 * cB G.Z := by
          ring
        omega) (List.range (m.eval G.E ns)) (i.eval G.E c₀ ns ls) k
    have hF := wmcF_le hN hT c₀ ns ls i
    have hres := Gl.res_le_opc G.E c₀ (.foldM m i b) ns ls k
    simp only [glmc, Gl.sz]
    set F := glFoldOps (fun acc u => Gl.den G.E c₀ (ns ++ [u]) (ls ++ [acc]) b)
      (fun acc u => Gl.opc G.E c₀ (ns ++ [u]) (ls ++ [acc]) b) (List.range (m.eval G.E ns)) (i.eval G.E c₀ ns ls) k
    set oi := i.ops G.E c₀ ns ls
    have hopc : Gl.opc G.E c₀ ns ls (.foldM m i b) k = oi + 1 + F := rfl
    rw [hopc] at hres ⊢
    set r := ((Gl.den G.E c₀ ns ls (.foldM m i b)).run k).2.length
    have hc : 128 * i.sz * oi + 8 + 25 * szNE m + 16 + (256 * b.sz + 58) * F + 24 * (oi + 1 + F + 1) ≤
        256 * (szNE m + i.sz + b.sz + 1) * (oi + 1 + F) := by
      have e : 256 * (szNE m + i.sz + b.sz + 1) * (oi + 1 + F) = 256 * (i.sz * oi) + 256 * (b.sz * F) + 256 * oi +
          256 * F + 256 * szNE m + 256 * (szNE m * oi + szNE m * F + i.sz + i.sz * F + b.sz * oi + b.sz + 1) := by
        ring
      have e2 : 128 * i.sz * oi = 128 * (i.sz * oi) := by ring
      have e3 : (256 * b.sz + 58) * F = 256 * (b.sz * F) + 58 * F := by ring
      omega
    have h3 := Nat.mul_le_mul_right (cB G.Z) hc
    have h4 : 24 * cB G.Z * (r + 1) ≤ 24 * cB G.Z * (oi + 1 + F + 1) := Nat.mul_le_mul_left _ (by omega)
    have e : (128 * i.sz * oi + 8 + 25 * szNE m + 16 + (256 * b.sz + 58) * F + 24 * (oi + 1 + F + 1)) * cB G.Z =
        (128 * i.sz * oi + 8) * cB G.Z + 25 * szNE m * cB G.Z + 16 * cB G.Z + (256 * b.sz + 58) * cB G.Z * F +
          24 * cB G.Z * (oi + 1 + F + 1) := by ring
    omega
  | red o w =>
    intro ns ls k
    have h1 := wmcF_le hN hT c₀ ns ls w
    have h2 := GlW.length_le_ops G.E c₀ ns ls w
    simp only [glmc, Gl.sz, Gl.opc]
    set ow := w.ops G.E c₀ ns ls
    set l := (w.eval G.E c₀ ns ls).length
    have hc : 128 * w.sz * ow + 8 + 80 * (l + 1) ≤ 256 * (w.sz + 1) * (ow + 4 * l + 2) := by
      have e : 256 * (w.sz + 1) * (ow + 4 * l + 2) =
          256 * (w.sz * ow) + 256 * (4 * (w.sz * l) + 2 * w.sz + ow + 4 * l + 2) := by ring
      have e2 : 128 * w.sz * ow = 128 * (w.sz * ow) := by ring
      omega
    have h3 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (128 * w.sz * ow + 8 + 80 * (l + 1)) * cB G.Z =
        (128 * w.sz * ow + 8) * cB G.Z + 80 * cB G.Z * (l + 1) := by ring
    omega
  | addC xs ys c =>
    intro ns ls k
    simp only [glmc, Gl.sz, Gl.opc]
    set q := min (xs.eval G.E c₀ ns ls).length (ys.eval G.E c₀ ns ls).length
    have h1 := wmcL_le hN hT c₀ ns ls xs q
    have h2 := wmcL_le hN hT c₀ ns ls ys q
    have h3 := wmcP_le hN hT c₀ ns ls xs q
    have h4 := wmcP_le hN hT c₀ ns ls ys q
    have h5 := emc_le hN c
    set ox := xs.opsP G.E c₀ ns ls q
    set oy := ys.opsP G.E c₀ ns ls q
    have hc : 128 * xs.sz * ox + 128 * ys.sz * oy + 41 * c.sz + 160 * (q + 1) ≤
        256 * (xs.sz + ys.sz + c.sz + 1) * (ox + oy + 6 * q + 1) := by
      have e : 256 * (xs.sz + ys.sz + c.sz + 1) * (ox + oy + 6 * q + 1) = 256 * (xs.sz * ox) + 256 * (ys.sz * oy) +
          256 * c.sz + 256 * (xs.sz * oy + 6 * (xs.sz * q) + xs.sz + ys.sz * ox + 6 * (ys.sz * q) + ys.sz +
            c.sz * ox + c.sz * oy + 6 * (c.sz * q) + ox + oy + 6 * q + 1) := by ring
      have e2 : 128 * xs.sz * ox = 128 * (xs.sz * ox) := by ring
      have e3 : 128 * ys.sz * oy = 128 * (ys.sz * oy) := by ring
      omega
    have h6 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (128 * xs.sz * ox + 128 * ys.sz * oy + 41 * c.sz + 160 * (q + 1)) * cB G.Z =
        64 * xs.sz * ox * cB G.Z + 64 * ys.sz * oy * cB G.Z + 64 * xs.sz * ox * cB G.Z + 64 * ys.sz * oy * cB G.Z +
          41 * c.sz * cB G.Z + 160 * cB G.Z * (q + 1) := by ring
    omega
  | notL xs =>
    intro ns ls k
    have h1 := wmcF_le hN hT c₀ ns ls xs
    simp only [glmc, Gl.sz, Gl.opc]
    set ox := xs.ops G.E c₀ ns ls
    set l := (xs.eval G.E c₀ ns ls).length
    have hc : 128 * xs.sz * ox + 8 + 48 * (l + 1) ≤ 256 * (xs.sz + 1) * (ox + 2 * l + 1) := by
      have e : 256 * (xs.sz + 1) * (ox + 2 * l + 1) =
          256 * (xs.sz * ox) + 256 * (2 * (xs.sz * l) + xs.sz + ox + 2 * l + 1) := by ring
      have e2 : 128 * xs.sz * ox = 128 * (xs.sz * ox) := by ring
      omega
    have h3 := Nat.mul_le_mul_right (cB G.Z) hc
    have e : (128 * xs.sz * ox + 8 + 48 * (l + 1)) * cB G.Z =
        (128 * xs.sz * ox + 8) * cB G.Z + 48 * cB G.Z * (l + 1) := by ring
    omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
