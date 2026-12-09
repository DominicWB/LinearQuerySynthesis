import LinearQuerySynthesis.Consistency.RowLayout.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Kit
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag
open LinearQuerySynthesis.RandomSubcubic.W5bf (natAbs_lt_of)

def numsCode : LProg :=
  (.bind .div (av 3) (al 3) (.bind .div (av 4) (al 3) (.bind .mul (av 2) (av 0) (.bind .add (av 7) (av 5) (.bind .add (av 8) (al 1) (.bind .sub (av 6) (av 9) (.bind .sub (av 10) (al 1) (.bind .add (av 1) (al 2) (.bind .mul (av 12) (av 0) (.bind .add (av 13) (av 11) (outs [av 14,av 9])))))))))))

def numsEnv (W L o D J : ℕ) : List ℤ :=
  [(W:ℤ),(L:ℤ),(o:ℤ),((3*D:ℕ):ℤ),((3*J:ℕ):ℤ)]

theorem numsCode_pt (W L o D J F B N : ℕ) (Q : Mem→Prop)
    (eqn : J=F+(o*W+D+1)+1) (bound : J+(L+2)*W+L+4≤N) (hB : N.size≤B) :
    PT numsCode (numsEnv W L o D J) Q (encL [(L+2)*W+F,o*W+D+1]) 14 B := by
  let R := o*W+D+1
  have he : J=F+R+1 := eqn
  let e0 := numsEnv W L o D J
  let e1 := e0++[((D:ℕ):ℤ)]
  let e2 := e1++[((J:ℕ):ℤ)]
  let e3 := e2++[((o*W:ℕ):ℤ)]
  let e4 := e3++[((o*W+D:ℕ):ℤ)]
  let e5 := e4++[((R:ℕ):ℤ)]
  let e6 := e5++[((F+1:ℕ):ℤ)]
  let e7 := e6++[((F:ℕ):ℤ)]
  let e8 := e7++[((L+2:ℕ):ℤ)]
  let e9 := e8++[(((L+2)*W:ℕ):ℤ)]
  let e10 := e9++[(((L+2)*W+F:ℕ):ℤ)]
  have safe : ∀ x : ℕ, x≤N → ∀ Z, B≤Z → ((x:ℤ)).natAbs<2^Z :=
    fun _ hx _ hz=>natAbs_lt_of hx hB hz
  have h10 := pt_outs (L:=e10) (Q:=Q) [av 14,av 9] (by simp [Atom.WS,e10,e9,e8,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv])
  have tail := pt_mono (pt_eq h10 (o':=encL [(L+2)*W+F,o*W+D+1]) (by simp [Atom.ev,encL,e10,e9,e8,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv,R]))
    (W':=4) (by decide) (B':=B) (by simp [argsLmax,Atom.lmax])
  have b9 := pt_bind (L:=e9) (Q:=Q) .add (av 13) (av 11)
    (by simp [Atom.WS,e9,e8,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv]) (by simp [Atom.WS,e9,e8,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv]) (x:=(((L+2)*W+F:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e9,e8,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv,R]) tail (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b8 := pt_bind (L:=e8) (Q:=Q) .mul (av 12) (av 0)
    (by simp [Atom.WS,e8,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv]) (by simp [Atom.WS,e8,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv]) (x:=(((L+2)*W:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e8,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv,R]) b9 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b7 := pt_bind (L:=e7) (Q:=Q) .add (av 1) (al 2)
    (by simp [Atom.WS,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv]) (by simp [Atom.WS]) (x:=((L+2:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e7,e6,e5,e4,e3,e2,e1,e0,numsEnv,R]) b8 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b6 := pt_bind (L:=e6) (Q:=Q) .sub (av 10) (al 1)
    (by simp [Atom.WS,e6,e5,e4,e3,e2,e1,e0,numsEnv]) (by simp [Atom.WS]) (x:=((F:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e6,e5,e4,e3,e2,e1,e0,numsEnv]) b7 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b5 := pt_bind (L:=e5) (Q:=Q) .sub (av 6) (av 9)
    (by simp [Atom.WS,e5,e4,e3,e2,e1,e0,numsEnv]) (by simp [Atom.WS,e5,e4,e3,e2,e1,e0,numsEnv]) (x:=((F+1:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e5,e4,e3,e2,e1,e0,numsEnv]; omega) b6 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b4 := pt_bind (L:=e4) (Q:=Q) .add (av 8) (al 1)
    (by simp [Atom.WS,e4,e3,e2,e1,e0,numsEnv]) (by simp [Atom.WS]) (x:=((R:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e4,e3,e2,e1,e0,numsEnv,R]) b5 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b3 := pt_bind (L:=e3) (Q:=Q) .add (av 7) (av 5)
    (by simp [Atom.WS,e3,e2,e1,e0,numsEnv]) (by simp [Atom.WS,e3,e2,e1,e0,numsEnv]) (x:=((o*W+D:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e3,e2,e1,e0,numsEnv]) b4 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b2 := pt_bind (L:=e2) (Q:=Q) .mul (av 2) (av 0)
    (by simp [Atom.WS,e2,e1,e0,numsEnv]) (by simp [Atom.WS,e2,e1,e0,numsEnv]) (x:=((o*W:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e2,e1,e0,numsEnv]) b3 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b1 := pt_bind (L:=e1) (Q:=Q) .div (av 4) (al 3)
    (by simp [Atom.WS,e1,e0,numsEnv]) (by simp [Atom.WS]) (x:=((J:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e1,e0,numsEnv]) b2 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  have b0 := pt_bind (L:=e0) (Q:=Q) .div (av 3) (al 3)
    (by simp [Atom.WS,e0,numsEnv]) (by simp [Atom.WS]) (x:=((D:ℕ):ℤ))
    (by simp [Atom.ev,Op.app,e0,numsEnv]) b1 (fun Z _ hz _ _ _ _=>safe _ (by dsimp [R] at *;omega) Z hz)
  exact b0

end LinearQuerySynthesis.RandomSubcubic.W5bgF
