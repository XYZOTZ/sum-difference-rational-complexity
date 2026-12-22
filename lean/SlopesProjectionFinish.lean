import SlopesCloneIndep
namespace SlopesFinite.Clone
open ReuseEntropy IndependentBlocks Recover Polynomial
noncomputable section
variable {A G : Type} [Fintype A] [AddCommGroup G]

theorem shuffled (p : Law A) (x y u v : A → G) (N δ : ℝ)
    (h0 : entropy p (fun w => u w+y w) ≤ N) (h1 : entropy p (fun w => x w+y w) ≤ N)
    (h2 : entropy p (fun w => x w+v w) ≤ N)
    (joint : 2*N-3*δ ≤ H p (pair x y) (pair u v)) :
    entropy p (fun w => u w+v w) ≤ N+3*δ := by
  let a := fun w => u w+y w
  let b := fun w => x w+y w
  let c := fun w => x w+v w
  let t := fun w => u w+v w
  let C := pair (pair a b) c
  let D := pair u v
  have h := decoder p C (pair x y) t D (fun _ => ())
    (by
      intro i j _ e
      have ha : a i = a j := congrArg (fun z : (G×G)×G => z.1.1) e
      have hb : b i = b j := congrArg (fun z : (G×G)×G => z.1.2) e
      have hc : c i = c j := congrArg (fun z : (G×G)×G => z.2) e
      have rel (w : A) : t w = a w-b w+c w := by dsimp [a,b,c,t]; abel
      rw [rel,rel,ha,hb,hc])
    (by intro i j _ e; exact congrArg (fun w : G×G => w.1+w.2) e)
    (by
      intro i j _ ed ec
      have eu : u i = u j := congrArg (fun w : G×G => w.1) ed
      have ev : v i = v j := congrArg (fun w : G×G => w.2) ed
      have ea : u i+y i = u j+y j := congrArg (fun z : (G×G)×G => z.1.1) ec
      have ec' : x i+v i = x j+v j := congrArg (fun z : (G×G)×G => z.2) ec
      rw [eu] at ea; rw [ev] at ec'
      exact Prod.ext (add_right_cancel ec') (add_left_cancel ea))
  have hs : H p (pair x y) (pair (fun _ => ()) D) = H p (pair x y) D := by apply H_side; simp [pair]
  rw [hs] at h
  change entropy p t + H p (pair x y) D ≤ entropy p C at h
  have h3 : entropy p C ≤ entropy p (pair a b)+entropy p c := H_subadd p (conditioning p) _ _ _
  have h4 : entropy p (pair a b) ≤ entropy p a+entropy p b := H_subadd p (conditioning p) _ _ _
  change entropy p a ≤ N at h0
  change entropy p b ≤ N at h1
  change entropy p c ≤ N at h2
  change 2*N-3*δ ≤ H p (pair x y) D at joint
  change entropy p t ≤ _
  linarith

theorem projection_cost (p : Law A) (x y u v : A → G) (P Q : G →+ G) (N δ h0 c : ℝ)
    (ht : entropy p (fun w => Q (u w)+P (y w)) = 2*N-δ)
    (cross : entropy p x-δ ≤ H p x (pair u y))
    (shuffle : entropy p (fun w => u w+v w) ≤ N+3*δ)
    (cost : H p (fun w => Q (v w)-P (y w)) x-h0 ≤ c*δ)
    (fresh : H p v (pair x (pair u y)) = h0) :
    N ≤ (5+c)*δ := by
  let t := fun w => Q (u w)+P (y w)
  let a := fun w => u w+v w
  let b := fun w => Q (v w)-P (y w)
  let D := pair u y
  let M := pair a b
  have cc := decoder p M v t D x
    (by
      intro i j _ e
      have ha : a i = a j := congrArg (fun z : G×G => z.1) e
      have hb : b i = b j := congrArg (fun z : G×G => z.2) e
      have rel (w : A) : t w = Q (a w)-b w := by dsimp [t,a,b];rw [map_add];abel
      rw [rel,rel,ha,hb])
    (by intro i j _ ed; exact congrArg (fun m : G×G => Q m.1+P m.2) ed)
    (by
      intro i j _ ed em
      have hu : u i = u j := congrArg (fun z : G×G => z.1) ed
      have ha : u i+v i = u j+v j := congrArg (fun z : G×G => z.1) em
      rw [hu] at ha; exact add_left_cancel ha)
  have la := H_subadd p (conditioning p) a b x
  have ha := H_le_entropy p a x
  let z := fun _ : A => ()
  have dpi := (dpi_of_conditioning p (conditioning p)) x D z (fun m : G×G => Q m.1+P m.2)
  change I p x t z ≤ I p x D z at dpi
  rw [I_symmetry p x D z] at dpi
  unfold I at dpi
  have l : H p t (pair z x) = H p t x := by apply H_side; simp [pair,z]
  have r : H p x (pair z D) = H p x D := by apply H_side; simp [pair,z]
  rw [l,r] at dpi
  change entropy p t-H p t x ≤ entropy p x-H p x D at dpi
  change entropy p t = 2*N-δ at ht
  change entropy p x-δ ≤ H p x D at cross
  change entropy p a ≤ _ at shuffle
  change H p b x-h0 ≤ _ at cost
  change H p v (pair x D) = h0 at fresh
  change H p M x ≤ _ at la
  linarith

end
end SlopesFinite.Clone
