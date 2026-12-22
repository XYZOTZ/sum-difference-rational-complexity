import SlopesClone
namespace SlopesFinite.Clone
open ReuseEntropy IndependentBlocks Cells Recover
open scoped BigOperators
noncomputable section
variable {A G K V : Type} [Fintype A]

theorem observed_first (p : Law A) (x : A → K) (y : A → G) (f : K → G → V) :
    entropy (law p x) (fun w => f (observed x w) (first x y w)) =
    entropy p (fun w => f (x w) (y w)) := by
  have h (w : Samples x) : f (observed x w) (first x y w) = (fun i => f (x i) (y i)) w.2.1.1 :=
    congrArg (fun c => f c (y w.2.1.1)) w.2.1.2.symm
  rw [funext h]
  exact entropy_eq_of_sameLaw _ _ _ _ (left_marg p x (fun i => f (x i) (y i)))

theorem observed_second (p : Law A) (x : A → K) (y : A → G) (f : K → G → V) :
    entropy (law p x) (fun w => f (observed x w) (second x y w)) =
    entropy p (fun w => f (x w) (y w)) := by
  have h (w : Samples x) : f (observed x w) (second x y w) = (fun i => f (x i) (y i)) w.2.2.1 :=
    congrArg (fun c => f c (y w.2.2.1)) w.2.2.2.symm
  rw [funext h]
  exact entropy_eq_of_sameLaw _ _ _ _ (right_marg p x (fun i => f (x i) (y i)))

set_option maxHeartbeats 900000 in
theorem eq14 [AddCommGroup G] (p : Law A) (x y : A → G) (a : G →+ G) (N d : ℝ)
    (hxy : 2*N-d ≤ entropy p (pair x y)) (hx : entropy p x ≤ N) (hy : entropy p y ≤ N)
    (hsum : entropy p (fun i => x i+y i) ≤ N) (hdir : entropy p (fun i => x i+a (y i)) ≤ N) :
    H (law p x) (fun i => first x y i - a (second x y i)) (observed x)-H p y x ≤ 3*d := by
  let Q := law p x
  let X := observed x
  let U := first x y
  let V := second x y
  let D := pair U V
  let t := fun i => U i-a (V i)
  let l := fun i => X i+U i
  let r := fun i => X i+a (V i)
  let C := pair l r
  have hu : entropy Q U ≤ N := (observed_first p x y (fun _ b => b)).le.trans hy
  have hv : entropy Q V ≤ N := (observed_second p x y (fun _ b => b)).le.trans hy
  have xx : entropy Q X = entropy p x := observed_first p x y (fun b _ => b)
  have hl : entropy Q l ≤ N := (observed_first p x y (fun c v => c+v)).le.trans hsum
  have hr : entropy Q r ≤ N := (observed_second p x y (fun c v => c+a v)).le.trans hdir
  have hh := H_cond_chain p x y
  have hcond : N-d ≤ H p y x := by linarith
  have hD : entropy Q D ≤ entropy Q U+entropy Q V := H_subadd _ (conditioning _) _ _ _
  have hC : entropy Q C ≤ entropy Q l+entropy Q r := H_subadd _ (conditioning _) _ _ _
  have rot : entropy Q (pair D X) = entropy Q (pair X D) := by
    apply H_recode
    intro i j _
    simp only [pair,Prod.mk.injEq,and_comm]
  have hA := H_cond_chain Q D X
  have hB := H_cond_chain Q X D
  have hIID : H Q D X = 2*H p y x := condition_independence p x y
  have low : N-2*d ≤ H Q X D := by linarith
  have hdec := decoder Q C X t D (fun _ => ())
    (by
      intro i j _ e
      have e1 : l i = l j := congrArg (fun m : G × G => m.1) e
      have e2 : r i = r j := congrArg (fun m : G × G => m.2) e
      have skip (w : Samples x) : t w = l w-r w := by dsimp [t,l,r];abel
      rw [skip,skip,e1,e2])
    (by
      intro i j _ ed
      exact congrArg (fun m : G × G => m.1-a m.2) ed)
    (by
      intro i j _ ed ec
      have eu : U i = U j := congrArg (fun m : G × G => m.1) ed
      have e1 : X i+U i = X j+U j := congrArg (fun m : G × G => m.1) ec
      rw [eu] at e1
      exact add_right_cancel e1)
  have hn : H Q X (pair (fun _ => ()) D) = H Q X D := by apply H_side; simp [pair]
  rw [hn] at hdec
  change entropy Q t + H Q X D ≤ entropy Q C at hdec
  have ht := H_le_entropy Q t X
  change H Q t X-H p y x ≤ _
  linarith

end
end SlopesFinite.Clone
