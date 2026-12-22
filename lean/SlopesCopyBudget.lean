import SlopesProjectionFinish
namespace SlopesFinite.Clone
open ReuseEntropy IndependentBlocks Recover
noncomputable section
variable {A G B C D : Type} [Fintype A]

theorem entropy_first (p : Law A) (k : A → G) (x : A → B) :
    entropy (law p k) (first k x) = entropy p x :=
  entropy_eq_of_sameLaw _ _ _ _ (left_marg p k x)
theorem first_H (p : Law A) (k : A → G) (x : A → B) (s : A → C) :
    H (law p k) (first k x) (first k s) = H p x s := by
  rw [H_cond_chain,H_cond_chain p]
  exact congrArg₂ (·-·) (entropy_first p k (pair s x)) (entropy_first p k s)
theorem first_key (k : A → G) : first k k = observed k := funext fun i => i.2.1.2
theorem second_key (k : A → G) : second k k = observed k := funext fun i => i.2.2.2
theorem swappedH (p : Law A) (x : A → B) (y : A → C) :
    entropy p (pair x y) = entropy p (pair y x) := by apply H_recode; simp [pair,and_comm]

/- The second conditional clone is a real sample. These two exact posterior
identities and a four-variable lower bound pay for deconditioning in §7. -/
set_option maxHeartbeats 1000000 in
theorem second_budget (p : Law A) (x y v : A → G) (N δ : ℝ)
    (hxy : 2*N-δ ≤ entropy p (pair x y)) (hx : entropy p x ≤ N)
    (hy : entropy p y ≤ N) (hv : entropy p v ≤ N)
    (indep : H p v (pair x y) = H p y x) :
    let R := law p y
    let X := first y x
    let Y := observed y
    let U := second y x
    let V := first y v
    (2*N-3*δ ≤ H R (pair X Y) (pair U V)) ∧
      (entropy R X-δ ≤ H R X (pair U Y)) ∧
      H R V (pair X (pair U Y)) = H p y x := by
  dsimp only
  let R := law p y
  let X := first y x
  let Y := observed y
  let U := second y x
  let V := first y v
  have hX : entropy R X = entropy p x := entropy_first p y x
  have hY : entropy R Y = entropy p y := observed_first p y x (fun b _ => b)
  have hU : entropy R U = entropy p x := observed_second p y x (fun _ b => b)
  have hV : entropy R V = entropy p v := entropy_first p y v
  have a := H_cond_chain p x y
  have b := H_cond_chain p y x
  rw [swappedH p y x] at b
  have hc : H R X (pair U Y) = H p x y := by
    have hs : H R X (pair U Y) = H R X (pair Y U) := by apply H_side; simp [pair,and_comm]
    exact hs.trans (first_indep p y x x)
  have hf : H R V (pair X (pair U Y)) = H p y x := by
    have hs : H R V (pair X (pair U Y)) = H R V (pair Y (pair X U)) := by
      apply H_side
      intro i j
      simp only [pair,Prod.mk.injEq]
      tauto
    have hk : H p v (pair y x) = H p v (pair x y) := by apply H_side; simp [pair,and_comm]
    exact hs.trans ((first_given p y x v x).trans (hk.trans indep))
  have hh : entropy p (pair y (pair x v)) = entropy p (pair x y) + H p y x := by
    have h : entropy p (pair y (pair x v)) = entropy p (pair (pair x y) v) := by
      apply H_recode
      intro i j _
      simp only [pair,Prod.mk.injEq]
      tauto
    have hvx := H_cond_chain p (pair x y) v
    linarith
  have hcross : H R (pair (pair X V) U) Y = H p (pair x v) y+H p x y := cross_ent p y (pair x v) x
  have hc0 := H_cond_chain p y (pair x v)
  have hfull := H_cond_chain R Y (pair (pair X V) U)
  have hfour : entropy R (pair (pair U V) (pair X Y)) = entropy R (pair Y (pair (pair X V) U)) := by
    apply H_recode
    intro i j _
    simp only [pair,Prod.mk.injEq]
    tauto
  have hneed := H_cond_chain R (pair U V) (pair X Y)
  have hUV : entropy R (pair U V) ≤ entropy R U+entropy R V := H_subadd R (conditioning R) _ _ _
  refine ⟨?_,?_,hf⟩
  · change 2*N-3*δ ≤ H R (pair X Y) (pair U V)
    linarith
  · change entropy R X-δ ≤ H R X (pair U Y)
    linarith

end
end SlopesFinite.Clone
