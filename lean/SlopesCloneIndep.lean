import SlopesEq15
namespace SlopesFinite.Clone
open ReuseEntropy IndependentBlocks Cells Recover
open scoped BigOperators
noncomputable section
variable {A K S T V X : Type} [Fintype A]

set_option maxHeartbeats 800000 in
theorem cross_ent (p : Law A) (k : A → K) (x : A → X) (y : A → V) :
    H (law p k) (pair (first k x) (second k y)) (observed k) = H p x k+H p y k := by
  rw [cond_pair,conditional_entropy p k x,conditional_entropy p k y,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  let q := conditional p k c
  let a := fun w : Cell k c.val => x w.1
  let b := fun w : Cell k c.val => y w.1
  change fiber p k c.val * entropy (prod q q) (split a b) = fiber p k c.val*entropy q a+fiber p k c.val*entropy q b
  rw [paired_unconditional,mul_add]

theorem first_pairH (p : Law A) (k : A → K) (x : A → X) :
    H (law p k) (first k x) (observed k) = H p x k := by
  rw [H_cond_chain,H_cond_chain p]
  exact congrArg₂ (·-·) (observed_first p k x Prod.mk) (observed_first p k x (fun a _ => a))
theorem second_pairH (p : Law A) (k : A → K) (x : A → X) :
    H (law p k) (second k x) (observed k) = H p x k := by
  rw [H_cond_chain,H_cond_chain p]
  exact congrArg₂ (·-·) (observed_second p k x Prod.mk) (observed_second p k x (fun a _ => a))

theorem first_indep (p : Law A) (k : A → K) (x : A → X) (y : A → V) :
    H (law p k) (first k x) (pair (observed k) (second k y)) = H p x k := by
  let q := law p k
  let X := first k x
  let Y := second k y
  let Z := observed k
  have sw : H q (pair Y X) Z = H q (pair X Y) Z := by apply H_recode; simp [pair,and_comm]
  have h := H_chain q Y X Z
  have h1 : H q (pair X Y) Z = H p x k +H p y k := cross_ent _ _ _ _
  have h2 : H q Y Z = H p y k := second_pairH _ _ _
  change H q X (pair Z Y) = _
  linarith

set_option maxHeartbeats 700000 in
theorem first_given (p : Law A) (k : A → K) (a : A → X) (x : A → S) (y : A → V) :
    H (law p k) (first k x) (pair (observed k) (pair (first k a) (second k y))) =
      H p x (pair k a) := by
  let q := law p k
  let X := first k x
  let U := first k a
  let Y := second k y
  let Z := observed k
  have e : H q (pair (pair U Y) X) Z = H q (pair (first k (pair a x)) Y) Z := by
    apply H_recode
    intro i j _
    simp [pair,U,X,Y,first,and_assoc,and_comm]
  rw [cross_ent] at e
  have h := H_chain q (pair U Y) X Z
  have hu : H q (pair U Y) Z = H p a k+ H p y k := cross_ent _ _ _ _
  have h0 := H_chain p a x k
  change H q X (pair Z (pair U Y)) = H p x (pair k a)
  linarith

end
end SlopesFinite.Clone
