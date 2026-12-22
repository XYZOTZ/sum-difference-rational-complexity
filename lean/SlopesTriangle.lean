import SlopesEq14
namespace SlopesFinite.Polynomial
open ReuseEntropy IndependentBlocks Recover State
open scoped BigOperators
noncomputable section
variable {A B C T K V G : Type} [Fintype A] [Fintype B] [Fintype C]

theorem marginalL (p : Law A) (q : Law B) (x : A → K) :
    SameLaw (prod p q) p (fun w => x w.1) x := by
  intro v
  have e := fiber_split p q x (fun _ => ()) v ()
  have he : fiber (prod p q) (fun w => x w.1) v = fiber (prod p q) (split x (fun _ => ())) (v,()) := by
    apply fiber_event
    simp [split]
  rw [he,e]
  simp [fiber,q.total]

theorem same_product (p : Law A) (q : Law B) (q' : Law C) (x : A → K) (y : B → T) (z : C → T)
    (f : K × T → V) (hs : SameLaw q q' y z) :
    entropy (prod p q) (f ∘ split x y) = entropy (prod p q') (f ∘ split x z) := by
  apply entropy_eq_of_sameLaw
  apply sameLaw_comp
  rintro ⟨a,b⟩; rw [fiber_split,fiber_split,hs b]

set_option maxHeartbeats 600000 in
theorem triangle [AddCommGroup G] (p : Law A) (z : A → G) (P Q : G →+ G) :
    entropy (prod p p) ((fun w : G × G => Q w.1-P w.2) ∘ split z z) + entropy p z ≤
    entropy (prod p p) ((fun w : G × G => w.1-P w.2) ∘ split z z) +
    entropy (prod p p) ((fun w : G × G => w.1-Q w.2) ∘ split z z) := by
  let q := prod p p
  let law := prod p q
  let Z := fun w : A × (A × A) => z w.1
  let D := fun w : A × (A × A) => (z w.2.1,z w.2.2)
  let F := fun w : G × G => Q w.1-P w.2
  let T := F ∘ D
  let f := fun w : G × G => w.1-P w.2
  let g := fun w : G × G => w.1-Q w.2
  let l := fun w : A × (A × A) => Z w - P (D w).2
  let r := fun w : A × (A × A) => Z w - Q (D w).1
  let C := pair l r
  have hl : entropy law l = entropy q (f ∘ split z z) :=
    same_product p q p z (fun w => z w.2) z f (sameLaw_right p p z)
  have hr : entropy law r = entropy q (g ∘ split z z) :=
    same_product p q p z (fun w => z w.1) z g (marginalL p p z)
  have ht : entropy law T = entropy q (F ∘ split z z) :=
    entropy_eq_of_sameLaw _ _ _ _ (sameLaw_right p q (F ∘ split z z))
  have hs : H law Z (pair (fun _ => ()) D) = entropy p z := by
    let s := split (fun _ : A => ()) (split z z)
    have h : H law Z (pair (fun _ => ()) D) = H law Z s := by
      apply H_side
      intro v w
      rfl
    exact h.trans (H_left p q z (fun _ => ()) (split z z))
  have bound := decoder law C Z T D (fun _ => ())
    (by
      intro i j _ e
      have el : l i = l j := congrArg (fun m : G × G => m.1) e
      have er : r i = r j := congrArg (fun m : G × G => m.2) e
      have diff (w : A × (A × A)) : T w = l w-r w := by dsimp [T,F,l,r];abel
      rw [diff,diff,el,er])
    (by intro i j _ e; exact congrArg F e)
    (by
      intro i j _ ed ec
      have el : Z i-P (D i).2 = Z j-P (D j).2 := congrArg (fun m : G × G => m.1) ec
      rw [ed] at el
      exact sub_left_inj.mp el)
  change entropy law T + H law Z (pair (fun _ => ()) D) ≤ entropy law C at bound
  have sub : entropy law C ≤ entropy law l + entropy law r := H_subadd law (conditioning law) l r (fun _ => ())
  rw [ht,hs] at bound
  rw [hl,hr] at sub
  exact bound.trans sub

end
end SlopesFinite.Polynomial
