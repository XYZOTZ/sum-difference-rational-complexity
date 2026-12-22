import SlopesFiniteSpec
import SlopesEq9

/-! Fubini re-indexing for conditional entropy: pair of independent arrays
and array of independent pairs, with exactly the same underlying weights. -/
namespace ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A B G K T V : Type} [Fintype A] [Fintype B]

/-- Transport the weighted finite sum, checking each atom rather than
postulating invariance of an entropy functional. -/
theorem sum_transport (e : A ≃ B) (p : Law A) (q : Law B)
    (hw : ∀ w, p.wt w = q.wt (e w)) (f : B → ℝ) :
    (∑ w, p.wt w * f (e w)) = ∑ t, q.wt t * f t := by
  simp only [hw]
  exact e.sum_comp (fun t => q.wt t * f t)

theorem fiber_transport (e : A ≃ B) (p : Law A) (q : Law B)
    (hw : ∀ w, p.wt w = q.wt (e w)) (x : B → G) (t : G) :
    fiber p (x ∘ e) t = fiber q x t := by
  classical
  unfold fiber
  simp only [Function.comp_apply, hw]
  exact e.sum_comp (fun v => if x v = t then q.wt v else 0)

theorem cp_transport (e : A ≃ B) (p : Law A) (q : Law B)
    (hw : ∀ w, p.wt w = q.wt (e w)) (x : B → G) (k : B → K) (w : A) :
    cp p (x ∘ e) (k ∘ e) w = cp q x k (e w) := by
  change fiber p ((pair x k) ∘ e) _ / fiber p (k ∘ e) _ = _
  rw [fiber_transport e p q hw, fiber_transport e p q hw]
  rfl

theorem H_transport (e : A ≃ B) (p : Law A) (q : Law B)
    (hw : ∀ w, p.wt w = q.wt (e w)) (x : B → G) (k : B → K) :
    H p (x ∘ e) (k ∘ e) = H q x k := by
  unfold H
  simp only [cp_transport e p q hw, hw]
  exact e.sum_comp (fun w => (-q.wt w) * Real.log (cp q x k w))

variable {J : Type} [Fintype J] [DecidableEq J]

def arrayEquiv : ((J → A) × (J → B)) ≃ (J → A × B) where
  toFun w i := (w.1 i, w.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem array_weights (p : J → Law A) (q : J → Law B) :
    ∀ w : (J → A) × (J → B),
      (prod (piLaw p) (piLaw q)).wt w =
        (piLaw (fun i => prod (p i) (q i))).wt (arrayEquiv w) := by
  intro w
  change (∏ i, (p i).wt (w.1 i)) * (∏ i, (q i).wt (w.2 i)) =
    ∏ i, (p i).wt (w.1 i) * (q i).wt (w.2 i)
  exact Finset.prod_mul_distrib.symm

theorem H_arrays (p : J → Law A) (q : J → Law B)
    (x : (J → A × B) → G) (k : (J → A × B) → K) :
    H (prod (piLaw p) (piLaw q)) (x ∘ arrayEquiv) (k ∘ arrayEquiv) =
      H (piLaw (fun i => prod (p i) (q i))) x k :=
  H_transport arrayEquiv _ _ (array_weights p q) x k

variable [AddCommGroup G]
/-- Full probabilistic inequality (9), with all m rows and two families
of iid copies, weight transport and the term-decoding identity. No entropy
hypothesis occurs. There is no injectivity requirement on the maps. -/
theorem eq9_phi (p : Law A) (q : Law B) (U : A → G) (Z : B → G)
    (C : A → K) (S : B → T) (b : J → G →+ G) (a : G →+ G)
    (comm : ∀ i x, b i (a x) = a (b i x)) :
    SlopesFinite.listEntropy (prod p q) (fun w => Z w.2)
      (fun w => ((C w.1,S w.2),U w.1 + a (Z w.2))) b ≤
    SlopesFinite.listEntropy p U C b + SlopesFinite.listEntropy q Z S b -
      SlopesFinite.listEntropy (prod p q) (fun w => U w.1 + a (Z w.2))
        (split C S) b := by
  let P := piLaw (fun _ : J => p)
  let Q := piLaw (fun _ : J => q)
  let R := piLaw (fun _ : J => prod p q)
  let M := fun (w : J → A) => ∑ i, b i (U (w i))
  let V := fun (w : J → B) => ∑ i, b i (Z (w i))
  let Cs := fun (w : J → A) i => C (w i)
  let Ss := fun (w : J → B) i => S (w i)
  let rows := fun (w : (J → A) × (J → B)) i => U (w.1 i) + a (Z (w.2 i))
  let total := fun (w : J → A × B) => ∑ i, b i (U (w i).1 + a (Z (w i).2))
  let small := fun (w : J → A × B) i => (C (w i).1, S (w i).2)
  let full := fun (w : J → A × B) i => ((C (w i).1,S (w i).2), U (w i).1 + a (Z (w i).2))
  let Ztot := fun (w : J → A × B) => ∑ i, b i (Z (w i).2)
  let decode := fun (y : J → G) => ∑ i, b i (y i)
  have hd : ∀ w, decode (rows w) = M w.1 + a (V w.2) := by
    intro w
    simp [decode,rows,M,V,map_add,map_sum,Finset.sum_add_distrib,comm]
  have et : total ∘ arrayEquiv = fun w => M w.1 + a (V w.2) := by
    funext w
    exact hd w
  have hsum : H R total small = H (prod P Q) (fun t => M t.1 + a (V t.2)) (split Cs Ss) := by
    rw [← H_arrays (fun _ : J => p) (fun _ : J => q) total small, et]
    apply H_side
    intro v w
    change (fun i => (C (v.1 i), S (v.2 i))) = (fun i => (C (w.1 i), S (w.2 i))) ↔
      ((fun i => C (v.1 i)), fun i => S (v.2 i)) = ((fun i => C (w.1 i)), fun i => S (w.2 i))
    simp [funext_iff, forall_and]
  have hsrc : H R Ztot full = H (prod P Q) (fun t => V t.2) (pair (split Cs Ss) rows) := by
    rw [← H_arrays (fun _ : J => p) (fun _ : J => q) Ztot full]
    apply H_side
    intro v w
    simp [full,arrayEquiv, Function.comp_apply, pair, split,Cs,Ss,rows,
      funext_iff, forall_and, and_assoc]
  change H R Ztot full ≤ H P M Cs + H Q V Ss - H R total small
  rw [hsrc,hsum]
  exact eq9_terms P Q M V a Cs Ss rows decode hd

#print axioms ReuseEntropy.IndependentBlocks.eq9_phi
end
end ReuseEntropy.IndependentBlocks
