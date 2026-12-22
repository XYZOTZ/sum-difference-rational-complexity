import SlopesFiniteSpec
/-! Finite marginal calculus and side comparisons for Section 3. -/
namespace SlopesFinite
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {A B G : Type} [Fintype A] [Fintype B]

theorem cp_unit (p : Law A) (x : A → G) (w : A) :
    cp p x (fun _ => ()) w = fiber p x (x w) := by
  classical
  have h : fiber p (pair x (fun _ => ())) (pair x (fun _ => ()) w) = fiber p x (x w) := by
    apply fiber_event
    intro v
    simp [pair]
  have hone : fiber p (fun _ => ()) () = 1 := by simp [fiber,p.total]
  simp [cp,h,hone]

theorem sum_by_cell (p : Law A) (x : A → G) (s : Finset G) (hs : ∀ w, x w ∈ s)
    (f : G → ℝ) : (∑ w, p.wt w * f (x w)) = ∑ z ∈ s, fiber p x z * f z := by
  classical
  unfold fiber
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [ite_mul,hs]

theorem entropy_eq_of_sameLaw (p : Law A) (q : Law B) (x : A → G) (y : B → G)
    (he : SameLaw p q x y) : entropy p x = entropy q y := by
  classical
  let sup := support x ∪ support y
  have hx : ∀ w, x w ∈ sup := fun w => Finset.mem_union_left _ ((mem_support _ _).2 ⟨w,rfl⟩)
  have hy : ∀ w, y w ∈ sup := fun w => Finset.mem_union_right _ ((mem_support _ _).2 ⟨w,rfl⟩)
  unfold entropy H
  simp only [cp_unit,neg_mul,Finset.sum_neg_distrib]
  congr 1
  rw [sum_by_cell p x sup hx (fun t => Real.log (fiber p x t)),
    sum_by_cell q y sup hy (fun t => Real.log (fiber q y t))]
  change ∀ z, fiber p x z = fiber q y z at he
  simp only [he]

theorem H_le_entropy (p : Law A) (z : A → G) {S : Type} (s : A → S) :
    H p z s ≤ entropy p z := conditioning p z s (fun _ => ())

/-- Adding an independently drawn left block preserves the right marginal,
including zero-mass target values. -/
theorem sameLaw_right (p : Law A) (q : Law B) (z : B → G) :
    SameLaw (IndependentBlocks.prod p q) q (fun w => z w.2) z := by
  classical
  intro u
  have h : fiber (IndependentBlocks.prod p q) (fun w => z w.2) u =
      fiber (IndependentBlocks.prod p q) (IndependentBlocks.split (fun _ => ()) z) ((),u) := by
    apply fiber_event
    intro w
    simp [IndependentBlocks.split]
  rw [h,IndependentBlocks.fiber_split]
  simp [fiber,p.total]

#print axioms SlopesFinite.entropy_eq_of_sameLaw
end
end SlopesFinite
