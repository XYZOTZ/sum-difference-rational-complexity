import SlopesFiniteSpec

/-! Realizing the near-minimizer hypotheses for actual finite laws. -/
namespace SlopesFinite
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {A S G J : Type} [Fintype A] [Fintype J] [DecidableEq J]

/-- Integration against a finite independent product marginalizes all
coordinates other than i, even when atom weights are nonuniform. -/
theorem expect_coordinate (p : J → Law A) (i : J) (f : A → ℝ) :
    ∑ w : J → A, (piLaw p).wt w * f (w i) = ∑ u : A, (p i).wt u * f u := by
  classical
  let g (j : J) (u : A) := (p j).wt u * (if j=i then f u else 1)
  have hg : ∀ w : J → A, (piLaw p).wt w * f (w i) = ∏ j, g j (w j) := by
    intro w
    change (∏ j, (p j).wt (w j)) * f (w i) = _
    simp only [g,Finset.prod_mul_distrib]
    congr 1
    simp
  simp only [hg]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g,hj,Law.total]
  · simp

theorem H_coordinate [Zero G] (p : J → Law A) (i : J) (z : A → G) (k : J → A → S) :
    H (piLaw p) (fun w => z (w i)) (fun w j => k j (w j)) = H (p i) z (k i) := by
  unfold H
  simp_rw [cp_pi_coordinate]
  simpa only [neg_mul, Finset.sum_neg_distrib] using
    congrArg Neg.neg (expect_coordinate p i (fun u => Real.log (cp (p i) z (k i) u)))

variable [AddCommGroup G]
/-- The identity summand survives independently even for singular or repeated
other maps. This proves Phi >= h in the concrete probability family. -/
theorem listEntropy_ge (p : Law A) (z : A → G) (s : A → S) (b : J → G →+ G)
    (i : J) (hi : b i = AddMonoidHom.id G) : H p z s ≤ listEntropy p z s b := by
  classical
  let ps := fun _ : J => p
  let k := fun (j : J) (u : A) => (s u, if j=i then (0:G) else z u)
  let c := fun (w : J → A) j => k j (w j)
  let total := fun (w : J → A) => ∑ j, b j (z (w j))
  have hhead : H p z (k i) = H p z s := by
    apply IndependentBlocks.H_side
    intro v w
    simp [k]
  have hobs : H (piLaw ps) total c = H (piLaw ps) (fun w => z (w i)) c := by
    apply H_recode
    intro v w hw
    have ez (j : J) (hj : j ≠ i) : z (v j) = z (w j) := by
      have hh := congrArg Prod.snd (congrFun hw j)
      simpa [k,c,hj] using hh
    have hrest : ∑ j ∈ Finset.univ.erase i, b j (z (v j)) =
        ∑ j ∈ Finset.univ.erase i, b j (z (w j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ez j (Finset.ne_of_mem_erase hj)]
    dsimp only [total]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => b j (z (w j))) (Finset.mem_univ i), hrest, hi]
    simp
  have hb : H (piLaw ps) total c ≤ H (piLaw ps) total (fun w j => s (w j)) :=
    conditioning _ _ c (fun t j => (t j).1)
  rw [hobs] at hb
  have hp : H (piLaw ps) (fun w => z (w i)) c = H p z s :=
    (H_coordinate ps i z k).trans hhead
  rw [hp] at hb
  exact hb

#print axioms SlopesFinite.listEntropy_ge
end
end SlopesFinite
