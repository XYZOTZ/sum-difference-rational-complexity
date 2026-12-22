import ReuseEntropyRules
import Mathlib.Tactic.Ring

/-! The elementary finite-sum Gibbs proof that conditioning decreases Shannon
entropy. No information-theory library or axiom is used. -/
namespace ReuseEntropy
open scoped BigOperators
noncomputable section
variable {Ω A B D : Type} [Fintype Ω]

private def vals (X : Ω → A) : Finset A := by
  classical
  exact Finset.univ.image X

private theorem in_vals (X : Ω → A) (w : Ω) : X w ∈ vals X := by
  classical
  exact Finset.mem_image_of_mem X (Finset.mem_univ w)

private theorem fiber_nn (p : Law Ω) (X : Ω → A) (a : A) : 0 ≤ fiber p X a := by
  classical
  unfold fiber
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact (p.pos w).le
  · exact le_rfl

private theorem sum_fibers (p : Law Ω) (X : Ω → A) :
    ∑ a ∈ vals X, fiber p X a = 1 := by
  classical
  unfold fiber
  rw [Finset.sum_comm]
  simpa [in_vals] using p.total

private theorem sum_cells (p : Law Ω) (X : Ω → A) (C : Ω → B) (c : B) :
    ∑ a ∈ vals X, fiber p (pair X C) (a,c) = fiber p C c := by
  classical
  unfold fiber
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : C w = c <;> simp [pair, e, in_vals]

private theorem table_sum (p : Law Ω) (X : Ω → A) (C : Ω → B) (F : A → B → ℝ) :
    (∑ w, p.wt w * F (X w) (C w)) =
    ∑ c ∈ vals C, ∑ a ∈ vals X, fiber p (pair X C) (a,c) * F a c := by
  classical
  unfold fiber
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ w, ∑ c ∈ vals C, ∑ a ∈ vals X,
        (if pair X C w = (a,c) then p.wt w else 0) * F a c := by
          apply Finset.sum_congr rfl
          intro w _
          have h (c : B) : (∑ a ∈ vals X,
              (if pair X C w = (a,c) then p.wt w else 0) * F a c) =
              if C w = c then p.wt w * F (X w) c else 0 := by
            by_cases e : C w = c
            · simp [pair, e, ite_mul, in_vals]
            · simp [pair, e]
          simp only [h]
          simp [in_vals]
    _ = ∑ c ∈ vals C, ∑ a ∈ vals X, ∑ w,
          (if pair X C w = (a,c) then p.wt w else 0) * F a c := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]

  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : pair X C w = (a,c) <;> simp only [e, ↓reduceIte]

/-- The expected ratio of the coarse posterior to the fine posterior, evaluated
at the actual sample, is at most one. Missing refined cells are why this is
an inequality rather than an equality in general. -/
private theorem ratio_budget (p : Law Ω) (X : Ω → A) (K : Ω → B) (f : B → D) :
    (∑ w, p.wt w * (cp p X (f ∘ K) w / cp p X K w)) ≤ 1 := by
  classical
  let C := f ∘ K
  let Q := fun a b => fiber p (pair X C) (a,f b) / fiber p C (f b)
  let F := fun a b => Q a b / (fiber p (pair X K) (a,b) / fiber p K b)
  change (∑ w, p.wt w * F (X w) (K w)) ≤ _
  rw [table_sum]
  calc
    _ ≤ ∑ b ∈ vals K, ∑ a ∈ vals X, fiber p K b * Q a b := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro a _
      have hb := fiber_nn p K b
      have hq : 0 ≤ Q a b := div_nonneg (fiber_nn _ _ _) (fiber_nn _ _ _)
      by_cases e : fiber p (pair X K) (a,b) = 0
      · simpa [F,e] using mul_nonneg hb hq
      · dsimp only [F]
        rw [div_div_eq_mul_div, ← mul_div_assoc]
        field_simp [e]
        nlinarith only
    _ = ∑ b ∈ vals K, fiber p K b := by
      apply Finset.sum_congr rfl
      intro b hb
      have nz : fiber p C (f b) ≠ 0 := by
        change b ∈ Finset.univ.image K at hb
        obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hb
        exact (fiber_pos p C w).ne'
      rw [← Finset.mul_sum]
      simp only [Q, div_eq_mul_inv, ← Finset.sum_mul, sum_cells, mul_inv_cancel₀ nz, mul_one]
    _ = 1 := sum_fibers p K

/-- Conditioning cannot increase the finite-support Shannon entropy. -/
theorem conditioning (p : Law Ω) : Conditioning p := by
  intro U V W X K f
  have e : H p X K - H p X (f ∘ K) =
      ∑ w, p.wt w * Real.log (cp p X (f ∘ K) w / cp p X K w) := by
    unfold H
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [Real.log_div (cp_pos _ _ _ _).ne' (cp_pos _ _ _ _).ne']
    ring
  have el : (∑ w, p.wt w * Real.log (cp p X (f ∘ K) w / cp p X K w)) ≤
      ∑ w, p.wt w * ((cp p X (f ∘ K) w / cp p X K w) - 1) := by
    apply Finset.sum_le_sum
    intro w _
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (cp_pos _ _ _ _) (cp_pos _ _ _ _))) (p.pos w).le
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, p.total] at el
  have eb := ratio_budget p X K f
  linarith

#print axioms ReuseEntropy.conditioning
end
end ReuseEntropy
