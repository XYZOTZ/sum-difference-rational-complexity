import SlopesListBudget
/-! Two exact, finite-law regression theorems for the shared Z' in (11).
These prove the whole assertion for cancelling lists, not for arbitrary B*. -/
namespace SlopesFinite
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {A G S J : Type} [Fintype A] [Fintype J] [DecidableEq J] [AddCommGroup G]

/-- Stronger than the all-zero maps test: if the *sum* of the maps vanishes
on the support, (11) follows for arbitrary p, side information and L.
No homomorphism need vanish individually. -/
theorem lemmaE_cancel (p : Law A) (z : A → G) (side : A → S) (b : J → G →+ G)
    (L : ℕ) (α : Fin L → G →+ G)
    (cancel : ∀ t : A, ∑ i, α i (z t) = 0) :
    LemmaE p z side b L α := by
  intro _ slot ids _
  have head := listEntropy_ge p z side b (slot (.inl 0)) (ids 0)
  have hx : (fun w : A × A => z w.1 + ∑ i, α i (z w.2)) = fun w => z w.1 := by
    funext w
    simp only [cancel,add_zero]
  rw [hx,IndependentBlocks.H_left]
  linarith

theorem lemmaE_zero (p : Law A) (z : A → G) (side : A → S) (b : J → G →+ G)
    (L : ℕ) : LemmaE p z side b L (fun _ => 0) :=
  lemmaE_cancel p z side b L _ (by simp)

/-- The exact two-row alpha and -alpha case; if the primed input were
accidentally resampled for each row, the cancellation would fail in general. -/
theorem lemmaE_opposite (p : Law A) (z : A → G) (side : A → S) (b : J → G →+ G)
    (f : G →+ G) : LemmaE p z side b 2 ![f,-f] := by
  apply lemmaE_cancel
  intro t
  simp [Fin.sum_univ_two]

#print axioms SlopesFinite.lemmaE_cancel
#print axioms SlopesFinite.lemmaE_zero
#print axioms SlopesFinite.lemmaE_opposite
end
end SlopesFinite
