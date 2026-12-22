import S6Tests
import SlopesA3Closed
/-! Specialize the independent S5 feasibility and lower-boundedness to the
exact direction list used by the direct grid count, with no repetition. -/
set_option autoImplicit false
namespace DotComb.Slopes
open Finset SlopesFinite DotLean.SlopeA
noncomputable section
variable {F : Type} [Field F] {k : ℕ}

theorem ent_nonnegative (r : Fin k → F) (s : F) (c : ℝ)
    (hc : EntBound (dirs r) (dirs_nonempty r) s c) : 0 ≤ c :=
  ent_exponent_nonneg _ _ _ _ hc

theorem card_nonnegative (r : Fin k → F) (s : F) (c : ℝ)
    (hc : CardBound (dirs r) (dirs_nonempty r) s c) : 0 ≤ c :=
  card_exponent_nonneg _ _ _ _ hc

theorem ent_feasible_two (r : Fin k → F) (s : F) : EntBound (dirs r) (dirs_nonempty r) s 2 := by
  classical exact trivial_entropy_two _ _ (by simp [dirs]) (by simp [dirs]) s

theorem card_feasible_two (r : Fin k → F) (s : F) : CardBound (dirs r) (dirs_nonempty r) s 2 :=
  entropy_to_card _ _ _ _ (ent_feasible_two r s)
end
end DotComb.Slopes