import SlopesAuxState
import SlopesIteration
/-! Genuine telescoping of (10) for actual repeated additions of iid Y, not
an abstract recurrence on entropies. -/
namespace SlopesFinite.State
open scoped BigOperators
noncomputable section
variable {G J : Type} [AddCommGroup G] [Fintype J] [DecidableEq J]

def foldIndependent (Y U : State G) (L : List (G →+ G)) :=
  L.foldl (fun acc a => sum a acc Y) U

/-- Each new summand gets its own independent copy of Y, via State.sum.
All side information survives and singular endomorphisms are permitted. -/
theorem foldIndependent_growth (b : J → G →+ G) (Y : State G) (K ε : ℝ)
    (step : ∀ (a : G →+ G), (∀ i x, b i (a x) = a (b i x)) →
      ∀ U : State G, Φ b (sum a U Y)-Φ b U ≤ K*(h (sum a U Y)-h U)+ε)
    (L : List (G →+ G)) (hc : ∀ a ∈ L, ∀ i x, b i (a x) = a (b i x))
    (U : State G) :
    Φ b (foldIndependent Y U L)-Φ b U ≤ K*(h (foldIndependent Y U L)-h U)+L.length*ε := by
  induction L generalizing U with
  | nil => simp [foldIndependent]
  | cons a L ih =>
    have h1 := step a (hc a (by simp)) U
    have h2 := ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (sum a U Y)
    change Φ b (foldIndependent Y (sum a U Y) L)-Φ b U ≤
      K*(h (foldIndependent Y (sum a U Y) L)-h U)+((a::L).length:ℝ)*ε
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

#print axioms SlopesFinite.State.foldIndependent_growth
end
end SlopesFinite.State
