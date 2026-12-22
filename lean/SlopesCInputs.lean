import SlopesUncondition
import SlopesLetterBudget
namespace SlopesFinite.Polynomial
open ReuseEntropy ReuseEntropy.IndependentBlocks State
open scoped BigOperators
noncomputable section
variable {G : Type} [AddCommGroup G] {k : ℕ}
attribute [local instance] State.finite

def gain (Z : State G) (a : G →+ G) := entropy (prod Z.law Z.law)
  ((fun (w : G × G) => w.1-a w.2) ∘ split Z.value Z.value) - Z.H0

def E0 (Z : State G) (r : Fin k → G →+ G) :=
  (k+2:ℕ)*gain Z (AddMonoidHom.id G) + ∑ i, gain Z (r i)

theorem bare_cost (Z : State G) (a : G →+ G) : cost Z.bare (-a) = gain Z a := by
  change H (prod Z.law Z.law) (fun w => Z.value w.1+(-a) (Z.value w.2)) _ -Z.H0 = _
  have h : (fun w : Z.Ω × Z.Ω => Z.value w.1 + (-a) (Z.value w.2)) =
      (fun w : G × G => w.1-a w.2) ∘ split Z.value Z.value := by
    funext w; simp [split,sub_eq_add_neg]
  rw [h]
  unfold gain
  congr 1
  apply H_side
  intro v w; exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem original_budget (Z : State G) (r : Fin k → G →+ G) :
    Φ (letter r) Z.bare-Z.H0 ≤ E0 Z r := by
  have h := total_except Z.bare (letter r) none rfl
  change Φ (letter r) Z.bare-Z.H0 ≤ _ at h
  refine h.trans_eq ?_
  rw [Fintype.sum_option]
  simp only [Option.some_ne_none,if_false]
  rw [Fintype.sum_sum_type]
  simp [letter,bare_cost,E0,Fintype.card_fin,nsmul_eq_mul]

theorem letter_comm (r : Fin k → G →+ G) (hc : ∀ i j x, r i (r j x) = r j (r i x)) :
    ∀ i j x, letter r i (letter r j x) = letter r j (letter r i x) := by
  rintro (_|i) (_|j) x
  · rfl
  · rfl
  · rfl
  · rcases i with i|i <;> rcases j with j|j <;> simp [letter]; exact hc _ _ _

theorem map_order (r : Fin k → G →+ G) (hc : ∀ i j x, r i (r j x) = r j (r i x))
    {l u : List (Fin k)} (h : l.Perm u) : lettersProduct r l = lettersProduct r u := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (fun a => (r i).comp a) ih
  | swap i j w => ext x; exact hc j i _
  | trans _ _ hi hj => exact hi.trans hj

theorem remove_error {a b c : ℝ} (hc : 0 < c) (h : ∀ e : ℝ, 0 < e → a ≤ b+c*e) :
    a ≤ b := by
  by_contra! hn
  have hp : 0 < (a-b)/(2*c) := by positivity
  have hl := h _ hp
  have he : c*((a-b)/(2*c)) = (a-b)/2 := by field_simp
  linarith

end
end SlopesFinite.Polynomial
