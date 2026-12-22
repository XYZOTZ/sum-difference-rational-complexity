import ReuseEntropyRules
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! A canonical product model. This constructs all L²+2 labeled copies for
any finite law and proves full fiber factorization, including zero cells;
it does not assume the information-theoretic iid consequences. -/
namespace ReuseEntropy
open scoped BigOperators
noncomputable section
variable {J Ω A B : Type} [Fintype J] [DecidableEq J] [Fintype Ω]

def piLaw (p : J → Law Ω) : Law (J → Ω) where
  wt := fun x => ∏ i, (p i).wt (x i)
  pos := fun x => Finset.prod_pos (fun i _ => (p i).pos (x i))
  total := by
    rw [← Fintype.prod_sum (fun i (a : Ω) => (p i).wt a)]
    simp [Law.total]

/-- Independent coordinates stay independent after separate deterministic
maps. The output type need not be finite and each map may be singular. -/
theorem fibers_piLaw (p : J → Law Ω) (F : J → Ω → A) (a : J → A) :
    fiber (piLaw p) (fun w i => F i (w i)) a = ∏ i, fiber (p i) (F i) (a i) := by
  classical
  unfold fiber
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : (fun i => F i (w i)) = a
  · rw [if_pos e]
    change (∏ i, (p i).wt (w i)) = _
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun e i)]
  · rw [if_neg e]
    obtain ⟨i,hi⟩ : ∃ i, F i (w i) ≠ a i := by
      by_contra! hn
      exact e (funext hn)
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Given EACH coordinate's side, the full conditional distribution for
the independent observations still factors. -/
theorem cp_piLaw (p : J → Law Ω) (X : J → Ω → A) (K : J → Ω → B) (w : J → Ω) :
    cp (piLaw p) (fun t i => X i (t i)) (fun t i => K i (t i)) w =
      ∏ i, cp (p i) (X i) (K i) (w i) := by
  have hj : fiber (piLaw p)
      (pair (fun t i => X i (t i)) (fun t i => K i (t i)))
      (pair (fun t i => X i (t i)) (fun t i => K i (t i)) w) =
      fiber (piLaw p) (fun t i => pair (X i) (K i) (t i))
        (fun i => pair (X i) (K i) (w i)) := by
    apply fiber_event
    intro t
    simp [pair, funext_iff, forall_and]
  unfold cp
  rw [hj, fibers_piLaw, fibers_piLaw, Finset.prod_div_distrib]

theorem canonical_iid (p : Law Ω) (y : Ω → A × B) :
    IidCopies (J := J) (piLaw (fun _ : J => p)) p y (fun i w => y (w i)) :=
  fun a => fibers_piLaw _ _ a

variable {L : ℕ}
def canonicalDiagram (y : Ω → A × B) : Diagram ((Bool ⊕ Fin L × Fin L) → Ω) A B L where
  y₀ := fun w => y (w (.inl false))
  y' := fun w => y (w (.inl true))
  block := fun i j w => y (w (.inr (i,j)))

theorem canonicalDiagram_iid (p : Law Ω) (y : Ω → A × B) :
    (canonicalDiagram (L := L) y).iid (piLaw (fun _ : Bool ⊕ Fin L × Fin L => p)) p y := by
  unfold Diagram.iid
  have e : (Sum.elim (fun b : Bool => if b then (canonicalDiagram (L := L) y).y'
        else (canonicalDiagram (L := L) y).y₀)
      (fun ij : Fin L × Fin L => (canonicalDiagram (L := L) y).block ij.1 ij.2)) =
      (fun (i : Bool ⊕ Fin L × Fin L) (w : (Bool ⊕ Fin L × Fin L) → Ω) => y (w i)) := by
    funext i w
    cases i with
    | inl b => cases b <;> rfl
    | inr _ => rfl
  rw [e]
  exact canonical_iid p y

#print axioms ReuseEntropy.fibers_piLaw
#print axioms ReuseEntropy.cp_piLaw
#print axioms ReuseEntropy.canonicalDiagram_iid
end
end ReuseEntropy
