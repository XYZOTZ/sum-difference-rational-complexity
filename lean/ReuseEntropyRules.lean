import ReuseEntropy
import Mathlib.Tactic.Abel

/-! Generic rules for the finite Shannon model in ReuseEntropy. These dispatch
the deterministic DPI and tuple subadditivity from a SINGLE standard Shannon
principle: conditioning on a refinement cannot increase entropy. -/
namespace ReuseEntropy
open scoped BigOperators
noncomputable section
variable {Ω A B C D : Type} [Fintype Ω]

theorem fiber_event (p : Law Ω) {X : Ω → A} {Y : Ω → B} {x : A} {y : B}
    (e : ∀ v, X v = x ↔ Y v = y) : fiber p X x = fiber p Y y := by
  classical
  unfold fiber
  apply Finset.sum_congr rfl
  intro v _
  simp only [e v]

/-- Changing an observation by a different coding with exactly the same
fibers within each side-information cell preserves its conditional entropy. -/
theorem H_recode (p : Law Ω) (X : Ω → A) (Y : Ω → B) (K : Ω → C)
    (e : ∀ v w, K v = K w → (X v = X w ↔ Y v = Y w)) :
    H p X K = H p Y K := by
  unfold H
  apply Finset.sum_congr rfl
  intro w _
  have hf : fiber p (pair X K) (pair X K w) = fiber p (pair Y K) (pair Y K w) := by
    apply fiber_event
    intro v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun h => ⟨(e v w h.2).mp h.1, h.2⟩, fun h => ⟨(e v w h.2).mpr h.1, h.2⟩⟩
  simp only [cp, hf]

theorem H_const (p : Law Ω) (a : A) (K : Ω → C) :
    H p (fun _ => a) K = 0 := by
  unfold H
  apply Finset.sum_eq_zero
  intro w _
  have hf : fiber p (pair (fun _ => a) K) (pair (fun _ => a) K w) = fiber p K (K w) := by
    apply fiber_event
    intro v
    simp [pair]
  simp [cp, hf, (fiber_pos p K w).ne']

theorem H_chain (p : Law Ω) (X : Ω → A) (Y : Ω → B) (K : Ω → C) :
    H p (pair X Y) K = H p X K + H p Y (pair K X) := by
  unfold H
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have h1 : fiber p (pair Y (pair K X)) (pair Y (pair K X) w) =
      fiber p (pair (pair X Y) K) (pair (pair X Y) K w) := by
    apply fiber_event
    intro v
    simp [pair, and_comm, and_left_comm, and_assoc]
  have h2 : fiber p (pair K X) (pair K X w) = fiber p (pair X K) (pair X K w) := by
    apply fiber_event
    intro v
    simp [pair, and_comm]
  rw [← mul_add]
  unfold cp
  rw [h1, h2, Real.log_div (fiber_pos _ _ _).ne' (fiber_pos _ _ _).ne',
    Real.log_div (fiber_pos _ _ _).ne' (fiber_pos _ _ _).ne',
    Real.log_div (fiber_pos _ _ _).ne' (fiber_pos _ _ _).ne']
  congr 1
  abel

theorem I_symmetry (p : Law Ω) (X : Ω → A) (Y : Ω → B) (K : Ω → C) :
    I p X Y K = I p Y X K := by
  have e : H p (pair X Y) K = H p (pair Y X) K := by
    apply H_recode
    intro v w _
    simp [pair, and_comm]
  rw [H_chain, H_chain] at e
  unfold I
  linarith

/-- The (unproved here) standard finite Shannon conditioning inequality.
The function f is an arbitrary deterministic coarsening of the conditioning
variable. This is not a manuscript-specific hypothesis. -/
def Conditioning (p : Law Ω) : Prop :=
  ∀ {U V W : Type} (X : Ω → U) (K : Ω → V) (f : V → W),
    H p X K ≤ H p X (f ∘ K)

theorem dpi_of_conditioning (p : Law Ω) (mono : Conditioning p) : DPI p := by
  intro U V T K x v c f
  rw [I_symmetry p x (f ∘ v) c, I_symmetry p x v c]
  unfold I
  exact sub_le_sub_left (mono x (pair c v) (fun a => (a.1, f a.2))) _

theorem H_subadd (p : Law Ω) (mono : Conditioning p) (X : Ω → A) (Y : Ω → B) (K : Ω → C) :
    H p (pair X Y) K ≤ H p X K + H p Y K := by
  rw [H_chain]
  exact add_le_add_right (mono Y (pair K X) Prod.fst) _

variable {J G : Type} [Fintype J] [Zero G]

private def cut (s : Finset J) (v : J → Ω → G) (w : Ω) (i : J) : G := by
  classical
  exact if i ∈ s then v i w else 0

omit [Fintype J] in
private theorem cut_bound (p : Law Ω) (mono : Conditioning p) (K : Ω → C)
    (v : J → Ω → G) (s : Finset J) : H p (cut s v) K ≤ ∑ i ∈ s, H p (v i) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : cut (∅ : Finset J) v = (fun _ _ => (0 : G)) := by
      funext w i
      simp [cut]
    rw [e, H_const, Finset.sum_empty]
  | @insert i s hi ih =>
    have e : H p (cut (insert i s) v) K = H p (pair (v i) (cut s v)) K := by
      apply H_recode
      intro w u _
      simp only [pair, Prod.mk.injEq, funext_iff]
      constructor
      · intro eq
        refine ⟨?_, ?_⟩
        · simpa [cut] using eq i
        · intro j
          by_cases hj : j ∈ s
          · simpa [cut, hj] using eq j
          · simp [cut, hj]
      · rintro ⟨ei, es⟩ j
        by_cases hj : j = i
        · subst j
          simpa [cut] using ei
        · simpa [cut, hj] using es j
    rw [e, Finset.sum_insert hi]
    exact (H_subadd p mono (v i) (cut s v) K).trans (add_le_add_right ih _)

theorem H_tuple_le (p : Law Ω) (mono : Conditioning p) (x₀ : Ω → A)
    (v : J → Ω → G) (K : Ω → C) :
    H p (pair x₀ (fun w i => v i w)) K ≤ H p x₀ K + ∑ i, H p (v i) K := by
  classical
  have h := cut_bound p mono K v Finset.univ
  have e : cut Finset.univ v = (fun w i => v i w) := by
    funext w i
    simp [cut]
  rw [e] at h
  exact (H_subadd p mono _ _ K).trans (add_le_add_right h _)

variable {T S : Type} [AddCommGroup T] {L : ℕ}
namespace Diagram
variable (d : Diagram Ω T S L) (α : Fin L → T →+ T)

/-- Translation by the total shared-input contribution is reversible on
each (C,Z')-cell even for zero or singular maps. -/
theorem fixed_prime_translation (p : Law Ω) :
    H p (d.observed α) (pair d.c d.z') = H p (d.totalW α) (pair d.c d.z') := by
  apply H_recode
  intro a b eq
  have ez : d.z' a = d.z' b := congrArg Prod.snd eq
  simp [observed, bStar, ez]

/-- On each (C,rows)-cell all block noise terms are a fixed translation. -/
theorem fixed_rows_translation (p : Law Ω) :
    H p (d.observed α) (pair d.c d.rows) = H p (d.target α) (pair d.c d.rows) := by
  apply H_recode
  intro a b eq
  have er : d.rows a = d.rows b := congrArg Prod.snd eq
  have erz (i j : Fin L) : (d.block i j a).1 = (d.block i j b).1 :=
    congrFun (congrFun er i) j
  simp only [observed, totalW, target, erz]
  simp [add_right_comm]

/-- A strengthened statement of conditional Lemma E. (i) Entropy is the
positive-support Shannon formula; (ii) deterministic data processing,
conditional subadditivity, conditional independence => entropy equality
and the two translations are DERIVED, not passed in. What's left:
the standard Conditioning principle and explicit iid-copy/budget inputs. -/
theorem eq11_of_conditioning (p : Law Ω) (hL : 1 ≤ L) (s : ℕ → ℝ) (h u : ℝ)
    (first : s 1 = h)
    (dec : ∀ t, 1 ≤ t → t ≤ L → s (L+1) - s L ≤ s (t+1) - s t)
    (budget : s (L+1) ≤ h+u)
    (mono : Conditioning p)
    (fact : Factors p d.z₀ (d.v α) (pair d.c d.z'))
    (h₀ : H p d.z₀ (pair d.c d.z') = H p d.z₀ d.c)
    (blockMI : ∀ i, I p d.z' (d.raw i) d.c = s (L+1) - s L)
    (Wbudget : H p (d.totalW α) d.c ≤ h+u)
    (dropPrime : H p (d.totalW α) (pair d.c d.z') = H p (d.totalW α) d.c)
    (dropRows : H p (d.target α) (pair d.c d.rows) = H p (d.target α) d.side₂) :
    H p (d.target α) d.side₂ ≤ h+2*u :=
  d.eq11 α p hL s h u first dec budget (dpi_of_conditioning p mono)
    (H_tuple_le p mono _ _ _) fact h₀ blockMI Wbudget
    ((d.fixed_prime_translation α p).trans dropPrime)
    (mono (d.observed α) (pair d.c d.rows) Prod.fst)
    ((d.fixed_rows_translation α p).trans dropRows)
end Diagram

#print axioms ReuseEntropy.H_chain
#print axioms ReuseEntropy.dpi_of_conditioning
#print axioms ReuseEntropy.H_tuple_le
#print axioms ReuseEntropy.Diagram.fixed_prime_translation
#print axioms ReuseEntropy.Diagram.fixed_rows_translation
#print axioms ReuseEntropy.Diagram.eq11_of_conditioning
end
end ReuseEntropy
