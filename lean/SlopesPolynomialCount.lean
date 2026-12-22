import SlopesMonomial
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Multiset
namespace SlopesFinite.Polynomial
open State
open scoped BigOperators
noncomputable section
variable {k d : ℕ}

def labels (e : Fin k →₀ ℕ) (d : ℕ) : List (Option (Fin k)) :=
  (Finsupp.toMultiset e).toList.map some ++ List.replicate (d - (Finsupp.toMultiset e).card) none

theorem labels_size (e : Fin k →₀ ℕ) (h : (Finsupp.toMultiset e).card ≤ d) :
    (labels e d).length = d := by
  simp only [labels,List.length_append,List.length_map,Multiset.length_toList,List.length_replicate]
  omega

theorem labels_recover (e : Fin k →₀ ℕ) (d : ℕ) :
    ((labels e d).filterMap id : Multiset (Fin k)) = Finsupp.toMultiset e := by
  simp [labels,List.filterMap_map]

def getLength {X : Type} (l : List X) (h : l.length = d) (i : Fin d) := l.get (Fin.cast h.symm i)

theorem ofFn_getLength {X : Type} (l : List X) (h : l.length = d) :
    List.ofFn (getLength l h) = l := by subst d; exact List.ofFn_get l

theorem support_card (P : MvPolynomial (Fin k) ℤ) (hd : P.totalDegree ≤ d) :
    P.support.card ≤ (k+1)^d := by
  classical
  let enc (i : P.support) : Fin d → Option (Fin k) :=
    getLength (labels i.1 d) (labels_size i.1 (by
      rw [Finsupp.card_toMultiset]; exact (MvPolynomial.le_totalDegree i.2).trans hd))
  have hinj : Function.Injective enc := by
    intro i j e
    have hh := congrArg List.ofFn e
    change List.ofFn (getLength _ _) = List.ofFn (getLength _ _) at hh
    rw [ofFn_getLength,ofFn_getLength] at hh
    have hm := congrArg (fun xs : List (Option (Fin k)) => (xs.filterMap id : Multiset (Fin k))) hh
    rw [labels_recover,labels_recover] at hm
    apply Subtype.ext
    ext a
    simpa [Finsupp.count_toMultiset] using congrArg (Multiset.count a) hm
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc hinj

abbrev Tokens (P : MvPolynomial (Fin k) ℤ) :=
  (e : P.support) × Fin ((MvPolynomial.coeff e.1 P).natAbs)

theorem token_card (P : MvPolynomial (Fin k) ℤ) (hd : P.totalDegree ≤ d)
    (hc : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d) :
    Fintype.card (Tokens P) ≤ 2^d * (k+1)^d := by
  classical
  simp only [Tokens,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ ≤ ∑ _ : P.support, 2^d := Finset.sum_le_sum fun i _ => hc _ i.2
    _ = 2^d*P.support.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (support_card P hd)

theorem token_nonempty (P : MvPolynomial (Fin k) ℤ) (hp : P ≠ 0) : Nonempty (Tokens P) := by
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hp
  have h := MvPolynomial.mem_support_iff.mp he
  exact ⟨⟨⟨_,he⟩,⟨0,Int.natAbs_pos.mpr h⟩⟩⟩

end
end SlopesFinite.Polynomial
