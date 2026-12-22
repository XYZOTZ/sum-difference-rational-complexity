import SlopesPolynomialCount
namespace SlopesFinite.Polynomial
open State
open scoped BigOperators
noncomputable section
variable {k d : ℕ} {G : Type} [AddCommGroup G]

def listWord {X : Type} : (l : List X) → Word X l.length
  | [] => (0 : Fin 1)
  | x :: t => (x,listWord t)

def lettersProduct {X : Type} (b : X → G →+ G) : List X → (G →+ G)
  | [] => AddMonoidHom.id G
  | x::t => (b x).comp (lettersProduct b t)

theorem word_product {X : Type} (b : X → G →+ G) (l : List X) :
    wordMap b l.length (listWord l) = lettersProduct b l := by
  induction l with
  | nil => rfl
  | cons x t ih => exact congrArg (fun a => (b x).comp a) ih

theorem word_of_product {X : Type} (b : X → G →+ G) (l : List X) (h : l.length = d) :
    ∃ w : Word X d, wordMap b d w = lettersProduct b l := by
  subst d
  exact ⟨listWord l,word_product b l⟩

theorem pad_neutral (r : Fin k → G →+ G) (xs : List (Fin k)) (n : ℕ) :
    lettersProduct (plain r) (xs.map some ++ List.replicate n none) = lettersProduct r xs := by
  induction xs with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change lettersProduct (plain r) (List.replicate (n+1) none) = _
      rw [List.replicate_succ]
      change (AddMonoidHom.id G).comp _ = _
      simpa only [AddMonoidHom.id_comp,List.map_nil,List.nil_append] using ih
  | cons i t ih => exact congrArg (fun a => (r i).comp a) ih

def monomialMap (r : Fin k → G →+ G) (e : Fin k →₀ ℕ) :=
  lettersProduct r (Finsupp.toMultiset e).toList

/-- Evaluate in additive endomorphisms by composing the coefficient's
occurrence list and taking its integer multiple. No ambient commuting-ring
or characteristic-zero hypothesis is imposed on the abelian group. -/
def polynomialMap (r : Fin k → G →+ G) (P : MvPolynomial (Fin k) ℤ) : G →+ G :=
  ∑ e : P.support, MvPolynomial.coeff e.1 P • monomialMap r e.1

def negativeSign (c : ℤ) : Bool := decide (0 ≤ c)

def tokenMap (r : Fin k → G →+ G) (P : MvPolynomial (Fin k) ℤ) (i : Tokens P) :=
  signed (negativeSign (MvPolynomial.coeff i.1.1 P)) (monomialMap r i.1.1)

theorem sum_sign (c : ℤ) (a : G →+ G) :
    (∑ _ : Fin c.natAbs, signed (negativeSign c) a) = -(c • a) := by
  cases c with
  | ofNat n => simp [signed,negativeSign]; exact congrArg (fun t : ℕ => t • a) (Fintype.card_fin _)
  | negSucc n => simp [signed,negativeSign]; exact congrArg (fun t : ℕ => t • a) (Fintype.card_fin _)

theorem sum_tokens (r : Fin k → G →+ G) (P : MvPolynomial (Fin k) ℤ) :
    (∑ i : Tokens P, tokenMap r P i) = -polynomialMap r P := by
  rw [Fintype.sum_sigma]
  simp only [tokenMap,sum_sign,polynomialMap,Finset.sum_neg_distrib]

theorem token_rep (r : Fin k → G →+ G) (P : MvPolynomial (Fin k) ℤ) (hd : P.totalDegree ≤ d)
    (i : Tokens P) : ∃ w : Word (Option (Fin k)) d, ∃ s,
    signed s (wordMap (plain r) d w) = tokenMap r P i := by
  obtain ⟨w,hw⟩ := word_of_product (plain r) (labels i.1.1 d)
    (labels_size i.1.1 (by rw [Finsupp.card_toMultiset]; exact (MvPolynomial.le_totalDegree i.1.2).trans hd))
  refine ⟨w, negativeSign (MvPolynomial.coeff i.1.1 P),?_⟩
  rw [hw]
  exact congrArg _ (pad_neutral r _ _)

/-- Full slot certificate for -P on arbitrary commuting scalar directions
(in fact ordered evaluation exists without commutation). Coefficient bounds
and total degree are the only combinatorial hypotheses; repeated directions
and the empty variable set are allowed. -/
theorem polynomial_slots (r : Fin k → G →+ G) (P : MvPolynomial (Fin k) ℤ)
    (hp : P ≠ 0) (hd : 0 < d) (deg : P.totalDegree ≤ d)
    (hc : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 2^d*(k+1)^d ∧ ∃ α : Fin L → G →+ G,
    (∑ i, α i) = -polynomialMap r P ∧
    ∃ slot : Slot L ↪ Word (Alphabet k) (5*d+1),
    (∀ i, wordMap (letter r) (5*d+1) (slot (.inl i)) = AddMonoidHom.id G) ∧
    (∀ i j, wordMap (letter r) (5*d+1) (slot (.inr (i,j))) = α i) := by
  let L := Fintype.card (Tokens P)
  let e := (Fintype.equivFin (Tokens P)).symm
  let α : Fin L → G →+ G := fun i => tokenMap r P (e i)
  let a : Slot L → G →+ G := Sum.elim (fun _ => AddMonoidHom.id G) (fun ij => α ij.1)
  letI := token_nonempty P hp
  have hL := token_card P deg hc
  refine ⟨L,Fintype.card_pos,hL,α,(Equiv.sum_comp e (tokenMap r P)).trans (sum_tokens r P),?_⟩
  have reps (i : Slot L) : ∃ w : Word (Option (Fin k)) d, ∃ s,
      signed s (wordMap (plain r) d w) = a i := by
    cases i with
    | inl i => exact ⟨idWord none d,false,wordId (plain r) none rfl d⟩
    | inr ij => exact token_rep r P deg (e ij.1)
  obtain ⟨slot,hs⟩ := signed_slots r d L hd hL a reps
  exact ⟨slot,fun i => hs (.inl i),fun i j => hs (.inr (i,j))⟩

@[simp] theorem polynomial_zero (r : Fin k → G →+ G) :
    polynomialMap r (0 : MvPolynomial (Fin k) ℤ) = 0 := by simp [polynomialMap]

end
end SlopesFinite.Polynomial
