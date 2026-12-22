import SlopesRationalFamily
namespace SlopesFinite.Worst
open scoped BigOperators
noncomputable section
variable {k : ℕ}

def given (k d : ℕ) : MvPolynomial (Fin k) ℤ :=
  ∑ i : Fin k, MvPolynomial.monomial (Finsupp.single i d) 2

theorem exponent_injective {d : ℕ} (hd : 0<d) : Function.Injective (fun i : Fin k => Finsupp.single i d) := by
  intro i j eqn
  by_contra hij
  have h := congrArg (fun e : Fin k →₀ ℕ => e i) eqn
  simp [hij,Nat.ne_zero_of_lt hd] at h

theorem given_height {d : ℕ} (hd : 0 < d) :
    ∀ e ∈ (given k d).support, (MvPolynomial.coeff e (given k d)).natAbs ≤ 2^d := by
  classical
  intro e he
  have hbound : 2 ≤ 2^d := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hd)
  by_cases eqn : ∃ i : Fin k,Finsupp.single i d=e
  · obtain ⟨i,rfl⟩ := eqn
    simpa [given,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,(exponent_injective (k:=k) hd).eq_iff] using hbound
  · push Not at eqn
    have hz : MvPolynomial.coeff e (given k d)=0 := by
      simp [given,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,eqn]
    rw [hz];simp

theorem given_degree (d : ℕ) : (given k d).totalDegree≤d := by
  classical
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le;intro i _
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  simp

theorem given_evaluates (T d : ℕ) :
    (given k d).eval₂ (Int.castRingHom ℚ) (r T)=s (k:=k) T d := by
  classical
  rw [displayed_target,Finset.mul_sum]
  simp only [given,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_monomial]
  apply Finset.sum_congr rfl;intro i _
  simp

theorem one_bounded (d : ℕ) :
    (1:MvPolynomial (Fin k) ℤ).totalDegree≤d ∧
    ∀ e ∈ (1:MvPolynomial (Fin k) ℤ).support,
        (MvPolynomial.coeff e (1:MvPolynomial (Fin k) ℤ)).natAbs ≤ 2^d := by
  classical
  constructor
  · simp
  · intro e he
    have e0 : e=0 := by simpa using he
    subst e;simp;exact Nat.one_le_pow _ _ (by decide)

end
end SlopesFinite.Worst
