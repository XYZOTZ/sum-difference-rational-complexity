import SlopesRationalFamily
import Mathlib.Algebra.MvPolynomial.Eval
namespace SlopesFinite.Worst
open scoped BigOperators
noncomputable section
variable {k d : ℕ}

theorem scaled_monomial (b : ℕ) (v : Fin k → ℕ) (z : Fin k → ℚ)
    (hz : ∀ i, (b:ℚ)*z i=(v i:ℚ)) (e : Fin k →₀ ℕ) (he : ∑ i, e i ≤ d) :
    ∃ a : ℤ, (b:ℚ)^d * (∏ i, (z i)^(e i)) = (a:ℚ) := by
  classical
  let n := d-∑ i, e i
  have hn : d = n+∑ i, e i := by dsimp [n];omega
  refine ⟨((b^n*∏ i, (v i)^(e i):ℕ):ℤ),?_⟩
  push_cast
  rw [hn,pow_add,mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro i _
  rw [←mul_pow,hz]

theorem scaled_polynomial (b : ℕ) (v : Fin k → ℕ) (z : Fin k → ℚ)
    (hz : ∀ i, (b:ℚ)*z i=(v i:ℚ)) (P : MvPolynomial (Fin k) ℤ) (hd : P.totalDegree≤d) :
    ∃ a : ℤ, (b:ℚ)^d * P.eval₂ (Int.castRingHom ℚ) z = (a:ℚ) := by
  classical
  have hm (e : P.support) : ∑ i,e.1 i≤d := by
    have h := (MvPolynomial.le_totalDegree e.property).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact h
  choose a ha using fun e : P.support => scaled_monomial b v z hz e.val (hm e)
  refine ⟨∑ e : P.support, P.coeff e.1 * a e,?_⟩
  rw [MvPolynomial.eval₂_eq, ← Finset.sum_attach,Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl;intro e _
  have hp : (∏ i ∈ e.1.support, z i ^ e.1 i) = ∏ i, z i ^ e.1 i := Finsupp.prod_fintype _ _ (by simp)
  rw [hp,← ha e]
  simp [mul_left_comm]

theorem eval_abs_bound (z : Fin k → ℚ) (hz : ∀ i, |z i|≤1)
    (P : MvPolynomial (Fin k) ℤ) (hd : P.totalDegree≤d)
    (hc : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d) :
    |P.eval₂ (Int.castRingHom ℚ) z| ≤ 2^d*(k+1:ℚ)^d := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _e ∈ P.support,(2:ℚ)^d := by
      apply Finset.sum_le_sum;intro e he
      rw [abs_mul,Finset.abs_prod]
      have hprod : ∏ i ∈ e.support, |(z i)^(e i)| ≤ 1 := Finset.prod_le_one (by intros;positivity) (by
        intro i _;rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (hz i))
      have hcc : |((MvPolynomial.coeff e P : ℤ):ℚ)| ≤ 2^d := by
        exact_mod_cast (by simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using
          (show ((MvPolynomial.coeff e P).natAbs:ℤ) ≤ ((2^d:ℕ):ℤ) by exact_mod_cast hc e he) :
            |MvPolynomial.coeff e P| ≤ (2:ℤ)^d)
      exact (mul_le_of_le_one_right (abs_nonneg _) hprod).trans hcc
    _ = (2:ℚ)^d * P.support.card := by simp [mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Polynomial.support_card P hd

theorem scaled_family (T : ℕ) (P : MvPolynomial (Fin k) ℤ) (hd : P.totalDegree≤d) :
    ∃ a : ℤ, (base (k:=k) T:ℚ)^d * P.eval₂ (Int.castRingHom ℚ) (r T) = (a:ℚ) := by
  classical
  apply scaled_polynomial _ (fun i => ∏ j ∈ Finset.univ.erase i, p T j) _ _ _ hd
  intro i
  have h : (∏ j ∈ Finset.univ.erase i, p T j)*p T i = base T :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hp : (p T i:ℚ) ≠ 0 := by exact_mod_cast (show p T i ≠ 0 by unfold p;omega)
  rw [← h]
  unfold r
  push_cast
  field_simp

end
end SlopesFinite.Worst
