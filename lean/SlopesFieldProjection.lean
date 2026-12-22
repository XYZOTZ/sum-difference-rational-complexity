import SlopesPolynomialSlots
import SlopesFiniteSpec
import ReuseEntropyRules

/-! Theorem A, left side, sections 1--2. The only analytic input in this
    module is precisely the field-specialized assertion (4), exposed as FieldB.
    The coefficients and degree restrictions belong to its producer. -/
namespace DotLean.SlopeA
open Finset ReuseEntropy SlopesFinite SlopesFinite.Polynomial
open scoped BigOperators
noncomputable section
variable {F : Type} [Field F] {k : ℕ}

def slopeCoeff (k d : ℕ) : ℝ := 2 - 1/(5+360*((k:ℝ)+1)*(d:ℝ))

theorem slopeCoeff_nonneg (k d : ℕ) : 0 ≤ slopeCoeff k d := by
  unfold slopeCoeff
  have hn : (1:ℝ) ≤ 5+360*((k:ℝ)+1)*(d:ℝ) := by nlinarith [show 0 ≤ 360*((k:ℝ)+1)*(d:ℝ) by positivity]
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hn
  linarith

theorem scalar_letters (r : Fin k → F) (L : List (Fin k)) (v : F) :
    lettersProduct (fun i => AddMonoidHom.mulLeft (r i)) L v = (L.map r).prod*v := by
  induction L with
  | nil => simp [lettersProduct]
  | cons i t ih =>
    change r i * lettersProduct (fun j => AddMonoidHom.mulLeft (r j)) t v = _
    rw [ih]; simp [mul_assoc]

theorem scalar_monomial (r : Fin k → F) (e : Fin k →₀ ℕ) (v : F) :
    monomialMap (fun i => AddMonoidHom.mulLeft (r i)) e v = (e.prod fun i n => (r i)^n)*v := by
  unfold monomialMap
  rw [scalar_letters]
  congr 1
  calc
    (e.toMultiset.toList.map r).prod = (Multiset.map r (↑e.toMultiset.toList)).prod := rfl
    _ = _ := by
      rw [Multiset.coe_toList,Finsupp.toMultiset_map,Finsupp.prod_toMultiset,
        Finsupp.prod_mapDomain_index (fun a => pow_zero a) (fun a m n => pow_add a m n)]

/-- Evaluation in scalar additive endomorphisms agrees with the *standard*
    Mathlib eval₂ over the field. Characteristic zero is NOT assumed. -/
theorem scalar_polynomial (r : Fin k → F) (P : MvPolynomial (Fin k) ℤ) (v : F) :
    polynomialMap (fun i => AddMonoidHom.mulLeft (r i)) P v =
      P.eval₂ (Int.castRingHom F) r * v := by
  classical
  unfold polynomialMap
  rw [AddMonoidHom.finsetSum_apply,MvPolynomial.eval₂_eq,Finset.sum_mul]
  simp_rw [AddMonoidHom.smul_apply,scalar_monomial,zsmul_eq_mul]
  rw [Finset.sum_subtype P.support (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro e _
  change _ = (((P.coeff e.val:ℤ):F)*(e.val.prod fun i n => r i^n))*v
  ring

/-- The field instance of (4), without building in any projection or cardinal
    implication from (3). All finite laws and arbitrary dependent X,Y occur. -/
def FieldB (r : Fin k → F) (P Q : MvPolynomial (Fin k) ℤ) (d : ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : Law Ω) (x y : Ω → F) (N : ℝ),
    entropy p x ≤ N → entropy p y ≤ N → entropy p (fun w => x w+y w) ≤ N →
      (∀ i, entropy p (fun w => x w + r i*y w) ≤ N) →
    entropy p (fun w => polynomialMap (fun i => AddMonoidHom.mulLeft (r i)) Q (x w)
      + polynomialMap (fun i => AddMonoidHom.mulLeft (r i)) P (y w)) ≤ slopeCoeff k d*N

/-- A nonzero Q makes the projected scalar target a bijective recoding of QX+PY. -/
theorem target_recode {Ω : Type} [Fintype Ω] (p : Law Ω) (r : Fin k → F)
    (P Q : MvPolynomial (Fin k) ℤ) (s : F)
    (hQ : Q.eval₂ (Int.castRingHom F) r ≠ 0)
    (hs : s=P.eval₂ (Int.castRingHom F) r / Q.eval₂ (Int.castRingHom F) r)
    (x y : Ω → F) :
    entropy p (fun w => x w+s*y w) = entropy p (fun w =>
      polynomialMap (fun i => AddMonoidHom.mulLeft (r i)) Q (x w)
       + polynomialMap (fun i => AddMonoidHom.mulLeft (r i)) P (y w)) := by
  have hmul : Q.eval₂ (Int.castRingHom F) r*s = P.eval₂ (Int.castRingHom F) r := by
    rw [hs]; field_simp
  simp_rw [scalar_polynomial]
  apply H_recode
  intro v w _
  have he (j : Ω) : Q.eval₂ (Int.castRingHom F) r*(x j+s*y j) =
     Q.eval₂ (Int.castRingHom F) r*x j + P.eval₂ (Int.castRingHom F) r*y j := by
    rw [mul_add,← mul_assoc,hmul]
  rw [← he v,← he w,mul_right_inj' hQ]

/-- Entropic exponent certificate for any R containing the stipulated directions.
    No finite-cardinality assumption on F and no independence of x,y. -/
theorem left_entropy (R : Finset (Option F)) (hR : R.Nonempty) (r : Fin k → F)
    (h0 : some (0:F) ∈ R) (h1 : some (1:F) ∈ R) (hInf : none ∈ R)
    (hr : ∀ i, some (r i) ∈ R)
    (P Q : MvPolynomial (Fin k) ℤ) (s : F) (d : ℕ)
    (hQ : Q.eval₂ (Int.castRingHom F) r ≠ 0)
    (hs : s=P.eval₂ (Int.castRingHom F) r / Q.eval₂ (Int.castRingHom F) r)
    (hB : FieldB r P Q d) : EntBound R hR s (slopeCoeff k d) := by
  intro Ω hf p xy
  let x w := (xy w).1
  let y w := (xy w).2
  let V a := entropy p (proj a ∘ xy)
  let N := R.sup' hR V
  have hX : entropy p x ≤ N := by
    simpa only [V,proj,Function.comp_def,x,N,zero_mul,add_zero] using Finset.le_sup' V h0
  have hY : entropy p y ≤ N := Finset.le_sup' V hInf
  have hXY : entropy p (fun w => x w+y w) ≤ N := by
    simpa only [V,proj,Function.comp_def,x,y,N,one_mul] using Finset.le_sup' V h1
  have hdir : ∀ i, entropy p (fun w => x w + r i*y w) ≤ N :=
    fun i => Finset.le_sup' V (hr i)
  exact (target_recode p r P Q s hQ hs x y).le.trans (hB Ω p x y N hX hY hXY hdir)
end
end DotLean.SlopeA
