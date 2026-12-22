import SlopesTheoremB
import SlopesZeroMass
namespace SlopesFinite.ZeroMass
open ReuseEntropy Polynomial
open scoped BigOperators
noncomputable section
variable {A G F : Type} [Fintype A]

def rawEntropy (q : A → ℝ) (z : A → G) := rawH q z (fun _ => ())

theorem trimmed_entropy (q : A→ℝ) (nn : ∀ a,0≤q a) (norm : ∑ a,q a=1) (z : A→G) :
    entropy (trimmed q nn norm) (z ∘ incl q)=rawEntropy q z :=
  raw_H_trim _ _ _ (fun _=>rfl) (zero_off q nn) _ (fun _=>())

theorem raw_of_law (p : Law A) (z : A→G) : rawEntropy p.wt z=entropy p z := by
  let e := Function.Embedding.refl A
  exact (raw_H_trim p p.wt e (fun _=>rfl) (by intro y h;exact (h ⟨y,rfl⟩).elim) z (fun _=>())).symm

set_option maxHeartbeats 1000000 in
/-- Equation (1) is identical, as an exponent predicate, before and after deleting
zero-weight atoms. This applies simultaneously to every projection in the maximum. -/
theorem entBound_iff_raw [Field F] (R : Finset (Option F)) (hR : R.Nonempty) (s : F) (c : ℝ) :
    EntBound R hR s c ↔
      ∀ (Ω : Type) [Fintype Ω] (q : Ω→ℝ) (_ : ∀ a,0≤q a) (_ : ∑ a,q a=1) (xy : Ω→F×F),
      rawEntropy q (proj (some s) ∘ xy) ≤ c * R.sup' hR (fun t=>rawEntropy q (proj t ∘ xy)) := by
  constructor
  · intro h Ω _ q nn norm xy
    let p := trimmed q nn norm
    have a (t : Option F) : entropy p (proj t ∘ (xy ∘ incl q))=rawEntropy q (proj t ∘ xy) :=
      trimmed_entropy q nn norm (proj t ∘ xy)
    have eqn := funext a
    rw [← eqn, ← a (some s)]
    exact h (Active q) p (xy ∘ incl q)
  · intro h Ω _ p xy
    have a (t : Option F) := raw_of_law p (proj t ∘ xy)
    have eqn := funext a
    rw [← eqn,← a (some s)]
    exact h Ω p.wt (fun u=>(p.pos u).le) p.total xy

/-- Theorem B on the original, possibly non-full-support sample space and raw
nonnegative weights. Its hypotheses impose no positivity or independence. -/
theorem theoremB_nonnegative [AddCommGroup G] {k d : ℕ}
    (q : A → ℝ) (nn : ∀ a,0≤q a) (norm : ∑ a,q a=1)
    (x y : A→G) (r : Fin k→G→+G) (P Q : MvPolynomial (Fin k) ℤ)
    (comm : ∀ i j g,r i (r j g)=r j (r i g)) (hd : 0<d)
    (dp : P.totalDegree≤d) (dq : Q.totalDegree≤d)
    (cp : ∀ e∈P.support,(MvPolynomial.coeff e P).natAbs≤2^d)
    (cq : ∀ e∈Q.support,(MvPolynomial.coeff e Q).natAbs≤2^d)
    (N : ℝ) (hx : rawEntropy q x≤N) (hy : rawEntropy q y≤N)
    (hi : rawEntropy q (fun w=>x w+y w)≤N)
    (hr : ∀ i,rawEntropy q (fun w=>x w+r i (y w))≤N) :
    rawEntropy q (fun w=>polynomialMap r Q (x w)+polynomialMap r P (y w))≤
      (2-1/(5+360*((k:ℝ)+1)*(d:ℝ)))*N := by
  let p := trimmed q nn norm
  have eqn (z : A→G) : entropy p (z ∘ incl q)=rawEntropy q z := trimmed_entropy q nn norm z
  rw [←eqn]
  apply theoremB p (x ∘ incl q) (y ∘ incl q) r P Q comm hd dp dq cp cq N
  · exact (eqn x).le.trans hx
  · exact (eqn y).le.trans hy
  · exact (eqn (fun w=>x w+y w)).le.trans hi
  · intro i;exact (eqn (fun w=>x w+r i (y w))).le.trans (hr i)
end
end SlopesFinite.ZeroMass
