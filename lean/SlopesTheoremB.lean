import SlopesExtension
namespace SlopesFinite.Polynomial
open ReuseEntropy IndependentBlocks Recover Clone
open scoped BigOperators
noncomputable section
variable {A G : Type} [Fintype A] [AddCommGroup G] {k d : ℕ}

set_option maxHeartbeats 1800000 in
theorem theoremB (p : Law A) (x y : A → G) (r : Fin k → G →+ G) (P Q : MvPolynomial (Fin k) ℤ)
    (comm : ∀ i j g, r i (r j g) = r j (r i g)) (hd : 0 < d)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d)
    (N : ℝ) (hx : entropy p x ≤ N) (hy : entropy p y ≤ N)
    (hi : entropy p (fun w => x w+y w) ≤ N)
    (hr : ∀ i, entropy p (fun w => x w+r i (y w)) ≤ N) :
    entropy p (fun w => polynomialMap r Q (x w)+polynomialMap r P (y w)) ≤
      (2-1/(5+360*((k:ℝ)+1)*(d:ℝ)))*N := by
  let a := polynomialMap r P
  let b := polynomialMap r Q
  let T := entropy p (fun w => b (x w)+a (y w))
  let δ := 2*N-T
  let c := 360*(d:ℝ)*((k:ℝ)+1)
  have t : T = 2*N-δ := by dsimp [δ];ring
  have hxy : 2*N-δ ≤ entropy p (pair x y) := by
    rw [← t]
    exact obs_mono p (pair x y) (fun w => b (x w)+a (y w)) (fun _ => ())
      (by intro i j _ e; exact congrArg (fun w : G×G => b w.1+a w.2) e)
  let q := law p x
  let X := observed x
  let Y := second x y
  let V := first x y
  have hj : 2*N-δ ≤ entropy q (pair X Y) :=
    hxy.trans_eq (observed_second p x y Prod.mk).symm
  have hhx : entropy q X ≤ N := (observed_first p x y (fun a _ => a)).le.trans hx
  have hhy : entropy q Y ≤ N := (observed_second p x y (fun _ b => b)).le.trans hy
  have hhv : entropy q V ≤ N := (entropy_first p x y).le.trans hy
  have h0 : entropy q (fun i => X i+Y i) ≤ N := (observed_second p x y (·+·)).le.trans hi
  have h1 : entropy q (fun i => X i+V i) ≤ N := (observed_first p x y (·+·)).le.trans hi
  have h2 : entropy q (fun i => b (X i)+a (Y i)) = 2*N-δ :=
    (observed_second p x y (fun u v => b u+a v)).trans t
  have he : H q Y X = H p y x := second_pairH p x y
  have indep : H q V (pair X Y) = H q Y X := (first_indep p x y y).trans he.symm
  have co := eq15 p x y r P Q comm hd dp dq cp cq N δ hxy hx hy hi hr
  change H q (fun i => b (V i)-a (Y i)) X-H p y x ≤ c*δ at co
  rw [← he] at co
  have bound := extension q X Y V a b N δ c hj hhx hhy hhv h0 h1 h2 indep co
  have hcpos : 0 < 5+c := by dsimp [c]; positivity
  have hdiv : N/(5+c) ≤ δ := (div_le_iff₀ hcpos).mpr (by linarith)
  change T ≤ _
  calc
    T ≤ 2*N-N/(5+c) := by linarith
    _ = _ := by dsimp [c];ring

end
end SlopesFinite.Polynomial
