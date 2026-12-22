import SlopesTriangle
namespace SlopesFinite.Clone
open ReuseEntropy IndependentBlocks Cells Recover Polynomial State
open scoped BigOperators
noncomputable section
variable {A G : Type} [Fintype A] [AddCommGroup G] {k d : ℕ}
attribute [local instance] State.finite

def cellState (p : Law A) (x y : A → G) (c : support x) : State G :=
  ⟨Cell x c.val,cellFt x c.val,Unit,conditional p x c,fun i => y i.val,fun _ => ()⟩

def avg (p : Law A) (x : A → G) (f : (support x) → ℝ) := ∑ c, fiber p x c.val * f c

theorem avg_gain (p : Law A) (x y : A → G) (a : G →+ G) :
    avg p x (fun c => gain (cellState p x y c) a) =
    H (law p x) (fun i => first x y i-a (second x y i)) (observed x)-H p y x := by
  rw [cond_pair,conditional_entropy,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  exact mul_sub _ _ _

omit [AddCommGroup G] in
theorem avg_mono (p : Law A) (x : A → G) (f g : (support x) → ℝ) (h : ∀ c, f c ≤ g c) :
    avg p x f ≤ avg p x g := by
  apply Finset.sum_le_sum
  exact fun c _ => mul_le_mul_of_nonneg_left (h c) (mass_positive p x c).le

theorem avg_E0 (p : Law A) (x y : A → G) (r : Fin k → G →+ G) (u : ℝ)
    (hid : avg p x (fun c => gain (cellState p x y c) (AddMonoidHom.id G)) ≤ u)
    (hr : ∀ i, avg p x (fun c => gain (cellState p x y c) (r i)) ≤ u) :
    avg p x (fun c => E0 (cellState p x y c) r) ≤ (2*(k:ℝ)+2)*u := by
  let Z := cellState p x y
  have eq : avg p x (fun c => E0 (Z c) r) =
      (k+2:ℕ)*avg p x (fun c => gain (Z c) (AddMonoidHom.id G)) +
      ∑ i, avg p x (fun c => gain (Z c) (r i)) := by
    unfold avg E0
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro c _
      ring
    · apply Finset.sum_comm
  rw [eq]
  have su := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hr i)
  have sc : (∑ _ : Fin k, u) = (k:ℝ)*u := by simp [Fintype.card_fin,nsmul_eq_mul]
  rw [sc] at su
  change avg p x (fun c => gain (Z c) _) ≤ u at hid
  change (∑ i, avg p x (fun c => gain (Z c) (r i))) ≤ _ at su
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hid (show 0 ≤ (k:ℝ)+2 by positivity)]

set_option maxHeartbeats 1400000 in
theorem eq15 (p : Law A) (x y : A → G) (r : Fin k → G →+ G) (P Q : MvPolynomial (Fin k) ℤ)
    (comm : ∀ i j g, r i (r j g) = r j (r i g)) (hd : 0 < d)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d)
    (N δ : ℝ) (hxy : 2*N-δ ≤ entropy p (pair x y))
    (hx : entropy p x ≤ N) (hy : entropy p y ≤ N)
    (hi : entropy p (fun w => x w+y w) ≤ N)
    (hr : ∀ i, entropy p (fun w => x w+r i (y w)) ≤ N) :
    H (law p x) (fun i => polynomialMap r Q (first x y i)-polynomialMap r P (second x y i))
      (observed x) - H p y x ≤ 360*(d:ℝ)*((k:ℝ)+1)*δ := by
  let Z := cellState p x y
  let F := fun (a : G × G) => polynomialMap r Q a.1-polynomialMap r P a.2
  let t := fun c => entropy (prod (Z c).law (Z c).law) (F ∘ split (Z c).value (Z c).value) - (Z c).H0
  have hcell (c : support x) : t c ≤ 60*(d:ℝ)*E0 (Z c) r := by
    have h := triangle (Z c).law (Z c).value (polynomialMap r P) (polynomialMap r Q)
    have a := lemmaC (Z c) r P comm hd dp cp
    have b := lemmaC (Z c) r Q comm hd dq cq
    unfold gain at a b
    change entropy _ (F ∘ _) + (Z c).H0 ≤ _ at h
    dsimp only [t]
    linarith
  have lim := avg_mono p x _ _ hcell
  have fac : avg p x (fun c => 60*(d:ℝ)*E0 (Z c) r) = 60*(d:ℝ)*avg p x (fun c => E0 (Z c) r) := by
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [fac] at lim
  have gid := eq14 p x y (AddMonoidHom.id G) N δ hxy hx hy hi hi
  rw [← avg_gain] at gid
  have gr (i : Fin k) := eq14 p x y (r i) N δ hxy hx hy hi (hr i)
  have e := avg_E0 p x y r (3*δ) gid (fun i => (avg_gain p x y (r i)).le.trans (gr i))
  have key : H (law p x) (fun i => polynomialMap r Q (first x y i)-polynomialMap r P (second x y i))
      (observed x) - H p y x = avg p x t := by
    rw [cond_pair,conditional_entropy,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    exact (mul_sub _ _ _).symm
  rw [key]
  calc
    _ ≤ 60*(d:ℝ)*avg p x (fun c => E0 (Z c) r) := lim
    _ ≤ 60*(d:ℝ)*((2*(k:ℝ)+2)*(3*δ)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring

end
end SlopesFinite.Clone
