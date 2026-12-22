import SlopesCopyBudget
namespace SlopesFinite.Clone
open ReuseEntropy IndependentBlocks Recover Polynomial State
noncomputable section
variable {A G : Type} [Fintype A] [AddCommGroup G]

set_option maxHeartbeats 1200000 in
theorem extension (p : Law A) (x y v : A → G) (P Q : G →+ G) (N δ c : ℝ)
    (hxy : 2*N-δ ≤ entropy p (pair x y)) (hx : entropy p x ≤ N)
    (hy : entropy p y ≤ N) (hv : entropy p v ≤ N)
    (hsum : entropy p (fun i => x i+y i) ≤ N) (hplus : entropy p (fun i => x i+v i) ≤ N)
    (target : entropy p (fun i => Q (x i)+P (y i)) = 2*N-δ)
    (indep : H p v (pair x y) = H p y x)
    (cost : H p (fun i => Q (v i)-P (y i)) x - H p y x ≤ c*δ) :
    N ≤ (5+c)*δ := by
  let R := law p y
  let X := first y x
  let Y := observed y
  let U := second y x
  let V := first y v
  have h := second_budget p x y v N δ hxy hx hy hv indep
  obtain ⟨joint,cross,fresh⟩ := h
  have h0 : entropy R (fun i => U i+Y i) ≤ N := (observed_second p y x (fun a b => b+a)).le.trans hsum
  have h1 : entropy R (fun i => X i+Y i) ≤ N := (observed_first p y x (fun a b => b+a)).le.trans hsum
  have h2 : entropy R (fun i => X i+V i) ≤ N := (entropy_first p y (fun i => x i+v i)).le.trans hplus
  have t : entropy R (fun i => Q (U i)+P (Y i)) = 2*N-δ :=
    (observed_second p y x (fun a b => Q b+P a)).trans target
  have co : H R (fun i => Q (V i)-P (Y i)) X - H p y x ≤ c*δ := by
    change H _ (fun i => Q (first y v i)-P (observed y i)) (first y x) - _ ≤ _
    rw [← first_key]
    exact (sub_le_sub_right (first_H p y (fun i => Q (v i)-P (y i)) x).le _).trans cost
  exact projection_cost R X Y U V P Q N δ (H p y x) c t cross
    (shuffled R X Y U V N δ h0 h1 h2 joint) co fresh

end
end SlopesFinite.Clone
