import SlopesCInputs
namespace SlopesFinite.Polynomial
open ReuseEntropy IndependentBlocks State
open scoped BigOperators
noncomputable section
variable {G : Type} [AddCommGroup G] {k d : ℕ}
attribute [local instance] State.finite

theorem gain_zero (Z : State G) : gain Z (0 : G →+ G) = 0 := by
  let f := fun w : G × G => w.1-(0 : G →+ G) w.2
  have hx : f ∘ split Z.value Z.value = fun w => Z.value w.1 := by funext w; simp [f,split]
  change entropy (prod Z.law Z.law) (f ∘ split Z.value Z.value) -Z.H0 = _
  rw [hx]
  have hh := H_left Z.law Z.law Z.value (fun _ => ()) (fun _ => ())
  have hside := H_side (prod Z.law Z.law) (fun w => Z.value w.1) (fun _ => ())
    (split (fun _ : Z.Ω => ()) (fun _ : Z.Ω => ())) (by simp [split])
  exact sub_eq_zero.mpr (hside.trans hh)

set_option maxHeartbeats 1200000 in
theorem lemmaC (Z : State G) (r : Fin k → G →+ G) (P : MvPolynomial (Fin k) ℤ)
    (comm : ∀ i j x, r i (r j x) = r j (r i x)) (hd : 0 < d) (deg : P.totalDegree ≤ d)
    (hc : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d) :
    gain Z (polynomialMap r P) ≤ 30*(d:ℝ)*E0 Z r := by
  classical
  let b := letter r
  let j := 5*d+1
  let m : ℝ := Fintype.card (Alphabet k)
  let E := Φ b Z.bare - Z.H0
  have ePos : 0 ≤ E := sub_nonneg.mpr (listEntropy_ge Z.bare.law Z.bare.value Z.bare.side b none rfl)
  have hBud : E ≤ E0 Z r := original_budget Z r
  have hE0 := ePos.trans hBud
  by_cases hP : P = 0
  · subst P; rw [polynomial_zero,gain_zero]; positivity
  obtain ⟨L,hL,_,α,hα,slot,ids,rows⟩ := polynomial_slots r P hP hd deg hc
  have hj : 0 < (j:ℝ) := by dsimp [j]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  let f := fun w : G × G => w.1-polynomialMap r P w.2
  have hTarget : gain Z (polynomialMap r P) ≤ 5*(j:ℝ)*E := by
    apply remove_error (c:=(j:ℝ)+4*(j:ℝ)*m^j) (by positivity)
    intro ε hε
    obtain ⟨Y,same,h1,h2⟩ := State.lemmaD Z b none rfl (letter_comm r comm) j (by dsimp [j];omega) hε
    have hs := SlopesFinite.lemmaE Y.law Y.value Y.side (wordMap b j) L α hL slot ids rows
    have hx : (fun w : Y.Ω × Y.Ω => Y.value w.1 + ∑ i, α i (Y.value w.2)) = f ∘ split Y.value Y.value := by
      funext w
      change _ = _ - _
      have he := DFunLike.congr_fun hα (Y.value w.2)
      have ha (t : Finset (Fin L)) : (∑ i ∈ t, α i) (Y.value w.2) = ∑ i ∈ t, α i (Y.value w.2) := by
        induction t using Finset.induction_on with
        | empty => simp
        | insert i t hi ih => simp [hi,ih]
      rw [← ha Finset.univ,he,sub_eq_add_neg]
      rfl
    rw [hx] at hs
    change H _ (f ∘ split Y.value Y.value) _ ≤ Y.h+2*((tensor (wordMap b j) Y).h-Y.h) at hs
    have hu := uncondition_pair Y.law Y.value Y.side f
    have hsame := sameLaw_iid Y.law Z.law Y.value Z.value same f
    have hsame0 := entropy_eq_of_sameLaw Y.law Z.law Y.value Z.value same
    rw [hsame,hsame0] at hu
    change Z.H0-Y.h ≤ (j:ℝ)*(E+ε) at h1
    change (tensor (wordMap b j) Y).h-Y.h ≤ 2*(j:ℝ)*(E+m^j*ε) at h2
    change entropy _ (f ∘ split Z.value Z.value)-Z.H0 ≤ _
    change entropy _ (f ∘ split Z.value Z.value) ≤ H _ _ _ + 2*(Z.H0-Y.h) at hu
    linarith
  have jd : (j:ℝ) ≤ 6*(d:ℝ) := by
    exact_mod_cast (show j ≤ 6*d by dsimp [j];omega)
  calc
    _ ≤ 5*(j:ℝ)*E := hTarget
    _ ≤ 5*(6*(d:ℝ))*E0 Z r := by gcongr
    _ = _ := by ring

end
end SlopesFinite.Polynomial
