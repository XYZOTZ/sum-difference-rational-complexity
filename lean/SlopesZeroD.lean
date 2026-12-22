import SlopesLemmaD
import SlopesZeroMass
/-! Nonnegative input-law version of (6). The original raw (untrimmed)
space is used for H_* and E. The chosen auxiliary distribution is certified
by *individual original marginal atom masses*, not entropy equality alone. -/
namespace SlopesFinite.ZeroMass
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {A G J : Type} [Fintype A] [AddCommGroup G] [Fintype J] [DecidableEq J]
attribute [local instance] State.finite

set_option maxHeartbeats 1400000 in
theorem lemmaD_nonnegative (q : A → ℝ) (nn : ∀ i, 0 ≤ q i) (norm : ∑ i, q i = 1)
    (z : A → G) (b : J → G →+ G) (i0 : J) (hi : b i0 = AddMonoidHom.id G)
    (comm : ∀ i j x, b i (b j x) = b j (b i x)) (d : ℕ) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    let Hstar := rawH q z (fun _ => ())
    let E := rawH (fun w : J → A => ∏ i, q (w i))
      (fun w => ∑ i, b i (z (w i))) (fun _ => fun _ : J => ()) - Hstar
    ∃ Y : State G,
      (∀ g, fiber Y.law Y.value g = rawFiber q z g) ∧
      Hstar - Y.h ≤ (d:ℝ)*(E+ε) ∧
      (State.tensor (State.wordMap b d) Y).h-Y.h ≤ 2*(d:ℝ)*(E+(Fintype.card J:ℝ)^d*ε) := by
  dsimp only
  let p := trimmed q nn norm
  let Z : State G := ⟨Active q, activeFintype q, Unit,p,z ∘ incl q,fun _ => ()⟩
  have hm (g : G) : fiber Z.law Z.value g = rawFiber q z g :=
    raw_fiber_trim p q (incl q) (fun _ => rfl) (zero_off q nn) z g
  have hH : Z.H0 = rawH q z (fun _ => ()) :=
    raw_H_trim p q (incl q) (fun _ => rfl) (zero_off q nn) z (fun _ => ())
  have hj : ∀ w : J → A, w ∉ Set.range (inclPi (J := J) q) → (∏ j, q (w j)) = 0 := by
    classical
    intro w h
    by_contra ne
    have hh := Finset.prod_ne_zero_iff.mp ne
    exact h ⟨fun j => ⟨w j, lt_of_le_of_ne (nn _) (hh j (Finset.mem_univ j)).symm⟩,rfl⟩
  have hPhi : State.Φ b Z.bare =
      rawH (fun w : J → A => ∏ i, q (w i)) (fun w => ∑ i, b i (z (w i))) (fun _ => fun _ : J => ()) :=
    raw_H_trim (piLaw (fun _ : J => p)) (fun w : J → A => ∏ i, q (w i)) (inclPi q) (fun _ => rfl) hj (fun w => ∑ i, b i (z (w i))) (fun _ => fun _ : J => ())
  obtain ⟨Y,hy,h1,h2⟩ := State.lemmaD Z b i0 hi comm d hd hε
  rw [hH,hPhi] at h1 h2
  exact ⟨Y,fun g => (hy g).trans (hm g),h1,h2⟩

#print axioms SlopesFinite.ZeroMass.lemmaD_nonnegative
end
end SlopesFinite.ZeroMass
