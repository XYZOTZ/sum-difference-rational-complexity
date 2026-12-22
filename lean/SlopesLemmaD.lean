import SlopesWord
/-! Complete Lemma D: one finite auxiliary pair on the original marginal
simultaneously gives BOTH bounds (6) for the true array of all ordered
words of the requested depth. No recurrence/entropy input is assumed. -/
namespace SlopesFinite.State
open ReuseEntropy
noncomputable section
variable {G J : Type} [AddCommGroup G] [Fintype J] [DecidableEq J]
attribute [local instance] State.finite

set_option maxHeartbeats 1200000 in
theorem lemmaD (Z : State G) (b : J → G →+ G) (i0 : J) (hi : b i0 = AddMonoidHom.id G)
    (comm : ∀ i j x, b i (b j x) = b j (b i x)) (d : ℕ) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : State G, Y.same Z ∧
      Z.H0-h Y ≤ (d:ℝ)*(Φ b Z.bare-Z.H0+ε) ∧
      h (tensor (wordMap b d) Y)-h Y ≤ 2*(d:ℝ)*(Φ b Z.bare-Z.H0+(Fintype.card J:ℝ)^d*ε) := by
  let K := 1+1/(d:ℝ)
  let E := Φ b Z.bare-Z.H0
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  obtain ⟨Y,same,hδ,h7,_,step⟩ := eq7_8_10 Z b i0 hi K hK hε
  have hh : h Y ≤ Z.H0 :=
    (H_le_entropy Y.law Y.value Y.side).trans_eq
      (entropy_eq_of_sameLaw Y.law Z.law Y.value Z.value same)
  have hu : Φ b Y-h Y ≤ E+ε := by
    change Φ b Y-h Y ≤ E+ε-(K-1)*(Z.H0-h Y) at h7
    linarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hh)]
  have first : Z.H0-h Y ≤ (d:ℝ)*(E+ε) := eq6_first hd' hδ h7
  have hE : 0 ≤ E := sub_nonneg.mpr (listEntropy_ge Z.bare.law Z.bare.value Z.bare.side b i0 hi)
  let W := fun n => tensor (wordMap b n) Y
  let u := fun n => h (W n)-h Y
  have hu0 : u 0 = 0 := by
    have he : h Y = h (W 0) := h_Iso (unitTensor Y (fun _ : Fin 1 => AddMonoidHom.id G) rfl)
    dsimp only [u]
    rw [← he,sub_self]
  have hnext (n : ℕ) : Φ b (W n) = h (W (n+1)) :=
    h_Iso (flattenTensor Y b (wordMap b n))
  have recstep (n : ℕ) (_ : n < d) : u (n+1) ≤ K*u n + E + (Fintype.card J:ℝ)^n*ε := by
    have hg := tensor_growth b Y K ε step (wordMap b n) (idWord i0 n)
      (wordId b i0 hi n) (wordComm b comm n)
    change Φ b (W n)-Φ b Y ≤ K*(h (W n)-h Y)+((Fintype.card (Word J n):ℝ)-1)*ε at hg
    rw [wordCard,Nat.cast_pow] at hg
    change h (W (n+1))-h Y ≤ K*(h (W n)-h Y)+E+(Fintype.card J:ℝ)^n*ε
    rw [← hnext]
    linarith
  letI : Nonempty J := ⟨i0⟩
  exact ⟨Y,same,first,eq6_iterate hd Fintype.card_pos hE hε.le u hu0 recstep⟩

#print axioms SlopesFinite.State.lemmaD
end
end SlopesFinite.State
