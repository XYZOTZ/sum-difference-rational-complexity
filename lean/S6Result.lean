import S6Polynomial
import S6Exponents

/-! Original (2) and both sides of (3). Constants are literal, and none
means no integral polynomial ratio exists, not an abstract oracle value. -/
set_option autoImplicit false
namespace DotComb.Slopes
open SlopesFinite DotLean.SlopeA
noncomputable section
variable {F : Type} [Field F] {k : ℕ}

def upperGap (k : ℕ) : Option ℕ → ℝ
  | none => 0
  | some d => 21*((k:ℝ)+1)/d

theorem finite_right (r : Fin k → F) (s : F) {d : ℕ} (h : complexity r s=some d) :
    2-sInf (EntExponents (dirs r) (dirs_nonempty r) s) ≤ 21*((k:ℝ)+1)/d ∧
    2-sInf (CardExponents (dirs r) (dirs_nonempty r) s) ≤ 21*((k:ℝ)+1)/d := by
  have z := complexity_some r s h
  have lo : BelowRatio r s d := by
    intro j hj jd
    apply (ratio_iff r s hj).2
    intro y;exact (not_le_of_gt jd) (z.2 j y)
  exact ⟨ent_gap r s d z.1.1 lo,card_gap r s d z.1.1 lo⟩

theorem infinite_exact (r : Fin k → F) (s : F) (h : complexity r s=none) :
    sInf (EntExponents (dirs r) (dirs_nonempty r) s)=2 ∧
    sInf (CardExponents (dirs r) (dirs_nonempty r) s)=2 := by
  have lo (d : ℕ) (hd : 0<d) : NoRatio r s d :=
    (ratio_iff r s hd).2 (fun hrep => (complexity_none r s).1 h ⟨d,hrep⟩)
  exact ⟨infinite_ent r s lo,infinite_card r s lo⟩

theorem A_right (r : Fin k → F) (s : F) :
    2-sInf (EntExponents (dirs r) (dirs_nonempty r) s) ≤ upperGap k (complexity r s) ∧
    2-sInf (CardExponents (dirs r) (dirs_nonempty r) s) ≤ upperGap k (complexity r s) := by
  cases h : complexity r s with
  | none => obtain ⟨a,b⟩:=infinite_exact r s h;simp [upperGap,a,b]
  | some d => exact finite_right r s h

theorem theoremA (r : Fin k → F) (s : F) :
    (lowerGap k (complexity r s) ≤ 2-sInf (EntExponents (dirs r) (dirs_nonempty r) s) ∧
      2-sInf (EntExponents (dirs r) (dirs_nonempty r) s) ≤ upperGap k (complexity r s)) ∧
    (lowerGap k (complexity r s) ≤ 2-sInf (CardExponents (dirs r) (dirs_nonempty r) s) ∧
      2-sInf (CardExponents (dirs r) (dirs_nonempty r) s) ≤ upperGap k (complexity r s)) := by
  classical
  have lo := A_left (dirs r) (dirs_nonempty r) r (by simp [dirs]) (by simp [dirs])
     (by simp [dirs]) (fun i => by simp [dirs]) s
  have hi := A_right r s
  exact ⟨⟨lo.1,hi.1⟩,lo.2,hi.2⟩

end
end DotComb.Slopes