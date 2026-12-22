import SlopesRationalFamily
import S6Tests
import S8Limits
import SlopesA3Left

/-! Section 9: the original finite grid, written with zero-based coordinates.
No independence, numerator size, or characteristic-zero hypothesis is hidden
in the field argument: this construction is explicitly over the rationals. -/
namespace DotLean.WorstGrid
open Finset SlopesFinite DotComb.Slopes DotComb.GridEntropy
open scoped BigOperators
noncomputable section

abbrev Sample (m : ℕ) := Fin m × Fin m
def xy {m : ℕ} (v : Sample m) : ℚ × ℚ := (v.1.val,v.2.val)

/-- For the original denominator box, the target separates ALL m² points. -/
theorem grid_injective (t : ℚ) {m : ℕ} (hm : t.den = m) :
    Function.Injective (proj (some t) ∘ (xy : Sample m → ℚ×ℚ)) := by
  intro a b h
  have hq : (a.1.val:ℚ)+t*a.2.val = (b.1.val:ℚ)+t*b.2.val := h
  have hden : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  rw [← t.num_div_den] at hq
  field_simp at hq
  have cross : (t.den:ℤ)*((b.1.val:ℤ)-a.1.val) = t.num*((a.2.val:ℤ)-b.2.val) := by
    have eq : (t.den:ℚ)*((b.1.val:ℚ)-a.1.val) = (t.num:ℚ)*((a.2.val:ℚ)-b.2.val) := by linarith
    exact_mod_cast eq
  obtain ⟨u,v,bez⟩ := t.isCoprime_num_den
  let z : ℤ := (a.2.val:ℤ)-b.2.val
  have div : (t.den:ℤ) ∣ z := by
    refine ⟨u*((b.1.val:ℤ)-a.1.val)+v*z,?_⟩
    calc z = (u*t.num+v*(t.den:ℤ))*z := by rw [bez,one_mul]
         _ = _ := by dsimp [z] at *;linear_combination -u*cross
  have aa := a.2.isLt
  have bb := b.2.isLt
  have small : z.natAbs < (t.den:ℤ).natAbs := by
    simp only [Int.natAbs_natCast,hm]
    dsimp [z]
    omega
  have ez := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div small
  have second : a.2=b.2 := by apply Fin.ext; dsimp [z] at ez; omega
  have first : a.1=b.1 := by
    apply Fin.ext
    have r : (a.1.val:ℚ)+t*a.2.val = (b.1.val:ℚ)+t*b.2.val := h
    rw [second] at r
    exact_mod_cast add_right_cancel r
  exact Prod.ext first second

/-- A bounded linear integer numerator encodes every known direction. -/
theorem source_encode {k T : ℕ} (b : Option ℚ) (hb : b ∈ dirs (Worst.r (k:=k) T)) :
    ∃ a c q : ℕ, 0 < q ∧ 0 < a+c ∧ a+c ≤ DotComb.Worst.maxBound k T ∧
      ∀ x y : ℕ, proj b ((x:ℚ),(y:ℚ)) = ((a*x+c*y:ℕ):ℚ)/(q:ℚ) := by
  classical
  simp [dirs] at hb
  rcases hb with rfl|rfl|rfl|⟨i,rfl⟩
  · exact ⟨0,1,1,by decide,by decide,by simp [DotComb.Worst.maxBound]; omega,by simp [proj]⟩
  · exact ⟨1,0,1,by decide,by decide,by simp [DotComb.Worst.maxBound]; omega,by simp [proj]⟩
  · exact ⟨1,1,1,by decide,by decide,by simp [DotComb.Worst.maxBound],by simp [proj]⟩
  · let p := Worst.p T i
    have pp : 0 < p := by dsimp [p,Worst.p]; omega
    have bnd : p+1 ≤ DotComb.Worst.maxBound k T := by
      have h := Nat.mul_le_mul_right (Worst.step k T) (show i.val+1≤k by omega)
      dsimp [p,Worst.p,DotComb.Worst.maxBound,Worst.step] at *
      nlinarith
    refine ⟨p,1,p,pp,by omega,bnd,?_⟩
    intro x y
    change (x:ℚ)+(1/(p:ℚ))*(y:ℚ)=_
    push_cast
    field_simp

theorem known_card {k T m : ℕ} (b : Option ℚ) (hb : b ∈ dirs (Worst.r (k:=k) T)) :
    (support (proj b ∘ (xy : Sample m → ℚ×ℚ))).card ≤ DotComb.Worst.maxBound k T*m := by
  classical
  obtain ⟨a,c,q,_,hac,hab,eq⟩ := source_encode b hb
  let B := DotComb.Worst.maxBound k T
  let target : Finset ℚ := (range (B*m)).image (fun n : ℕ => (n:ℚ)/(q:ℚ))
  have sub : support (proj b ∘ (xy : Sample m → ℚ×ℚ)) ⊆ target := by
    intro z hz
    obtain ⟨v,rfl⟩ := (mem_support _ _).mp hz
    apply mem_image.mpr
    refine ⟨a*v.1.val+c*v.2.val,mem_range.mpr ?_,(eq v.1.val v.2.val).symm⟩
    have h1 := Nat.mul_le_mul_left a (show v.1.val+1 ≤ m from v.1.isLt)
    have h2 := Nat.mul_le_mul_left c (show v.2.val+1 ≤ m from v.2.isLt)
    have h3 := Nat.mul_le_mul_right m hab
    dsimp only [B]
    nlinarith
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

end
end DotLean.WorstGrid
