import SlopesAuxLaw
import Mathlib
/-! Uniform Law and sharp support bound shared between S5 and S6. -/
set_option autoImplicit false
namespace DotComb.GridEntropy
open ReuseEntropy SlopesFinite Finset
noncomputable section
variable {A B : Type} [Fintype A]

def uniformLaw (α : Type) [Fintype α] [Nonempty α] : Law α where
  wt := fun _ => 1/(Fintype.card α:ℝ)
  pos := by intro _; positivity
  total := by simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card α ≠ 0)]

theorem uniform_injective [Nonempty A] (x : A → B) (hx : Function.Injective x) :
    entropy (uniformLaw A) x = Real.log (Fintype.card A : ℝ) := by
  classical
  have fib (a : A) : fiber (uniformLaw A) x (x a) = 1/(Fintype.card A:ℝ) := by
    simp [fiber,uniformLaw,hx.eq_iff]
  unfold entropy H
  simp only [cp_unit,fib]
  simp only [uniformLaw,one_div,Real.log_inv,neg_mul_neg]
  rw [sum_const,card_univ,nsmul_eq_mul]
  have pos : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem entropy_support (p : Law A) (x : A → B) : entropy p x ≤ Real.log ((support x).card : ℝ) := by
  classical
  have ne : Nonempty A := by
    by_contra hn
    haveI : IsEmpty A := not_nonempty_iff.mp hn
    have h := p.total
    simp at h
  let S := support x
  let n : ℝ := S.card
  have hsup (w : A) : x w∈S := (mem_support _ _).2 ⟨w,rfl⟩
  have hne : S.Nonempty := ⟨_,hsup (Classical.choice ne)⟩
  have hp : 0<n := by dsimp [n];exact_mod_cast card_pos.mpr hne
  let mass := fiber p x
  have wt (b : B) (hb : b∈S) : 0 < mass b := by
    obtain ⟨w,rfl⟩ := (mem_support _ _).1 hb
    exact fiber_pos _ _ _
  have norm : (∑ b ∈ S,mass b) = 1 := by
    have eq := sum_by_cell p x S hsup (fun _ => (1:ℝ))
    simpa [mass,p.total] using eq.symm
  have one (b : B) (hb : b∈S) :
      mass b * (-Real.log (mass b)) ≤ mass b * Real.log n + (1/n - mass b) := by
    have hz := wt b hb
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(n*mass b))) hz.le
    rw [Real.log_div (by norm_num) (mul_ne_zero hp.ne' hz.ne'),Real.log_one,
        Real.log_mul hp.ne' hz.ne'] at h
    have eq : mass b*(1/(n*mass b)-1) = 1/n-mass b := by field_simp
    linarith [eq]
  calc entropy p x = ∑ b ∈ S,mass b * (-Real.log (mass b)) := by
        unfold entropy H; simp only [cp_unit,neg_mul,mul_neg]
        simpa [mass] using sum_by_cell p x S hsup (fun b => -Real.log (mass b))
       _ ≤ ∑ b ∈ S,(mass b * Real.log n + (1/n-mass b)) := sum_le_sum one
       _ = Real.log n := by rw [sum_add_distrib,sum_sub_distrib,←sum_mul,norm]; simp only [one_mul,sum_const,nsmul_eq_mul];change Real.log n + (n*(1/n)-1)=Real.log n;field_simp;ring

theorem entropy_nonnegative (p : Law A) (x : A → B) : 0 ≤ entropy p x := by
  classical
  unfold entropy H
  apply sum_nonneg
  intro w _
  rw [cp_unit,neg_mul]
  apply neg_nonneg.mpr
  apply mul_nonpos_of_nonneg_of_nonpos (p.pos w).le
  apply Real.log_nonpos (fiber_pos p x w).le
  rw [←p.total];apply sum_le_sum
  intro v _; split <;> first | exact le_rfl | exact (p.pos v).le

end
end DotComb.GridEntropy
