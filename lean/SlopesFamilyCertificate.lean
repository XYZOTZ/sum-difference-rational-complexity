import SlopesRationalExact
import SlopesRationalSeparation
namespace SlopesFinite.Worst
open DotLean.SlopeA Filter
noncomputable section
variable {k D : ℕ}

/-- Complete certified rational family for §9: literal least polynomial complexity and all
separation conditions. The lower threshold depends only on k,D. -/
theorem family_certificate (hk : 0<k) (hd : 0<D) :
    ∀ᶠ T : ℕ in atTop, complexity (r (k:=k) T) (s (k:=k) T D)=some D ∧
      Function.Injective (r (k:=k) T) ∧
      (∀ i : Fin k,r T i≠0 ∧ r T i≠1) ∧
      s (k:=k) T D≠0 ∧ s (k:=k) T D≠1 ∧ ∀ i : Fin k,s (k:=k) T D≠r T i := by
  filter_upwards [eventually_exact hk hd,eventually_ge_atTop 1] with T hex ht
  exact ⟨hex,coords_inj ht,coord_good ht,target_good hk ht hd⟩

theorem example_22_values : p 1 (0:Fin 2)=5 ∧ p 1 (1:Fin 2)=9 ∧
    s (k:=2) 1 2 = (212:ℚ)/2025 := by
  norm_num [p,step,displayed_target,Fin.sum_univ_two,r,Nat.factorial]

theorem example_22_complexity : complexity (r (k:=2) 1) (s (k:=2) 1 2)=some 2 := by
  apply complexity_of_base 1 (by decide)
  norm_num [base,Fin.prod_univ_two,p,step,Nat.factorial]

end
end SlopesFinite.Worst
