import S6Result
import SlopesA3Left

/-! Explicit constants in the two different order statements. The result for
one configuration uses (3). The smaller upper constant 2/(kD) applies only
to the infimum over rational configurations of exact complexity, via (17). -/
namespace DotLean.OrderAudit
open SlopesFinite DotComb.Slopes DotLean.SlopeA
noncomputable section

theorem pointwise_constants {k d : ℕ} (hd : 0 < d) :
    1 / ((5+360*((k:ℝ)+1))*(d:ℝ)) ≤ 1/(5+360*((k:ℝ)+1)*(d:ℝ)) := by
  apply one_div_le_one_div_of_le (by positivity)
  have dd : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by omega)
  nlinarith

/-- For fixed slope count, the gap for *each* finite-complexity configuration
is between explicit positive constants times 1/D, for either least exponent. -/
theorem fixed_k {F : Type} [Field F] {k d : ℕ} (r : Fin k → F) (s : F)
    (hd : complexity r s = some d) :
    (1/((5+360*((k:ℝ)+1))*(d:ℝ)) ≤ 2-sInf (EntExponents (dirs r) (dirs_nonempty _) s) ∧
      2-sInf (EntExponents (dirs r) (dirs_nonempty _) s) ≤ 21*((k:ℝ)+1)/(d:ℝ)) ∧
    (1/((5+360*((k:ℝ)+1))*(d:ℝ)) ≤ 2-sInf (CardExponents (dirs r) (dirs_nonempty _) s) ∧
      2-sInf (CardExponents (dirs r) (dirs_nonempty _) s) ≤ 21*((k:ℝ)+1)/(d:ℝ)) := by
  obtain ⟨ep,cp⟩ := theoremA r s
  rw [hd] at ep cp
  have hh := (complexity_some r s hd).1.1
  exact ⟨⟨(pointwise_constants (k:=k) hh).trans ep.1,ep.2⟩,
         ⟨(pointwise_constants (k:=k) hh).trans cp.1,cp.2⟩⟩

/-- If a quantity satisfies exactly the two bounds (17) then 1/725 and 2
are valid *absolute* constants in its 1/(kD) comparison for k,D≥1. -/
theorem absolute_order_of_17 {k d : ℕ} (hk : 0<k) (hd : 0<d) {a : ℝ}
    (lo : 1/(5+360*((k:ℝ)+1)*(d:ℝ)) ≤ a)
    (hi : a ≤ 2/((k:ℝ)*(d:ℝ)+1)) :
    1/(725*((k:ℝ)*(d:ℝ))) ≤ a ∧ a ≤ 2/((k:ℝ)*(d:ℝ)) := by
  have x : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have y : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by omega)
  have xy : 0 < (k:ℝ)*(d:ℝ) := by positivity
  have xy' := mul_nonneg (sub_nonneg.mpr x) (le_trans (by norm_num : (0:ℝ)≤1) y)
  refine ⟨(one_div_le_one_div_of_le (by positivity) ?_).trans lo,
     hi.trans ((div_le_div_iff₀ (by positivity : (0:ℝ)<k*d+1) xy).mpr (by nlinarith))⟩
  nlinarith

/-- 1/725 is the largest universal numerator derivable by normalizing the
left-hand *formula* of (17) alone; not an optimality claim for true exponents. -/
theorem best_uniform_lower_formula (c : ℝ)
    (h : ∀ k d : ℕ, 0<k → 0<d → c/((k:ℝ)*(d:ℝ)) ≤
          1/(5+360*((k:ℝ)+1)*(d:ℝ))) : c ≤ 1/725 := by
  simpa only [Nat.cast_one,one_mul,div_one] using
    (show c/(1*1:ℝ) ≤ 1/725 by convert h 1 1 (by decide) (by decide) using 1 <;> norm_num)

end
end DotLean.OrderAudit
