import Mathlib
/-! §9: the actual limit along all natural T, rather than only a cofinal
subsequence. The integer factors are arbitrary positive affine functions. -/
set_option autoImplicit false
namespace DotComb.Worst
open Filter Finset Topology
noncomputable section

theorem log_affine_ratio (b c : ℝ) (hc : 0<c) :
    Tendsto (fun T : ℕ => Real.log (b+c*(T:ℝ))/Real.log (T:ℝ)) atTop (𝓝 1) := by
  have natUp : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have invT : Tendsto (fun T : ℕ => (T:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp natUp
  have inner : Tendsto (fun T : ℕ => b*(T:ℝ)⁻¹+c) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x:=b)).mul invT).add_const c
  have numer : Tendsto (fun T : ℕ => Real.log (b*(T:ℝ)⁻¹+c)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp inner
  have invlog : Tendsto (fun T : ℕ => (Real.log (T:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp natUp)
  have z : Tendsto (fun T : ℕ => 1+Real.log (b*(T:ℝ)⁻¹+c)*(Real.log (T:ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (numer.mul invlog)
  apply z.congr'
  have hpos : ∀ᶠ T : ℕ in atTop, 0<b*(T:ℝ)⁻¹+c := inner (Ioi_mem_nhds hc)
  filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with T hT hv
  have tp : 1 < (T:ℝ) := by exact_mod_cast (show 1<T by omega)
  have tp0 : 0 < (T:ℝ) := by linarith
  have lp := Real.log_pos tp
  have eq : b+c*(T:ℝ) = (T:ℝ)*(b*(T:ℝ)⁻¹+c) := by field_simp
  rw [eq,Real.log_mul tp0.ne' hv.ne']
  field_simp

def factor (k : ℕ) (i : Fin k) (T : ℕ) := 1+(2*(i.val+1)*k.factorial)*T
def mass (k d T : ℕ) := (∏ i : Fin k,factor k i T)^d
def maxBound (k T : ℕ) := 2+(2*k*k.factorial)*T

theorem factor_pos (k : ℕ) (i : Fin k) (T : ℕ) : 0<factor k i T := by simp [factor]

theorem log_mass (k d T : ℕ) :
    Real.log (mass k d T:ℝ)=(d:ℝ)*∑ i : Fin k,Real.log (factor k i T:ℝ) := by
  simp only [mass,Nat.cast_pow,Nat.cast_prod,Real.log_pow]
  rw [Real.log_prod (fun i _ => by exact_mod_cast (factor_pos k i T).ne')]

theorem log_mass_ratio (k d : ℕ) :
    Tendsto (fun T : ℕ => Real.log (mass k d T:ℝ)/Real.log (T:ℝ)) atTop (𝓝 ((k:ℝ)*d)) := by
  have one (i : Fin k) : Tendsto (fun T : ℕ => Real.log (factor k i T:ℝ)/Real.log (T:ℝ)) atTop (𝓝 1) := by
    simpa [factor] using log_affine_ratio 1 ((2*(i.val+1)*k.factorial:ℕ):ℝ) (by positivity)
  have sm : Tendsto (fun T : ℕ => ∑ i : Fin k, Real.log (factor k i T:ℝ)/Real.log (T:ℝ)) atTop (𝓝 (k:ℝ)) := by
    simpa using tendsto_finsetSum univ (fun i _ => one i)
  have z := (tendsto_const_nhds (x:=(d:ℝ))).mul sm
  convert z using 1
  · funext T;rw [log_mass,←Finset.sum_div];ring
  · ring_nf

theorem log_max_ratio (k : ℕ) (hk : 0<k) :
    Tendsto (fun T : ℕ => Real.log (maxBound k T:ℝ)/Real.log (T:ℝ)) atTop (𝓝 1) := by
  simpa [maxBound] using log_affine_ratio 2 ((2*k*k.factorial:ℕ):ℝ) (by positivity)

theorem projection_limit (k d : ℕ) (hk : 0<k) :
    Tendsto (fun T : ℕ => 2*Real.log (mass k d T:ℝ) /
      (Real.log (mass k d T:ℝ)+Real.log (maxBound k T:ℝ))) atTop
      (𝓝 (2*((k:ℝ)*d)/((k:ℝ)*d+1))) := by
  have lm := log_mass_ratio k d
  have lm' := log_max_ratio k hk
  have z := ((tendsto_const_nhds (x:=(2:ℝ))).mul lm).div (lm.add lm') (by positivity : (k:ℝ)*d+1 ≠ 0)
  apply z.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with T ht
  have pos : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast (show 1<T by omega))
  dsimp
  rw [←add_div]
  field_simp

end
end DotComb.Worst