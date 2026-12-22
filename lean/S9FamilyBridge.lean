import S9Variational
import SlopesRationalFamily
/-! Identifies the actual rational witness family in the limits, including
the special k=d=1 case; no free variable for its denominator is retained. -/
set_option autoImplicit false
namespace DotComb.Worst
open Finset Filter Topology SlopesFinite
noncomputable section
variable {k : ℕ}

theorem factor_eq (T : ℕ) (i : Fin k) : factor k i T=SlopesFinite.Worst.p T i := by
  unfold factor SlopesFinite.Worst.p SlopesFinite.Worst.step;ring

theorem mass_eq (k d T : ℕ) : mass k d T=SlopesFinite.Worst.M (k:=k) T d := by
  simp only [mass,SlopesFinite.Worst.M,factor_eq,Finset.prod_pow]

theorem genuine_rate (k d T : ℕ) :
    rate k d T =
    2*Real.log (SlopesFinite.Worst.M (k:=k) T d:ℝ)/
      (Real.log (SlopesFinite.Worst.M (k:=k) T d:ℝ)+Real.log (maxBound k T:ℝ)) := by
  rw [rate,mass_eq]

theorem family_limit (k d : ℕ) (hk : 0<k) :
    Tendsto (fun T : ℕ => 2*Real.log (SlopesFinite.Worst.M (k:=k) T d:ℝ)/
      (Real.log (SlopesFinite.Worst.M (k:=k) T d:ℝ)+Real.log (maxBound k T:ℝ))) atTop
      (𝓝 (2*((k:ℝ)*d)/((k:ℝ)*d+1))) := by
  simpa only [←mass_eq] using projection_limit k d hk

theorem regression_one : Tendsto (fun T : ℕ => 2*Real.log (SlopesFinite.Worst.M (k:=1) T 1:ℝ)/
      (Real.log (SlopesFinite.Worst.M (k:=1) T 1:ℝ)+Real.log (maxBound 1 T:ℝ))) atTop (𝓝 1) := by
  convert family_limit 1 1 (by decide) using 1; norm_num
end
end DotComb.Worst