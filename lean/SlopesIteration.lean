import SlopesNearMin
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Exact numerical iteration in the final paragraph of §4. This module
accepts the one-step recurrence as a named hypothesis; bridging the
concrete word-array endomorphism sums to it is separate. -/
namespace SlopesFinite
open scoped BigOperators

theorem amplifier_lt_three (J : ℕ) (hJ : 0 < J) :
    (1 + 1 / (J:ℝ)) ^ J < 3 := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have ub : 1 + 1 / (J:ℝ) ≤ Real.exp (1 / (J:ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (1/(J:ℝ))
  have hp := pow_le_pow_left₀ (show 0 ≤ 1 + 1/(J:ℝ) by positivity) ub J
  rw [← Real.exp_nat_mul] at hp
  have e : (J:ℝ) * (1/(J:ℝ)) = 1 := by field_simp
  rw [e] at hp
  exact hp.trans_lt Real.exp_one_lt_three

/-- Numerical implication in (6) for every sequence satisfying the genuine
per-step error E + m^t eps, not a postulated closed-form bound. -/
theorem eq6_iterate {J m : ℕ} (hJ : 0 < J) (hm : 1 ≤ m)
    {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 ≤ ε) (u : ℕ → ℝ) (h0 : u 0 = 0)
    (step : ∀ t < J, u (t+1) ≤ (1+1/(J:ℝ))*u t + E + (m:ℝ)^t*ε) :
    u J ≤ 2*(J:ℝ)*(E+(m:ℝ)^J*ε) := by
  let K := 1 + 1/(J:ℝ)
  let B := E + (m:ℝ)^J*ε
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hrec (t) : (J:ℝ)*(K^(t+1)-1) = K*((J:ℝ)*(K^t-1))+1 := by
    rw [pow_succ]
    have e : (J:ℝ)*(K-1) = 1 := by dsimp [K]; field_simp; ring
    linarith only [e]
  have bound : ∀ t ≤ J, u t ≤ (J:ℝ)*(K^t-1)*B := by
    intro t
    induction t with
    | zero => intro _; simp [h0]
    | succ t ih =>
      intro ht
      have hlt : t < J := Nat.lt_of_succ_le ht
      have hp := pow_le_pow_right₀ hm' hlt.le
      have hstep : u (t+1) ≤ K * u t + B := by
        dsimp [B,K]
        linarith [step t hlt,mul_le_mul_of_nonneg_right hp hε]
      calc
        _ ≤ K*u t+B := hstep
        _ ≤ K*((J:ℝ)*(K^t-1)*B)+B :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hlt.le) hk) le_rfl
        _ = (J:ℝ)*(K^(t+1)-1)*B := by rw [hrec]; ring
  have hpow : K^J ≤ 3 := (amplifier_lt_three J hJ).le
  apply (bound J le_rfl).trans
  change (J:ℝ)*(K^J-1)*B ≤ 2*(J:ℝ)*B
  apply mul_le_mul_of_nonneg_right _ hb
  calc
    _ ≤ (J:ℝ)*2 := mul_le_mul_of_nonneg_left (by linarith) hj.le
    _ = _ := mul_comm _ _

#print axioms SlopesFinite.eq6_iterate
end SlopesFinite
