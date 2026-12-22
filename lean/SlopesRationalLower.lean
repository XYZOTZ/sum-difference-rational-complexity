import SlopesRationalScaling
namespace SlopesFinite.Worst
open scoped BigOperators
noncomputable section
variable {k : ℕ}

theorem rat_den_le {s : ℚ} (a b : ℤ) (hb : b ≠ 0) (hs : s=(a:ℚ)/(b:ℚ)) :
    (s.den:ℚ) ≤ |(b:ℚ)| := by
  have dv : (s.den:ℤ) ∣ b := by rw [hs,←Rat.divInt_eq_div];exact Rat.den_dvd _ _
  have dv' : s.den ∣ b.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) dv'
  exact_mod_cast (by simpa only [Int.natCast_natAbs] using
    (show (s.den:ℤ) ≤ (b.natAbs:ℤ) by exact_mod_cast h) : (s.den:ℤ) ≤ |b|)

theorem base_pos (T : ℕ) : 0 < base (k:=k) T := by
  apply Finset.prod_pos;intro i _;unfold p;omega

theorem M_eq (T D : ℕ) : M (k:=k) T D=(base (k:=k) T)^D :=
  Finset.prod_pow _ _ _

theorem r_small (T : ℕ) (i : Fin k) : |r T i|≤1 := by
  have h : (1:ℚ) ≤ p T i := by exact_mod_cast (show 1≤p T i by unfold p;omega)
  unfold r;rw [abs_of_nonneg (by positivity)];exact (div_le_one (by positivity)).2 h

theorem lower_degree (T D d : ℕ) (hd : 0 < D)
    (big : 2^D*(k+1)^D < base (k:=k) T)
    (P Q : MvPolynomial (Fin k) ℤ) (hP : P.totalDegree≤d) (hQ : Q.totalDegree≤d)
    (hc : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs≤2^d)
    (hq : Q.eval₂ (Int.castRingHom ℚ) (r T) ≠ 0)
    (rep : s (k:=k) T D = P.eval₂ (Int.castRingHom ℚ) (r T)/Q.eval₂ (Int.castRingHom ℚ) (r T)) :
    D≤d := by
  by_contra! lt
  let B := base (k:=k) T
  have bpos : (0:ℚ)<B := by exact_mod_cast base_pos (k:=k) T
  have nonneg : 0≤(B:ℚ)^d := by positivity
  obtain ⟨a,ha⟩ := scaled_family T P hP
  obtain ⟨b,hb⟩ := scaled_family T Q hQ
  have hb' : (b:ℚ) ≠ 0 := by rw [← hb];exact mul_ne_zero (pow_ne_zero _ bpos.ne') hq
  have hbb : b ≠ 0 := by exact_mod_cast hb'
  have hform : s (k:=k) T D=(a:ℚ)/(b:ℚ) := by
    rw [rep, ← ha,←hb];exact (mul_div_mul_left _ _ (pow_ne_zero _ bpos.ne')).symm
  have he := rat_den_le a b hbb hform
  rw [exact_denominator T D hd,M_eq, Nat.cast_pow,← hb,abs_mul,abs_of_nonneg nonneg] at he
  have bound := eval_abs_bound (r (k:=k) T) (r_small T) Q hQ hc
  have cap : (2:ℚ)^d*(k+1:ℚ)^d < B := by
    have h1 := Nat.pow_le_pow_right (by decide : 0<2) lt.le
    have h2 := Nat.pow_le_pow_right (Nat.succ_pos k) lt.le
    exact_mod_cast (lt_of_le_of_lt (Nat.mul_le_mul h1 h2) big)
  have hab : (B:ℚ)^D ≤ (B:ℚ)^d*(2^d*(k+1:ℚ)^d) := he.trans (mul_le_mul_of_nonneg_left bound nonneg)
  have small : (B:ℚ)^d*(2^d*(k+1:ℚ)^d) < (B:ℚ)^(d+1) := by
    rw [pow_succ];exact mul_lt_mul_of_pos_left cap (pow_pos bpos _)
  have b1 : (1:ℚ)≤B := by exact_mod_cast (base_pos (k:=k) T)
  exact (not_lt_of_ge (pow_le_pow_right₀ b1 lt)) (hab.trans_lt small)

theorem big_base {T k : ℕ} (hk : 0<k) : T < base (k:=k) T := by
  let i : Fin k := ⟨0,hk⟩
  have htstep : T ≤ step k T := by
    unfold step;exact Nat.le_mul_of_pos_left T (Nat.mul_pos (by decide) (Nat.factorial_pos k))
  have pp : T < p T i := by simp only [i,p,zero_add,one_mul];omega
  have ppdiv : p T i ∣ base T := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact pp.trans_le (Nat.le_of_dvd (base_pos T) ppdiv)

end
end SlopesFinite.Worst
