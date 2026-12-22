import SlopesPolynomialCount
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas
namespace SlopesFinite.Worst
open scoped BigOperators
noncomputable section
variable {k : ℕ}

def step (k T : ℕ) := 2*k.factorial*T
def p (T : ℕ) (i : Fin k) := 1+(i.val+1)*step k T
def base (T : ℕ) := ∏ i : Fin k, p T i
def M (T d : ℕ) := ∏ i : Fin k, (p T i)^d
def omitOne (T d : ℕ) (i : Fin k) := ∏ j ∈ Finset.univ.erase i, (p T j)^d
def numerator (T d : ℕ) := 2*∑ i : Fin k, omitOne T d i
def r (T : ℕ) (i : Fin k) : ℚ := 1/(p T i:ℚ)
def s (T d : ℕ) : ℚ := (numerator (k:=k) T d:ℚ)/(M (k:=k) T d:ℚ)

theorem step_pos {T : ℕ} (ht : 0 < T) : 0 < step k T := by
  unfold step; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) ht

theorem p_large {T : ℕ} (ht : 0 < T) (i : Fin k) : 1 < p T i := by
  have h := Nat.mul_pos (Nat.succ_pos i.val) (step_pos (k:=k) ht)
  exact Nat.lt_add_of_pos_right h

theorem coprime_step (T : ℕ) (i : Fin k) : (p T i).Coprime (step k T) := by
  apply (Nat.add_coprime_iff_left (Nat.dvd_mul_left _ _)).mpr
  simp

theorem pairwise_aux (T : ℕ) {i j : Fin k} (hij : i < j) : (p T i).Coprime (p T j) := by
  let g := (p T i).gcd (p T j)
  have g1 : g ∣ p T i := Nat.gcd_dvd_left _ _
  have g2 : g ∣ p T j := Nat.gcd_dvd_right _ _
  have gc : g.Coprime (step k T) := Nat.Coprime.coprime_dvd_left g1 (coprime_step T i)
  have iv : i.val < j.val := hij
  have dif : p T j - p T i = (j.val-i.val)*step k T := by
    obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le iv.le
    simp [p,en,Nat.add_mul]
    omega
  have h := Nat.dvd_sub g2 g1
  rw [dif] at h
  have gD := gc.dvd_of_dvd_mul_right h
  have dF : j.val-i.val ∣ k.factorial := Nat.dvd_factorial (by omega) (by omega)
  have fS : k.factorial ∣ step k T := by unfold step; exact dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  exact gc.eq_one_of_dvd ((gD.trans dF).trans fS)

theorem pairwise (T : ℕ) (i j : Fin k) (hij : i ≠ j) : (p T i).Coprime (p T j) := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact pairwise_aux T h
  · exact (pairwise_aux T h).symm

theorem oddCoprime (T : ℕ) (i : Fin k) : (p T i).Coprime 2 := by
  apply Nat.Coprime.coprime_dvd_right _ (coprime_step T i)
  unfold step
  exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _

theorem omit_mul (T d : ℕ) (i : Fin k) : omitOne T d i * (p T i)^d = M (k:=k) T d :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ i)

theorem coprime_numerator (T d : ℕ) (hd : 0 < d) :
    (numerator (k:=k) T d).Coprime (M (k:=k) T d) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.mul_left (oddCoprime T i).symm
  let f := omitOne (k:=k) T d
  change (∑ j, f j).Coprime (p T i)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),Nat.add_comm]
  apply (Nat.add_coprime_iff_left ?_).mpr
  · apply Nat.coprime_prod_left_iff.mpr
    intro j hj
    exact Nat.Coprime.pow_left d (pairwise T j i (Finset.mem_erase.mp hj).1)
  · apply Finset.dvd_sum
    intro j hj
    change p T i ∣ ∏ m ∈ Finset.univ.erase j, (p T m)^d
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hi : p T i ∣ (p T i)^(n+1) := by rw [pow_succ]; exact Nat.dvd_mul_left _ _
    exact hi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm,Finset.mem_univ i⟩))

theorem M_pos (T d : ℕ) : 0 < M (k:=k) T d := by
  unfold M
  apply Finset.prod_pos
  intro i _
  apply pow_pos
  unfold p
  omega

theorem exact_denominator (T d : ℕ) (hd : 0 < d) : (s (k:=k) T d).den = M (k:=k) T d := by
  let N := numerator (k:=k) T d
  let D := M (k:=k) T d
  have hD : 0 < (D:ℤ) := by exact_mod_cast M_pos (k:=k) T d
  have h := Rat.den_div_eq_of_coprime (a:=(N:ℤ)) (b:=(D:ℤ)) hD (by simpa only [Int.natAbs_natCast] using coprime_numerator (k:=k) T d hd)
  change ((N:ℚ)/(D:ℚ)).den = D
  apply Int.ofNat_inj.mp
  simpa only [Int.cast_natCast] using h

theorem displayed_target (T d : ℕ) : s (k:=k) T d = 2*∑ i : Fin k, (r T i)^d := by
  let D := M (k:=k) T d
  have hD : (D:ℚ) ≠ 0 := by exact_mod_cast (M_pos (k:=k) T d).ne'
  change ((2*∑ i : Fin k, omitOne T d i : ℕ):ℚ) / (D:ℚ) = _
  rw [div_eq_iff hD]
  push_cast
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : (omitOne T d i:ℚ) * (p T i:ℚ)^d = (D:ℚ) := by exact_mod_cast omit_mul T d i
  have hp : (p T i:ℚ) ≠ 0 := by exact_mod_cast (show p T i ≠ 0 by unfold p;omega)
  rw [←h]
  unfold r
  rw [one_div, inv_pow]
  field_simp

end
end SlopesFinite.Worst
