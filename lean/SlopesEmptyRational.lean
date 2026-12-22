import SlopesA3Closed
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
namespace SlopesFinite.Worst
open DotLean.SlopeA
noncomputable section

theorem empty_vars_C (P : MvPolynomial (Fin 0) ℤ) : P=MvPolynomial.C (MvPolynomial.coeff 0 P) := by
  ext e
  have hz : e=0 := Subsingleton.elim _ _
  subst e;simp only [MvPolynomial.coeff_C,if_true]

theorem empty_vars_height (a : ℤ) (d : ℕ) :
    boundedPoly (MvPolynomial.C a : MvPolynomial (Fin 0) ℤ) d ↔ a.natAbs≤2^d := by
  classical
  rw [boundedPoly]
  constructor
  · intro ⟨_,h⟩
    by_cases hz : a=0
    · simp [hz]
    · have e : (0:Fin 0 →₀ ℕ)∈(MvPolynomial.C a : MvPolynomial (Fin 0) ℤ).support :=
        MvPolynomial.mem_support_iff.mpr (by simpa only [MvPolynomial.coeff_C,if_true] using hz)
      simpa only [MvPolynomial.coeff_C,if_true] using h 0 e
  · intro h;refine ⟨by rw [MvPolynomial.totalDegree_C];omega,?_⟩
    intro e _
    have hz : e=0 := Subsingleton.elim _ _
    subst e;simpa only [MvPolynomial.coeff_C,if_true] using h

theorem reduced_height_iff (r0 : Fin 0 → ℚ) (s : ℚ) (d : ℕ) :
    RepresentsAt r0 s d ↔ 0<d ∧ s.num.natAbs≤2^d ∧ s.den≤2^d := by
  constructor
  · rintro ⟨hd,P,Q,hP,hQ,hne,hr⟩
    let a := MvPolynomial.coeff 0 P
    let b := MvPolynomial.coeff 0 Q
    have ep : P=MvPolynomial.C a := empty_vars_C P
    have eq : Q=MvPolynomial.C b := empty_vars_C Q
    rw [ep] at hP;rw [eq] at hQ
    rw [ep,eq] at hr
    rw [eq] at hne
    simp only [MvPolynomial.eval₂_C] at hr hne
    change s=(a:ℚ)/(b:ℚ) at hr
    change (b:ℚ)≠0 at hne
    have b0 : b≠0 := by exact_mod_cast hne
    rw [←Rat.divInt_eq_div] at hr
    have ha := (empty_vars_height a d).mp hP
    have hb := (empty_vars_height b d).mp hQ
    have dv := Rat.den_dvd a b
    have dv' : s.den ∣ b.natAbs := by
      rw [hr];simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
    refine ⟨hd,?_,(Nat.le_of_dvd (Int.natAbs_pos.mpr b0) dv').trans hb⟩
    by_cases a0 : a=0
    · rw [hr,Rat.divInt_eq_div,a0];simp
    · have v : s.num ∣ a := by rw [hr];exact Rat.num_dvd a b0
      exact (Nat.le_of_dvd (Int.natAbs_pos.mpr a0) (Int.natAbs_dvd_natAbs.mpr v)).trans ha
  · rintro ⟨hd,ha,hb⟩
    refine ⟨hd, MvPolynomial.C s.num, MvPolynomial.C (s.den:ℤ), (empty_vars_height _ d).mpr ha,
        (empty_vars_height _ d).mpr (by simpa only [Int.natAbs_natCast] using hb),?_,?_⟩
    · rw [MvPolynomial.eval₂_C]
      change ((s.den:ℤ):ℚ)≠0
      exact_mod_cast s.den_ne_zero
    · rw [MvPolynomial.eval₂_C,MvPolynomial.eval₂_C]
      change s=(s.num:ℚ)/((s.den:ℤ):ℚ)
      simpa only [Int.cast_natCast] using (Rat.num_div_den s).symm

/-- Includes the “no extra direction beyond 0,1,∞” special case of §1 without any
choice of numerator or denominator other than the genuinely reduced fraction. -/
theorem empty_complexity_iff (r0 : Fin 0 → ℚ) (s : ℚ) (d : ℕ) :
    complexity r0 s=some d ↔
      IsLeast {e:ℕ|0<e ∧ s.num.natAbs≤2^e ∧ s.den≤2^e} d := by
  classical
  constructor
  · intro h
    obtain ⟨hr,hl⟩ := complexity_some r0 s h
    exact ⟨(reduced_height_iff r0 s d).mp hr,fun e he =>hl e ((reduced_height_iff r0 s e).mpr he)⟩
  · intro h
    have ex : ∃ e, RepresentsAt r0 s e := ⟨d,(reduced_height_iff r0 s d).mpr h.1⟩
    have eqn := le_antisymm (Nat.find_min' ex ((reduced_height_iff r0 s d).mpr h.1))
        (h.2 ((reduced_height_iff r0 s _).mp (Nat.find_spec ex)))
    simp [complexity,ex,eqn]


/-- Explicit positive-integer normalization of the manuscript's inverse-log example. -/
theorem empty_complexity_formula (r0 : Fin 0 → ℚ) (s : ℚ) :
    complexity r0 s = some (max 1 (Nat.clog 2 (max s.num.natAbs s.den))) := by
  let H := max s.num.natAbs s.den
  let q := Nat.clog 2 H
  apply (empty_complexity_iff _ _ _).mpr
  have height : H ≤ 2^(max 1 q) := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp (le_max_right 1 q)
  constructor
  · exact ⟨(le_max_left 1 q), (le_max_left s.num.natAbs s.den).trans height,
        (le_max_right s.num.natAbs s.den).trans height⟩
  · intro e he
    exact max_le he.1 ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (max_le he.2.1 he.2.2))

end
end SlopesFinite.Worst
