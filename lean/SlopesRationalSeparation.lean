import SlopesRationalLower
namespace SlopesFinite.Worst
open scoped BigOperators
noncomputable section
variable {k : ℕ}

theorem r_den (T : ℕ) (i : Fin k) : (r T i).den=p T i := by
  have hp : 0<(p T i:ℤ) := by exact_mod_cast (show 0<p T i by unfold p;omega)
  have h := Rat.den_div_eq_of_coprime (a:=1) (b:=(p T i:ℤ)) hp (by simp)
  apply Int.ofNat_inj.mp
  simpa only [r,Int.cast_one,Int.cast_natCast] using h

theorem coords_inj {T : ℕ} (ht : 0<T) : Function.Injective (r (k:=k) T) := by
  intro i j h;by_contra hij
  have he := congrArg Rat.den h
  rw [r_den,r_den] at he
  have hc := pairwise T i j hij
  rw [he] at hc
  exact (Nat.ne_of_gt (p_large ht j)) (by simpa using hc)

theorem coord_good {T : ℕ} (ht : 0<T) (i : Fin k) : r T i ≠ 0 ∧ r T i ≠ 1 := by
  constructor <;> intro h <;> have e := congrArg Rat.den h <;> rw [r_den] at e <;>
    exact (Nat.ne_of_gt (p_large ht i)) (by simpa using e)

theorem p_le_base (T : ℕ) (i : Fin k) : p T i ≤ base (k:=k) T :=
  Nat.le_of_dvd (base_pos T) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem base_lt_if_two {T : ℕ} (ht : 0<T) (hk : 1<k) (i : Fin k) : p T i < base (k:=k) T := by
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨j, hj⟩ := exists_ne i
  let a := ∏ l ∈ Finset.univ.erase i, p T l
  have e : a*p T i = base (k:=k) T := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have ap : 0<a := by
    apply Finset.prod_pos;intro l _;exact (p_large ht l).trans' (by decide)
  have dv : p T j ∣ a := Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  have a2 := (p_large ht j).trans_le (Nat.le_of_dvd ap dv)
  rw [← e]
  simpa using (Nat.mul_lt_mul_of_pos_right a2 (by have := p_large ht i; omega))

theorem target_good {T D : ℕ} (hk : 0<k) (ht : 0<T) (hd : 0<D) :
    s (k:=k) T D ≠ 0 ∧ s (k:=k) T D ≠ 1 ∧ ∀ i : Fin k, s (k:=k) T D ≠ r T i := by
  let B := base (k:=k) T
  have bbig : 1 < B := (p_large ht (⟨0,hk⟩ : Fin k)).trans_le (p_le_base _ _)
  have bm : B ≤ M (k:=k) T D := by
    rw [M_eq];simpa [B] using (Nat.pow_le_pow_right (by omega : 0<B) hd)
  have m1 : 1<M (k:=k) T D := bbig.trans_le bm
  constructor
  · intro eq;have e := congrArg Rat.den eq;rw [exact_denominator T D hd] at e
    exact m1.ne' (by simpa using e)
  constructor
  · intro eq;have e := congrArg Rat.den eq;rw [exact_denominator T D hd] at e
    exact m1.ne' (by simpa using e)
  intro i eq
  have e := congrArg Rat.den eq
  rw [exact_denominator T D hd,r_den] at e
  by_cases k2 : 1<k
  · exact ((base_lt_if_two ht k2 i).trans_le bm).ne' e
  by_cases d2 : 1<D
  · have hbig : B < B^2 := by nlinarith
    have hpow : B^2 ≤ M (k:=k) T D := by rw [M_eq];exact Nat.pow_le_pow_right (by omega) d2
    exact ((p_le_base _ i).trans_lt (hbig.trans_le hpow)).ne' e
  have ek : k=1 := by omega
  have ed : D=1 := by omega
  subst k;subst D
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  rw [displayed_target] at eq
  simp only [Fin.sum_univ_one,pow_one] at eq
  exact (coord_good ht (0:Fin 1)).1 (by linarith)

end
end SlopesFinite.Worst
