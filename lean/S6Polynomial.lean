import S6Limits
/-! Literal equivalence of integer-polynomial definition (2) and ratios of
the polynomial-image boxes. Coefficient heights are measured in Z, not F. -/
set_option autoImplicit false
namespace DotComb.Slopes
open Finset DotLean.SlopeA
noncomputable section
variable {F : Type} [Field F] {k d : ℕ}

def expo (v : Exp k d) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm v.val

theorem expo_coe (v : Exp k d) (i : Fin k) : expo v i = v.val i := by simp [expo]

theorem expo_inj : Function.Injective (@expo k d) := fun _ _ e =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective e)

def asPoly (c : Exp k d → Coeff d) : MvPolynomial (Fin k) ℤ :=
  ∑ v, MvPolynomial.monomial (expo v) (c v).val

theorem poly_at (c : Exp k d → Coeff d) (v : Exp k d) :
    MvPolynomial.coeff (expo v) (asPoly c) = (c v).val := by
  classical simp [asPoly,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,expo_inj.eq_iff]

theorem poly_out (c : Exp k d → Coeff d) (e : Fin k →₀ ℕ) (h : ∀ v : Exp k d,expo v≠e) :
    MvPolynomial.coeff e (asPoly c) = 0 := by
  classical simp [asPoly,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,h]

theorem poly_bound (c : Exp k d → Coeff d) : boundedPoly (asPoly c) d := by
  classical
  constructor
  · apply (MvPolynomial.totalDegree_finsetSum _ _).trans;apply Finset.sup_le;intro v _
    apply (MvPolynomial.totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa only [id_eq,expo_coe] using v.property
  · intro e he
    by_cases eq : ∃ v : Exp k d,expo v=e
    · obtain ⟨v,rfl⟩ := eq
      rw [poly_at,←Nat.cast_le (α:=ℤ),Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat]
      exact abs_le.mpr (c v).property
    · push Not at eq
      exact (MvPolynomial.mem_support_iff.mp he (poly_out c e eq)).elim

theorem poly_eval (r : Fin k → F) (c : Exp k d → Coeff d) :
    (asPoly c).eval₂ (Int.castRingHom F) r=evaluate r c := by
  classical
  simp only [asPoly,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_monomial,evaluate]
  apply sum_congr rfl;intro e _
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [monomial,expo_coe]

theorem coeff_cap (P : MvPolynomial (Fin k) ℤ) (hp : boundedPoly P d) (e : Fin k →₀ ℕ) :
    |MvPolynomial.coeff e P| ≤ (2:ℤ)^d := by
  classical
  by_cases hz : e ∈ P.support
  · have h := hp.2 e hz
    exact_mod_cast (by simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using
      (show ((MvPolynomial.coeff e P).natAbs:ℤ) ≤ ((2^d:ℕ):ℤ) by exact_mod_cast h) : |MvPolynomial.coeff e P| ≤ (2:ℤ)^d)
  · rw [not_iff_not.mpr MvPolynomial.mem_support_iff] at hz
    simp [not_ne_iff.mp hz]

def ofPoly (P : MvPolynomial (Fin k) ℤ) (hp : boundedPoly P d) (e : Exp k d) : Coeff d :=
  ⟨MvPolynomial.coeff (expo e) P,abs_le.mp (coeff_cap P hp _)⟩

theorem poly_inverse (P : MvPolynomial (Fin k) ℤ) (hp : boundedPoly P d) :
    asPoly (ofPoly P hp)=P := by
  classical
  ext e
  by_cases hex : ∃ v : Exp k d,expo v=e
  · obtain ⟨v,rfl⟩:=hex;exact poly_at _ _
  · push Not at hex
    rw [poly_out _ _ hex]
    by_contra h
    have hm : e∈P.support := MvPolynomial.mem_support_iff.mpr (Ne.symm h)
    have bound := (MvPolynomial.le_totalDegree hm).trans hp.1
    rw [Finsupp.sum_fintype _ _ (by simp)] at bound
    let v : Exp k d := ⟨fun i => e i,bound⟩
    apply hex v
    ext i;exact expo_coe v i

theorem in_box_iff_poly (r : Fin k → F) (x : F) :
    x∈box r d ↔ ∃ P : MvPolynomial (Fin k) ℤ,boundedPoly P d ∧ P.eval₂ (Int.castRingHom F) r=x := by
  constructor
  · intro hx;obtain ⟨c,hc⟩:=(mem_box r x).1 hx
    exact ⟨asPoly c,poly_bound c,(poly_eval r c).trans hc⟩
  · rintro ⟨P,hp,e⟩
    apply (mem_box r x).2;refine ⟨ofPoly P hp,?_⟩
    rw [←poly_eval,poly_inverse P hp,e]

theorem ratio_iff (r : Fin k → F) (s : F) (hd : 0<d) :
    NoRatio r s d ↔ ¬RepresentsAt r s d := by
  constructor
  · intro h; rintro ⟨_,P,Q,p,q,hn,eqn⟩
    exact h _ ((in_box_iff_poly r _).2 ⟨P,p,rfl⟩) _ ((in_box_iff_poly r _).2 ⟨Q,q,rfl⟩) hn eqn
  · intro h u hu v hv hn e
    obtain ⟨P,hp,ep⟩ := (in_box_iff_poly r _).1 hu
    obtain ⟨Q,hq,eq⟩ := (in_box_iff_poly r _).1 hv
    exact h ⟨hd,P,Q,hp,hq,by rwa [eq],by rwa [ep,eq]⟩
end
end DotComb.Slopes