import SlopesCardTransfer
import SlopesTheoremB

/-! Equation (3), the lower bound on the gap, with no analytic assumption.
The entropy and cardinal assertions share the same polynomial representation.
If no representation exists the lower bound is zero; we cover it as well. -/
namespace DotLean.SlopeA
open Finset ReuseEntropy SlopesFinite SlopesFinite.Polynomial
open scoped BigOperators
noncomputable section
variable {F : Type} [Field F] {k d : ℕ}

/-- The exact polynomial degree/height condition from (2), before evaluation. -/
def boundedPoly (P : MvPolynomial (Fin k) ℤ) (d : ℕ) : Prop :=
  P.totalDegree ≤ d ∧ ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d

/-- Original field-independent complexity witness; no coefficient-size bound
on the *image* in the field has been substituted for integral height. -/
def RepresentsAt (r : Fin k → F) (s : F) (d : ℕ) : Prop :=
  0 < d ∧ ∃ P Q : MvPolynomial (Fin k) ℤ, boundedPoly P d ∧ boundedPoly Q d ∧
    Q.eval₂ (Int.castRingHom F) r ≠ 0 ∧
    s = P.eval₂ (Int.castRingHom F) r / Q.eval₂ (Int.castRingHom F) r

theorem fieldB_from_theoremB (r : Fin k → F) (P Q : MvPolynomial (Fin k) ℤ)
    (hd : 0 < d) (hp : boundedPoly P d) (hq : boundedPoly Q d) : FieldB r P Q d := by
  intro Ω hf p x y N hx hy hi hr
  let a (i : Fin k) := AddMonoidHom.mulLeft (r i)
  have hc (i j : Fin k) (v : F) : a i (a j v) = a j (a i v) := by
    change r i*(r j*v)=r j*(r i*v)
    ring
  exact theoremB p x y a P Q hc hd hp.1 hq.1 hp.2 hq.2 N hx hy hi hr

/-- Works for every representing d, hence for the *least* representing d. -/
theorem A_left_of_rep (R : Finset (Option F)) (hR : R.Nonempty) (r : Fin k → F)
    (h0 : some (0:F) ∈ R) (h1 : some (1:F) ∈ R) (hInf : none ∈ R)
    (hr : ∀ i, some (r i) ∈ R) (s : F) (hrep : RepresentsAt r s d) :
    1/(5+360*((k:ℝ)+1)*(d:ℝ)) ≤ 2-sInf (EntExponents R hR s) ∧
    1/(5+360*((k:ℝ)+1)*(d:ℝ)) ≤ 2-sInf (CardExponents R hR s) := by
  obtain ⟨hd,P,Q,hp,hq,hne,eq⟩ := hrep
  exact left_both R hR r h0 h1 hInf hr P Q s d hne eq (fieldB_from_theoremB r P Q hd hp hq)

theorem trivial_entropy_two (R : Finset (Option F)) (hR : R.Nonempty)
    (h0 : some (0:F) ∈ R) (hInf : none ∈ R) (s : F) : EntBound R hR s 2 := by
  intro Ω hf p xy
  let x w := (xy w).1
  let y w := (xy w).2
  let V a := entropy p (proj a ∘ xy)
  let N := R.sup' hR V
  have hx : entropy p x ≤ N := by
    simpa only [x,N,V,proj,Function.comp_def,zero_mul,add_zero] using Finset.le_sup' V h0
  have hy : entropy p y ≤ N := Finset.le_sup' V hInf
  have he : entropy p (proj (some s) ∘ xy) ≤ entropy p (pair x y) :=
    Recover.obs_mono p (pair x y) (proj (some s) ∘ xy) (fun _ => ()) (by
      intro i j _ h
      exact congrArg (proj (some s)) h)
  have hh : entropy p (pair x y) ≤ entropy p x + entropy p y :=
    H_subadd p (conditioning p) x y (fun _ => ())
  change _ ≤ 2 * N
  linarith

/-- This is the D=∞ side of the left inequality, independent of height. -/
theorem zero_le_gaps (R : Finset (Option F)) (hR : R.Nonempty)
    (h0 : some (0:F) ∈ R) (hInf : none ∈ R) (s : F) :
    0 ≤ 2-sInf (EntExponents R hR s) ∧ 0 ≤ 2-sInf (CardExponents R hR s) := by
  have he := trivial_entropy_two R hR h0 hInf s
  have hc := entropy_to_card R hR s _ he
  have eb : BddBelow (EntExponents R hR s) := ⟨0,fun c h => ent_exponent_nonneg R hR s c h⟩
  have cb : BddBelow (CardExponents R hR s) := ⟨0,fun c h => card_exponent_nonneg R hR s c h⟩
  exact ⟨sub_nonneg.mpr (csInf_le eb he),sub_nonneg.mpr (csInf_le cb hc)⟩

/-- none = no rational representation; some D = the least positive degree/height. -/
def complexity (r : Fin k → F) (s : F) : Option ℕ := by
  classical
  exact if h : ∃ d, RepresentsAt r s d then some (Nat.find h) else none

theorem complexity_some (r : Fin k → F) (s : F) {d : ℕ} (h : complexity r s = some d) :
    RepresentsAt r s d ∧ ∀ e, RepresentsAt r s e → d ≤ e := by
  classical
  unfold complexity at h
  split at h
  next hh =>
    have e := Option.some.inj h
    rw [← e]
    exact ⟨Nat.find_spec hh,fun _ he => Nat.find_min' hh he⟩
  next => contradiction

theorem complexity_none (r : Fin k → F) (s : F) :
    complexity r s = none ↔ ¬ ∃ d, RepresentsAt r s d := by
  classical
  by_cases h : ∃ d, RepresentsAt r s d <;> simp [complexity,h]

def lowerGap (k : ℕ) : Option ℕ → ℝ
  | none => 0
  | some n => 1/(5+360*((k:ℝ)+1)*(n:ℝ))

/-- Left inequality (3) for both exponents, for all original rational
complexities, including ∞, with Theorem B and the entropy/card bridges proved. -/
theorem A_left (R : Finset (Option F)) (hR : R.Nonempty) (r : Fin k → F)
    (h0 : some (0:F) ∈ R) (h1 : some (1:F) ∈ R) (hInf : none ∈ R)
    (hr : ∀ i, some (r i) ∈ R) (s : F) :
    lowerGap k (complexity r s) ≤ 2-sInf (EntExponents R hR s) ∧
    lowerGap k (complexity r s) ≤ 2-sInf (CardExponents R hR s) := by
  cases h : complexity r s with
  | none => exact zero_le_gaps R hR h0 hInf s
  | some d => exact A_left_of_rep R hR r h0 h1 hInf hr s (complexity_some r s h).1

end
end DotLean.SlopeA
