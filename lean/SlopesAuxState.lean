import SlopesAuxLaw
import SlopesListBudget
import SlopesArrayEq9
import SlopesNearMin
/-! Fiberwise same-marginal auxiliary states. No entropy hypothesis is carried
in a State: it contains only a finite support, its law, and two observations. -/
namespace SlopesFinite
open ReuseEntropy
open scoped BigOperators
noncomputable section

structure State (G : Type) where
  Ω : Type
  finite : Fintype Ω
  S : Type
  law : @Law Ω finite
  value : Ω → G
  side : Ω → S

namespace State
variable {G J : Type} [AddCommGroup G] [Fintype J] [DecidableEq J]
attribute [local instance] State.finite
def h (Y : State G) := H Y.law Y.value Y.side
def H0 (Y : State G) := entropy Y.law Y.value
def Φ (b : J → G →+ G) (Y : State G) := listEntropy Y.law Y.value Y.side b
def same (Y Z : State G) := SameLaw Y.law Z.law Y.value Z.value
def bare (Y : State G) : State G :=
  ⟨Y.Ω,Y.finite,Unit,Y.law,Y.value,fun _ => ()⟩

def refine (a : G →+ G) (U Y : State G) : State G where
  Ω := U.Ω × Y.Ω
  finite := inferInstance
  S := (U.S × Y.S) × G
  law := IndependentBlocks.prod U.law Y.law
  value := fun w => Y.value w.2
  side := fun w => ((U.side w.1,Y.side w.2), U.value w.1 + a (Y.value w.2))

def sum (a : G →+ G) (U Y : State G) : State G where
  Ω := U.Ω × Y.Ω
  finite := inferInstance
  S := U.S × Y.S
  law := IndependentBlocks.prod U.law Y.law
  value := fun w => U.value w.1 + a (Y.value w.2)
  side := IndependentBlocks.split U.side Y.side

theorem same_refine (a : G →+ G) (U Y : State G) : (refine a U Y).same Y :=
  sameLaw_right U.law Y.law Y.value

theorem eq9_concrete (b : J → G →+ G) (a : G →+ G)
    (comm : ∀ i x, b i (a x) = a (b i x)) (U Y : State G) :
    Φ b (refine a U Y) ≤ Φ b U + Φ b Y - Φ b (sum a U Y) :=
  IndependentBlocks.eq9_phi U.law Y.law U.value Y.value U.side Y.side b a comm

theorem single_concrete (a : G →+ G) (U Y : State G) :
    h Y - h (refine a U Y) = h (sum a U Y) - h U := by
  have he := IndependentBlocks.eq9_affine U.law Y.law U.value Y.value a U.side Y.side
  change H Y.law Y.value Y.side - _ = _ - H U.law U.value U.side
  change _ - H (IndependentBlocks.prod U.law Y.law) (fun w => Y.value w.2)
    (pair (IndependentBlocks.split U.side Y.side) (fun w => U.value w.1 + a (Y.value w.2))) =
      H (IndependentBlocks.prod U.law Y.law) (fun w => U.value w.1 + a (Y.value w.2))
        (IndependentBlocks.split U.side Y.side) - _
  linarith

/-- (7), uniform (8), and the all-U version of (10): one and the same
finite auxiliary state works for every independent U and commuting a.
Some auxiliary state exists even without an attained minimizer. -/
theorem eq7_8_10 (Z : State G) (b : J → G →+ G) (i : J) (hi : b i = AddMonoidHom.id G)
    (K : ℝ) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : State G, Y.same Z ∧ 0 ≤ Φ b Y-h Y ∧
      Φ b Y-h Y ≤ (Φ b Z.bare-Z.H0)+ε-(K-1)*(Z.H0-h Y) ∧
      (∀ T : State G, T.same Z → Φ b Y - Φ b T ≤ K*(h Y-h T)+ε) ∧
      ∀ (a : G →+ G) (_ : ∀ j x, b j (a x) = a (b j x)) (U : State G),
        Φ b (sum a U Y)-Φ b U ≤ K*(h (sum a U Y)-h U)+ε := by
  let A := {T : State G // T.same Z}
  let origin : A := ⟨Z.bare, fun _ => rfl⟩
  have hh (v : A) : h v.val ≤ h origin.val := by
    have hle := H_le_entropy v.val.law v.val.value v.val.side
    have he := entropy_eq_of_sameLaw v.val.law Z.law v.val.value Z.value v.property
    exact hle.trans_eq he
  have hφ (v : A) : h v.val ≤ Φ b v.val :=
    listEntropy_ge v.val.law v.val.value v.val.side b i hi
  obtain ⟨t,hn,hbd,hall⟩ := nearMin_budget (fun v : A => h v.val) (fun v : A => Φ b v.val)
    origin K hK hh hφ hε
  refine ⟨t.val,t.property,hn,hbd,?_,?_⟩
  · intro T hT
    exact hall ⟨T,hT⟩
  · intro a comm U
    have hs : (refine a U t.val).same Z := fun z =>
      ((same_refine a U t.val) z).trans (t.property z)
    exact eq10_of_8_9 (hall ⟨refine a U t.val,hs⟩)
      (eq9_concrete b a comm U t.val) (single_concrete a U t.val)

/-- First inequality of (6) for the actual family; the same chosen Y has
the uniform one-step (10), so this statement does not choose incompatible
near optimizers. The second inequality of (6) is not being asserted. -/
theorem eq6_first_and_step (Z : State G) (b : J → G →+ G) (i : J) (hi : b i = AddMonoidHom.id G)
    (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : State G, Y.same Z ∧
      Z.H0-h Y ≤ (n:ℝ)*(Φ b Z.bare-Z.H0+ε) ∧
      ∀ (a : G →+ G) (_ : ∀ j x, b j (a x) = a (b j x)) (U : State G),
        Φ b (sum a U Y)-Φ b U ≤ (1+1/(n:ℝ))*(h (sum a U Y)-h U)+ε := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hK : 1 ≤ 1 + 1/(n:ℝ) := le_add_of_nonneg_right (by positivity)
  obtain ⟨Y,hs,hδ,hbd,_,hstep⟩ := eq7_8_10 Z b i hi _ hK hε
  exact ⟨Y,hs,eq6_first hn' hδ hbd,hstep⟩

#print axioms SlopesFinite.State.eq7_8_10
#print axioms SlopesFinite.State.eq6_first_and_step
end State
end
end SlopesFinite
