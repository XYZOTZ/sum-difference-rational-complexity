import SlopesIndependentBlocks

/-! Specification (NOT a proof of Lemma E). The public bound is a proposition
over raw finite supports and independent products. No intermediate Shannon
premises occur in it. This file does not postulate that proposition. -/
namespace SlopesFinite
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {A G S : Type} [Fintype A]

/-- Actual image atoms; strict positivity in Law means exactly these atoms
have nonzero mass. The codomain itself need not be finite. -/
def support (x : A → G) : Finset G := by
  classical
  exact Finset.univ.image x

theorem mem_support (x : A → G) (v : G) : v ∈ support x ↔ ∃ w, x w = v := by
  classical
  simp [support]

def SameLaw {B : Type} [Fintype B] (p : Law A) (q : Law B) (x : A → G)
    (y : B → G) : Prop := ∀ z, fiber p x z = fiber q y z

def entropy (p : Law A) (x : A → G) := H p x (fun _ => ())

/-- none denotes the infinite direction, some a the finite slope a. -/
def proj {F : Type} [Field F] (r : Option F) (xy : F × F) : F :=
  match r with
  | none => xy.2
  | some a => xy.1 + a * xy.2

/-- Entropic exponent certificate (1), all joint finite laws, not only
independent X,Y. The nonempty slope list is supplied explicitly. -/
def EntBound {F : Type} [Field F] (R : Finset (Option F)) (hR : R.Nonempty)
    (s : F) (c : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : Law Ω) (xy : Ω → F × F),
    entropy p (proj (some s) ∘ xy) ≤ c * R.sup' hR (fun r => entropy p (proj r ∘ xy))

/-- Cardinal certificate of the other inequality (1); separate from entropy. -/
def CardBound {F : Type} [Field F] (R : Finset (Option F)) (hR : R.Nonempty)
    (s : F) (c : ℝ) : Prop := by
  classical
  exact ∀ (W : Finset (F × F)), W.Nonempty →
    ((W.image (proj (some s))).card : ℝ) ≤
      (R.sup' hR (fun r => ((W.image (proj r)).card : ℝ))) ^ c

def EntExponents {F : Type} [Field F] (R : Finset (Option F)) (hR : R.Nonempty)
    (s : F) : Set ℝ := {c | EntBound R hR s c}

def CardExponents {F : Type} [Field F] (R : Finset (Option F)) (hR : R.Nonempty)
    (s : F) : Set ℝ := {c | CardBound R hR s c}

variable [AddCommGroup G]
variable {J : Type} [Fintype J] [DecidableEq J]

/-- h of the sum over actual independent labeled copies. Repeated maps
do not imply repeated random atoms. -/
def listEntropy (p : Law A) (z : A → G) (side : A → S) (b : J → G →+ G) : ℝ :=
  H (piLaw (fun _ : J => p)) (fun w => ∑ j, b j (z (w j))) (fun w j => side (w j))

/-- Raw, assumption-transparent (11), as an explicit FORMALIZATION TARGET.
There are L+1 distinct identity slots plus L² distinct row slots, and all
listed slots are disjoint even if an alpha is itself the identity or zero.
Additional slots and all their endomorphisms are unrestricted; two new draws
enter the target and the *same* right draw supplies all L maps.
No proof is asserted by this definition. -/
def LemmaE (p : Law A) (z : A → G) (side : A → S) (b : J → G →+ G)
    (L : ℕ) (α : Fin L → G →+ G) : Prop :=
  ∀ (_ : 1 ≤ L) (slot : (Fin (L+1) ⊕ (Fin L × Fin L)) ↪ J),
    (∀ i, b (slot (.inl i)) = AddMonoidHom.id G) →
    (∀ i j, b (slot (.inr (i,j))) = α i) →
    H (IndependentBlocks.prod p p)
      (fun w => z w.1 + ∑ i, α i (z w.2))
      (IndependentBlocks.split side side) ≤
    H p z side + 2 * (listEntropy p z side b - H p z side)

end
end SlopesFinite
