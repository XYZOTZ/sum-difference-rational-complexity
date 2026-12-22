import SlopesSublist
import SlopesListBudget
namespace SlopesFinite
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A S G J : Type} [Fintype A] [Fintype J] [DecidableEq J] [AddCommGroup G]

def twoEquiv : (A × A) ≃ (Bool → A) where
  toFun w i := if i then w.2 else w.1
  invFun w := (w false,w true)
  left_inv := fun _ => rfl
  right_inv := by intro f; funext i; cases i <;> rfl

def twoMaps (f : G →+ G) (i : Bool) : G →+ G := if i then f else AddMonoidHom.id G

theorem listEntropy_two (p : Law A) (z : A → G) (s : A → S) (f : G →+ G) :
    listEntropy p z s (twoMaps f) =
      H (prod p p) (fun w => z w.1 + f (z w.2)) (split s s) := by
  let P := piLaw (fun _ : Bool => p)
  let total := fun (w : Bool → A) => ∑ i, twoMaps f i (z (w i))
  let side := fun (w : Bool → A) i => s (w i)
  have hw (v : A × A) : (prod p p).wt v = P.wt (twoEquiv v) := by
    change p.wt v.1 * p.wt v.2 = ∏ i : Bool, p.wt (twoEquiv v i)
    simp [twoEquiv, mul_comm]
  have ho : total ∘ twoEquiv = fun (w : A × A) => z w.1 + f (z w.2) := by
    funext w
    simp [total,twoEquiv,twoMaps,add_comm]
  change H P total side = _
  rw [← H_transport twoEquiv (prod p p) P hw total side,ho]
  apply H_side
  intro v w
  constructor
  · intro h
    exact Prod.ext (congrFun h false) (congrFun h true)
  · intro h
    funext i
    cases i with
    | false => exact congrArg Prod.fst h
    | true => exact congrArg Prod.snd h

/-- If B* occurs directly as a separate input slot, the bound is h+u
instead of h+2u. Only equality of map sums on the support is necessary. -/
theorem lemmaE_present_sharp (p : Law A) (z : A → G) (s : A → S)
    (b : J → G →+ G) {L : ℕ} (α : Fin L → G →+ G) (f : G →+ G)
    (e : Bool ↪ J) (id0 : b (e false) = AddMonoidHom.id G) (f1 : b (e true) = f)
    (onSupport : ∀ w : A, ∑ i, α i (z w) = f (z w)) :
    H (prod p p) (fun w => z w.1 + ∑ i, α i (z w.2)) (split s s) ≤
      listEntropy p z s b := by
  simp only [onSupport]
  rw [← listEntropy_two]
  have h : twoMaps f = b ∘ e := by
    funext i
    cases i with
    | false => exact id0.symm
    | true => exact f1.symm
  rw [h]
  exact listEntropy_mono_embedding _ _ _ _ _

def firstPair : Bool ↪ (Fin 2 ⊕ (Fin 1 × Fin 1)) where
  toFun t := if t then .inr (0,0) else .inl 0
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

/-- Entire paper E for a single block, with arbitrary repeated, zero or
singular alpha, an arbitrary finite sample law and any leftover list slots. -/
theorem lemmaE_one (p : Law A) (z : A → G) (s : A → S) (b : J → G →+ G)
    (α : Fin 1 → G →+ G) : LemmaE p z s b 1 α := by
  intro _ slot ids rows
  let e := firstPair.trans slot
  have h := lemmaE_present_sharp p z s b α (α 0) e (ids 0) (rows 0 0) (by simp)
  have h0 := listEntropy_ge p z s b (slot (.inl 0)) (ids 0)
  linarith

#print axioms SlopesFinite.lemmaE_one
#print axioms SlopesFinite.lemmaE_present_sharp
end
end SlopesFinite
