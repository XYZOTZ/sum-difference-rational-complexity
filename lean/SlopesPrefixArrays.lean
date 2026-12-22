import SlopesPrefixes
import SlopesSublist
namespace SlopesFinite.State
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A G J : Type} [AddCommGroup G] [Fintype J] [DecidableEq J]
attribute [local instance] State.finite

def oneArray : A ≃ (Fin 1 → A) where
  toFun u _ := u
  invFun w := w 0
  left_inv := fun _ => rfl
  right_inv := by intro w; funext i; exact congrArg w (Subsingleton.elim 0 i)

def extendArray {n : ℕ} : ((Fin n → A) × A) ≃ (Fin (n+1) → A) where
  toFun w := Fin.cons w.2 w.1
  invFun w := (fun i => w i.succ, w 0)
  left_inv := by intro w; ext i <;> rfl
  right_inv := by intro w; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def iidArray (Y : State G) : (n : ℕ) → (iidPrefix Y n).Ω ≃ (Fin (n+1) → Y.Ω)
  | 0 => oneArray
  | n+1 => ((iidArray Y n).prodCongr (Equiv.refl _)).trans extendArray

theorem iidArray_wt (Y : State G) (n : ℕ) (w : (iidPrefix Y n).Ω) :
    (iidPrefix Y n).law.wt w = ∏ i, Y.law.wt (iidArray Y n w i) := by
  induction n with
  | zero => simp [iidArray,oneArray,iidPrefix]; rfl
  | succ n ih =>
    change (iidPrefix Y n).law.wt w.1 * Y.law.wt w.2 =
      ∏ i, Y.law.wt (Fin.cons (α := fun _ : Fin (n+2) => Y.Ω) w.2 (iidArray Y n w.1) i)
    rw [Fin.prod_univ_succ, ih]
    simp [mul_comm]

theorem iidArray_val (Y : State G) (n : ℕ) (w : (iidPrefix Y n).Ω) :
    (iidPrefix Y n).value w = ∑ i, Y.value (iidArray Y n w i) := by
  induction n with
  | zero => simp [iidArray,oneArray,iidPrefix]; rfl
  | succ n ih =>
    change (iidPrefix Y n).value w.1 + Y.value w.2 =
      ∑ i, Y.value (Fin.cons (α := fun _ : Fin (n+2) => Y.Ω) w.2 (iidArray Y n w.1) i)
    rw [Fin.sum_univ_succ, ih]
    simp [add_comm]

theorem iidArray_side (Y : State G) (n : ℕ) (v w : (iidPrefix Y n).Ω) :
    (iidPrefix Y n).side v = (iidPrefix Y n).side w ↔
      ∀ i, Y.side (iidArray Y n v i) = Y.side (iidArray Y n w i) := by
  induction n with
  | zero => simp [iidArray,oneArray,iidPrefix]; rfl
  | succ n ih =>
    change ((iidPrefix Y n).side v.1,Y.side v.2) = ((iidPrefix Y n).side w.1,Y.side w.2) ↔
      ∀ i, Y.side (Fin.cons (α := fun _ : Fin (n+2) => Y.Ω) v.2 (iidArray Y n v.1) i) = Y.side (Fin.cons (α := fun _ : Fin (n+2) => Y.Ω) w.2 (iidArray Y n w.1) i)
    simp [Fin.forall_fin_succ,ih,and_comm]

theorem iidPrefix_list (Y : State G) (n : ℕ) :
    h (iidPrefix Y n) = listEntropy Y.law Y.value Y.side (fun _ : Fin (n+1) => AddMonoidHom.id G) := by
  let W := iidPrefix Y n
  let R := piLaw (fun _ : Fin (n+1) => Y.law)
  let total := fun (w : Fin (n+1) → Y.Ω) => ∑ i, Y.value (w i)
  let side := fun (w : Fin (n+1) → Y.Ω) i => Y.side (w i)
  change H W.law W.value W.side = H R total side
  rw [← H_transport (iidArray Y n) W.law R (iidArray_wt Y n) total side]
  have hx : W.value = total ∘ iidArray Y n := funext (iidArray_val Y n)
  rw [← hx]
  apply H_side
  intro v w
  exact (iidArray_side Y n v w).trans funext_iff.symm

/-- Both inequalities (12) with s built from actual iid copies and u
computed from the *raw input list*, not supplied as an entitlement. -/
theorem eq12_in_list (Y : State G) (b : J → G →+ G) (L : ℕ)
    (e : Fin (L+1) ↪ J) (hid : ∀ i, b (e i) = AddMonoidHom.id G) :
    (L:ℝ)*(h (iidPrefix Y L)-h (iidPrefix Y (L-1))) ≤ h (iidPrefix Y L)-h Y ∧
      h (iidPrefix Y L)-h Y ≤ Φ b Y-h Y := by
  refine ⟨eq12_prefix Y L, sub_le_sub_right ?_ _⟩
  rw [iidPrefix_list]
  have hm := listEntropy_mono_embedding Y.law Y.value Y.side b e
  have he : b ∘ e = fun _ : Fin (L+1) => AddMonoidHom.id G := funext hid
  rwa [he] at hm

#print axioms SlopesFinite.State.eq12_in_list
end
end SlopesFinite.State
