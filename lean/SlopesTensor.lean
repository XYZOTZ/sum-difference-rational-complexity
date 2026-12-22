import SlopesFold
import SlopesPrefixArrays
/-! A presentation equivalence checks weights, values, and equality of side
partition cells on the actual supports; actual coding of side tuples may differ. -/
namespace SlopesFinite.State
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {G I J : Type} [AddCommGroup G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
attribute [local instance] State.finite

structure Iso (U V : State G) where
  e : U.Ω ≃ V.Ω
  mass : ∀ w, U.law.wt w = V.law.wt (e w)
  val : ∀ w, U.value w = V.value (e w)
  cells : ∀ v w, U.side v = U.side w ↔ V.side (e v) = V.side (e w)

def tensor (b : J → G →+ G) (Y : State G) : State G where
  Ω := J → Y.Ω
  finite := inferInstance
  S := J → Y.S
  law := piLaw (fun _ : J => Y.law)
  value := fun w => ∑ i, b i (Y.value (w i))
  side := fun w i => Y.side (w i)

omit [AddCommGroup G] in
theorem h_Iso {U V : State G} (i : Iso U V) : h U = h V := by
  change H U.law U.value U.side = H V.law V.value V.side
  rw [← H_transport i.e U.law V.law i.mass V.value V.side, ← (show U.value = V.value ∘ i.e from funext i.val)]
  exact H_side U.law _ _ _ i.cells

def tensorIso (b : J → G →+ G) {U V : State G} (i : Iso U V) : Iso (tensor b U) (tensor b V) where
  e := { toFun := fun w j => i.e (w j)
         invFun := fun w j => i.e.symm (w j)
         left_inv := by intro w; funext j; simp
         right_inv := by intro w; funext j; simp }
  mass := by intro w; change (∏ j, U.law.wt (w j)) = ∏ j, V.law.wt (i.e (w j)); simp only [i.mass]
  val := by intro w; change (∑ j, b j (U.value (w j))) = ∑ j, b j (V.value (i.e (w j))); simp only [i.val]
  cells := by
    intro v w
    change (fun j => U.side (v j)) = (fun j => U.side (w j)) ↔
      (fun j => V.side (i.e (v j))) = (fun j => V.side (i.e (w j)))
    simp only [funext_iff,i.cells]

theorem phi_Iso (b : J → G →+ G) {U V : State G} (i : Iso U V) : Φ b U = Φ b V :=
  h_Iso (tensorIso b i)

def relabelTensor (Y : State G) (b : J → G →+ G) (e : I ≃ J) :
    Iso (tensor (b ∘ e) Y) (tensor b Y) where
  e := renameEquiv e
  mass := by
    intro w
    change (∏ i, Y.law.wt (w i)) = ∏ j, Y.law.wt (w (e.symm j))
    simpa using e.prod_comp (fun j => Y.law.wt (w (e.symm j)))
  val := by
    intro w
    change (∑ i, b (e i) (Y.value (w i))) = ∑ j, b j (Y.value (w (e.symm j)))
    simpa using e.sum_comp (fun j => b j (Y.value (w (e.symm j))))
  cells := by
    intro v w
    change (fun i => Y.side (v i)) = (fun i => Y.side (w i)) ↔
      (fun j => Y.side (v (e.symm j))) = (fun j => Y.side (w (e.symm j)))
    constructor
    · intro h; funext j; exact congrFun h _
    · intro h; funext i; simpa using congrFun h (e i)

/-- Exact regrouping of every coordinate of a tensor of independent tensors.
No uniformity or commutativity among coefficient maps is needed here. -/
def flattenTensor (Y : State G) (b : J → G →+ G) (a : I → G →+ G) :
    Iso (tensor b (tensor a Y)) (tensor (fun ji : J × I => (b ji.1).comp (a ji.2)) Y) where
  e := { toFun := fun w ji => w ji.1 ji.2
         invFun := fun w j i => w (j,i)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }
  mass := by
    intro w
    change (∏ j, ∏ i, Y.law.wt (w j i)) = ∏ ji : J × I, Y.law.wt (w ji.1 ji.2)
    rw [Fintype.prod_prod_type]
  val := by
    intro w
    change (∑ j, b j (∑ i, a i (Y.value (w j i)))) =
      ∑ ji : J × I, b ji.1 (a ji.2 (Y.value (w ji.1 ji.2)))
    simp only [map_sum,Fintype.sum_prod_type]
  cells := by
    intro v w
    change (fun j i => Y.side (v j i)) = (fun j i => Y.side (w j i)) ↔
      (fun ji : J × I => Y.side (v ji.1 ji.2)) = (fun ji : J × I => Y.side (w ji.1 ji.2))
    constructor
    · intro h; exact funext fun ji => congrFun (congrFun h ji.1) ji.2
    · intro h; exact funext fun j => funext fun i => congrFun h (j,i)

def unitTensor (Y : State G) (b : Fin 1 → G →+ G) (hb : b 0 = AddMonoidHom.id G) :
    Iso Y (tensor b Y) where
  e := oneArray
  mass := by intro w; change Y.law.wt w = ∏ _ : Fin 1, Y.law.wt w; simp
  val := by intro w; change Y.value w = ∑ i : Fin 1, b i (Y.value w); simp [hb]
  cells := by intro v w; change Y.side v = Y.side w ↔ (fun _ : Fin 1 => Y.side v) = (fun _ => Y.side w); simp [funext_iff]

def consTensor {n : ℕ} (Y : State G) (a : Fin (n+1) → G →+ G) :
    Iso (sum (a 0) (tensor (fun i : Fin n => a i.succ) Y) Y) (tensor a Y) where
  e := extendArray
  mass := by
    intro w
    change (∏ i, Y.law.wt (w.1 i))*Y.law.wt w.2 = ∏ i, Y.law.wt (Fin.cons (α := fun _ => Y.Ω) w.2 w.1 i)
    rw [Fin.prod_univ_succ]
    simp [mul_comm]
  val := by
    intro w
    change (∑ i, a i.succ (Y.value (w.1 i))) + a 0 (Y.value w.2) =
      ∑ i, a i (Y.value (Fin.cons (α := fun _ => Y.Ω) w.2 w.1 i))
    rw [Fin.sum_univ_succ]
    simp [add_comm]
  cells := by
    intro v w
    change ((fun i => Y.side (v.1 i)),Y.side v.2) = ((fun i => Y.side (w.1 i)),Y.side w.2) ↔
      (fun j => Y.side (Fin.cons (α := fun _ => Y.Ω) v.2 v.1 j)) =
      (fun j => Y.side (Fin.cons (α := fun _ => Y.Ω) w.2 w.1 j))
    simp [funext_iff,Fin.forall_fin_succ,and_comm]

end
end SlopesFinite.State
