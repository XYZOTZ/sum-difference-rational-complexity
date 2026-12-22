import SlopesSelect
namespace SlopesFinite.Grid
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A G S J : Type} [Fintype A] [AddCommGroup G] [Fintype J] [DecidableEq J] {L : ℕ}

def unitEmb {T U : Type} (i : T) : Unit ⊕ U ↪ T ⊕ U where
  toFun := Sum.elim (fun _ => .inl i) .inr
  inj' := by intro u v h; cases u <;> cases v <;> simp_all

abbrev WLabel (L : ℕ) := Unit ⊕ (Fin L × Fin L)
def wb (α : Fin L → G →+ G) : WLabel L → G →+ G :=
  Sum.elim (fun _ => AddMonoidHom.id G) (fun ij => α ij.1)

theorem W_sublist (p : Law A) (z : A → G) (s : A → S) (α : Fin L → G →+ G) :
    H (law p L) ((D z s L).totalW α) (D z s L).c = listEntropy p z s (wb α) := by
  let e : WLabel L ↪ Label L := unitEmb false
  let W := fun (w : WLabel L → A) => ∑ i, wb α i (z (w i))
  let obs := fun (w : Label L → A) => W (w ∘ e)
  have he : (D z s L).totalW α = obs ∘ flatten := by
    funext w
    simp [D,Diagram.totalW,Diagram.z₀,obs,W,e,wb,flatten,unitEmb,
      Fintype.sum_sum_type,Fintype.sum_prod_type,map_sum]
  rw [he,H_flat]
  exact H_restrict p e W (fun _ => s)

theorem W_budget (p : Law A) (z : A → G) (s : A → S) (α : Fin L → G →+ G)
    (b : J → G →+ G) (slot : (Fin (L+1) ⊕ (Fin L × Fin L)) ↪ J)
    (ids : ∀ i, b (slot (.inl i)) = AddMonoidHom.id G)
    (rows : ∀ i j, b (slot (.inr (i,j))) = α i) :
    H (law p L) ((D z s L).totalW α) (D z s L).c ≤ listEntropy p z s b := by
  rw [W_sublist]
  let e : WLabel L ↪ J := (unitEmb (0 : Fin (L+1))).trans slot
  have he : wb α = b ∘ e := by
    funext i
    cases i with
    | inl u => exact (ids 0).symm
    | inr ij => exact (rows ij.1 ij.2).symm
  rw [he]
  exact listEntropy_mono_embedding p z s b e

omit [AddCommGroup G] in
theorem noPrime {B : Type} (p : Law A) (z : A → G) (s : A → S) (X : A × Rows A L → B) :
    NoExtra (law p L) (fun w => X (w.1.1,w.2)) (D z s L).c (D z s L).z' := by
  let rr := rowsLaw p L
  let Q := prod (prod p rr) p
  let e : Sample A L ≃ ((A × Rows A L) × A) := swapTail
  let obs := fun (w : (A × Rows A L) × A) => X w.1
  let sk := split s (cs (L := L) s)
  let k := split sk s
  let zp := fun (w : (A × Rows A L) × A) => z w.2
  have hw (w : Sample A L) : (law p L).wt w = Q.wt (e w) := by
    change (p.wt w.1.1 * p.wt w.1.2) * rr.wt w.2 = (p.wt w.1.1 * rr.wt w.2) * p.wt w.1.2
    ring
  have hk (t w : Sample A L) : (D z s L).c t = (D z s L).c w ↔ k (e t) = k (e w) := by
    change ((s t.1.1,s t.1.2),cs s t.2) = ((s w.1.1,s w.1.2),cs s w.2) ↔
      ((s t.1.1,cs s t.2),s t.1.2) = ((s w.1.1,cs s w.2),s w.1.2)
    simp only [Prod.mk.injEq]; tauto
  intro w
  calc
    _ = cp (law p L) (obs ∘ e) ((pair k zp) ∘ e) w := by
      apply cp_side
      intro t
      change ((D z s L).c t, z t.1.2) = ((D z s L).c w, z w.1.2) ↔
        (k (e t), z t.1.2) = (k (e w), z w.1.2)
      simp only [Prod.mk.injEq,hk t w]
    _ = cp Q obs (pair k zp) (e w) := cp_transport e _ _ hw _ _ _
    _ = cp Q obs k (e w) := noExtraRight (prod p rr) p X sk s z _
    _ = cp (law p L) (obs ∘ e) (k ∘ e) w := (cp_transport e _ _ hw _ _ _).symm
    _ = _ := by
      apply cp_side
      intro t
      exact (hk t w).symm

theorem dropPrime (p : Law A) (z : A → G) (s : A → S) (α : Fin L → G →+ G) :
    NoExtra (law p L) ((D z s L).totalW α) (D z s L).c (D z s L).z' :=
  noPrime p z s (fun w => z w.1 + ∑ i, α i (∑ j, z (w.2 i j)))

theorem H_target (p : Law A) (z : A → G) (s : A → S) (α : Fin L → G →+ G) :
    H (law p L) ((D z s L).target α) (D z s L).side₂ =
      H (prod p p) (fun w => z w.1 + ∑ i, α i (z w.2)) (split s s) := by
  let X := fun (w : A × A) => z w.1 + ∑ i, α i (z w.2)
  let k := split s s
  trans H (law p L) (fun w => X w.1) (split k (fun _ : Rows A L => ()))
  · apply H_side
    intro t w
    change k t.1 = k w.1 ↔ (k t.1,()) = (k w.1,())
    simp
  · exact H_left (prod p p) (rowsLaw p L) X k _

#print axioms SlopesFinite.Grid.W_budget
#print axioms SlopesFinite.Grid.dropPrime
end
end SlopesFinite.Grid
