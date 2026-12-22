import SlopesGridBudget
namespace SlopesFinite.Grid
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A G S : Type} [Fintype A] [AddCommGroup G] {L : ℕ}
def rowEmb (i : Fin L) : Fin L ↪ Label L where
  toFun j := .inr (i,j)
  inj' := by intro x y h; exact (Prod.mk.inj (Sum.inr.inj h)).2

def rowPlus (i : Fin L) : Fin (L+1) ↪ Label L where
  toFun := Fin.cases (.inl true) (fun j => .inr (i,j))
  inj' := by
    intro j k
    refine Fin.cases ?_ (fun u => ?_) j <;> refine Fin.cases ?_ (fun v => ?_) k <;> simp

def rowTotal (z : A → G) (i : Fin L) (w : Sample A L) := ∑ j, z (w.2 i j)

theorem H_row (p : Law A) (z : A → G) (s : A → S) (i : Fin L) :
    H (law p L) (rowTotal z i) (D z s L).c =
    listEntropy p z s (fun _ : Fin L => AddMonoidHom.id G) := by
  let F := fun w : Fin L → A => ∑ j, z (w j)
  let obs := fun w : Label L → A => F (w ∘ rowEmb i)
  change H (law p L) (obs ∘ flatten) (D z s L).c = _
  rw [H_flat]
  exact H_restrict p (rowEmb i) F (fun _ => s)

theorem H_raw (p : Law A) (z : A → G) (s : A → S) (i : Fin L) :
    H (law p L) ((D z s L).raw i) (D z s L).c =
    listEntropy p z s (fun _ : Fin (L+1) => AddMonoidHom.id G) := by
  let F := fun w : Fin (L+1) → A => ∑ j, z (w j)
  let obs := fun w : Label L → A => F (w ∘ rowPlus i)
  have he : (D z s L).raw i = obs ∘ flatten := by
    funext w
    simp [D,Diagram.raw,Diagram.z',rowPlus,obs,flatten,F,Fin.sum_univ_succ,add_comm]
  rw [he,H_flat]
  exact H_restrict p (rowPlus i) F (fun _ => s)

theorem blockMI (p : Law A) (z : A → G) (s : A → S) (i : Fin L) :
    I (law p L) (D z s L).z' ((D z s L).raw i) (D z s L).c =
      listEntropy p z s (fun _ : Fin (L+1) => AddMonoidHom.id G) -
      listEntropy p z s (fun _ : Fin L => AddMonoidHom.id G) := by
  let d := D z s L
  have he : H (law p L) (d.raw i) (pair d.c d.z') =
      H (law p L) (rowTotal z i) (pair d.c d.z') := by
    apply H_recode
    intro v w h
    have hp := congrArg Prod.snd h
    change d.z' v = d.z' w at hp
    change rowTotal z i v+d.z' v = rowTotal z i w+d.z' w ↔ rowTotal z i v = rowTotal z i w
    rw [hp,add_right_cancel_iff]
  have hd : NoExtra (law p L) (rowTotal z i) d.c d.z' :=
    noPrime p z s (fun w : A × Rows A L => ∑ j, z (w.2 i j))
  change H (law p L) (d.raw i) d.c - H (law p L) (d.raw i) (pair d.c d.z') = _
  rw [he,H_of_NoExtra _ _ _ _ hd,H_row,H_raw]

#print axioms SlopesFinite.Grid.blockMI
end
end SlopesFinite.Grid
