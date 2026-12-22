import SlopesGrid

namespace SlopesFinite
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A B S I J K : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- A selection of coordinates may be processed by an arbitrary function.
Conditioning on the entire vector of coordinate-wise sides costs nothing
over conditioning on the selected sides under the true product law. -/
theorem H_restrict (p : Law A) (e : I ↪ J) (X : (I → A) → B) (s : J → A → S) :
    H (piLaw (fun _ : J => p)) (fun w => X (w ∘ e)) (fun w j => s j (w j)) =
    H (piLaw (fun _ : I => p)) X (fun w i => s (e i) (w i)) := by
  classical
  let K := {j : J // j ∉ Set.range e}
  let ec := embedCompl e
  let E : ((I → A) × (K → A)) ≃ (J → A) := joinEquiv.trans (renameEquiv ec)
  let P := piLaw (fun _ : I => p)
  let Q := piLaw (fun _ : K => p)
  let R := piLaw (fun _ : J => p)
  let rest := fun (w : K → A) k => s k.val (w k)
  let seen := fun (w : I → A) i => s (e i) (w i)
  let full := fun (w : J → A) j => s j (w j)
  have hn (w : (I → A) × (K → A)) (i : I) : E w (e i) = w.1 i := by
    change joinEquiv w (ec.symm (ec (.inl i))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hr (w : (I → A) × (K → A)) (k : K) : E w k.val = w.2 k := by
    change joinEquiv w (ec.symm (ec (.inr k))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hw (w : (I → A) × (K → A)) : (prod P Q).wt w = R.wt (E w) := by
    calc
      _ = ∏ l, p.wt (joinEquiv w l) := join_weights p w
      _ = ∏ j, p.wt (joinEquiv w (ec.symm j)) := by
        simpa using ec.prod_comp (fun j => p.wt (joinEquiv w (ec.symm j)))
      _ = _ := rfl
  have hX : (fun (w : J → A) => X (w ∘ e)) ∘ E = fun w => X w.1 := by
    funext w
    exact congrArg X (funext (hn w))
  change H R _ full = _
  rw [← H_transport E (prod P Q) R hw _ full,hX]
  trans H (prod P Q) (fun w => X w.1) (split seen rest)
  · apply H_side
    intro v w
    constructor
    · intro h
      apply Prod.ext
      · funext i
        change s (e i) (v.1 i) = s (e i) (w.1 i)
        simpa only [Function.comp_apply,full,hn] using congrFun h (e i)
      · funext k
        change s k.val (v.2 k) = s k.val (w.2 k)
        simpa only [Function.comp_apply,full,hr] using congrFun h k.val
    · intro h
      funext j
      obtain ⟨u,rfl⟩ := ec.surjective j
      cases u with
      | inl i =>
        change s (e i) (E v (e i)) = s (e i) (E w (e i))
        simpa only [hn] using (show s (e i) (v.1 i) = s (e i) (w.1 i) from congrFun (congrArg Prod.fst h) i)
      | inr k =>
        change s k.val (E v k.val) = s k.val (E w k.val)
        simpa only [hr] using (show s k.val (v.2 k) = s k.val (w.2 k) from congrFun (congrArg Prod.snd h) k)
  · exact H_left P Q X seen rest

namespace Grid
variable {G : Type} [AddCommGroup G] {L : ℕ}
abbrev Label (L : ℕ) := Bool ⊕ (Fin L × Fin L)
def flatten : Sample A L ≃ (Label L → A) where
  toFun w := Sum.elim (fun b => if b then w.1.2 else w.1.1) (fun ij => w.2 ij.1 ij.2)
  invFun w := ((w (.inl false),w (.inl true)), fun i j => w (.inr (i,j)))
  left_inv := by intro w; rfl
  right_inv := by intro w; funext j; cases j with
                  | inl b => cases b <;> rfl
                  | inr ij => rfl

theorem flatten_weights (p : Law A) (w : Sample A L) :
    (law p L).wt w = (piLaw (fun _ : Label L => p)).wt (flatten w) := by
  change (p.wt w.1.1 * p.wt w.1.2) * (∏ i, ∏ j, p.wt (w.2 i j)) =
    ∏ l, p.wt (flatten w l)
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp [flatten,mul_comm]

omit [AddCommGroup G] in
theorem H_flat (p : Law A) (X : (Label L → A) → B) (s : A → S) (z : A → G) :
    H (law p L) (X ∘ flatten) (D z s L).c =
      H (piLaw (fun _ : Label L => p)) X (fun w j => s (w j)) := by
  let side := fun (w : Label L → A) j => s (w j)
  rw [← H_transport flatten (law p L) _ (flatten_weights p) X side]
  apply H_side
  intro v w
  change ((s v.1.1,s v.1.2),cs s v.2) = ((s w.1.1,s w.1.2),cs s w.2) ↔
    side (flatten v) = side (flatten w)
  constructor
  · intro h
    funext j
    cases j with
    | inl b =>
      cases b with
      | false => exact congrArg (fun t => t.1.1) h
      | true => exact congrArg (fun t => t.1.2) h
    | inr ij => exact congrFun (congrFun (congrArg Prod.snd h) ij.1) ij.2
  · intro h
    apply Prod.ext
    · exact Prod.ext (congrFun h (.inl false)) (congrFun h (.inl true))
    · exact funext fun i => funext fun j => congrFun h (.inr (i,j))

end Grid
end
end SlopesFinite
