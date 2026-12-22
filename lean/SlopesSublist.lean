import SlopesArrayEq9

namespace SlopesFinite
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A S G I J K : Type} [Fintype A] [AddCommGroup G]
variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Adding an independent block cannot lower conditional entropy when both
sets of side observations are retained; no invertibility of the right block. -/
theorem added_ge_left {B V : Type} [Fintype B] (p : Law A) (q : Law B)
    (x : A → G) (y : B → G) (s : A → S) (v : B → V) :
    H p x s ≤ H (prod p q) (fun w => x w.1+y w.2) (split s v) := by
  have hn : 0 ≤ ReuseEntropy.I (prod p q) (fun w => y w.2) (fun w => x w.1+y w.2) (split s v) := by
    apply sub_nonneg.mpr
    exact conditioning _ _ (pair (split s v) (fun w => y w.2)) Prod.fst
  rw [I_add_right] at hn
  linarith

def joinEquiv : ((I → A) × (K → A)) ≃ (I ⊕ K → A) where
  toFun w := Sum.elim w.1 w.2
  invFun w := (w ∘ Sum.inl,w ∘ Sum.inr)
  left_inv := fun _ => rfl
  right_inv := by intro w; funext j; cases j <;> rfl

theorem join_weights (p : Law A) :
    ∀ w : (I → A) × (K → A),
      (prod (piLaw (fun _ : I => p)) (piLaw (fun _ : K => p))).wt w =
      (piLaw (fun _ : I ⊕ K => p)).wt (joinEquiv w) := by
  intro w
  change (∏ i, p.wt (w.1 i))*(∏ j, p.wt (w.2 j)) =
    ∏ l, p.wt (Sum.elim w.1 w.2 l)
  rw [Fintype.prod_sum_type]
  rfl

theorem listEntropy_inl (p : Law A) (z : A → G) (s : A → S) (b : I ⊕ K → G →+ G) :
    listEntropy p z s (b ∘ Sum.inl) ≤ listEntropy p z s b := by
  let P := piLaw (fun _ : I => p)
  let Q := piLaw (fun _ : K => p)
  let R := piLaw (fun _ : I ⊕ K => p)
  let X := fun (u : I → A) => ∑ i, b (.inl i) (z (u i))
  let Y := fun (v : K → A) => ∑ j, b (.inr j) (z (v j))
  let sx := fun (u : I → A) i => s (u i)
  let sy := fun (v : K → A) j => s (v j)
  let total := fun (w : I ⊕ K → A) => ∑ i, b i (z (w i))
  let side := fun (w : I ⊕ K → A) i => s (w i)
  have he : total ∘ joinEquiv = fun w => X w.1 + Y w.2 := by
    funext w
    simp [total,joinEquiv,X,Y,Fintype.sum_sum_type]
  have hs : H R total side = H (prod P Q) (fun w => X w.1+Y w.2) (split sx sy) := by
    rw [← H_transport joinEquiv (prod P Q) R (join_weights p) total side, he]
    apply H_side
    intro t w
    constructor
    · intro hh
      apply Prod.ext
      · exact funext fun i => congrFun hh (.inl i)
      · exact funext fun j => congrFun hh (.inr j)
    · intro hh
      funext j
      cases j with
      | inl i => exact congrFun (congrArg Prod.fst hh) i
      | inr j => exact congrFun (congrArg Prod.snd hh) j
  change H P X sx ≤ H R total side
  rw [hs]
  exact added_ge_left _ _ _ _ _ _

def renameEquiv (e : I ≃ J) : (I → A) ≃ (J → A) where
  toFun f := f ∘ e.symm
  invFun f := f ∘ e
  left_inv := by intro f; funext i; simp
  right_inv := by intro f; funext j; simp

theorem listEntropy_equiv (p : Law A) (z : A → G) (s : A → S) (b : J → G →+ G)
    (e : I ≃ J) : listEntropy p z s (b ∘ e) = listEntropy p z s b := by
  let P := piLaw (fun _ : I => p)
  let Q := piLaw (fun _ : J => p)
  let tot := fun (w : J → A) => ∑ j, b j (z (w j))
  let side := fun (w : J → A) j => s (w j)
  have hw (v : I → A) : P.wt v = Q.wt (renameEquiv e v) := by
    change (∏ i, p.wt (v i)) = ∏ j, p.wt (v (e.symm j))
    simpa using e.prod_comp (fun j => p.wt (v (e.symm j)))
  have ho : tot ∘ (renameEquiv e) = fun (v : I → A) => ∑ i, b (e i) (z (v i)) := by
    funext v
    exact (by simpa [tot,renameEquiv] using (e.sum_comp (fun j => b j (z (v (e.symm j))))).symm)
  unfold listEntropy
  rw [← H_transport (renameEquiv e) P Q hw tot side, ho]
  apply H_side
  intro v w
  constructor
  · intro h
    funext j
    exact congrFun h (e.symm j)
  · intro h
    funext i
    simpa [side,renameEquiv] using congrFun h (e i)
/-- Split any injection into its image and the literal complement. -/
def embedCompl (e : I ↪ J) : I ⊕ {j : J // j ∉ Set.range e} ≃ J :=
  Equiv.ofBijective (Sum.elim e Subtype.val) (by
    constructor
    · intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (e.injective h)
        | inr j => exact False.elim (j.property ⟨i,h⟩)
      | inr i =>
        cases y with
        | inl j => exact False.elim (i.property ⟨j,h.symm⟩)
        | inr j => exact congrArg Sum.inr (Subtype.ext h)
    · intro j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,hi⟩ := hj
        exact ⟨.inl i,hi⟩
      · exact ⟨.inr ⟨j,hj⟩,rfl⟩)

theorem listEntropy_mono_embedding (p : Law A) (z : A → G) (s : A → S)
    (b : J → G →+ G) (e : I ↪ J) :
    listEntropy p z s (b ∘ e) ≤ listEntropy p z s b := by
  classical
  let ec := embedCompl e
  have h := listEntropy_inl p z s (b ∘ ec)
  have q := listEntropy_equiv p z s b ec
  exact h.trans_eq q

/-- Raw-list entropy budget for both the identity-only sublist in (12)
and the identity-plus-rows sublist for W in (13). The equality requested
is algebraic and permits singular/repeated homomorphisms. -/
theorem listEntropy_budget (p : Law A) (z : A → G) (s : A → S)
    (b : J → G →+ G) (a : I → G →+ G) (e : I ↪ J) (he : ∀ i, a i = b (e i)) :
    listEntropy p z s a ≤ H p z s + (listEntropy p z s b - H p z s) := by
  have h : a = b ∘ e := funext he
  rw [h]
  linarith [listEntropy_mono_embedding p z s b e]

#print axioms SlopesFinite.listEntropy_budget
end
end SlopesFinite
