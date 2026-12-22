import SlopesArrayEq9
/-! Diminishing conditional entropy increments on explicit independent
finite supports, prior to assigning a common law to the consecutive copies. -/
namespace ReuseEntropy.IndependentBlocks
noncomputable section
variable {A B D X Y S T U G : Type} [Fintype A] [Fintype B] [Fintype D]

theorem I_transport (e : A ≃ B) (p : Law A) (q : Law B) (hw : ∀ w, p.wt w = q.wt (e w))
    (x : B → X) (v : B → Y) (k : B → S) :
    I p (x ∘ e) (v ∘ e) (k ∘ e) = I q x v k := by
  unfold I
  rw [H_transport e p q hw]
  congr 1
  exact H_transport e p q hw v (pair k x)

theorem I_side (p : Law A) (x : A → X) (v : A → Y) (k : A → S) (d : A → T)
    (he : ∀ w t, k w = k t ↔ d w = d t) : I p x v k = I p x v d := by
  unfold I
  rw [H_side p v k d he]
  congr 1
  apply H_side
  intro w t
  simp only [pair,Prod.mk.injEq,he w t]

def swapTail : ((A × B) × D) ≃ ((A × D) × B) where
  toFun w := ((w.1.1,w.2),w.1.2)
  invFun w := ((w.1.1,w.2),w.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable [AddCommGroup G]
/-- General three-block version of the decreasing increments for (12):
adding B after independent D costs no more than adding B before D.
All six functions may be noninjective and nonuniform. -/
theorem diminishing (p : Law A) (q : Law B) (r : Law D) (x : A → G) (y : B → G) (n : D → G)
    (a : A → S) (b : B → T) (d : D → U) :
    H (prod (prod p r) q) (fun w => (x w.1.1 + n w.1.2) + y w.2) (split (split a d) b) -
        H (prod p r) (fun w => x w.1+n w.2) (split a d) ≤
    H (prod p q) (fun w => x w.1+y w.2) (split a b) - H p x a := by
  let L := prod (prod p q) r
  let R := prod (prod p r) q
  let X := fun (t : (A × D) × B) => y t.2
  let V := fun (t : (A × D) × B) => (x t.1.1+n t.1.2)+y t.2
  let K := split (split a d) b
  let K' := split (split a b) d
  have hw : ∀ w : (A × B) × D, L.wt w = R.wt (swapTail w) := by
    intro w
    change (p.wt w.1.1*q.wt w.1.2)*r.wt w.2 = (p.wt w.1.1*r.wt w.2)*q.wt w.1.2
    ring
  have hK : ∀ w t : (A × B) × D, (K ∘ swapTail) w = (K ∘ swapTail) t ↔ K' w = K' t := by
    intro w t
    simp [K,K',swapTail,split, and_assoc, and_left_comm, and_comm]
  have hV : V ∘ swapTail = fun (w : (A × B) × D) => (x w.1.1+y w.1.2)+n w.2 := by
    funext w
    change (x w.1.1+n w.2)+y w.1.2 = _
    abel
  have hI : I R X V K = I L (fun w => y w.1.2)
      (fun w => (x w.1.1+y w.1.2)+n w.2) K' := by
    rw [← I_transport swapTail L R hw X V K,I_side L _ _ _ K' hK,hV]
    rfl
  have hR := I_add_right (prod p r) q (fun w => x w.1+n w.2) y (split a d) b
  have hL := I_add_right p q x y a b
  rw [← hR,← hL]
  change I R X V K ≤ _
  rw [hI]
  exact independent_addNoiseDPI (prod p q) r (fun w => y w.2)
    (fun w => x w.1+y w.2) n (split a b) d

#print axioms ReuseEntropy.IndependentBlocks.diminishing
end
end ReuseEntropy.IndependentBlocks
