import SlopesIndependentBlocks

/-! Actual independent-law equality and deterministic-observation inequality in
(9). The aggregate M and V may already be arbitrarily complicated functions
of their respective finite blocks. The map a need not be injective. -/
namespace ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A B X Y K T C D G : Type} [Fintype A] [Fintype B]

theorem cp_right (p : Law A) (q : Law B) (y : B → Y) (c : A → K) (d : B → T)
    (w : A × B) : cp (prod p q) (fun t => y t.2) (split c d) w = cp q y d w.2 := by
  have hf : fiber (prod p q) (pair (fun t => y t.2) (split c d))
          (pair (fun t => y t.2) (split c d) w) =
      fiber (prod p q) (split c (pair y d)) (c w.1,pair y d w.2) := by
    apply fiber_event
    intro t
    simp [pair, split, and_left_comm]
  unfold cp
  rw [hf, fiber_split]
  change _ / fiber (prod p q) (split c d) (c w.1,d w.2) = _
  rw [fiber_split]
  have nz := (fiber_pos p c w.1).ne'
  field_simp

theorem H_right (p : Law A) (q : Law B) (y : B → Y) (c : A → K) (d : B → T) :
    H (prod p q) (fun t => y t.2) (split c d) = H q y d := by
  unfold H
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ i : A, (-q.wt j * Real.log (cp q y d j)) * p.wt i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cp_right]
      change -(p.wt i * q.wt j) * _ = _
      ring
    _ = _ := by rw [← Finset.mul_sum, p.total, mul_one]

theorem H_split (p : Law A) (q : Law B) (x : A → X) (y : B → Y) (c : A → K) (d : B → T) :
    H (prod p q) (split x y) (split c d) = H p x c + H q y d := by
  change H (prod p q) (pair (fun t => x t.1) (fun t => y t.2)) _ = _
  rw [H_chain, H_left]
  congr 1
  calc
    _ = H (prod p q) (fun t => y t.2) (split (pair c x) d) := by
      apply H_side
      intro t w
      simp [pair, split, and_assoc, and_comm]
    _ = _ := H_right _ _ _ _ _

variable [AddCommGroup G]

/-- The first line of (9) as a finite-atom identity. In fact substitution of
any deterministic shift f(V), not just a homomorphism, is valid. -/
theorem eq9_affine (p : Law A) (q : Law B) (m : A → G) (v : B → Y) (f : Y → G)
    (c : A → K) (d : B → T) :
    H p m c + H q v d - H (prod p q) (fun t => m t.1 + f (v t.2)) (split c d) =
    H (prod p q) (fun t => v t.2)
      (pair (split c d) (fun t => m t.1 + f (v t.2))) := by
  let obs := fun (t : A × B) => m t.1 + f (v t.2)
  have e : H (prod p q) (pair obs (fun t => v t.2)) (split c d) =
      H (prod p q) (split m v) (split c d) := by
    apply H_recode
    intro i j _
    change (m i.1 + f (v i.2), v i.2) = (m j.1 + f (v j.2), v j.2) ↔
      (m i.1, v i.2) = (m j.1,v j.2)
    constructor
    · intro h
      have he := congrArg Prod.snd h
      change v i.2 = v j.2 at he
      have hs := congrArg Prod.fst h
      change m i.1 + f (v i.2) = m j.1 + f (v j.2) at hs
      rw [he] at hs
      exact Prod.ext (add_right_cancel hs) he
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change m i.1 = m j.1 at h1
      change v i.2 = v j.2 at h2
      rw [h1, h2]
  rw [H_chain, H_split] at e
  change _ - H _ obs _ = H _ _ (pair _ obs)
  linarith

/-- (9) inequality for an explicit finer observation, whose decoding is
the only local input. This is an algebraic restriction on observations,
not an entropy inequality assumed of the summands. -/
theorem eq9_terms (p : Law A) (q : Law B) (m : A → G) (v : B → Y) (f : Y → G)
    (c : A → K) (d : B → T) (terms : A × B → D) (decode : D → G)
    (hdecode : ∀ t : A × B, decode (terms t) = m t.1 + f (v t.2)) :
    H (prod p q) (fun t => v t.2) (pair (split c d) terms) ≤
      H p m c + H q v d - H (prod p q) (fun t => m t.1 + f (v t.2)) (split c d) := by
  rw [eq9_affine]
  let g : (K × T) × D → (K × T) × G := fun u => (u.1,decode u.2)
  have h := conditioning (prod p q) (fun t => v t.2) (pair (split c d) terms) g
  have e : g ∘ pair (split c d) terms =
      pair (split c d) (fun t => m t.1 + f (v t.2)) := by
    funext t
    change (_, decode (terms t)) = (_, m t.1 + f (v t.2))
    rw [hdecode]; rfl
  simpa only [e] using h

#print axioms ReuseEntropy.IndependentBlocks.eq9_affine
#print axioms ReuseEntropy.IndependentBlocks.eq9_terms
end
end ReuseEntropy.IndependentBlocks
