import SlopesGridInfo
/-! Unconditional proof of manuscript Lemma E (11), from primitive finite
atom weights, the raw table of endomorphisms, and its distinct labeled slots.
All eight probability/budget premises of the baseline eq11_shannon are
constructed here. The same single primed variable is used by every row. -/
namespace SlopesFinite
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {A G S J : Type} [Fintype A] [AddCommGroup G] [Fintype J] [DecidableEq J]

theorem lemmaE (p : Law A) (z : A → G) (side : A → S) (b : J → G →+ G)
    (L : ℕ) (α : Fin L → G →+ G) : LemmaE p z side b L α := by
  intro hL slot ids rows
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  let Y : State G := ⟨A,inferInstance,S,p,z,side⟩
  let seq := fun t => State.h (State.iidPrefix Y (t-1))
  let u := listEntropy p z side b-H p z side
  let d := Grid.D z side (n+1)
  let P := Grid.law p (n+1)
  have s1 : seq 1 = H p z side := rfl
  have adj : ∀ t, 1 ≤ t → t < n+1 → seq (t+2) - seq (t+1) ≤ seq (t+1) - seq t := by
    intro t ht _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simpa [seq] using State.iidPrefix_diminishing Y j
  let emb : Fin (n+1+1) ↪ J :=
    ⟨fun i => slot (.inl i), fun _ _ h => Sum.inl.inj (slot.injective h)⟩
  have budget : seq (n+1+1) ≤ seq 1+u := by
    have hb := (State.eq12_in_list Y b (n+1) emb ids).2
    change State.h (State.iidPrefix Y (n+1))-H p z side ≤ u at hb
    change State.h (State.iidPrefix Y (n+1)) ≤ H p z side + u
    linarith
  have mi (i : Fin (n+1)) : I P d.z' (d.raw i) d.c = seq (n+1+1)-seq (n+1) := by
    rw [Grid.blockMI]
    change _ = State.h (State.iidPrefix Y (n+1))-State.h (State.iidPrefix Y n)
    rw [State.iidPrefix_list,State.iidPrefix_list]
  have wb : H P (d.totalW α) d.c ≤ seq 1+u := by
    rw [s1]
    have he := Grid.W_budget p z side α b slot ids rows
    dsimp only [u]
    change H P (d.totalW α) d.c ≤ listEntropy p z side b at he
    linarith
  have result := d.eq11_shannon α P hL seq u adj budget (Grid.rowFactors p z side α)
    (Grid.headPrime p z side) mi wb (Grid.dropPrime p z side α) (Grid.dropRows p z side α)
  rw [Grid.H_target,s1] at result
  exact result

#print axioms SlopesFinite.lemmaE
end
end SlopesFinite
