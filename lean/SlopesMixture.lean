import SlopesRecover
namespace SlopesFinite.Mixture
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {I V : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
attribute [local instance] Classical.propDecidable

def mix (p : Law I) (q : ∀ i, Law (A i)) : Law (Sigma A) where
  wt := fun w => p.wt w.1 * (q w.1).wt w.2
  pos := fun w => mul_pos (p.pos _) ((q _).pos _)
  total := by
    rw [Fintype.sum_sigma]
    change (∑ i, ∑ a : A i, p.wt i*(q i).wt a) = 1
    calc
      _ = ∑ i, p.wt i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum,(q i).total,mul_one]
      _ = 1 := p.total

theorem marginal (p : Law I) (q : ∀ i, Law (A i)) (c : I) :
    fiber (mix p q) Sigma.fst c = p.wt c := by
  classical
  unfold fiber
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i, if i = c then p.wt i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = c
      · subst i; simp [mix,← Finset.mul_sum,(q c).total]
      · simp [h]
    _ = _ := by simp

theorem joint (p : Law I) (q : ∀ i, Law (A i)) (y : Sigma A → V) (c : I) (v : V) :
    fiber (mix p q) (pair y Sigma.fst) (v,c) = p.wt c * fiber (q c) (fun w => y ⟨c,w⟩) v := by
  classical
  unfold fiber
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : y ⟨c,w⟩ = v <;> simp [pair,mix,e]
  · intro i _ hi
    simp [pair,hi]
  · simp

theorem H_mix (p : Law I) (q : ∀ i, Law (A i)) (y : Sigma A → V) :
    H (mix p q) y Sigma.fst = ∑ i, p.wt i * entropy (q i) (fun a => y ⟨i,a⟩) := by
  classical
  unfold H
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ a : A i, -(p.wt i*(q i).wt a)*Real.log _) = p.wt i * ∑ a, _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hc : cp (mix p q) y Sigma.fst ⟨i,a⟩ = cp (q i) (fun w => y ⟨i,w⟩) (fun _ => ()) a := by
    rw [cp_unit]
    change fiber _ (pair y Sigma.fst) (y ⟨i,a⟩,i)/fiber _ Sigma.fst i = _
    rw [joint,marginal]
    field_simp [(p.pos i).ne']
  rw [hc]
  ring

end
end SlopesFinite.Mixture
