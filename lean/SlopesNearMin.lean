import SlopesIndependentBlocks
/-! The approximate minimization in §3 is an actual choice of one admissible
state, not a postulated entropy minimizer and not an assumption of compactness.
The resulting scalar bounds are deliberately kept separate from the construction
of the family of all side-information laws and from its term-wise iteration. -/
namespace SlopesFinite
open scoped BigOperators
noncomputable section

/-- An arbitrary bounded-below real objective on a nonempty family admits an
epsilon-near optimizer even when no minimizing element exists. -/
theorem nearMin {A : Type*} (f : A → ℝ) (origin : A) (hb : BddBelow (Set.range f))
    {ε : ℝ} (hε : 0 < ε) : ∃ a, ∀ t, f a ≤ f t + ε := by
  let s := Set.range f
  have hn : s.Nonempty := ⟨f origin,origin,rfl⟩
  have hl : sInf s < sInf s + ε := by linarith
  obtain ⟨v,hv,he⟩ := exists_lt_of_csInf_lt hn hl
  obtain ⟨a,rfl⟩ := hv
  refine ⟨a, fun t => ?_⟩
  have ht : sInf s ≤ f t := csInf_le hb ⟨t,rfl⟩
  linarith

/-- Concrete comparison with the no-side-information origin: (7) and (8)
hold for one and the same chosen object, not separately chosen optimizers. -/
theorem nearMin_budget {A : Type*} (h Φ : A → ℝ) (origin : A) (K : ℝ) (hK : 1 ≤ K)
    (bounded : ∀ a, h a ≤ h origin) (dominates : ∀ a, h a ≤ Φ a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a, 0 ≤ Φ a - h a ∧
      Φ a - h a ≤ (Φ origin - h origin) + ε - (K-1)*(h origin - h a) ∧
      ∀ t, Φ a - Φ t ≤ K*(h a-h t) + ε := by
  let f := fun a => Φ a - K*h a
  have hb : BddBelow (Set.range f) := by
    refine ⟨-(K-1)*h origin, ?_⟩
    rintro v ⟨a,rfl⟩
    have hh := mul_le_mul_of_nonneg_left (bounded a) (sub_nonneg.mpr hK)
    dsimp [f]
    linarith [dominates a]
  obtain ⟨a,ha⟩ := nearMin f origin hb hε
  have h0 := ha origin
  dsimp [f] at h0
  refine ⟨a, sub_nonneg.mpr (dominates a), by linarith, ?_⟩
  intro t
  have ht := ha t
  dsimp [f] at ht
  linarith

/-- First inequality of (6) from (7). Positivity of J is explicit. -/
theorem eq6_first {J Hstar h E ε δ : ℝ} (hJ : 0 < J) (hδ : 0 ≤ δ)
    (budget : δ ≤ E+ε-((1+1/J)-1)*(Hstar-h)) : Hstar-h ≤ J*(E+ε) := by
  have h1 : (Hstar-h)/J ≤ E+ε := by
    have e : ((1+1/J)-1)*(Hstar-h) = (Hstar-h)/J := by ring
    rw [e] at budget
    linarith
  simpa [mul_comm] using (div_le_iff₀ hJ).mp h1

/-- Elementary last step from (8), (9), and the single-summand chain
identity to (10). This scalar lemma does not claim the probabilistic inputs. -/
theorem eq10_of_8_9 {ΦU ΦY Φref Φsum h hstar hsum hU K ε : ℝ}
    (eq8 : ΦY - Φref ≤ K*(h-hstar)+ε)
    (eq9 : Φref ≤ ΦU+ΦY-Φsum)
    (single : h-hstar = hsum-hU) : Φsum-ΦU ≤ K*(hsum-hU)+ε := by
  rw [← single]
  linarith

end
end SlopesFinite
