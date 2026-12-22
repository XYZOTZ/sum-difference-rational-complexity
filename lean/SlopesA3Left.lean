import SlopesA3Closed

/-! The exponents in (1) are genuine least exponents, not unattained infima.
Each finite observation defines a closed constraint; all have common exponent 2. -/
namespace DotLean.SlopeA
open Finset ReuseEntropy SlopesFinite
noncomputable section
variable {F : Type} [Field F]

theorem entExponents_closed (R : Finset (Option F)) (hR : R.Nonempty) (s : F) :
    IsClosed (EntExponents R hR s) := by
  suffices h : closure (EntExponents R hR s) = EntExponents R hR s by
    rw [← h]; exact isClosed_closure
  apply Set.Subset.antisymm _ subset_closure
  intro c hc Ω hf p xy
  let a := entropy p (proj (some s) ∘ xy)
  let b := R.sup' hR (fun r => entropy p (proj r ∘ xy))
  have closed : IsClosed {z:ℝ | a ≤ z*b} := isClosed_le continuous_const (continuous_id.mul continuous_const)
  have hs : EntExponents R hR s ⊆ {z:ℝ | a ≤ z*b} := fun _ hz => hz Ω p xy
  exact closure_minimal hs closed hc

theorem cardExponents_closed (R : Finset (Option F)) (hR : R.Nonempty) (s : F) :
    IsClosed (CardExponents R hR s) := by
  classical
  suffices h : closure (CardExponents R hR s) = CardExponents R hR s by
    rw [← h]; exact isClosed_closure
  apply Set.Subset.antisymm _ subset_closure
  intro c hc W hW
  let a := ((W.image (proj (some s))).card:ℝ)
  let b := R.sup' hR (fun r => ((W.image (proj r)).card:ℝ))
  obtain ⟨r,hr⟩ := hR
  have hp : (0:ℝ) < (W.image (proj r)).card := by exact_mod_cast Finset.card_pos.mpr (hW.image _)
  have hb : 0 < b := hp.trans_le (Finset.le_sup' (fun t => ((W.image (proj t)).card:ℝ)) hr)
  have closed : IsClosed {z:ℝ | a ≤ b^z} := isClosed_le continuous_const (Real.continuous_const_rpow hb.ne')
  have hs : CardExponents R _ s ⊆ {z:ℝ | a ≤ b^z} := fun _ hz => hz W hW
  exact closure_minimal hs closed hc

/-- Both card and entropy exponents in (3) are attained by admissible exponents. -/
theorem both_least (R : Finset (Option F)) (hR : R.Nonempty)
    (h0 : some (0:F) ∈ R) (hInf : none ∈ R) (s : F) :
    IsLeast (EntExponents R hR s) (sInf (EntExponents R hR s)) ∧
    IsLeast (CardExponents R hR s) (sInf (CardExponents R hR s)) := by
  have he := trivial_entropy_two R hR h0 hInf s
  have hc := entropy_to_card R hR s _ he
  have eb : BddBelow (EntExponents R hR s) := ⟨0,fun c h => ent_exponent_nonneg R hR s c h⟩
  have cb : BddBelow (CardExponents R hR s) := ⟨0,fun c h => card_exponent_nonneg R hR s c h⟩
  exact ⟨⟨(entExponents_closed R hR s).csInf_mem ⟨2,he⟩ eb,fun _ hx => csInf_le eb hx⟩,
         ⟨(cardExponents_closed R hR s).csInf_mem ⟨2,hc⟩ cb,fun _ hx => csInf_le cb hx⟩⟩

end
end DotLean.SlopeA
