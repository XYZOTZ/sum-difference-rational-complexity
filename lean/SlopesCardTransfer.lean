import SlopesFieldProjection
import SlopesGridEntropy

/-! Entropic bounds imply cardinal bounds: choose exactly one representative
    in W of each *target* fiber and draw uniformly over those representatives.
    Uniform draws on W itself are in general not sufficient. -/
namespace DotLean.SlopeA
open Finset SlopesFinite ReuseEntropy DotComb.GridEntropy
noncomputable section
variable {F : Type} [Field F]

/-- The chosen representatives live in W and their distinct target values
    exhaust the original target image. -/
theorem representatives [DecidableEq F] (W : Finset (F×F)) (s : F) :
    ∃ g : ↥(W.image (proj (some s))) → F×F, (∀ j, g j ∈ W) ∧
      ∀ j, proj (some s) (g j) = j.1 := by
  classical
  have h (j : W.image (proj (some s))) := mem_image.mp j.property
  choose g hg hproj using h
  exact ⟨g,hg,hproj⟩

/-- Every entropy certificate c is nonnegative on a field. A uniform horizontal
    two-point sample proves this even if no horizontal source direction is listed. -/
theorem ent_exponent_nonneg (R : Finset (Option F)) (hR : R.Nonempty) (s : F) (c : ℝ)
    (he : EntBound R hR s c) : 0 ≤ c := by
  classical
  let x (b : Bool) : F := if b then 1 else 0
  let xy (b : Bool) : F×F := (x b,0)
  let p := uniformLaw Bool
  have inj : Function.Injective (proj (some s) ∘ xy) := by
    intro i j h
    cases i <;> cases j <;> simp_all [xy,x,proj]
  have ht := uniform_injective (proj (some s) ∘ xy) inj
  have hlog : 0 < Real.log (Fintype.card Bool : ℝ) := by simp; exact Real.log_pos (by norm_num)
  have hpos : 0 < entropy p (proj (some s) ∘ xy) := ht.symm ▸ hlog
  obtain ⟨r,hr⟩ := hR
  have hs : 0 ≤ R.sup' ⟨r,hr⟩ (fun a => entropy p (proj a ∘ xy)) :=
    (entropy_nonnegative p (proj r ∘ xy)).trans (le_sup' (fun a => entropy p (proj a ∘ xy)) hr)
  by_contra! hc
  exact (not_lt_of_ge (by simpa [p] using he Bool (uniformLaw Bool) xy))
    (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hc.le hs) hpos)

/-- Transfer on any field, finite or infinite, with a genuinely nonempty finite W. -/
theorem entropy_to_card (R : Finset (Option F)) (hR : R.Nonempty) (s : F) (c : ℝ)
    (he : EntBound R hR s c) : CardBound R hR s c := by
  intro W hW
  classical
  let T := W.image (proj (some s))
  have hT : T.Nonempty := hW.image _
  letI : Nonempty T := let ⟨a,ha⟩ := hT; ⟨⟨a,ha⟩⟩
  let p := uniformLaw T
  obtain ⟨g,hg,hproj⟩ := representatives W s
  have inj : Function.Injective (proj (some s) ∘ g) := by
    intro i j eq
    apply Subtype.ext
    exact (hproj i).symm.trans (eq.trans (hproj j))
  let U := R.sup' hR (fun r => ((W.image (proj r)).card:ℝ))
  have hU : 0 < U := by
    obtain ⟨a,ha⟩ := hR
    have hn : 0<((W.image (proj a)).card:ℝ) := by exact_mod_cast card_pos.mpr (hW.image _)
    exact hn.trans_le (le_sup' (fun r => ((W.image (proj r)).card:ℝ)) ha)
  have hc := ent_exponent_nonneg R hR s c he
  have hx (r : Option F) (hr : r∈R) :
      entropy p (proj r ∘ g) ≤ Real.log U := by
    let V := support (proj r ∘ g)
    have sub : V ⊆ W.image (proj r) := by
      intro a ha
      obtain ⟨j,rfl⟩ := (mem_support (proj r ∘ g) a).mp ha
      exact mem_image.mpr ⟨g j,hg j,rfl⟩
    have hn : V.Nonempty := ⟨_,(mem_support (proj r ∘ g) _).mpr ⟨Classical.choice (inferInstance : Nonempty T),rfl⟩⟩
    have hN : 0 < (V.card:ℝ) := by exact_mod_cast card_pos.mpr hn
    have hle : (V.card:ℝ) ≤ ((W.image (proj r)).card:ℝ) := by exact_mod_cast card_le_card sub
    exact (entropy_support p _).trans (Real.log_le_log hN (hle.trans (le_sup' (fun r => ((W.image (proj r)).card:ℝ)) hr)))
  have hbound := (he T p g).trans (mul_le_mul_of_nonneg_left (Finset.sup'_le hR _ hx) hc)
  have ht : entropy p (proj (some s) ∘ g) = Real.log (T.card:ℝ) := by
    simpa [p,T] using uniform_injective (proj (some s) ∘ g) inj
  rw [ht] at hbound
  have hTp : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  change (T.card:ℝ) ≤ U^c
  rw [← Real.exp_log hTp,Real.rpow_def_of_pos hU]
  exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hbound)

/-- Even the infimum interpretation of a minimal admissible exponent is
    legitimate: every cardinal certificate is nonnegative (two horizontal points). -/
theorem card_exponent_nonneg (R : Finset (Option F)) (hR : R.Nonempty) (s : F) (c : ℝ)
    (he : CardBound R hR s c) : 0 ≤ c := by
  classical
  let W : Finset (F×F) := {(0,0),(1,0)}
  have hw : W.Nonempty := ⟨(0,0), by simp [W]⟩
  have hv : W.image (proj (some s)) = {0,1} := by simp [W,proj]
  have h := he W hw
  rw [hv] at h
  have hi : (({(0:F),1}:Finset F).card:ℝ)=2 := by simp
  rw [hi] at h
  obtain ⟨a,ha⟩ := hR
  have hn : (1:ℝ) ≤ (W.image (proj a)).card := by exact_mod_cast card_pos.mpr (hw.image _)
  have hU := hn.trans (le_sup' (fun r => ((W.image (proj r)).card:ℝ)) ha)
  by_contra! hc
  exact (not_le_of_gt (by norm_num : (1:ℝ)<2)) (h.trans (Real.rpow_le_one_of_one_le_of_nonpos hU hc.le))

/-- Section 1 equation (3), left-hand side for both infimal exponents, for any
    finite positive complexity certificate. FieldB is the precise remaining input. -/
theorem left_both {k : ℕ} (R : Finset (Option F)) (hR : R.Nonempty) (r : Fin k → F)
    (h0 : some (0:F) ∈ R) (h1 : some (1:F) ∈ R) (hInf : none ∈ R) (hr : ∀i, some (r i)∈R)
    (P Q : MvPolynomial (Fin k) ℤ) (s : F) (d : ℕ)
    (hQ : Q.eval₂ (Int.castRingHom F) r ≠ 0)
    (hs : s=P.eval₂ (Int.castRingHom F) r/Q.eval₂ (Int.castRingHom F) r)
    (hB : FieldB r P Q d) :
    1/(5+360*((k:ℝ)+1)*(d:ℝ)) ≤ 2-sInf (EntExponents R hR s) ∧
    1/(5+360*((k:ℝ)+1)*(d:ℝ)) ≤ 2-sInf (CardExponents R hR s) := by
  have he := left_entropy R hR r h0 h1 hInf hr P Q s d hQ hs hB
  have hc := entropy_to_card R hR s _ he
  have eb : BddBelow (EntExponents R hR s) := ⟨0,fun c h => ent_exponent_nonneg R hR s c h⟩
  have cb : BddBelow (CardExponents R hR s) := ⟨0,fun c h => card_exponent_nonneg R hR s c h⟩
  have hE := csInf_le eb (show slopeCoeff k d ∈ EntExponents R hR s from he)
  have hC := csInf_le cb (show slopeCoeff k d ∈ CardExponents R hR s from hc)
  unfold slopeCoeff at hE hC
  constructor <;> linarith
end
end DotLean.SlopeA
