import S6Closure
import S6Steps
import SlopesGridEntropy
set_option autoImplicit false
namespace DotComb.Slopes
open Finset SlopesFinite DotComb.GridEntropy
noncomputable section

def dirs {F : Type} [Field F] {k : Nat} (r : Fin k → F) : Finset (Option F) := by
  classical exact insert none (insert (some 0) (insert (some 1) (univ.image (fun i => some (r i)))))

lemma dirs_nonempty {F : Type} [Field F] {k : Nat} (r : Fin k → F) : (dirs r).Nonempty := by
  classical exact ⟨none,by simp [dirs]⟩

theorem known {F : Type} [Field F] {k d : Nat} (r : Fin k → F) (b : Option F) (hb : b∈dirs r)
    (z : F×F) (hz : z∈(box r d).product (box r d)) : proj b z∈box r (d+1) := by
  classical
  obtain ⟨x,y⟩:=mem_product.mp hz
  simp [dirs] at hb
  rcases hb with rfl|rfl|rfl|⟨i,rfl⟩
  · exact nested r y
  · simpa [proj] using nested r x
  · simpa [proj] using add_mem r x y
  · exact coord_mem r i x y

def NoRatio {F : Type} [Field F] {k : Nat} (r : Fin k → F) (s : F) (d : Nat) : Prop :=
  ∀ u∈box r d,∀ v∈box r d,v≠0 → s≠u/v

private lemma logbig {n : Nat} (h : 2≤n) : 0<Real.log (n:ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1<n by omega))

theorem ent_test {F : Type} [Field F] {k d : Nat} (r : Fin k → F) (s : F)
    (absent : NoRatio r s (d+1)) (c : ℝ) (hs : EntBound (dirs r) (dirs_nonempty r) s c) :
    0≤c ∧ 2*Real.log ((box r d).card:ℝ) ≤ c*Real.log ((box r (d+1)).card:ℝ) := by
  classical
  let A := box r d
  let W := A.product A
  have ex : W.Nonempty := nonempty_product.mpr ⟨⟨0,(zero_one r).1⟩,⟨0,(zero_one r).1⟩⟩
  letI : Nonempty W := ex.to_subtype
  let p := uniformLaw W
  let xy : W → F×F := Subtype.val
  let h (b : Option F) := entropy p (proj b ∘ xy)
  have tg : Function.Injective (proj (some s) ∘ xy) := by
    intro a b eq
    apply Subtype.ext
    exact (grid_inj s (fun _ hx _ hy => diff_mem r hx hy) absent a.property b.property eq)
  have z := uniform_injective _ tg
  have cards : Fintype.card W=A.card*A.card := by simp [W,Finset.card_product]
  have apos : 0 < (A.card:ℝ) := by have := card_two (d:=d) r; exact_mod_cast (show 0<A.card by dsimp [A];omega)
  have tz : h (some s) = 2*Real.log (A.card:ℝ) := by
    change entropy (uniformLaw W) _ = _
    rw [z,cards,Nat.cast_mul,Real.log_mul apos.ne' apos.ne'];ring
  have test := hs W p xy
  change h (some s) ≤ c*(dirs r).sup' (dirs_nonempty r) h at test
  rw [tz] at test
  have nonneg : 0 ≤ (dirs r).sup' (dirs_nonempty r) h :=
    (entropy_nonnegative p (proj none ∘ xy)).trans (le_sup' h (by simp [dirs] : none∈dirs r))
  have lh := logbig (card_two (d:=d) r)
  change 0 < Real.log (A.card:ℝ) at lh
  have c0 : 0≤c := by by_contra! hn;have := mul_nonpos_of_nonpos_of_nonneg hn.le nonneg;linarith
  refine ⟨c0,test.trans (mul_le_mul_of_nonneg_left (sup'_le _ _ ?_) c0)⟩
  intro b hb
  have hbnd := entropy_support p (proj b ∘ xy)
  apply hbnd.trans
  apply Real.log_le_log
  · have w : W := Classical.choice (inferInstance : Nonempty W)
    have pos : (support (proj b ∘ xy)).Nonempty := ⟨_,(mem_support _ _).2 ⟨w,rfl⟩⟩
    exact_mod_cast card_pos.mpr pos
  · exact_mod_cast card_le_card (show support (proj b ∘ xy) ⊆ box r (d+1) by
       intro u hu;obtain ⟨w,rfl⟩ := (mem_support _ _).1 hu;exact known r b hb _ w.property)

theorem card_test {F : Type} [Field F] {k d : Nat} (r : Fin k → F) (s : F)
    (absent : NoRatio r s (d+1)) (c : ℝ) (hs : CardBound (dirs r) (dirs_nonempty r) s c) :
    0≤c ∧ 2*Real.log ((box r d).card:ℝ) ≤ c*Real.log ((box r (d+1)).card:ℝ) := by
  classical
  let A := box r d
  let W := A.product A
  have ex : W.Nonempty := nonempty_product.mpr ⟨⟨0,(zero_one r).1⟩,⟨0,(zero_one r).1⟩⟩
  let h (b : Option F) := ((W.image (proj b)).card:ℝ)
  let M := (dirs r).sup' (dirs_nonempty r) h
  have bmax : M ≤ ((box r (d+1)).card:ℝ) := by
    apply sup'_le;intro b hb
    dsimp only [h]
    exact_mod_cast card_le_card (show W.image (proj b) ⊆ box r (d+1) by
      intro u hu;obtain ⟨w,hw,rfl⟩:=mem_image.mp hu;exact known r b hb _ hw)
  have m1 : 1≤M := by
    apply le_trans _ (le_sup' h (by simp [dirs] : none∈dirs r))
    change (1:ℝ) ≤ (W.image (proj none)).card
    have hp : 1 ≤ (W.image (proj none)).card := card_pos.mpr (ex.image (proj none))
    exact_mod_cast hp
  have A2 := card_two (d:=d) r
  change 2≤A.card at A2
  have Aval : (2:ℝ)≤A.card := by exact_mod_cast A2
  have target := grid_image_card A (box r (d+1)) s (fun _ hx _ hy => diff_mem r hx hy) absent
  have test := hs W ex
  change ((A.product A).image (linear s)).card ≤ M^c at test
  rw [target,Nat.cast_pow] at test
  have c0 : 0≤c := by
    by_contra! hn;have := Real.rpow_le_one_of_one_le_of_nonpos m1 hn.le;nlinarith
  have posA : 0<(A.card:ℝ) := by linarith
  have Bpos : 0<((box r (d+1)).card:ℝ) := by linarith
  have test' := test.trans (Real.rpow_le_rpow (by linarith : 0≤M) bmax c0)
  have logb := Real.log_le_log (pow_pos posA 2) test'
  rw [Real.log_pow,Real.log_rpow Bpos] at logb
  exact ⟨c0,by simpa using logb⟩

end
end DotComb.Slopes
