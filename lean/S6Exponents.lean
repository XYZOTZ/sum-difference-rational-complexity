import S6Limits
import S6Numeric
import S6Double
set_option autoImplicit false
namespace DotComb.Slopes
open Finset SlopesFinite
noncomputable section
variable {F : Type} [Field F] {k : ℕ}

def BelowRatio (r : Fin k → F) (s : F) (D : ℕ) := ∀ d,0<d → d<D → NoRatio r s d

theorem finite_lower (r : Fin k → F) (s : F) (D : ℕ) (hD : 0<D)
    (hb : BelowRatio r s D) (c : ℝ) (c0 : 0≤c)
    (test : ∀ d, NoRatio r s (d+1) → 2*Real.log ((box r d).card:ℝ) ≤ c*Real.log ((box r (d+1)).card:ℝ)) :
    2-21*((k:ℝ)+1)/D ≤ c := by
  by_cases hd : 8*(k+1)≤D
  · let l := (D-1)/2
    obtain ⟨lp,kl,du,_,_⟩ := floor_bounds k D hd
    obtain ⟨j,lj,jl,sm⟩ := log_step (fun n => (box r n).card) k l lp
      (fun n => by have := card_two (d:=n) r;omega) (box_double r kl)
    have jD : j+1<D := by dsimp [l] at jl;omega
    have pos : 0<Real.log ((box r j).card:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < (box r j).card from card_two r))
    exact ratio_lower c _ _ k D hd pos c0 (test j (hb _ (by omega) jD)) sm
  · have dp : 0<(D:ℝ) := by exact_mod_cast hD
    have sm : (D:ℝ) ≤ 8*((k:ℝ)+1) := by exact_mod_cast (show D≤8*(k+1) by omega)
    have bound : (2:ℝ) ≤ 21*((k:ℝ)+1)/D := (le_div_iff₀ dp).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    linarith

theorem ent_candidate_lower (r : Fin k → F) (s : F) (D : ℕ) (hD : 0<D)
    (hb : BelowRatio r s D) {c : ℝ} (hc : EntBound (dirs r) (dirs_nonempty r) s c) :
    2-21*((k:ℝ)+1)/D ≤ c :=
  finite_lower r s D hD hb c (ent_nonnegative r s c hc) (fun _ hn => (ent_test r s hn c hc).2)

theorem card_candidate_lower (r : Fin k → F) (s : F) (D : ℕ) (hD : 0<D)
    (hb : BelowRatio r s D) {c : ℝ} (hc : CardBound (dirs r) (dirs_nonempty r) s c) :
    2-21*((k:ℝ)+1)/D ≤ c :=
  finite_lower r s D hD hb c (card_nonnegative r s c hc) (fun _ hn => (card_test r s hn c hc).2)

theorem ent_gap (r : Fin k → F) (s : F) (D : ℕ) (hD : 0<D)
    (hb : BelowRatio r s D) :
    2-sInf (EntExponents (dirs r) (dirs_nonempty r) s) ≤ 21*((k:ℝ)+1)/D := by
  have low := le_csInf (s:=EntExponents (dirs r) (dirs_nonempty r) s) ⟨2,ent_feasible_two r s⟩
    (fun c hc => ent_candidate_lower r s D hD hb hc)
  linarith

theorem card_gap (r : Fin k → F) (s : F) (D : ℕ) (hD : 0<D)
    (hb : BelowRatio r s D) :
    2-sInf (CardExponents (dirs r) (dirs_nonempty r) s) ≤ 21*((k:ℝ)+1)/D := by
  have low := le_csInf (s:=CardExponents (dirs r) (dirs_nonempty r) s) ⟨2,card_feasible_two r s⟩
    (fun c hc => card_candidate_lower r s D hD hb hc)
  linarith

theorem infinite_ent (r : Fin k → F) (s : F) (absence : ∀ n,0<n → NoRatio r s n) :
    sInf (EntExponents (dirs r) (dirs_nonempty r) s)=2 := by
  let S := EntExponents (dirs r) (dirs_nonempty r) s
  have two : 2∈S := ent_feasible_two r s
  refine le_antisymm (csInf_le (s:=S) ⟨0,fun c h => ent_nonnegative r s c h⟩ two) ?_
  apply le_csInf (s:=S) ⟨2,two⟩
  intro c hc
  exact unbounded_lower c (21*((k:ℝ)+1)) (by positivity) (fun n hn => ent_candidate_lower r s n hn (fun d h _ => absence d h) hc)

theorem infinite_card (r : Fin k → F) (s : F) (absence : ∀ n,0<n → NoRatio r s n) :
    sInf (CardExponents (dirs r) (dirs_nonempty r) s)=2 := by
  let S := CardExponents (dirs r) (dirs_nonempty r) s
  have two : 2∈S := card_feasible_two r s
  refine le_antisymm (csInf_le (s:=S) ⟨0,fun c h => card_nonnegative r s c h⟩ two) ?_
  apply le_csInf (s:=S) ⟨2,two⟩
  intro c hc
  exact unbounded_lower c (21*((k:ℝ)+1)) (by positivity) (fun n hn => card_candidate_lower r s n hn (fun d h _ => absence d h) hc)
end
end DotComb.Slopes