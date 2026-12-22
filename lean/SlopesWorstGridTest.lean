import SlopesWorstGrid
namespace DotLean.WorstGrid
open Finset SlopesFinite DotComb.Slopes DotComb.GridEntropy DotLean.SlopeA
noncomputable section

/-- The same finite test works for both exponents: entropy uses the uniform
grid law; cardinality uses its actual image as a subset of the rational plane. -/
theorem grid_tests {k T m : ℕ} (t : ℚ) (hm : 0< m) (den : t.den=m) (c : ℝ) :
    (EntBound (dirs (Worst.r (k:=k) T)) (dirs_nonempty _) t c →
      2*Real.log (m:ℝ) ≤ c*Real.log ((DotComb.Worst.maxBound k T*m:ℕ):ℝ)) ∧
    (CardBound (dirs (Worst.r (k:=k) T)) (dirs_nonempty _) t c →
      2*Real.log (m:ℝ) ≤ c*Real.log ((DotComb.Worst.maxBound k T*m:ℕ):ℝ)) := by
  classical
  letI : DecidableEq ℚ := Classical.decEq ℚ
  letI : DecidableEq (ℚ×ℚ) := Classical.decEq (ℚ×ℚ)
  let A := Sample m
  letI : Nonempty A := ⟨(⟨0,hm⟩,⟨0,hm⟩)⟩
  let X : A → ℚ×ℚ := xy
  let R := dirs (Worst.r (k:=k) T)
  let hn : R.Nonempty := dirs_nonempty _
  let B := DotComb.Worst.maxBound k T
  let p := uniformLaw A
  let h (b : Option ℚ) := entropy p (proj b ∘ X)
  let n (b : Option ℚ) := (support (proj b ∘ X)).card
  have cardA : Fintype.card A=m*m := by simp [A,Sample]
  have mp : (0:ℝ)< m := by exact_mod_cast hm
  have bp : (0:ℝ)<B*m := by dsimp [B,DotComb.Worst.maxBound]; positivity
  have cr (b : Option ℚ) (hb : b∈R) : n b ≤ B*m := known_card b hb
  have nz (b : Option ℚ) : 0<n b := card_pos.mpr ⟨_,(mem_support _ _).mpr ⟨Classical.choice (inferInstance : Nonempty A),rfl⟩⟩
  have inj : Function.Injective (proj (some t) ∘ X) := grid_injective t den
  have ct : n (some t) = m*m := by
    change (univ.image _).card=_
    rw [card_image_of_injective _ inj,card_univ,cardA]
  constructor
  · intro he
    have cn := ent_exponent_nonneg R hn t c he
    have target : h (some t) = 2*Real.log (m:ℝ) := by
      change entropy (uniformLaw A) _ = _
      rw [uniform_injective _ inj,cardA,Nat.cast_mul,Real.log_mul mp.ne' mp.ne'];ring
    have src (b : Option ℚ) (hb : b∈R) : h b ≤ Real.log ((B*m:ℕ):ℝ) := by
      apply (entropy_support p (proj b ∘ X)).trans
      have p0 : (0:ℝ)<n b := by exact_mod_cast nz b
      exact Real.log_le_log p0 (by exact_mod_cast cr b hb)
    have test := he A p X
    change h (some t) ≤ c * R.sup' hn h at test
    exact target.ge.trans (test.trans (mul_le_mul_of_nonneg_left (sup'_le hn h src) cn))
  · intro hc
    have cn := card_exponent_nonneg R hn t c hc
    let W := support X
    have wp : W.Nonempty := ⟨_,(mem_support _ _).mpr ⟨Classical.choice (inferInstance : Nonempty A),rfl⟩⟩
    have we (b : Option ℚ) : W.image (proj b) = support (proj b ∘ X) := by
      simp only [W,support,Finset.image_image,Function.comp_def]
    let U := R.sup' hn (fun b => ((W.image (proj b)).card:ℝ))
    have us : U ≤ ((B*m:ℕ):ℝ) := by
      apply sup'_le
      intro b hb;rw [we]
      exact_mod_cast cr b hb
    have u0 : 0 ≤ U := by
      obtain ⟨b,hb⟩ := hn
      exact (show (0:ℝ) ≤ ((W.image (proj b)).card:ℝ) by positivity).trans (le_sup' (fun u => ((W.image (proj u)).card:ℝ)) hb)
    have test := hc W wp
    change ((W.image (proj (some t))).card:ℝ) ≤ U^c at test
    rw [we] at test
    change (n (some t):ℝ) ≤ _ at test
    rw [ct,Nat.cast_mul] at test
    have topl := test.trans (Real.rpow_le_rpow u0 us cn)
    have ll := Real.log_le_log (mul_pos mp mp) topl
    have pos : (0:ℝ) < ((B*m:ℕ):ℝ) := by simpa using bp
    rw [Real.log_mul mp.ne' mp.ne',Real.log_rpow pos] at ll
    linarith

/-- The exact lower bound on both original exponents along the explicit
family. Includes D=1, arbitrary k,T (even k=0 or T=0, then M=1). -/
theorem both_exponent_lower (k T D : ℕ) (hd : 0<D) :
    let t := Worst.s (k:=k) T D
    let R := dirs (Worst.r (k:=k) T)
    let U := (Worst.M (k:=k) T D:ℝ)
    let b := (DotComb.Worst.maxBound k T:ℝ)
    2*Real.log U/(Real.log U+Real.log b) ≤ sInf (EntExponents R (dirs_nonempty _) t) ∧
    2*Real.log U/(Real.log U+Real.log b) ≤ sInf (CardExponents R (dirs_nonempty _) t) := by
  classical
  dsimp only
  let r := Worst.r (k:=k) T
  let t := Worst.s (k:=k) T D
  let m := Worst.M (k:=k) T D
  let B := DotComb.Worst.maxBound k T
  have hm : 0< m := Worst.M_pos _ _
  have hp : (0:ℝ)< m := by exact_mod_cast hm
  have b1 : (1:ℝ)<B := by exact_mod_cast (show 1<B by dsimp [B,DotComb.Worst.maxBound]; omega)
  have bp : (0:ℝ)<B := by linarith
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have pos := add_pos_of_nonneg_of_pos (Real.log_nonneg m1) (Real.log_pos b1)
  have num (c : ℝ) (hh : 2*Real.log (m:ℝ) ≤ c*Real.log ((B*m:ℕ):ℝ)) :
      2*Real.log (m:ℝ)/(Real.log (m:ℝ)+Real.log (B:ℝ)) ≤ c := by
    rw [div_le_iff₀ pos]
    rw [Nat.cast_mul,Real.log_mul bp.ne' hp.ne',add_comm] at hh
    exact hh
  have both := both_least (dirs r) (dirs_nonempty r) (by simp [dirs]) (by simp [dirs]) t
  have grid := grid_tests (k:=k) (T:=T) t hm (Worst.exact_denominator T D hd)
  exact ⟨num _ ((grid _).1 both.1.1),num _ ((grid _).2 both.2.1)⟩

end
end DotLean.WorstGrid
