import S6Result
import S8Limits
/-! §9: the infimum is over *all* rational configurations of exact complexity,
with exactly k+3 known directions; not an infimum over the witness family. -/
set_option autoImplicit false
namespace DotComb.Worst
open Filter Finset Topology SlopesFinite DotLean.SlopeA DotComb.Slopes
noncomputable section

def admissible {k : ℕ} (d : ℕ) (r : Fin k → ℚ) (s : ℚ) : Prop :=
  (dirs r).card=k+3 ∧ some s∉dirs r ∧ complexity r s=some d

theorem of_distinct {k d : ℕ} {r : Fin k → ℚ} {s : ℚ}
    (hr : Function.Injective r) (h0 : ∀ i,r i≠0) (h1 : ∀ i,r i≠1)
    (s0 : s≠0) (s1 : s≠1) (hs : ∀ i,s≠r i) (degree : complexity r s=some d) :
    admissible d r s := by
  classical
  let B := (univ : Finset (Fin k)).image (fun i => some (r i))
  have zero : some 0∉B := by simp [B,h0]
  have one : some 1∉B := by simp [B,h1]
  have inf : (none : Option ℚ)∉B := by simp [B]
  have size : B.card=k := by
    dsimp only [B]
    rw [card_image_of_injective _ (fun _ _ eq => hr (Option.some.inj eq))]
    simp
  have sep : some s∉B := by
    intro hh;obtain ⟨i,_,hi⟩ := mem_image.mp hh;exact hs i (Option.some.inj hi).symm
  have dir : dirs r=insert none (insert (some 0) (insert (some 1) B)) := by
    ext b;simp [dirs,B]
  constructor
  · rw [dir]
    rw [card_insert_of_notMem (by simp [inf]),card_insert_of_notMem (by simp [zero]),
      card_insert_of_notMem one,size]
  · refine ⟨?_,degree⟩
    rw [dir]
    simp [sep,s0,s1]

/-- false=cardinality; true=entropy. -/
def gap {k : ℕ} (kind : Bool) (r : Fin k → ℚ) (s : ℚ) : ℝ := match kind with
  | true => 2-sInf (EntExponents (dirs r) (dirs_nonempty r) s)
  | false => 2-sInf (CardExponents (dirs r) (dirs_nonempty r) s)

def gaps (kind : Bool) (k d : ℕ) : Set ℝ :=
  {x | ∃ (r : Fin k → ℚ) (s : ℚ),admissible d r s ∧ x=gap kind r s}

theorem all_gap_lower {k d : ℕ} (kind : Bool) {x : ℝ} (hx : x∈gaps kind k d) :
    1/(5+360*((k:ℝ)+1)*d) ≤ x := by
  obtain ⟨r,s,adm,rfl⟩:=hx
  have h := theoremA r s
  rw [adm.2.2] at h
  cases kind with
  | true => exact h.1.1
  | false => exact h.2.1

def rate (k d T : ℕ) : ℝ :=
  2*Real.log (mass k d T:ℝ)/(Real.log (mass k d T:ℝ)+Real.log (maxBound k T:ℝ))

/-- A cofinal approximating family only supplies the UPPER bound for the
infimum. The LOWER bound used above applies to every admissible configuration. -/
theorem inf_sandwich {k d : ℕ} (hk : 0<k) (kind : Bool)
    (r : ℕ → Fin k → ℚ) (s : ℕ → ℚ)
    (ok : ∀ᶠ T in atTop, admissible d (r T) (s T))
    (up : ∀ᶠ T in atTop, gap kind (r T) (s T) ≤ 2-rate k d T) :
    1/(5+360*((k:ℝ)+1)*d) ≤ sInf (gaps kind k d) ∧
    sInf (gaps kind k d) ≤ 2/((k:ℝ)*d+1) := by
  have mem (T : ℕ) (hT : admissible d (r T) (s T)) : gap kind (r T) (s T)∈gaps kind k d :=
    ⟨r T,s T,hT,rfl⟩
  obtain ⟨T,hT⟩:=ok.exists
  have bounded : BddBelow (gaps kind k d) := ⟨_,fun _ hx => all_gap_lower kind hx⟩
  refine ⟨le_csInf ⟨_,mem T hT⟩ (fun _ hx => all_gap_lower kind hx),?_⟩
  have ev : ∀ᶠ t in atTop,sInf (gaps kind k d) ≤ 2-rate k d t := by
    filter_upwards [ok,up] with t ht h;exact (csInf_le bounded (mem t ht)).trans h
  have uu : sInf (gaps kind k d) ≤ 2-2*((k:ℝ)*d)/((k:ℝ)*d+1) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((tendsto_const_nhds (x:=(2:ℝ))).sub (projection_limit k d hk)) ev
  have pos : (0:ℝ)<(k:ℝ)*d+1 := by positivity
  rwa [show (2:ℝ)-2*((k:ℝ)*d)/((k:ℝ)*d+1)=2/((k:ℝ)*d+1) by field_simp;ring] at uu

theorem both_inf {k d : ℕ} (hk : 0<k) (r : ℕ → Fin k → ℚ) (s : ℕ → ℚ)
    (ok : ∀ᶠ T in atTop, admissible d (r T) (s T))
    (tests : ∀ᶠ T in atTop, rate k d T ≤ sInf (EntExponents (dirs (r T)) (dirs_nonempty _) (s T)) ∧
        rate k d T ≤ sInf (CardExponents (dirs (r T)) (dirs_nonempty _) (s T))) :
    ∀ kind, 1/(5+360*((k:ℝ)+1)*d) ≤ sInf (gaps kind k d) ∧
      sInf (gaps kind k d) ≤ 2/((k:ℝ)*d+1) := by
  intro kind;apply inf_sandwich hk kind r s ok
  filter_upwards [tests] with T hh
  cases kind with
  | true => exact sub_le_sub_left hh.1 2
  | false => exact sub_le_sub_left hh.2 2
end
end DotComb.Worst