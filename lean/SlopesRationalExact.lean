import SlopesRationalUpper
import SlopesRationalLower
import SlopesA3Closed
import Mathlib.Order.Filter.AtTopBot.Basic
namespace SlopesFinite.Worst
open DotLean.SlopeA Filter
open scoped BigOperators
noncomputable section
variable {k D : ℕ}

theorem representation (T : ℕ) (hd : 0<D) :
    RepresentsAt (r (k:=k) T) (s (k:=k) T D) D := by
  refine ⟨hd,given k D,1,⟨given_degree D,given_height hd⟩,one_bounded D,by simp,?_⟩
  simp [given_evaluates]

theorem complexity_of_base (T : ℕ) (hd : 0<D)
    (hb : 2^D*(k+1)^D < base (k:=k) T) :
    complexity (r (k:=k) T) (s (k:=k) T D)=some D := by
  classical
  have rep := representation (k:=k) T hd
  have ex : ∃ d, RepresentsAt (r (k:=k) T) (s (k:=k) T D) d := ⟨D,rep⟩
  have hmin : D ≤ Nat.find ex := by
    obtain ⟨_,P,Q,hP,hQ,hq,eq⟩ := Nat.find_spec ex
    exact lower_degree T D _ hd hb P Q hP.1 hQ.1 hQ.2 hq eq
  have eqn := le_antisymm (Nat.find_min' ex rep) hmin
  simp [complexity,ex,eqn]

theorem complexity_exact (T : ℕ) (hk : 0<k) (hd : 0<D)
    (ht : 2^D*(k+1)^D ≤ T) :
    complexity (r (k:=k) T) (s (k:=k) T D)=some D :=
  complexity_of_base T hd (ht.trans_lt (big_base hk))

theorem eventually_exact (hk : 0<k) (hd : 0<D) :
    ∀ᶠ T : ℕ in atTop, complexity (r (k:=k) T) (s (k:=k) T D)=some D :=
  eventually_atTop.mpr ⟨2^D*(k+1)^D,fun T h => complexity_exact T hk hd h⟩

end
end SlopesFinite.Worst
