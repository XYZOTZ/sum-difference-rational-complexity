import SlopesRecover
import SlopesZeroMass
namespace SlopesFinite.Cells
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {A X Y : Type} [Fintype A]
attribute [local instance] Classical.propDecidable

abbrev Cell (x : A → X) (c : X) := {i : A // x i = c}
instance cellFt (x : A → X) (c : X) : Fintype (Cell x c) := Fintype.ofFinite _

theorem sum_cell (x : A → X) (c : X) (f : A → ℝ) :
    ∑ i : Cell x c, f i.val = ∑ i, if x i = c then f i else 0 := by
  classical
  let e : Cell x c ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
  have h := ZeroMass.sum_embed e (fun i => if x i = c then f i else 0) (by
    intro y hy
    have hh : x y ≠ c := fun he => hy ⟨⟨y,he⟩,rfl⟩
    simp [hh])
  calc
    _ = ∑ i : Cell x c, (if x i.val = c then f i.val else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [if_pos i.2]
    _ = _ := h

theorem mass_positive (p : Law A) (x : A → X) (c : support x) : 0 < fiber p x c.1 := by
  obtain ⟨i,hi⟩ := (mem_support _ _).mp c.2
  rw [← hi]
  exact fiber_pos p x i

def conditional (p : Law A) (x : A → X) (c : support x) : Law (Cell x c.1) where
  wt := fun w => p.wt w.1 / fiber p x c.1
  pos := fun w => div_pos (p.pos _) (mass_positive p x c)
  total := by
    classical
    rw [← Finset.sum_div,sum_cell]
    change fiber p x c.1 / fiber p x c.1 = 1
    exact div_self (mass_positive p x c).ne'

theorem conditional_fiber (p : Law A) (x : A → X) (c : support x) (y : A → Y) (v : Y) :
    fiber (conditional p x c) (fun w => y w.1) v = fiber p (pair y x) (v,c.1)/fiber p x c.1 := by
  classical
  unfold fiber
  change (∑ w : Cell x c.val, if y w.1 = v then p.wt w.1 / fiber p x c.1 else 0) = _
  have h : (∑ w : Cell x c.1, if y w.1 = v then p.wt w.1 / fiber p x c.1 else 0) =
      (∑ w : Cell x c.1, if y w.1 = v then p.wt w.1 else 0) / fiber p x c.1 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp_all
  rw [h,sum_cell x c.1 (fun w => if y w = v then p.wt w else 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  by_cases hx : x w = c.1 <;> by_cases hy : y w = v <;> simp [hx,hy,pair]

theorem fibersum (x : A → X) (f : A → ℝ) :
    (∑ c : support x, ∑ i : Cell x c.1, f i.1) = ∑ i, f i := by
  classical
  simp only [sum_cell]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let c : support x := ⟨x i,(mem_support _ _).2 ⟨i,rfl⟩⟩
  have eq (t : support x) : x i = t.1 ↔ t = c := by
    constructor
    · intro h; exact Subtype.ext h.symm
    · intro h; subst t; rfl
  simp [eq]

theorem conditional_entropy (p : Law A) (x : A → X) (y : A → Y) :
    H p y x = ∑ c : support x, fiber p x c.1 * entropy (conditional p x c) (fun i => y i.1) := by
  classical
  unfold H entropy
  rw [← fibersum x (fun w => -p.wt w * Real.log (cp p y x w))]
  apply Finset.sum_congr rfl
  intro c _
  change _ = _ * ∑ i, _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cp_unit,conditional_fiber]
  change -p.wt i.1 * Real.log (cp p y x i.1) = fiber p x c.1 *
    (-(p.wt i.1/fiber p x c.1) * Real.log (fiber p (pair y x) (y i.1,c.1)/fiber p x c.1))
  have he : cp p y x i.1 = fiber p (pair y x) (y i.1,c.1)/fiber p x c.1 := by simp [cp,pair,i.2]
  rw [he]
  field_simp [(mass_positive p x c).ne']

end
end SlopesFinite.Cells
