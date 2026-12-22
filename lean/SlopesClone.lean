import SlopesCellLaw
import SlopesMixture
namespace SlopesFinite.Clone
open ReuseEntropy IndependentBlocks Cells Mixture
open scoped BigOperators
noncomputable section
variable {A X V : Type} [Fintype A]
attribute [local instance] Classical.propDecidable

def mass (p : Law A) (x : A → X) : Law (support x) where
  wt := fun c => fiber p x c.1
  pos := mass_positive p x
  total := by
    rw [← p.total,← fibersum x p.wt]
    apply Finset.sum_congr rfl
    intro c _
    exact (sum_cell x c.1 p.wt).symm

def uncell (x : A → X) : (Σ c : support x, Cell x c.val) ≃ A where
  toFun u := u.2.1
  invFun a := ⟨⟨x a,(mem_support _ _).2 ⟨a,rfl⟩⟩,a,rfl⟩
  left_inv := by rintro ⟨⟨c,hc⟩,⟨a,ha⟩⟩; change x a = c at ha; subst c; rfl
  right_inv := fun _ => rfl

theorem rebuilt_weight (p : Law A) (x : A → X) (w : Σ c : support x, Cell x c.1) :
    (mix (mass p x) (conditional p x)).wt w = p.wt (uncell x w) := by
  change fiber p x w.1.1*(p.wt w.2.1/fiber p x w.1.1) = p.wt w.2.1
  field_simp [(mass_positive p x w.1).ne']

abbrev Samples (x : A → X) := Σ c : support x, Cell x c.val × Cell x c.val
def law (p : Law A) (x : A → X) : Law (Samples x) :=
  mix (mass p x) fun c => prod (conditional p x c) (conditional p x c)

theorem fiber_mix {I T : Type} {B : I → Type} [Fintype I] [∀ i, Fintype (B i)]
    (p : Law I) (q : ∀ i, Law (B i)) (y : Sigma B → T) (v : T) :
    fiber (mix p q) y v = ∑ c, p.wt c * fiber (q c) (fun w => y ⟨c,w⟩) v := by
  classical
  unfold fiber
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : y ⟨c,w⟩ = v <;> simp [h,mix]

theorem left_marg (p : Law A) (x : A → X) (f : A → V) :
    SameLaw (law p x) p (fun w => f w.2.1.val) f := by
  intro v
  let y := fun w : (Σ c : support x, Cell x c.val) => f w.2.1
  have h := fiber_transport (uncell x) (mix (mass p x) (conditional p x)) p (rebuilt_weight p x) f v
  change fiber _ y v = _ at h
  rw [← h]
  change fiber (mix _ _) _ v = _
  rw [fiber_mix,fiber_mix]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  let q := conditional p x c
  let z := fun (w : Cell x c.1) => f w.1
  have e := fiber_split q q z (fun _ => ()) v ()
  have heq : fiber (prod q q) (fun w => z w.1) v = fiber (prod q q) (split z (fun _ => ())) (v,()) := by
    apply fiber_event
    simp [split]
  change fiber (prod q q) (fun w => z w.1) v = fiber q z v
  rw [heq,e]
  simp [fiber,q.total]

theorem right_marg (p : Law A) (x : A → X) (f : A → V) :
    SameLaw (law p x) p (fun w => f w.2.2.val) f := by
  intro v
  let y := fun w : (Σ c : support x, Cell x c.val) => f w.2.1
  have h := fiber_transport (uncell x) (mix (mass p x) (conditional p x)) p (rebuilt_weight p x) f v
  change fiber _ y v = _ at h
  rw [← h]
  change fiber (mix _ _) _ v = _
  rw [fiber_mix,fiber_mix]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  exact sameLaw_right (conditional p x c) (conditional p x c) (fun w => f w.1) v

def observed (x : A → X) (w : Samples x) := w.1.val
def first (x : A → X) (f : A → V) (w : Samples x) := f w.2.1.val
def second (x : A → X) (f : A → V) (w : Samples x) := f w.2.2.val

theorem cond_pair (p : Law A) (x : A → X) (f : Samples x → V) :
    H (law p x) f (observed x) =
      ∑ c : support x, fiber p x c.1 * entropy (prod (conditional p x c) (conditional p x c)) (fun w => f ⟨c,w⟩) := by
  have hh : H (law p x) f (observed x) = H (law p x) f Sigma.fst := by
    apply H_side
    intro i j
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  exact hh.trans (H_mix _ _ f)

set_option maxHeartbeats 1200000 in
theorem condition_independence (p : Law A) (x : A → X) (y : A → V) :
    H (law p x) (pair (first x y) (second x y)) (observed x) = 2*H p y x := by
  rw [cond_pair,conditional_entropy]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let q := conditional p x c
  let z := fun w : Cell x c.val => y w.1
  change fiber p x c.val * entropy (prod q q) (split z z) = 2*(fiber p x c.val*entropy q z)
  rw [paired_unconditional]
  ring

end
end SlopesFinite.Clone
