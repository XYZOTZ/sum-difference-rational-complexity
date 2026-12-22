import S6Encode
/-! Concrete boxes of polynomial evaluations indexed by all monomials up to
the displayed total degree. Coefficients are bounded in ℤ before evaluation. -/
set_option autoImplicit false
namespace DotComb.Slopes
open Finset
noncomputable section
abbrev Coeff (d : Nat) := Set.Icc (-(2:ℤ)^d) ((2:ℤ)^d)
def c0 (d : Nat) : Coeff d := ⟨0,abs_le.mp (by simp)⟩
def monomial {F : Type*} [Field F] {k : Nat} (r : Fin k → F) (v : Fin k → ℕ) : F := ∏ i,r i ^ v i
def evaluate {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) (c : Exp k d → Coeff d) : F :=
  ∑ e, ((c e).val : F) * monomial r e.val
def box {F : Type*} [Field F] {k : Nat} (r : Fin k → F) (d : Nat) : Finset F := by
  classical exact univ.image (@evaluate F _ k d r)

theorem mem_box {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) (x : F) :
    x∈box r d ↔ ∃ c : Exp k d → Coeff d, evaluate r c=x := by
  classical
  simp [box]

/-- Extend a bounded coefficient array by a common value. -/
def ext0 {A B C : Type*} (f : A ↪ B) (g : A → C) (z : C) (b : B) : C := by
  classical exact if h : ∃ a, f a=b then g (Classical.choose h) else z

lemma ext_at {A B C : Type*} (f : A ↪ B) (g : A → C) (z : C) (a : A) :
    ext0 f g z (f a) = g a := by
  classical
  unfold ext0; rw [dif_pos ⟨a,rfl⟩]
  exact congrArg g (f.injective (Classical.choose_spec (show ∃ b, f b = f a from ⟨a,rfl⟩)))

lemma ext_out {A B C : Type*} (f : A ↪ B) (g : A → C) (z : C) (b : B)
    (h : ¬∃a,f a=b) : ext0 f g z b=z := by
  classical
  simp [ext0,h]

lemma embed_sum {A B T : Type*} [Fintype A] [Fintype B] [AddCommMonoid T]
    (f : A ↪ B) (g : B → T) (zeroOutside : ∀ b, (¬∃ a, f a=b) → g b=0) :
    ∑ b,g b = ∑ a,g (f a) := by
  classical
  rw [←Finset.sum_image f.injective.injOn]
  apply (sum_subset (subset_univ _) ?_).symm
  intro b _ hn
  apply zeroOutside b
  simpa using hn

def parts {k l : Nat} (hp : 0<k) (hk : k≤l) :
    Exp k (2*l) ↪ Exp k (4*k) × Exp k l where
  toFun v := (⟨fun i => v.val i/(l/k),(split_degrees hp hk v).2⟩,
              ⟨fun i => v.val i%(l/k),(split_degrees hp hk v).1⟩)
  inj' := by
    intro x y eqn; apply Subtype.ext; funext i
    have hq := congrArg (fun p : Exp k (4*k) × Exp k l => p.1.val i) eqn
    have hr := congrArg (fun p : Exp k (4*k) × Exp k l => p.2.val i) eqn
    change x.val i/(l/k)=y.val i/(l/k) at hq
    change x.val i%(l/k)=y.val i%(l/k) at hr
    calc _ = x.val i%(l/k)+(l/k)*(x.val i/(l/k)) := (Nat.mod_add_div ..).symm
         _ = _ := by rw [hq,hr,Nat.mod_add_div]

lemma digit_exists (l : Nat) (z : Coeff (2*l)) :
    ∃ u v : Coeff l, z.val = u.val+(2:ℤ)^l*v.val := by
  have h : |z.val| ≤ ((2:ℤ)^l)^2 := by
    rw [←pow_mul, Nat.mul_comm l 2]; exact abs_le.mpr z.property
  obtain ⟨u,v,ub,vb,e⟩:=split_integer _ (by positivity) _ h
  exact ⟨⟨u,abs_le.mp ub⟩,⟨v,abs_le.mp vb⟩,e⟩

def digits (l : Nat) (z : Coeff (2*l)) : Coeff l × Coeff l :=
  ((digit_exists l z).choose,(digit_exists l z).choose_spec.choose)

theorem digits_eq (l : Nat) (z : Coeff (2*l)) :
    z.val=(digits l z).1.val+2^l*(digits l z).2.val := (digit_exists l z).choose_spec.choose_spec

lemma monomial_parts {F : Type*} [Field F] {k l : Nat} (r : Fin k → F)
    (hp : 0<k) (hk : k≤l) (e : Exp k (2*l)) :
    monomial r e.val =
      monomial r (fun i => (l/k)*((parts hp hk e).1.val i)) * monomial r (parts hp hk e).2.val := by
  unfold monomial; rw [← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [←pow_add]
  congr 1
  exact (Nat.div_add_mod (e.val i) (l/k)).symm

end
end DotComb.Slopes
