import S6Boxes
/-! Operands lie in genuine boxes over the original field; no assumption 
of additive independence for monomials or coefficients. -/
set_option autoImplicit false
namespace DotComb.Slopes
open Finset
noncomputable section

def promote {k d : Nat} : Exp k d ↪ Exp k (d+1) where
  toFun a := ⟨a.val,by have := a.property;omega⟩
  inj' := by intro a b h;exact Subtype.ext (congrArg (fun u : Exp k (d+1) => u.val) h)

def advance {k d : Nat} (i : Fin k) : Exp k d ↪ Exp k (d+1) where
  toFun a := ⟨fun j => a.val j+(if j=i then 1 else 0),by
    simp only [sum_add_distrib];simpa using a.property⟩
  inj' := by
    intro a b h; apply Subtype.ext;funext j
    have eq := congrArg (fun z : Exp k (d+1) => z.val j) h
    exact Nat.add_right_cancel eq

lemma monomial_advance {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) (i : Fin k)
    (v : Exp k d) : monomial r (advance i v).val = r i * monomial r v.val := by
  classical
  change (∏ j,r j ^ (v.val j + (if j=i then 1 else 0))) = r i * monomial r v.val
  simp_rw [pow_add];rw [prod_mul_distrib];simp [monomial,pow_ite,mul_comm]

def negC {d : Nat} (a : Coeff d) : Coeff d := ⟨-a.val,by
  obtain ⟨al,ah⟩:=a.property;constructor <;> linarith⟩
def sumC {d : Nat} (a b : Coeff d) : Coeff (d+1) := ⟨a.val+b.val,by
  obtain ⟨al,ah⟩:=a.property;obtain ⟨bl,bh⟩:=b.property;rw [Set.mem_Icc,pow_succ];constructor <;> linarith⟩

lemma lift_eval {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) (z : F)
    (e : Exp k d ↪ Exp k (d+1)) (w : Exp k d → Coeff d)
    (hm : ∀ v, monomial r (e v).val=z*monomial r v.val) :
    (∑ v,((ext0 e w (c0 d) v).val:F) * monomial r v.val)=z*evaluate r w := by
  classical
  rw [embed_sum e]
  · rw [evaluate,mul_sum]
    apply sum_congr rfl; intro v _; rw [ext_at,hm];ring
  · intro v hv;rw [ext_out _ _ _ _ hv];simp [c0]

theorem combine {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) (z : F)
    (e : Exp k d ↪ Exp k (d+1)) (hm : ∀ v, monomial r (e v).val=z*monomial r v.val)
    (x y : F) (hx : x∈box r d) (hy : y∈box r d) : x+z*y ∈ box r (d+1) := by
  classical
  obtain ⟨a,rfl⟩:=(mem_box r x).1 hx
  obtain ⟨b,rfl⟩:=(mem_box r y).1 hy
  apply (mem_box r _).2
  refine ⟨fun v => sumC (ext0 promote a (c0 d) v) (ext0 e b (c0 d) v),?_⟩
  have left := lift_eval r 1 promote a (by intros;simp [promote])
  have right := lift_eval r z e b hm
  dsimp only [evaluate,sumC];push_cast
  simp only [add_mul,sum_add_distrib]
  rw [left,right,one_mul];rfl

theorem negative {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) (x : F)
    (hx : x∈box r d) : -x∈box r d := by
  classical
  obtain ⟨a,rfl⟩:=(mem_box r x).1 hx
  exact (mem_box r _).2 ⟨fun v => negC (a v),by simp [evaluate,negC]⟩

def zeros (k d : Nat) : Exp k d := ⟨fun _ => 0,by simp⟩

theorem zero_one {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) :
    (0:F)∈box r d ∧ (1:F)∈box r d := by
  classical
  refine ⟨(mem_box r _).2 ⟨fun _ => c0 d,by simp [evaluate,c0]⟩,?_⟩
  let one : Coeff d := ⟨1,by have h : (1:ℤ)≤2^d := one_le_pow₀ (by norm_num);constructor <;> linarith⟩
  refine (mem_box r _).2 ⟨fun v => if v=zeros k d then one else c0 d,?_⟩
  unfold evaluate
  rw [sum_eq_single (zeros k d)]
  · simp [zeros,monomial,one]
  · intro v _ hv;simp [hv,c0]
  · simp

theorem card_two {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) : 2≤(box r d).card := by
  classical
  have h : ({0,1}:Finset F) ⊆ box r d := by
    intro x hx;simp at hx; rcases hx with rfl|rfl <;> simp [(zero_one r).1,(zero_one r).2]
  simpa using card_le_card h

theorem add_mem {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) {x y : F}
    (hx : x∈box r d) (hy : y∈box r d) : x+y ∈ box r (d+1) := by
  simpa using combine r 1 promote (by intro v;simp [promote]) _ _ hx hy

theorem diff_mem {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) {x y : F}
    (hx : x∈box r d) (hy : y∈box r d) : x-y ∈ box r (d+1) := by
  simpa [sub_eq_add_neg] using add_mem r hx (negative r y hy)

theorem coord_mem {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) (i : Fin k) {x y : F}
    (hx : x∈box r d) (hy : y∈box r d) : x+r i*y ∈ box r (d+1) :=
  combine r (r i) (advance i) (monomial_advance r i) _ _ hx hy

theorem nested {F : Type*} [Field F] {k d : Nat} (r : Fin k → F) : box r d ⊆ box r (d+1) := by
  intro x hx;simpa using add_mem r hx (zero_one r).1

end
end DotComb.Slopes
