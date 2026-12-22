import S6Boxes

/-! Actual polynomial image cardinality doubling bound, over an arbitrary field. -/
set_option autoImplicit false
namespace DotComb.Slopes
open Finset
noncomputable section

def genericParts {k l : Nat} (q : Nat)
    (h : ∀ v : Exp k (2*l), (∑ i,v.val i%q)≤l ∧ (∑ i,v.val i/q)≤4*k) :
    Exp k (2*l) ↪ Exp k (4*k) × Exp k l where
  toFun v := (⟨fun i => v.val i/q,(h v).2⟩,⟨fun i => v.val i%q,(h v).1⟩)
  inj' := by
    intro x y eqn; apply Subtype.ext; funext i
    have hq := congrArg (fun p : Exp k (4*k) × Exp k l => p.1.val i) eqn
    have hr := congrArg (fun p : Exp k (4*k) × Exp k l => p.2.val i) eqn
    change x.val i/q=y.val i/q at hq
    change x.val i%q=y.val i%q at hr
    calc _ = x.val i%q+q*(x.val i/q) := (Nat.mod_add_div ..).symm
         _ = _ := by rw [hq,hr,Nat.mod_add_div]

def pack {F : Type*} [Field F] {k l : Nat} (r : Fin k → F) (q : Nat)
    (g : Exp k (4*k) → ↥(box r l) × ↥(box r l)) : F :=
  ∑ b, monomial r (fun i => q*b.val i) * ((g b).1.val+(2:F)^l*(g b).2.val)

lemma pack_covers {F : Type*} [Field F] {k l : Nat} (r : Fin k → F) (q : Nat)
    (h : ∀ v : Exp k (2*l), (∑ i,v.val i%q)≤l ∧ (∑ i,v.val i/q)≤4*k)
    (x : F) (hx : x∈box r (2*l)) : ∃ g,pack (l:=l) r q g = x := by
  classical
  obtain ⟨c,rfl⟩:=(mem_box r x).1 hx
  let f := genericParts q h
  let d (p : Exp k (4*k) × Exp k l) := ext0 f (fun e => digits l (c e)) (c0 l,c0 l) p
  let v (b : Exp k (4*k)) (side : Bool) : Exp k l → Coeff l :=
    fun a => if side then (d (b,a)).1 else (d (b,a)).2
  let g (b : Exp k (4*k)) (side : Bool) : ↥(box r l) :=
    ⟨evaluate r (v b side),(mem_box r _).2 ⟨_,rfl⟩⟩
  refine ⟨fun b => (g b true,g b false),?_⟩
  let cost (p : Exp k (4*k) × Exp k l) : F := monomial r (fun i => q*p.1.val i) *
    (((d p).1.val:F) * monomial r p.2.val + (2:F)^l*((d p).2.val:F)*monomial r p.2.val)
  have expand :
      pack (l:=l) r q (fun b => (g b true,g b false)) = ∑ p, cost p := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl;intro b _
    simp only [g,v,evaluate,Bool.false_eq_true,↓reduceIte,cost,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro a _
    ring
  rw [expand,embed_sum f cost]
  · apply sum_congr rfl;intro e _
    have e1 := ext_at f (fun v => digits l (c v)) (c0 l,c0 l) e
    change d (f e) = digits l (c e) at e1
    have e2 : ((c e).val:F)=((digits l (c e)).1.val:F)+(2:F)^l*((digits l (c e)).2.val:F) := by
      simpa using congrArg (fun z : ℤ => (z:F)) (digits_eq l (c e))
    have mono : monomial r e.val =
        monomial r (fun i => q*(f e).1.val i) * monomial r (f e).2.val := by
      unfold monomial;rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _
      rw [←pow_add];congr 1;exact (Nat.div_add_mod (e.val i) q).symm
    dsimp only [cost];rw [e1,e2,mono];ring
  · intro b hb
    have hh := ext_out f (fun v => digits l (c v)) (c0 l,c0 l) b hb
    change d b=(c0 l,c0 l) at hh
    simp [cost,hh,c0]

theorem box_double {F : Type*} [Field F] {k l : Nat} (r : Fin k → F) (hk : k≤l) :
    (box r (2*l)).card ≤ (box r l).card^(2^(5*k+1)) := by
  classical
  obtain ⟨q,hq⟩ : ∃ q : Nat,∀ v : Exp k (2*l), (∑ i,v.val i%q)≤l ∧ (∑ i,v.val i/q)≤4*k := by
    cases k with
    | zero => exact ⟨1,by intro v;simp⟩
    | succ k => exact ⟨l/(k+1),split_degrees (by omega) hk⟩
  have sub : box r (2*l) ⊆ univ.image (pack (l:=l) r q) := by
    intro x hx;obtain ⟨g,h⟩:=pack_covers r q hq x hx;exact mem_image.mpr ⟨g,mem_univ _,h⟩
  have nz : 0 < (box r l).card := Finset.card_pos.mpr ⟨_,(mem_box r _).2 ⟨fun _ => c0 l,rfl⟩⟩
  calc _ ≤ _ := card_le_card sub
       _ ≤ _ := card_image_le
       _ = ((box r l).card ^ 2)^Fintype.card (Exp k (4*k)) := by simp [pow_two]
       _ ≤ _ := by
         rw [←pow_mul]
         apply Nat.pow_le_pow_right nz
         have h := Nat.mul_le_mul_left 2 (coarse_count k)
         rwa [pow_succ,Nat.mul_comm (2^(5*k)) 2]

end
end DotComb.Slopes
