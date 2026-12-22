import SlopesLemmaE
import SlopesLemmaD
namespace SlopesFinite
open ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A B G V S T : Type} [Fintype A] [Fintype B]

theorem paired_entropy (p : Law A) (q : Law B) (x : A → G) (y : B → V)
    (s : A → S) (t : B → T) :
    H (prod p q) (split x y) (split s t) = H p x s + H q y t := by
  change H (prod p q) (pair (fun i => x i.1) (fun i => y i.2)) (split s t) = _
  rw [H_chain,H_left]
  congr 1
  let e := Equiv.prodComm A B
  let side := split t (pair s x)
  have hc : H (prod p q) (fun i => y i.2) (pair (split s t) (fun i => x i.1)) =
      H (prod p q) (fun i => y i.2) (side ∘ e) := by
    apply H_side
    intro v w
    simp [side,e,split,pair,and_assoc,and_comm]
  rw [hc]
  exact (H_transport e (prod p q) (prod q p) (fun w => mul_comm _ _)
    (fun i => y i.1) side).trans (H_left q p y t (pair s x))

theorem paired_unconditional (p : Law A) (q : Law B) (x : A → G) (y : B → V) :
    entropy (prod p q) (split x y) = entropy p x + entropy q y := by
  exact (H_side _ _ _ (split (fun _ : A => ()) (fun _ : B => ())) (by simp [split])).trans
    (paired_entropy _ _ _ _ _ _)

theorem uncondition_pair (p : Law A) (z : A → G) (s : A → S) (f : G × G → V) :
    entropy (prod p p) (f ∘ split z z) ≤ H (prod p p) (f ∘ split z z) (split s s) +
      2*(entropy p z-H p z s) := by
  let Q := prod p p
  let x := split z z
  let t := split s s
  have hi := (dpi_of_conditioning Q (conditioning Q)) t x (fun _ => ()) f
  have joinSide (v : A × A → V) : H Q v (pair (fun _ => ()) t) = H Q v t := by
    apply H_side
    simp [pair]
  have joinX : H Q x (pair (fun _ => ()) t) = H Q x t := by
    apply H_side
    simp [pair]
  unfold I at hi
  rw [joinSide,joinX] at hi
  change entropy Q (f ∘ x) - H Q (f ∘ x) t ≤ entropy Q x - H Q x t at hi
  have h0 := paired_unconditional p p z z
  have h1 := paired_entropy p p z z s s
  change entropy Q x = _ at h0
  change H Q x t = _ at h1
  change entropy Q (f ∘ x) ≤ H Q (f ∘ x) t + _
  linarith

theorem sameLaw_comp (p : Law A) (q : Law B) (x : A → G) (y : B → G)
    (h : SameLaw p q x y) (f : G → V) : SameLaw p q (f ∘ x) (f ∘ y) := by
  classical
  let U := support x ∪ support y
  have hx : ∀ i, x i ∈ U := fun i => Finset.mem_union_left _ ((mem_support _ _).2 ⟨i,rfl⟩)
  have hy : ∀ i, y i ∈ U := fun i => Finset.mem_union_right _ ((mem_support _ _).2 ⟨i,rfl⟩)
  intro g
  let l := fun v => if f v = g then (1:ℝ) else 0
  have px := sum_by_cell p x U hx l
  have qy := sum_by_cell q y U hy l
  change ∀ a, fiber p x a = fiber q y a at h
  simp_rw [h] at px
  have hsum := px.trans qy.symm
  unfold fiber
  convert hsum using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> dsimp [l] <;> split <;> simp_all

theorem sameLaw_iid (p : Law A) (q : Law B) (x : A → G) (y : B → G)
    (h : SameLaw p q x y) (f : G × G → V) :
    entropy (prod p p) (f ∘ split x x) = entropy (prod q q) (f ∘ split y y) := by
  apply entropy_eq_of_sameLaw
  apply sameLaw_comp
  rintro ⟨a,b⟩
  rw [fiber_split,fiber_split,h a,h b]

end
end SlopesFinite
