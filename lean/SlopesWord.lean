import SlopesTensor
namespace SlopesFinite.State
open ReuseEntropy
open scoped BigOperators
noncomputable section
variable {G I J : Type} [AddCommGroup G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
attribute [local instance] State.finite

theorem tensor_growth_fin (b : J → G →+ G) (Y : State G) (K ε : ℝ)
    (step : ∀ (a : G →+ G), (∀ i x, b i (a x) = a (b i x)) →
      ∀ U : State G, Φ b (sum a U Y)-Φ b U ≤ K*(h (sum a U Y)-h U)+ε) :
    ∀ (n : ℕ) (a : Fin (n+1) → G →+ G), a (Fin.last n) = AddMonoidHom.id G →
    (∀ j i x, b i (a j x) = a j (b i x)) →
    Φ b (tensor a Y)-Φ b Y ≤ K*(h (tensor a Y)-h Y)+(n:ℝ)*ε := by
  intro n
  induction n with
  | zero =>
    intro a hid _
    have e := unitTensor Y a hid
    rw [← h_Iso e,← phi_Iso b e]
    simp
  | succ n ih =>
    intro a hid comm
    let tail := fun j : Fin (n+1) => a j.succ
    have prev := ih tail hid (fun j => comm j.succ)
    have next := step (a 0) (comm 0) (tensor tail Y)
    have e := consTensor Y a
    rw [← h_Iso e,← phi_Iso b e]
    change Φ b (sum (a 0) (tensor tail Y) Y)-Φ b Y ≤
      K*(h (sum (a 0) (tensor tail Y) Y)-h Y)+((n+1:ℕ):ℝ)*ε
    push_cast
    linarith

/-- The array need not be given in a special order. It suffices to know
one identity coordinate and commutation of the listed maps. -/
theorem tensor_growth (b : J → G →+ G) (Y : State G) (K ε : ℝ)
    (step : ∀ (a : G →+ G), (∀ i x, b i (a x) = a (b i x)) →
      ∀ U : State G, Φ b (sum a U Y)-Φ b U ≤ K*(h (sum a U Y)-h U)+ε)
    (a : I → G →+ G) (i0 : I) (hid : a i0 = AddMonoidHom.id G)
    (comm : ∀ j i x, b i (a j x) = a j (b i x)) :
    Φ b (tensor a Y)-Φ b Y ≤ K*(h (tensor a Y)-h Y)+((Fintype.card I:ℝ)-1)*ε := by
  classical
  letI : Nonempty I := ⟨i0⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  let f : Fin (n+1) ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hn])
  let e := f.trans (Equiv.swap (f (Fin.last n)) i0)
  have he : e (Fin.last n) = i0 := by simp [e]
  have ha : (a ∘ e) (Fin.last n) = AddMonoidHom.id G := by simp [he,hid]
  have hg := tensor_growth_fin b Y K ε step n (a ∘ e) ha (fun j => comm (e j))
  rw [phi_Iso b (relabelTensor Y a e),h_Iso (relabelTensor Y a e)] at hg
  simpa [hn] using hg

/-- Ordered word index; the unique depth-zero word acts as the identity. -/
def Word (J : Type) : ℕ → Type
  | 0 => Fin 1
  | t+1 => J × Word J t
instance wordFt (t : ℕ) : Fintype (Word J t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype (Fin 1))
  | succ t ih => exact inferInstanceAs (Fintype (J × Word J t))
instance wordDecEq (t : ℕ) : DecidableEq (Word J t) := by
  induction t with
  | zero => exact inferInstanceAs (DecidableEq (Fin 1))
  | succ t ih => exact inferInstanceAs (DecidableEq (J × Word J t))

omit [DecidableEq J] in
theorem wordCard (t : ℕ) : Fintype.card (Word J t) = Fintype.card J ^ t := by
  induction t with
  | zero => change Fintype.card (Fin 1) = _; simp
  | succ t ih =>
    change Fintype.card (J × Word J t) = _
    rw [Fintype.card_prod,ih,pow_succ,mul_comm]

def wordMap (b : J → G →+ G) : (t : ℕ) → Word J t → G →+ G
  | 0, _ => AddMonoidHom.id G
  | t+1, w => (b w.1).comp (wordMap b t w.2)

def idWord (i0 : J) : (t : ℕ) → Word J t
  | 0 => (0 : Fin 1)
  | t+1 => (i0,idWord i0 t)

omit [Fintype J] [DecidableEq J] in
theorem wordId (b : J → G →+ G) (i0 : J) (hi : b i0 = AddMonoidHom.id G) (t : ℕ) :
    wordMap b t (idWord i0 t) = AddMonoidHom.id G := by
  induction t with
  | zero => rfl
  | succ t ih => change (b i0).comp (wordMap b t (idWord i0 t)) = _; rw [hi,ih]; rfl

omit [Fintype J] [DecidableEq J] in
theorem wordComm (b : J → G →+ G) (hc : ∀ i j x, b i (b j x) = b j (b i x)) (t : ℕ) :
    ∀ w : Word J t, ∀ i x, b i (wordMap b t w x) = wordMap b t w (b i x) := by
  induction t with
  | zero => intro w i x; rfl
  | succ t ih =>
    intro w i x
    change b i (b w.1 (wordMap b t w.2 x)) = b w.1 (wordMap b t w.2 (b i x))
    rw [hc i w.1,ih w.2 i x]

#print axioms SlopesFinite.State.tensor_growth
end
end SlopesFinite.State
