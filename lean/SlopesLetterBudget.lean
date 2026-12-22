import SlopesPolynomialSlots
import SlopesDiminishing
namespace SlopesFinite.State
open ReuseEntropy IndependentBlocks
open scoped BigOperators
noncomputable section
variable {G J : Type} [AddCommGroup G] [Fintype J] [DecidableEq J]
attribute [local instance] State.finite

def sumIsoLeft (a : G →+ G) (Y : State G) {U V : State G} (i : Iso U V) :
    Iso (sum a U Y) (sum a V Y) where
  e := i.e.prodCongr (Equiv.refl Y.Ω)
  mass := by intro w; change U.law.wt w.1 * Y.law.wt w.2 = V.law.wt (i.e w.1) * Y.law.wt w.2; rw [i.mass]
  val := by intro w; change U.value w.1 + a _ = V.value (i.e w.1) + a (Y.value w.2); rw [i.val]
  cells := by
    intro w t
    change (U.side w.1,Y.side w.2) = (U.side t.1,Y.side t.2) ↔ (V.side (i.e w.1),Y.side w.2) = (V.side (i.e t.1),Y.side t.2)
    simp only [Prod.mk.injEq,i.cells]

def cost (Y : State G) (a : G →+ G) := h (sum a Y Y)-h Y

theorem list_increment (Y : State G) (c : G →+ G) : ∀ (n : ℕ) (a : Fin (n+1) → G →+ G),
    a (Fin.last n) = AddMonoidHom.id G →
    h (sum c (tensor a Y) Y)-h (tensor a Y) ≤ cost Y c := by
  intro n
  induction n with
  | zero =>
    intro a hid
    let e := unitTensor Y a hid
    rw [← h_Iso e,← h_Iso (sumIsoLeft c Y e)]
    exact le_rfl
  | succ n ih =>
    intro a hid
    let tail := fun i : Fin (n+1) => a i.succ
    let U := tensor tail Y
    let e := consTensor Y a
    rw [← h_Iso e,← h_Iso (sumIsoLeft c Y e)]
    have hh := diminishing U.law Y.law Y.law U.value (c ∘ Y.value) (a 0 ∘ Y.value)
      U.side Y.side Y.side
    exact hh.trans (ih tail hid)

theorem list_total (Y : State G) : ∀ (n : ℕ) (a : Fin (n+1) → G →+ G),
    a (Fin.last n) = AddMonoidHom.id G → h (tensor a Y)-h Y ≤
    ∑ i, if i = Fin.last n then 0 else cost Y (a i) := by
  intro n
  induction n with
  | zero =>
    intro a hid
    rw [← h_Iso (unitTensor Y a hid)]
    simp
  | succ n ih =>
    intro a hid
    let tail := fun i : Fin (n+1) => a i.succ
    have h1 := list_increment Y (a 0) n tail hid
    have h2 := ih tail hid
    rw [← h_Iso (consTensor Y a),Fin.sum_univ_succ]

    simp only [← Fin.succ_last,Fin.succ_inj]
    change h (sum (a 0) (tensor tail Y) Y)-h Y ≤ cost Y (a 0)+_
    linarith

theorem total_except (Y : State G) (b : J → G →+ G) (i0 : J) (hi : b i0 = AddMonoidHom.id G) :
    Φ b Y-h Y ≤ ∑ i, if i = i0 then 0 else cost Y (b i) := by
  classical
  letI : Nonempty J := ⟨i0⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card J ≠ 0)
  let f : Fin (n+1) ≃ J := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hn])
  let e := f.trans (Equiv.swap (f (Fin.last n)) i0)
  have he : e (Fin.last n) = i0 := by simp [e]
  have h := list_total Y n (b ∘ e) (by simpa [he] using hi)
  change State.h (tensor b Y)-State.h Y ≤ _
  rw [← h_Iso (relabelTensor Y b e),← Equiv.sum_comp e (fun i => if i = i0 then 0 else cost Y (b i))]
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = Fin.last n
  · subst i; simp [he]
  · have hj : e i ≠ i0 := fun w => hi (e.injective (w.trans he.symm))
    simp [hi,hj]

end
end SlopesFinite.State
