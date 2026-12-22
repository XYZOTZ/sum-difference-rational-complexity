import SlopesLemmaC
namespace SlopesFinite.Recover
open ReuseEntropy ReuseEntropy.IndependentBlocks
noncomputable section
variable {Ω A B C D K : Type} [Fintype Ω]

theorem cond_mono (p : Law Ω) (x : Ω → A) (s : Ω → B) (t : Ω → C)
    (f : ∀ i j, s i = s j → t i = t j) : H p x s ≤ H p x t := by
  have eq : H p x s = H p x (pair s t) := by
    apply H_side
    intro i j
    change _ ↔ (_,_) = (_,_)
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨h,f i j h⟩,And.left⟩
  rw [eq]
  exact conditioning p x (pair s t) Prod.snd

theorem H_nonnegative (p : Law Ω) (x : Ω → A) (s : Ω → B) : 0 ≤ H p x s := by
  have hz : H p x (pair s x) = 0 := by
    rw [← H_const p () (pair s x)]
    apply H_recode
    intro i j h
    exact iff_of_true (congrArg Prod.snd h) rfl
  rw [← hz]
  exact conditioning p x (pair s x) Prod.fst

theorem obs_mono (p : Law Ω) (x : Ω → A) (y : Ω → B) (s : Ω → C)
    (r : ∀ i j, s i = s j → x i = x j → y i = y j) : H p y s ≤ H p x s := by
  have e : H p x s = H p (pair y x) s := by
    apply H_recode
    intro i j h
    change x i = x j ↔ (_,_) = (_,_)
    simp only [Prod.mk.injEq]
    exact ⟨fun hx => ⟨r i j h hx,hx⟩,And.right⟩
  rw [e,H_chain]
  exact le_add_of_nonneg_right (H_nonnegative _ _ _)

/-- A decoder bound common to all three stages in §7: C reveals U;
given side D the remaining uncertainty in C pays for V. No assumptions
on independence, uniformity or invertibility of algebraic maps. -/
theorem decoder (p : Law Ω) (c : Ω → C) (v : Ω → A) (u : Ω → B) (d : Ω → D) (k : Ω → K)
    (cu : ∀ i j, k i = k j → c i = c j → u i = u j)
    (du : ∀ i j, k i = k j → d i = d j → u i = u j)
    (cv : ∀ i j, k i = k j → d i = d j → c i = c j → v i = v j) :
    H p u k + H p v (pair k d) ≤ H p c k := by
  have eq : H p c k = H p (pair u c) k := by
    apply H_recode
    intro i j hk
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun hc => ⟨cu i j hk hc,hc⟩,And.right⟩
  rw [eq,H_chain]
  apply add_le_add_right
  have a := obs_mono p c v (pair k d) (fun i j h hc => cv i j (congrArg Prod.fst h) (congrArg Prod.snd h) hc)
  have b := cond_mono p c (pair k d) (pair k u) (by
    intro i j h
    have hk : k i = k j := congrArg (fun v : K × D => v.1) h
    have hd : d i = d j := congrArg (fun v : K × D => v.2) h
    exact Prod.ext hk (du i j hk hd))
  exact a.trans b

theorem H_cond_chain (p : Law Ω) (x : Ω → A) (y : Ω → B) :
    H p y x = entropy p (pair x y) - entropy p x := by
  have hh := H_chain p x y (fun _ => ())
  have e : H p y (pair (fun _ => ()) x) = H p y x := by apply H_side; simp [pair]
  rw [e] at hh
  unfold entropy
  linarith

end
end SlopesFinite.Recover
