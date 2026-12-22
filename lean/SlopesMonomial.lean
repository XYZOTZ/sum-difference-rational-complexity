import SlopesWord
/-! Coding signed words on the polynomial alphabet by distinct slots of the
actual tensor used by Lemmas D/E, even if every effective map coincides. -/
namespace SlopesFinite.Polynomial
open State
noncomputable section
variable {G : Type} [AddCommGroup G] {k : ℕ}

abbrev Alphabet (k : ℕ) := Option (Fin (k+2) ⊕ Fin k)
abbrev Tag (k n : ℕ) := Fin n → Fin (k+2) × Fin (k+2)
abbrev Slot (L : ℕ) := Fin (L+1) ⊕ Fin L × Fin L

def letter (r : Fin k → G →+ G) : Alphabet k → G →+ G
  | none => AddMonoidHom.id G
  | some (.inl _) => -(AddMonoidHom.id G)
  | some (.inr i) => -(r i)

def plain (r : Fin k → G →+ G) : Option (Fin k) → G →+ G
  | none => AddMonoidHom.id G
  | some i => r i

def signed (s : Bool) (a : G →+ G) := if s then -a else a

theorem signed_prefix (r : Fin k → G →+ G) : ∀ (d : ℕ)
    (w : Word (Option (Fin k)) d) (s : Bool), ∃ v : Word (Alphabet k) (d+1),
    wordMap (letter r) (d+1) v = signed s (wordMap (plain r) d w) := by
  intro d
  induction d with
  | zero =>
    intro _ s
    cases s with
    | false => exact ⟨(none,(0:Fin 1)),rfl⟩
    | true => exact ⟨(some (.inl 0),(0:Fin 1)),rfl⟩
  | succ d ih =>
    rintro ⟨j,w⟩ s
    cases j with
    | none =>
      obtain ⟨v,hv⟩ := ih w s
      refine ⟨(none,v),?_⟩
      change (AddMonoidHom.id G).comp _ = signed s ((AddMonoidHom.id G).comp _)
      simpa only [AddMonoidHom.id_comp] using hv
    | some i =>
      obtain ⟨v,hv⟩ := ih w (!s)
      refine ⟨(some (.inr i),v),?_⟩
      change (-(r i)).comp (wordMap (letter r) (d+1) v) = signed s ((r i).comp _)
      rw [hv]
      cases s <;> ext x <;> simp [signed]

def pad {d : ℕ} : (n : ℕ) → Tag k n → Word (Alphabet k) d → Word (Alphabet k) (d+2*n)
  | 0, _, w => w
  | n+1, t, w => (some (.inl (t 0).1), some (.inl (t 0).2), pad n (fun i => t i.succ) w)

theorem pad_value (r : Fin k → G →+ G) {d : ℕ} : ∀ (n : ℕ) (t : Tag k n) (w : Word (Alphabet k) d),
    wordMap (letter r) (d+2*n) (pad n t w) = wordMap (letter r) d w := by
  intro n
  induction n with
  | zero => intro t w; rfl
  | succ n ih =>
    intro t w
    change (-(AddMonoidHom.id G)).comp ((-(AddMonoidHom.id G)).comp
      (wordMap (letter r) (d+2*n) (pad n (fun i => t i.succ) w))) = _
    rw [ih]
    ext x
    simp

theorem pad_tags {d : ℕ} : ∀ (n : ℕ) {t u : Tag k n} {x y : Word (Alphabet k) d},
    pad n t x = pad n u y → t = u := by
  intro n
  induction n with
  | zero => intro t u x y h; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro t u x y h
    change (_,_,pad n (fun i => t i.succ) x) = (_,_,pad n (fun i => u i.succ) y) at h
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun w => w.2.1) h
    have ht := ih (congrArg (fun w => w.2.2) h)
    funext i
    refine Fin.cases ?_ (fun j => congrFun ht j) i
    exact Prod.ext (Sum.inl.inj (Option.some.inj hx)) (Sum.inl.inj (Option.some.inj hy))

theorem capacity (k d L : ℕ) (hd : 0 < d) (hL : L ≤ 2^d*(k+1)^d) :
    L+1+L*L ≤ ((k+2)*(k+2))^(2*d) := by
  let n := (2*(k+1))^d
  have ha : L ≤ n := by simpa [n,mul_pow] using hL
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by dsimp [n]; positivity)
  have h2 : 2 ≤ 2^d := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [pow_succ]
    have : 0 < 2^j := by positivity
    omega
  have hbase : 2*(2*(k+1)) ≤ (k+2)*(k+2) := by nlinarith [sq_nonneg (k:ℤ)]
  have hp : 2*n ≤ ((k+2)*(k+2))^d := calc
    2*n ≤ 2^d*n := Nat.mul_le_mul_right _ h2
    _ = (2*(2*(k+1)))^d := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hbase _
  rw [show 2*d = d+d by omega,pow_add]
  have hsq := Nat.mul_le_mul hp hp
  have hsqL := Nat.mul_le_mul ha ha
  nlinarith [Nat.mul_le_mul_left n hn]

theorem slot_tags (k d L : ℕ) (hd : 0 < d) (hL : L ≤ 2^d*(k+1)^d) :
    Nonempty (Slot L ↪ Tag k (2*d)) := by
  have hc : Fintype.card (Slot L) ≤ Fintype.card (Tag k (2*d)) := by
    simpa [Slot,Tag,Fintype.card_fun] using capacity k d L hd hL
  let e : Fin (Fintype.card (Slot L)) ↪ Fin (Fintype.card (Tag k (2*d))) := ⟨Fin.castLE hc,fun _ _ eq => Fin.ext (congrArg (fun (j : Fin (Fintype.card (Tag k (2*d)))) => j.val) eq)⟩
  exact ⟨(Fintype.equivFin _).toEmbedding.trans (e.trans (Fintype.equivFin _).symm.toEmbedding)⟩

theorem signed_slots (r : Fin k → G →+ G) (d L : ℕ) (hd : 0 < d)
    (hL : L ≤ 2^d*(k+1)^d) (a : Slot L → G →+ G)
    (rep : ∀ i, ∃ w : Word (Option (Fin k)) d, ∃ s, signed s (wordMap (plain r) d w) = a i) :
    ∃ f : Slot L ↪ Word (Alphabet k) (5*d+1), ∀ i, wordMap (letter r) (5*d+1) (f i) = a i := by
  obtain ⟨tag⟩ := slot_tags k d L hd hL
  have hs (i : Slot L) : ∃ v : Word (Alphabet k) (d+1), wordMap (letter r) (d+1) v = a i := by
    obtain ⟨w,s,hw⟩ := rep i
    obtain ⟨v,hv⟩ := signed_prefix r d w s
    exact ⟨v,hv.trans hw⟩
  choose v hv using hs
  have hlen : 5*d+1 = (d+1)+2*(2*d) := by omega
  rw [hlen]
  refine ⟨⟨fun i => pad (2*d) (tag i) (v i),fun i j e => tag.injective (pad_tags (2*d) e)⟩,?_⟩
  intro i
  exact (pad_value r _ _ _).trans (hv i)

end
end SlopesFinite.Polynomial
