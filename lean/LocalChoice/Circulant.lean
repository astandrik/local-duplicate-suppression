module

public import LocalChoice.Literal

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Cyclic
variable {r p d : ℕ}

/-- Forward steps, expressed using one optional wrap. -/
def forward (d : ℕ) (i j : Fin r) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ s ≤ d ∧ (j.val = i.val+s ∨ j.val+r = i.val+s)

def shift (i : Fin r) (t : Fin d) (small : d < r) : Fin r :=
  if h : i.val + (t.val+1) < r then ⟨i.val+(t.val+1),h⟩
  else ⟨i.val+(t.val+1)-r,by omega⟩

theorem shift_eq (i : Fin r) (t : Fin d) (small : d < r) :
    (shift i t small).val = i.val+(t.val+1) ∨ (shift i t small).val+r = i.val+(t.val+1) := by
  unfold shift
  split <;> dsimp <;> omega

theorem plentiful (i : Fin r) (small : d < r) : d ≤ degree (forward d) i := by
  let f := fun t : Fin d ↦ shift i t small
  have sub : univ.image f ⊆ univ.filter (forward d i) := by
    intro j m
    obtain ⟨t,_,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_univ _,t.val+1,by omega,by omega,shift_eq i t small⟩
  have inj : Function.Injective f := by
    intro x y eq
    have hx := shift_eq i x small
    have hy := shift_eq i y small
    change shift i x small = shift i y small at eq
    apply Fin.ext
    omega
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_fin] at le
  exact le

theorem no_short (hp : p = 3 ∨ p = 4) (small : p*d < r) :
    ShortFree p (forward d : Relation (Fin r)) := by
  have tri : 3*d < r := by rcases hp with rfl | rfl <;> omega
  apply (Paper.avoid_iff hp).mpr
  refine ⟨?_,?_,?_,?_⟩
  · rintro x ⟨t,_,_,step⟩
    omega
  · rintro i j ⟨a,_,_,e⟩ ⟨b,_,_,f⟩
    omega
  · rintro i j k ⟨a,_,_,e⟩ ⟨b,_,_,f⟩ ⟨c,_,_,g⟩
    omega
  · rintro rfl i j k l ⟨a,_,_,e⟩ ⟨b,_,_,f⟩ ⟨c,_,_,g⟩ ⟨z,_,_,w⟩
    omega

theorem lower_extremal (hr : 0 < r) (hp : p = 3 ∨ p = 4) :
    (r-1)/p ≤ extremal r p := by
  have small : p*((r-1)/p) < r :=
    (Nat.mul_div_le (r-1) p).trans_lt (by omega)
  have lt : (r-1)/p < r := (Nat.div_le_self _ _).trans_lt (by omega)
  exact Nat.le_findGreatest lt.le
    ⟨forward _,no_short hp small,fun i ↦ plentiful i lt⟩

/-- The short-cycle conjecture at a specific order and threshold. -/
def CH (r p : ℕ) : Prop :=
  ∀ D : Relation (Fin r), Paper.Avoid p D → ∃ i, p * degree D i < r

theorem threshold_iff (hr : 0 < r) (hp : p = 3 ∨ p = 4) :
    CH r p ↔ Paper.maxOut r p = (r-1)/p := by
  rw [Paper.maxOut_eq _ hp]
  have hpos : 0 < p := by omega
  constructor
  · intro h
    obtain ⟨D,hD,_⟩ := realize r p hpos
    have maxDeg : degreePossible r p (extremal r p) := by
      have z : degreePossible r p 0 :=
        ⟨D,hD,fun _ ↦ Nat.zero_le _⟩
      exact Nat.findGreatest_spec (Nat.zero_le _) z
    obtain ⟨E,free,high⟩ := maxDeg
    obtain ⟨j,hj⟩ := h E ((Paper.avoid_iff hp).mp free)
    have ej := high j
    exact le_antisymm (ej.trans ((Nat.le_div_iff_mul_le hpos).mpr
      (by rw [Nat.mul_comm]; omega))) (lower_extremal hr hp)
  · intro eq D hd
    have free := (Paper.avoid_iff hp).mpr hd
    obtain ⟨i,large⟩ := witness_of_extremal hr hpos free
    have hc := known_card free hpos i
    unfold exponent at large
    have q : degree D i ≤ (r-1)/p := by omega
    exact ⟨i,(Nat.mul_le_mul_left p q).trans_lt
      ((Nat.mul_div_le (r-1) p).trans_lt (by omega))⟩

end Cyclic
end LocalChoice
