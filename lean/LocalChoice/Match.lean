module

public import LocalChoice.Count
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Match

abbrev Bit := ZMod 2
abbrev Row (t m : ℕ) := Fin t → Fin m

variable {m t : ℕ}

def apart (x y : Row t m) : Bit :=
  ∏ i, (1 - if x i = y i then (1:Bit) else 0)

def hit (x y : Row t m) : Bit := 1 - apart x y

theorem hit_eq (x y : Row t m) :
    hit x y = if ∃ j, x j = y j then 1 else 0 := by
  by_cases e : ∃ j, x j = y j
  · obtain ⟨i,hi⟩ := e
    have zero : apart x y = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    rw [hit,zero,ite_eq_left (show ∃ j, x j = y j from ⟨i,hi⟩),sub_zero]
  · push Not at e
    simp [hit,apart,e]

theorem one_plus : (1:Bit)+1=0 := by decide

theorem delta (ev : 2 ∣ m) (a b : Fin m) :
    ∑ j : Fin m, (1 - if a = j then (1:Bit) else 0) *
      (1 - if b = j then (1:Bit) else 0) = if a=b then 1 else 0 := by
  have ev' : (m:Bit)=0 := (CharP.cast_eq_zero_iff Bit 2 m).mpr ev
  have step (j : Fin m) :
      (1 - if a=j then (1:Bit) else 0) * (1 - if b=j then (1:Bit) else 0) =
      1 - (if a=j then 1 else 0) - (if b=j then 1 else 0) +
      (if a=j then (if a=b then 1 else 0) else 0) := by
    by_cases ha : a=j
    · subst j
      by_cases h : a=b
      · subst b; simp [one_plus]
      · simp [h,Ne.symm h]
    · simp only [ite_eq_right ha]
      ring
  simp only [step,sum_add_distrib,sum_sub_distrib]
  have two : (0:Bit)-1-1=0 := by decide
  simp only [Fintype.sum_ite_eq, sum_const, card_fin, nsmul_eq_mul, mul_one,ev',two,zero_add]

theorem apart_sum (ev : 2 ∣ m) (x : Row t m) :
    ∑ y, apart x y = 1 := by
  have ev' : (m:Bit)=0 := (CharP.cast_eq_zero_iff Bit 2 m).mpr ev
  unfold apart
  rw [← Fintype.prod_sum (κ := fun _ : Fin t ↦ Fin m)
    (fun i j ↦ (1 - if x i = j then (1:Bit) else 0))]
  simp [sum_sub_distrib,ev',show -(1:Bit) = 1 by decide]

theorem apart_dot (ev : 2 ∣ m) (x z : Row t m) :
    ∑ y, apart x y * apart z y = if x=z then 1 else 0 := by
  unfold apart
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t ↦ Fin m)
    (fun i j ↦ (1 - if x i = j then (1:Bit) else 0) *
      (1 - if z i = j then 1 else 0))]
  simp only [delta ev]
  by_cases same : x=z
  · subst z; simp
  rw [ite_eq_right same]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ z i := Function.ne_iff.mp same
  exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem hit_dot (ev : 2 ∣ m) (pos : 0 < t) (x z : Row t m) :
    ∑ y, hit x y * hit z y = if x=z then 1 else 0 := by
  have step (y) : hit x y * hit z y = 1 - apart x y - apart z y + apart x y*apart z y := by
    unfold hit
    ring
  have ev' : (m:Bit)=0 := (CharP.cast_eq_zero_iff Bit 2 m).mpr ev
  have zero : ∑ _ : Row t m, (1:Bit) = 0 := by
    simp [Row,ev',zero_pow pos.ne']
  simp only [step,sum_add_distrib,sum_sub_distrib,zero,apart_sum ev,apart_dot ev]
  have two : (0:Bit)-1-1=0 := by decide
  rw [two,zero_add]

end Match
end LocalChoice
