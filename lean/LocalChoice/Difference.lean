module

public import LocalChoice.Diagonal

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Intervals
open Geometry
variable {n m d h r p B a l : ℕ}

open Match

def meet (U V : Probe n) : Bit := if (U ∩ V).Nonempty then 1 else 0

def difference {X : Type} (C S Z : X → Probe n) (x y : X) :=
  meet (C x) (S y) - meet (C x) (Z y)

/-- The same row factor works for both probe families, even when the decoder
uses the entire real query and local states depend on the entire record. -/
theorem factor {c : Fin n → Vec d} (works : vectorWorks c r B (fun k ↦ k=p))
    (C S Z : Index h m → Probe n)
    (place : ∀ x, (C x).card = r ∧ Route c (C x))
    (ask : ∀ y, (S y).card = p ∧ Route c (S y))
    (ctrl : ∀ y, (Z y).card = p ∧ Route c (Z y))
    (invert : Full (difference C S Z)) : m^(h+1) ≤ n*B := by
  choose u hu using fun x ↦ (place x).2
  choose q hq using fun y ↦ (ask y).2
  choose z hz using fun y ↦ (ctrl y).2
  obtain ⟨lab,out,ok⟩ := works
  let A (x : Index h m) (a : Fin n × Fin B) : Bit :=
    if a.1 ∈ C x ∧ a.2 = lab (u x) (C x) a.1 then 1 else 0
  let D (v : Vec d) (T : Probe n) (a : Fin n × Fin B) : Bit :=
    if a.1 ∈ T ∧ out a.1 a.2 v T = true then 1 else 0
  have form (x) (v : Vec d) (T : Probe n) (count : T.card = p)
      (hv : dot v v = 1 ∧ Top c v T) : ∑ j, A x j * D v T j = meet (C x) T := by
    let P := fun i ↦ out i (lab (u x) (C x) i) v T = true
    let W := (C x ∩ T).filter P
    have single (i) : ∑ a : Fin B, A x (i,a) * D v T (i,a) = if i ∈ W then 1 else 0 := by
      by_cases e : i ∈ C x
      · rw [sum_eq_single (lab (u x) (C x) i)]
        · simp [A,D,e,W,P]
        · intro j _ h
          simp [A,h]
        · simp
      simp [A,e,W]
    have total : ∑ j, A x j * D v T j = (W.card : Bit) := by
      rw [Fintype.sum_prod_type]
      simp only [single]
      rw [Finset.sum_boole]
      simp
    have eq : W.card = if C x ∩ T = ∅ then 0 else 1 :=
      ok (u x) v (hu x).1 hv.1 (C x) T (place x).1 count (hu x).2 hv.2
    rw [total,eq]
    by_cases empty : C x ∩ T = ∅
    · simp [meet,empty]
    simp [meet,nonempty_iff_ne_empty,empty]
  have card : Fintype.card (Index h m) = m^(h+1) := by
    simp [Index,Row,pow_succ']
  rw [← card]
  refine rank_le _ invert A (fun y j ↦ D (q y) (S y) j - D (z y) (Z y) j) ?_
  intro x y
  simp only [mul_sub,sum_sub_distrib,form x _ _ (ask y).1 (hq y),
    form x _ _ (ctrl y).1 (hz y),difference]

end Intervals
end LocalChoice
