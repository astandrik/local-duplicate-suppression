module

public import LocalChoice.Match
public import LocalChoice.Vector

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Match

variable {t m n r p B d : ℕ}

/-- Each coordinate of a binary input vector is recovered by two explicit linear maps. -/
theorem rank_bound (ev : 2 ∣ m) (pos : 0 < t)
    (U V : Row t m → Fin n × Fin B → Bit)
    (fact : ∀ x y, ∑ j, U x j * V y j = hit x y) : m^t ≤ n*B := by
  let encode (w : Row t m → Bit) (j : Fin n × Fin B) := ∑ x, w x * U x j
  have first (w) (y) : ∑ j, encode w j * V y j = ∑ x, w x * hit x y := by
    simp only [encode, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, fact]
  have second (w : Row t m → Bit) (z : Row t m) :
      ∑ y, (∑ x, w x * hit x y) * hit z y = w z := by
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,hit_dot ev pos]
    simp [mul_ite]
  have inj : Function.Injective encode := by
    intro w v eq
    funext z
    rw [← second w z, ← second v z]
    apply sum_congr rfl
    intro y _
    rw [← first w, ← first v,eq]
  have cap := Fintype.card_le_of_injective encode inj
  simp only [Row,Fintype.card_fun,Bit,ZMod.card,Fintype.card_prod,Fintype.card_fin] at cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap

/-- The two sides of a matrix factorization extracted from arbitrary local decisions. -/
theorem label_bound (ev : 2 ∣ m) (pos : 0 < t)
    (members : Row t m → Probe n) (asked : Row t m → Probe n)
    (labels : Row t m → Fin n → Fin B)
    (response : Row t m → Fin n → Fin B → Bool)
    (exactly : ∀ x y, ((members x ∩ asked y).filter
      (fun i ↦ response y i (labels x i) = true)).card =
      if members x ∩ asked y = ∅ then 0 else 1)
    (overlap : ∀ x y, (members x ∩ asked y).Nonempty ↔ ∃ j, x j = y j) :
    m^t ≤ n*B := by
  let U (x : Row t m) (a : Fin n × Fin B) : Bit :=
    if a.1 ∈ members x ∧ a.2 = labels x a.1 then 1 else 0
  let V (y : Row t m) (a : Fin n × Fin B) : Bit :=
    if a.1 ∈ asked y ∧ response y a.1 a.2 = true then 1 else 0
  apply rank_bound ev pos U V
  intro x y
  let P := fun i ↦ response y i (labels x i) = true
  let W := (members x ∩ asked y).filter P
  have single (i) : ∑ z : Fin B, U x (i,z) * V y (i,z) = if i ∈ W then 1 else 0 := by
    by_cases e : i ∈ members x
    · rw [sum_eq_single (labels x i)]
      · simp [U,V,e,W,P]
      · intro j _ h
        simp [U,h]
      · simp
    · simp [U,e,W]
  have total : ∑ j, U x j * V y j = (W.card : Bit) := by
    rw [Fintype.sum_prod_type]
    simp only [single]
    rw [Finset.sum_boole]
    simp
  rw [total,hit_eq]
  simp only [← overlap x y]
  change (((members x ∩ asked y).filter P).card : Bit) = _
  unfold P
  rw [exactly]
  by_cases z : members x ∩ asked y = ∅
  · simp [z]
  · simp [z,nonempty_iff_ne_empty]

open Geometry

theorem route_lower {c : Fin n → Vec d} (ev : 2 ∣ m) (pos : 0 < t)
    (members asked : Row t m → Probe n)
    (mc : ∀ x, (members x).card = r) (ac : ∀ y, (asked y).card = p)
    (mr : ∀ x, ∃ u, dot u u = 1 ∧ Top c u (members x))
    (ar : ∀ y, ∃ q, dot q q = 1 ∧ Top c q (asked y))
    (overlap : ∀ x y, (members x ∩ asked y).Nonempty ↔ ∃ j, x j = y j)
    (ok : vectorWorks c r B (fun k ↦ k=p)) : m^t ≤ n*B := by
  choose u hu using mr
  choose q hq using ar
  obtain ⟨l,a,good⟩ := ok
  exact label_bound ev pos members asked (fun x ↦ l (u x) (members x))
    (fun y i z ↦ a i z (q y) (asked y))
    (fun x y ↦ good _ _ (hu x).1 (hq y).1 _ _ (mc x) (ac y) (hu x).2 (hq y).2) overlap

end Match
end LocalChoice
