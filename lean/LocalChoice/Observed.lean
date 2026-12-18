module

public import LocalChoice.Symmetry

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

open Match Intervals

/-- In addition to a B-symbol label, give every copy one of r arbitrary advice
values (e.g. its assignment rank), its exact score, and the whole score multiset.
Require correctness only on instances with a gap of g on both sides. -/
def informed (c : Fin n → Vec d) (r s B : ℕ) (g : ℝ) : Prop :=
  ∃ label : Vec d → Probe n → Fin n → Fin B,
  ∃ advice : Vec d → Probe n → Fin n → Fin r,
  ∃ out : Fin n → Fin B → Fin r → ℝ → Multiset ℝ → Vec d → Probe n → Bool,
  ∀ u q, dot u u = 1 → dot q q = 1 →
  ∀ C S : Probe n, C.card = r → S.card = s → Gap c g u C → Gap c g q S →
    ((C ∩ S).filter fun i ↦
      out i (label u C i) (advice u C i) (dot u (c i)) (scores c u) q S = true).card =
        if C ∩ S = ∅ then 0 else 1

variable {X Y : Type} [Fintype X]

def Independent (C : X → Probe n) (S : Y → Probe n) :=
  ∀ w : X → Bit, (∀ y, ∑ x, w x * meet (C x) (S y) = 0) → ∀ x, w x = 0

/-- Rank bound for an arbitrary family of record and query witnesses. -/
theorem capacity {Z : Type} [Fintype Z] (C : X → Probe n) (S : Y → Probe n)
    (lab : X → Fin n → Z) (out : Y → Fin n → Z → Bool)
    (one : ∀ x y, ((C x ∩ S y).filter fun i ↦ out y i (lab x i) = true).card =
      if C x ∩ S y = ∅ then 0 else 1)
    (ind : Independent C S) : Fintype.card X ≤ n * Fintype.card Z := by
  let A (x : X) (a : Fin n × Z) : Bit :=
    if a.1 ∈ C x ∧ a.2 = lab x a.1 then 1 else 0
  let D (y : Y) (a : Fin n × Z) : Bit :=
    if a.1 ∈ S y ∧ out y a.1 a.2 = true then 1 else 0
  have fact (x y) : ∑ j, A x j * D y j = meet (C x) (S y) := by
    let W := (C x ∩ S y).filter fun i ↦ out y i (lab x i) = true
    have single (i) : ∑ a : Z, A x (i,a) * D y (i,a) = if i ∈ W then 1 else 0 := by
      by_cases e : i ∈ C x
      · rw [sum_eq_single (lab x i)]
        · simp [A,D,e,W]
        · intro j _ h
          simp [A,h]
        · simp
      simp [A,e,W]
    have total : ∑ j, A x j * D y j = (W.card : Bit) := by
      rw [Fintype.sum_prod_type]
      simp only [single]
      rw [Finset.sum_boole]
      simp
    rw [total]
    unfold W
    rw [one]
    by_cases empty : C x ∩ S y = ∅
    · simp [meet,empty]
    simp [meet,nonempty_iff_ne_empty,empty]
  let enc (w : X → Bit) (j : Fin n × Z) := ∑ x, w x * A x j
  have form (w) (y) : ∑ j, enc w j * D y j = ∑ x, w x * meet (C x) (S y) := by
    simp only [enc, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, fact]
  have inject : Function.Injective enc := by
    intro w v eq
    have kill (y) : ∑ x, (w x - v x) * meet (C x) (S y) = 0 := by
      simp only [sub_mul,sum_sub_distrib]
      rw [← form,← form v,eq,sub_self]
    exact funext fun x ↦ sub_eq_zero.mp (ind (fun z ↦ w z - v z) kill x)
  have cap := Fintype.card_le_of_injective enc inject
  simp only [Fintype.card_fun,Bit,ZMod.card,Fintype.card_prod,Fintype.card_fin] at cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap

theorem observed {c : Fin n → Vec d} {g : ℝ} (hr : 0 < r)
    (works : informed c r s B g)
    (C : X → Probe n) (S : Y → Probe n) (u : X → Vec d) (q : Y → Vec d)
    (record : ∀ x, (C x).card = r ∧ dot (u x) (u x) = 1 ∧ Gap c g (u x) (C x))
    (query : ∀ y, (S y).card = s ∧ dot (q y) (q y) = 1 ∧ Gap c g (q y) (S y))
    (M : Multiset ℝ) (same : ∀ x, scores c (u x) = M)
    (value : Fin n → Fin r → ℝ)
    (few : ∀ x, ∀ i ∈ C x, ∃ z, dot (u x) (c i) = value i z)
    (ind : Independent C S) : Fintype.card X ≤ n * (B*(r*r)) := by
  obtain ⟨lab,extra,out,ok⟩ := works
  let encode (x) (i) := if h : i ∈ C x then (few x i h).choose else ⟨0,hr⟩
  let code (x) (i) := (lab (u x) (C x) i, extra (u x) (C x) i, encode x i)
  let answer (y) (i) (z : Fin B × Fin r × Fin r) :=
    out i z.1 z.2.1 (value i z.2.2) M (q y) (S y)
  have one (x y) :
      ((C x ∩ S y).filter fun i ↦ answer y i (code x i) = true).card =
        if C x ∩ S y = ∅ then 0 else 1 := by
    obtain ⟨a,b,cx⟩ := record x
    obtain ⟨d,e,f⟩ := query y
    rw [← ok _ _ b e _ _ a d cx f]
    congr 1
    apply filter_congr
    intro i m
    have mi := (mem_inter.mp m).1
    simp only [answer,code,encode,dite_eq_left mi]
    rw [same x,← (few x i mi).choose_spec]
  simpa only [Fintype.card_prod,Fintype.card_fin] using capacity C S code answer one ind

end Regular
end LocalChoice
