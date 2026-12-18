module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Finite model. The decoder may inspect all probe names, including nonmembers. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace LocalChoice

abbrev Names (n : ℕ) := Fin n
abbrev Probe (n : ℕ) := Finset (Names n)

/-- One symbol per incidence, represented by a total function.
Values outside the placement are never read. -/
structure Code (n B : ℕ) where
  label : Probe n → Names n → Fin B
  emit : Names n → Fin B → Probe n → Prop

def Wins {n B : ℕ} (f : Code n B) (C S : Probe n) (i : Names n) : Prop :=
  i ∈ C ∧ i ∈ S ∧ f.emit i (f.label C i) S

/-- Exactly one active record when a probe hits. Inactive copies contribute nothing. -/
def Correct {n B : ℕ} (f : Code n B) (r : ℕ) (allow : ℕ → Prop) : Prop :=
  ∀ C S : Probe n, C.card = r → allow S.card →
    (∃ i, i ∈ C ∧ i ∈ S) → ∃! i, Wins f C S i

def Feasible (n r B : ℕ) (allow : ℕ → Prop) : Prop :=
  0 < B ∧ ∃ f : Code n B, Correct f r allow

abbrev Relation (α : Type) := α → α → Prop

/-- Every nonempty induced subgraph on at most p vertices has a source. -/
def ShortFree {α : Type} (p : ℕ) (D : Relation α) : Prop :=
  ∀ S : Finset α, S.Nonempty → S.card ≤ p → ∃ i ∈ S, ∀ j ∈ S, ¬ D j i

def degree {r : ℕ} (D : Relation (Fin r)) (i : Fin r) : ℕ :=
  (univ.filter (D i)).card

def degreePossible (r p d : ℕ) : Prop :=
  ∃ D : Relation (Fin r), ShortFree p D ∧ ∀ i, d ≤ degree D i

/-- Largest achievable minimum outdegree under the short-cycle restriction. -/
def extremal (r p : ℕ) : ℕ := Nat.findGreatest (degreePossible r p) r

def exponent (r p : ℕ) : ℕ := r - 1 - extremal r p

/-- The leading power is stated as uniform finite inequalities.
The lower bound holds for every scheme. The upper bound exhibits a feasible alphabet. -/
def Bounds (r p : ℕ) (allow : ℕ → Prop) (loss : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 2 * r < n →
    (∃ B, Feasible n r B allow ∧ B ≤ r * n ^ exponent r p) ∧
    ∀ B, Feasible n r B allow →
      n ^ exponent r p ≤ c * loss n ^ exponent r p * B

def Three (r : ℕ) : Prop := Bounds r 3 (fun k ↦ k = 3) (fun _ ↦ 1)

def Four (r : ℕ) : Prop := Bounds r 4 (fun k ↦ k ≤ 4) (fun n ↦ Nat.log 2 n + 1)

end LocalChoice
