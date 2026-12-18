module

public import LocalChoice.Corners

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

open Match Intervals

def position (late : Bool) (R : ℕ) (b : Fin m) (toggle : Bool) :=
  if toggle then m+R-1 else if late then b.val else b.val+R-1

def Misses (N R P x y : ℕ) (late : Bool) : Prop :=
  ∀ i : Fin N, x ≤ i.val ∧ i.val < x+R →
    (if late then y ≤ i.val ∧ i.val < y+P else ¬(y ≤ i.val ∧ i.val < y+P))

def sign (N R P : ℕ) (late : Bool) (a b : Fin m) (u : Bool) :=
  binary (Misses N R P a.val (position late R b u) late)

variable {R P : ℕ}

theorem room (late : Bool) (b : Fin m) (u : Bool) (rp : 0 < R)
    (space : m+R+P ≤ N+1) : position late R b u + P ≤ N := by
  unfold position
  split_ifs <;> omega

theorem left (a : Fin m) (rp : 0 < R) (space : m+R+P ≤ N+1) (late : Bool)
    {y} (before : a.val+R ≤ y ∨ late = true ∧ a.val < y) :
    Misses N R P a.val y late ↔ late = false := by
  cases late
  · simp only [Misses,Bool.false_eq_true,ite_false,iff_true]
    simp only [Bool.false_eq_true,false_and,or_false] at before
    intro i hi
    omega
  · simp only [Misses,ite_true,Bool.true_eq_false,iff_false]
    intro all
    have lt := (all ⟨a.val,by omega⟩ (by dsimp;omega)).1
    dsimp at lt
    omega

theorem earlier (late : Bool) (a b : Fin m) (lt : a<b)
    (rp : 0 < R) (space : m+R+P ≤ N+1) :
    ∑ u, sign N R P late a b u = 0 := by
  have same (u) : Misses N R P a.val (position late R b u) late ↔ late = false :=
    left a rp space late (by cases late <;> cases u <;> simp [position] <;> omega)
  simp only [Fintype.sum_bool,sign,binary,same]
  cases late <;> simp [one_plus]

theorem main_entry (late : Bool) (a : Fin m) (rp : 0 < R) (pp : 0 < P)
    (pl : late = true → R ≤ P) (space : m+R+P ≤ N+1) :
    ∑ u, sign N R P late a a u = 1 := by
  have control : Misses N R P a.val (position late R a true) late ↔ late = false :=
    left a rp space late (by unfold position;left;simp;omega)
  have on : Misses N R P a.val (position late R a false) late ↔ late = true := by
    cases late
    · simp only [Misses,position,Bool.false_eq_true,ite_false,iff_false]
      intro none
      apply none ⟨a.val+R-1,by omega⟩
      · dsimp; omega
      dsimp; omega
    · simp only [Misses,position,ite_true,Bool.false_eq_true,ite_false,iff_true]
      have := pl rfl
      intro i mi
      omega
  simp only [Fintype.sum_bool,sign,binary,control,on]
  cases late <;> simp

def placed (e : Slot n t ≃ Fin n) (r : ℕ) (x : Row t m) :=
  Window e r (fun i ↦ (x i).val)

def start (r : ℕ) (late : Bool) (y : Test t m) (i : Fin t) :=
  position late (quota r i) (y.1 i) (y.2 i)

def toggled (e : Slot n t ≃ Fin n) (r p : ℕ) (late : Bool) (y : Test t m) : Probe n :=
  if late then (Window e p (start r late y))ᶜ else Window e p (start r late y)

end Regular
end LocalChoice
