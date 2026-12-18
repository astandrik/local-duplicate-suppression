module

public import LocalChoice.Peel
public import LocalChoice.Charge

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Grid
open Squares

abbrev Head (n : ℕ) := Bool × Fin n
abbrev Vertex (n : ℕ) := Cube.Table (Coord n) × Head n

variable {n : ℕ}

def cell (u v : Head n) : Coord n := if u.1 then (u.2,v.2) else (v.2,u.2)

def Near (x y : Vertex n) : Prop :=
  x.2.1 ≠ y.2.1 ∧ Cube.Diff x.1 y.1 (cell x.2 y.2)

theorem flip {u v : Head n} (h : u.1 ≠ v.1) : cell u v = cell v u := by
  rcases u with ⟨a,i⟩
  rcases v with ⟨b,j⟩
  cases a <;> cases b <;> simp_all [cell]

theorem near_symm {x y : Vertex n} (e : Near x y) : Near y x := by
  refine ⟨e.1.symm,?_⟩
  rw [← flip e.1]
  exact e.2.symm

theorem unique_flip {X Y Z : Cube.Table (Coord n)} {i : Coord n}
    (a : Cube.Diff X Y i) (b : Cube.Diff X Z i) : Y = Z := by
  funext j
  by_cases h : i = j
  · subst j
    have hy := a.1
    have hz := b.1
    by_cases t : X i <;> simp_all
  exact (a.2 _ h).symm.trans (b.2 _ h)

theorem unique_head {v w y : Vertex n} (a : Near v w) (b : Near v y)
    (h : w.2 = y.2) : w = y := by
  have eq : cell v.2 y.2 = cell v.2 w.2 := by rw [h]
  exact Prod.ext (unique_flip a.2 (eq ▸ b.2)) h

theorem unique_cell {v w y : Vertex n} (a : Near v w) (b : Near v y)
    (h : cell v.2 w.2 = cell v.2 y.2) : w = y := by
  apply unique_head a b
  apply Prod.ext
  · have h1 := a.1
    have h2 := b.1
    cases e : v.2.1 <;> cases f : w.2.1 <;> cases g : y.2.1 <;> simp_all
  · cases e : v.2.1 <;> simp_all [cell]

def moves (n : ℕ) : Walk.System (Vertex n) (Head n) (Coord n) where
  loc := Prod.snd
  tab := Prod.fst
  step := Near
  cell x y := cell x.2 y.2
  touch e i := i = (true,e.1) ∨ i = (false,e.2)
  few e := ⟨(true,e.1),(false,e.2),fun _ h ↦ h⟩
  ends := by
    intro v w e x
    have different := e.1
    rcases v with ⟨V, a, i⟩
    rcases w with ⟨W, b, j⟩
    cases a <;> cases b <;> simp_all [cell,or_comm]
  diff e := e.2
  byPos := unique_head
  byCell := unique_cell

def states (M : Finset (Cube.Table (Coord n))) : Finset (Vertex n) := M ×ˢ univ

def pay (M : Finset (Cube.Table (Coord n))) :=
  ((moves n).pay_exists (states M) (fun h ↦ near_symm h)).choose

theorem pay_spec (M : Finset (Cube.Table (Coord n))) :
    (moves n).Pays (states M) (pay M) :=
  ((moves n).pay_exists (states M) (fun h ↦ near_symm h)).choose_spec

theorem pay_size (M : Finset (Cube.Table (Coord n))) (x : Vertex n) :
    (pay M x).card ≤ Walk.budget M.card := by
  let : DecidableEq (Cube.Table (Coord n)) := fun a b ↦ Classical.propDecidable (a = b)
  refine ((pay_spec M).1 x).trans (Walk.budget_mono (card_le_card ?_))
  intro U h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact (mem_product.mp hv).1

theorem payment {M : Finset (Cube.Table (Coord n))} {U V : Cube.Table (Coord n)}
    {b d : Fin n} (hu : U ∈ M) (hv : V ∈ M) (diff : Cube.Diff U V (b,d)) :
    (true,b) ∈ pay M (U,false,d) ∨ (false,d) ∈ pay M (V,true,b) := by
  have u : (U,false,d) ∈ states M := mem_product.mpr ⟨hu,mem_univ _⟩
  have v : (V,true,b) ∈ states M := mem_product.mpr ⟨hv,mem_univ _⟩
  exact (pay_spec M).2 _ u _ v ⟨by simp,diff⟩

end Grid
end LocalChoice
