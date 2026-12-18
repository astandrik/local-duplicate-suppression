module

public import LocalChoice.Color
public import LocalChoice.Cube

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Squares

abbrev Coord (n : ℕ) := Fin n × Fin n
abbrev Pair (r : ℕ) := Palette r × Palette r

variable {n r B : ℕ} (f : Code n B) (χ : Painting n r)

/-- The same public grid is used on both sides. Outside it both tables are zero. -/
def left (a c : Fin n) (u : Pair r) (z : Fin B) : Cube.Table (Coord n) :=
  fun t ↦ χ t.1 = u.1 ∧ χ t.2 = u.2 ∧ f.emit a z {a,c,t.1,t.2}

def right (a c : Fin n) (u : Pair r) (z : Fin B) : Cube.Table (Coord n) :=
  fun t ↦ χ t.1 = u.1 ∧ χ t.2 = u.2 ∧ ¬f.emit c z {a,c,t.1,t.2}

def panels (a c : Fin n) (u : Pair r) : Finset (Cube.Table (Coord n)) :=
  univ.image (left f χ a c u) ∪ univ.image (right f χ a c u)

theorem panels_size (a c : Fin n) (u : Pair r) : (panels f χ a c u).card ≤ 2*B := by
  unfold panels
  have h := (card_union_le (univ.image (left f χ a c u)) (univ.image (right f χ a c u))).trans
    (Nat.add_le_add card_image_le card_image_le)
  simpa [two_mul] using h

/-- A list may be the left endpoint of one table comparison or the right endpoint of another. -/
def marks (a : Fin n) (z : Fin B) (c : Fin n) (u : Pair r) : Probe n :=
  let X := Cube.charged (panels f χ a c u) (left f χ a c u z)
  let Y := Cube.charged (panels f χ c a u) (right f χ c a u z)
  X.image Prod.fst ∪ Y.image Prod.snd

theorem marks_size (a : Fin n) (z : Fin B) (c : Fin n) (u : Pair r) :
    (marks f χ a z c u).card ≤ 2 * Nat.log 2 (2*B) := by
  unfold marks
  rw [two_mul (Nat.log 2 (2*B))]
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_)
    (card_image_le.trans ?_))
  · exact ((Cube.charged_spec _).1 _).trans (Nat.log_mono_right (panels_size f χ a c u))
  · exact ((Cube.charged_spec _).1 _).trans (Nat.log_mono_right (panels_size f χ c a u))

def large (a : Fin n) (z : Fin B) : Probe n :=
  secondLists f r a z ∪ (secondLists f r a z).biUnion fun c ↦
    (univ : Finset (Pair r)).biUnion (marks f χ a z c)

theorem second_sub (C : Probe n) (i : Fin n) :
    second f r C i ⊆ localLists f (large f χ) C i := subset_union_left

theorem large_size (i : Fin n) (z : Fin B) :
    (large f χ i z).card ≤
      secondBound r + secondBound r * ((r+1)*(r+1)*(2 * Nat.log 2 (2*B))) := by
  have h := second_size f r i z
  unfold large
  refine (card_union_le _ _).trans (Nat.add_le_add h ?_)
  refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ h)
  intro c _
  have t := card_biUnion_le_card_mul (univ : Finset (Pair r)) (marks f χ i z c)
    (2 * Nat.log 2 (2*B)) (fun u _ ↦ marks_size f χ i z c u)
  simpa [Pair,Palette,Fintype.card_prod] using t

theorem assigned {a b c d : Fin n} {u : Pair r} {z w : Fin B}
    (hc : c ∈ secondLists f r a z) (ha : a ∈ secondLists f r c w)
    (diff : Cube.Diff (left f χ a c u z) (right f χ a c u w) (b,d)) :
    b ∈ large f χ a z ∨ d ∈ large f χ c w := by
  have l : left f χ a c u z ∈ panels f χ a c u :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have e : right f χ a c u w ∈ panels f χ a c u :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  rcases (Cube.charged_spec _).2 _ l _ e _ diff with h|h
  · left
    exact mem_union_right _ (mem_biUnion.mpr ⟨c,hc,mem_biUnion.mpr
      ⟨u,mem_univ _,mem_union_left _ (mem_image.mpr ⟨(b,d),h,rfl⟩)⟩⟩)
  · right
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
      ⟨u,mem_univ _,mem_union_right _ (mem_image.mpr ⟨(b,d),h,rfl⟩)⟩⟩)

end Squares
end LocalChoice
