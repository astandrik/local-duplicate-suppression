module

public import LocalChoice.Grid
public import LocalChoice.Cycle
public import LocalChoice.Four

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Refined
open Squares

variable {n r B : ℕ} (f : Code n B) (χ : Painting n r)

/-- Use the known predecessor as the current column, or as the current row when
the local list takes the other role. All tie breaking is fixed for the table family. -/
def both (a : Fin n) (z : Fin B) (c d : Fin n) (u : Pair r) : Probe n :=
  let L := Grid.pay (panels f χ a c u) (left f χ a c u z,false,d)
  let R := Grid.pay (panels f χ c a u) (right f χ c a u z,true,d)
  L.image Prod.snd ∪ R.image Prod.snd

def enlarged (a : Fin n) (z : Fin B) : Probe n :=
  let J := secondLists f r a z
  J ∪ J.biUnion fun c ↦ J.biUnion fun d ↦ univ.biUnion (both f χ a z c d)

theorem both_size (a : Fin n) (z : Fin B) (c d : Fin n) (u : Pair r) :
    (both f χ a z c d u).card ≤ 2 * Walk.budget (2*B) := by
  unfold both
  rw [two_mul (Walk.budget _)]
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_)
    (card_image_le.trans ?_))
  · exact (Grid.pay_size _ _).trans (Walk.budget_mono (panels_size f χ a c u))
  · exact (Grid.pay_size _ _).trans (Walk.budget_mono (panels_size f χ c a u))

def cells (r : ℕ) := secondBound r * (secondBound r * ((r+1)*(r+1)))

theorem enlarged_size (a : Fin n) (z : Fin B) :
    (enlarged f χ a z).card ≤ secondBound r + cells r * (2 * Walk.budget (2*B)) := by
  let J := secondLists f r a z
  have hj := second_size f r a z
  let cost := 2 * Walk.budget (2*B)
  let cnt := (r+1)*(r+1)
  have count (c d : Fin n) :
      (univ.biUnion (both f χ a z c d)).card ≤ cnt * cost := by
    have u := card_biUnion_le_card_mul (univ : Finset (Pair r)) (both f χ a z c d)
      cost (fun u _ ↦ both_size f χ a z c d u)
    simpa [Pair,Palette,Fintype.card_prod,cnt] using u
  have dcount (c : Fin n) : (J.biUnion fun d ↦ (univ.biUnion (both f χ a z c d))).card ≤
      secondBound r * (cnt * cost) :=
    (card_biUnion_le_card_mul J _ _ (fun d _ ↦ count c d)).trans (Nat.mul_le_mul_right _ hj)
  unfold enlarged
  refine (card_union_le _ _).trans (Nat.add_le_add hj ?_)
  refine (card_biUnion_le_card_mul J _ _ (fun c _ ↦ dcount c)).trans ?_
  refine (Nat.mul_le_mul_right _ hj).trans ?_
  unfold cells cost cnt
  exact le_of_eq (by ring)

def width (n : ℕ) := (Nat.log 2 n).sqrt + 1
def price (r : ℕ) := secondBound r + cells r * (2 * (8 * (r+1))) + 1

theorem budget_le (hr : 0 < r) (hn : 2*r < n) (hb : 0 < B)
    (small : B < n ^ exponent r 4) :
    Walk.budget (2*B) ≤ 8 * ((r+1)*width n) := by
  have old := log_bound hr hn hb small
  have h : growth n ≤ width n * width n := Nat.lt_succ_sqrt _
  have gt : r < (r+1) * (r+1) := by
    exact (Nat.lt_succ_self r).trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have w : 0 < width n := Nat.succ_pos _
  unfold Walk.budget
  apply Nat.mul_le_mul_left
  apply Nat.sqrt_lt.mpr
  calc
    _ ≤ r * (width n * width n) := old.trans (Nat.mul_le_mul_left _ h)
    _ < ((r+1)*(r+1)) * (width n * width n) :=
      Nat.mul_lt_mul_of_pos_right gt (Nat.mul_pos w w)
    _ = _ := by ring

theorem size (hr : 0 < r) (hn : 2*r < n) (hb : 0 < B)
    (small : B < n ^ exponent r 4) (i : Fin n) (z : Fin B) :
    (enlarged f χ i z).card ≤ price r * width n := by
  apply le_trans (enlarged_size f χ i z)
  have a : secondBound r ≤ secondBound r * width n :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have b := budget_le hr hn hb small
  refine (Nat.add_le_add a (Nat.mul_le_mul_left (cells r) (Nat.mul_le_mul_left 2 b))).trans ?_
  refine le_trans (le_of_eq ?_)
    (Nat.mul_le_mul_right (width n)
      (Nat.le_succ (secondBound r + cells r * (2 * (8 * (r+1))))))
  ring

theorem charged {a b c d : Fin n} {u : Pair r} {z w : Fin B}
    (ac : c ∈ secondLists f r a z) (ad : d ∈ secondLists f r a z)
    (ca : a ∈ secondLists f r c w) (cb : b ∈ secondLists f r c w)
    (diff : Cube.Diff (left f χ a c u z) (right f χ a c u w) (b,d)) :
    b ∈ enlarged f χ a z ∨ d ∈ enlarged f χ c w := by
  have lv : left f χ a c u z ∈ panels f χ a c u :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have rv : right f χ a c u w ∈ panels f χ a c u :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  rcases Grid.payment lv rv diff with v|v
  · left
    exact mem_union_right _ (mem_biUnion.mpr ⟨c,ac,mem_biUnion.mpr ⟨d,ad,mem_biUnion.mpr
      ⟨u,mem_univ _,mem_union_left _ (mem_image.mpr ⟨(true,b),v,rfl⟩)⟩⟩⟩)
  · right
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,ca,mem_biUnion.mpr ⟨b,cb,mem_biUnion.mpr
      ⟨u,mem_univ _,mem_union_right _ (mem_image.mpr ⟨(false,d),v,rfl⟩)⟩⟩⟩)

end Refined
end LocalChoice
