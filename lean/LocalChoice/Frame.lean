module

public import LocalChoice.Difference

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Intervals
open Geometry
variable {n m d h r p B a l : ℕ}

open Match
variable {w e b : ℕ}

/-- One large block, followed by h blocks with m choices each. -/
structure Frame (n w h m : ℕ) where
  name : Fin h × Fin m ↪ Fin n
  after : ∀ p, w ≤ (name p).val

theorem storage (room : w+h*m ≤ n) : Nonempty (Frame n w h m) := by
  let U := seg n w (n-w)
  have cap : Fintype.card (Fin h × Fin m) ≤ Fintype.card ↥U := by
    unfold U
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,
      seg_count (by omega)]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le cap
  exact ⟨⟨f.trans (Function.Embedding.subtype _),
    fun p ↦ (mem_seg.mp (f p).property).1⟩⟩

namespace Frame

variable (F : Frame n w h m) (u v : Row h m)

def side : Probe n := univ.image fun j ↦ F.name (j,u j)

def row (a l : ℕ) : Probe n := seg n a l ∪ F.side u

theorem size : (F.side u).card = h := by
  have inj : Function.Injective (fun j ↦ F.name (j,u j)) := by
    intro i j eq
    exact congrArg Prod.fst (F.name.injective eq)
  rw [side,card_image_of_injective _ inj,card_fin]

theorem right {i : Fin n} (hi : i ∈ F.side u) : w ≤ i.val := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact F.after _

@[simp] theorem mem_name {j : Fin h} {x : Fin m} :
    F.name (j,x) ∈ F.side u ↔ u j = x := by
  constructor
  · intro hi
    obtain ⟨b,_,eq⟩ := mem_image.mp hi
    obtain ⟨rfl,hx⟩ := Prod.mk.inj (F.name.injective eq)
    exact hx
  · rintro rfl
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem split (inside : a+l ≤ w) : Disjoint (seg n a l) (F.side u) := by
  apply disjoint_left.mpr
  exact fun i hi hu ↦ ((mem_seg.mp hi).2.trans_le inside).not_ge (F.right u hu)

theorem count (inside : a+l ≤ w) (wn : w ≤ n) : (F.row u a l).card = l+h := by
  rw [row,card_union_of_disjoint (F.split u inside),seg_count (inside.trans wn),F.size]

theorem intersect (ha : a+l ≤ w) (hb : b+e ≤ w) :
    (F.row u a l ∩ F.row v b e).Nonempty ↔
      (seg n a l ∩ seg n b e).Nonempty ∨ ∃ j, u j = v j := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨hu,hv⟩ := mem_inter.mp hi
    rcases mem_union.mp hu with left|right
    · rcases mem_union.mp hv with m|m
      · exact Or.inl ⟨i,mem_inter.mpr ⟨left,m⟩⟩
      exact (disjoint_left.mp (F.split v ha) left m).elim
    rcases mem_union.mp hv with m|m
    · exact (disjoint_left.mp (F.split u hb) m right).elim
    obtain ⟨j,_,rfl⟩ := mem_image.mp right
    exact Or.inr ⟨j,((F.mem_name v).mp m).symm⟩
  · rintro (⟨i,hi⟩|⟨j,hj⟩)
    · exact ⟨i,mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hi).1,
        mem_union_left _ (mem_inter.mp hi).2⟩⟩
    refine ⟨F.name (j,u j),mem_inter.mpr ⟨mem_union_right _ ?_,mem_union_right _ ?_⟩⟩
    · exact (F.mem_name u).mpr rfl
    exact (F.mem_name v).mpr hj.symm

theorem contained (ha : a+l ≤ w) (hb : b+e ≤ w) :
    F.row u a l ⊆ F.row v b e ↔ seg n a l ⊆ seg n b e ∧ u=v := by
  constructor
  · intro sub
    constructor
    · intro i mi
      exact (mem_union.mp (sub (mem_union_left _ mi))).resolve_right
        (disjoint_left.mp (F.split v ha) mi)
    funext j
    have m : F.name (j,u j) ∈ F.side u := (F.mem_name u).mpr rfl
    have mb : F.name (j,u j) ∈ F.side v :=
      (mem_union.mp (sub (mem_union_right _ m))).resolve_left
        (fun k ↦ disjoint_left.mp (F.split u hb) k m)
    exact ((F.mem_name v).mp mb).symm
  rintro ⟨sub,rfl⟩
  exact union_subset_union sub (Subset.refl _)

end Frame

end Intervals
end LocalChoice
