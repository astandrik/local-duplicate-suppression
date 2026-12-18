module

public import LocalChoice.RootCycle

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Refined

variable {n r h t B k w : ℕ} {i : Fin n}

/-- First choose t members of the bounded list, then h-t members of the larger list. -/
def pairsBucket (r h t : ℕ) (i : Fin n) (U V : Probe n) : Finset (Probe n) :=
  (powersetCard t U).biUnion fun A ↦ (powersetCard (h-t) V).biUnion fun Y ↦
    (placements n (r-1-h)).image fun Z ↦ insert i ((A ∪ Y) ∪ Z)

theorem two_bound {U V : Probe n} (hu : U.card ≤ k) (hv : V.card ≤ w) :
    (pairsBucket r h t i U V).card ≤ k^t * (w^(h-t) * n^(r-1-h)) := by
  unfold pairsBucket
  have choose {S : Probe n} {a b : ℕ} (s : S.card ≤ a) :
      (powersetCard b S).card ≤ a^b := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left s b)
  refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (choose hu))
  intro A _
  refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (choose hv))
  intro Y _
  refine card_image_le.trans ?_
  rw [placements_card]
  exact Nat.choose_le_pow _ _

theorem two_mem {U V C : Probe n} (hc : C.card = r) (hi : i ∈ C)
    (ht : t ≤ h) (inc : U ⊆ V)
    (sm : t ≤ ((U ∩ C).erase i).card) (big : h ≤ ((V ∩ C).erase i).card) :
    C ∈ pairsBucket r h t i U V := by
  obtain ⟨A,sub,atot⟩ := exists_subset_card_eq sm
  let L := (V ∩ C).erase i
  have aL : A ⊆ L := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp (sub hx)
    have m := mem_inter.mp mem
    exact mem_erase.mpr ⟨ne,mem_inter.mpr ⟨inc m.1,m.2⟩⟩
  have able : h-t ≤ (L \ A).card := by
    rw [card_sdiff_of_subset aL,atot]
    exact Nat.sub_le_sub_right big _
  obtain ⟨Y,sy,ytot⟩ := exists_subset_card_eq able
  have yL : Y ⊆ L := fun _ m ↦ (mem_sdiff.mp (sy m)).1
  have dis : Disjoint A Y := disjoint_left.mpr fun _ a y ↦ (mem_sdiff.mp (sy y)).2 a
  have join : A ∪ Y ⊆ L := union_subset aL yL
  have total : (A ∪ Y).card = h := by rw [card_union_of_disjoint dis,atot,ytot]; omega
  have ni : i ∉ A ∪ Y := fun m ↦ (mem_erase.mp (join m)).1 rfl
  have inside : insert i (A ∪ Y) ⊆ C :=
    insert_subset hi (fun j m ↦ (mem_inter.mp (mem_erase.mp (join m)).2).2)
  refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨?_,atot⟩,
    mem_biUnion.mpr ⟨Y,mem_powersetCard.mpr ⟨?_,ytot⟩,?_⟩⟩
  · exact fun _ m ↦ (mem_inter.mp (mem_erase.mp (sub m)).2).1
  · exact fun _ m ↦ (mem_inter.mp (mem_erase.mp (yL m)).2).1
  refine mem_image.mpr ⟨C \ insert i (A ∪ Y),mem_placements.mpr ?_,?_⟩
  · rw [card_sdiff_of_subset inside,hc,card_insert_of_notMem ni,total]
    omega
  · ext j
    have incj : j ∈ A ∪ Y → j ∈ C := fun m ↦ inside (mem_insert_of_mem m)
    have e : j = i → j ∈ C := fun q ↦ q.symm ▸ hi
    simp only [mem_insert,mem_union,mem_sdiff] at incj ⊢
    tauto

theorem pair_count {pool : Finset (Probe n)} (f : Code n B) (U V : Lists n B)
    (hu : ∀ i z, (U i z).card ≤ k) (hv : ∀ i z, (V i z).card ≤ w)
    (wit : ∀ C ∈ pool, ∃ i ∈ C, C ∈ pairsBucket r h t i
      (U i (f.label C i)) (V i (f.label C i))) :
    pool.card ≤ n * (B * (k^t * (w^(h-t) * n^(r-1-h)))) := by
  let row (i : Fin n) (z : Fin B) := pairsBucket r h t i (U i z) (V i z)
  let part (i : Fin n) := (univ : Finset (Fin B)).biUnion (row i)
  have sub : pool ⊆ univ.biUnion part := by
    intro C hc
    obtain ⟨i,_,mem⟩ := wit C hc
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨f.label C i,mem_univ _,mem⟩⟩
  have bound (i) : (part i).card ≤ B*(k^t*(w^(h-t)*n^(r-1-h))) := by
    have u := card_biUnion_le_card_mul univ (row i) (k^t*(w^(h-t)*n^(r-1-h)))
      (fun z _ ↦ two_bound (hu i z) (hv i z))
    simpa only [part,card_fin] using u
  exact (card_le_card sub).trans (by
    simpa only [card_fin] using card_biUnion_le_card_mul univ part _ (fun i _ ↦ bound i))

end Refined
end LocalChoice
