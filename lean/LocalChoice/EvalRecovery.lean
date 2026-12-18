module

public import LocalChoice.EvalPad

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

open Refined
variable {F : Finset (Probe n)} {U C A Y : Probe n} {l h t w : ℕ} {i : Fin n}

/-- Pick a codeword containing the recorded subset, whenever one exists. -/
def finish (F : Finset (Probe n)) (P : Probe n) : Probe n :=
  if e : ∃ T ∈ F, P ⊆ T then e.choose else ∅

theorem save (lv : Design r l U F) (mem : C ∈ F) (slack : h+1 ≤ l) (th : t ≤ h)
    (inBin : C ∈ pairsBucket r h t i A Y) (lr : l≤r) :
    C ∈ (pairsBucket l h t i A Y).image (finish F) := by
  obtain ⟨V,mv,m₁⟩ := mem_biUnion.mp inBin
  obtain ⟨T,mt,m₂⟩ := mem_biUnion.mp m₁
  obtain ⟨Z,mz,e⟩ := mem_image.mp m₂
  have nz := mem_placements.mp mz
  let L := insert i (V ∪ T)
  have ce : C = L ∪ Z := by simp [← e,L,insert_union]
  have count : L.card = h+1 := by
    have a := (mem_powersetCard.mp mv).2
    have b := (mem_powersetCard.mp mt).2
    have cap : L.card ≤ (V ∪ T).card + 1 := card_insert_le _ _
    have h₁ := card_union_le V T
    have h₂ := card_union_le L Z
    have c := lv.size _ mem
    rw [ce] at c
    omega
  have sub : L ⊆ C := by rw [ce];exact subset_union_left
  have enough : l-1-h ≤ (C \ L).card := by
    rw [card_sdiff_of_subset sub,lv.size _ mem,count]
    omega
  obtain ⟨D,md,size⟩ := exists_subset_card_eq enough
  let P := L ∪ D
  have dis : Disjoint L D :=
    disjoint_left.mpr fun _ u v ↦ (mem_sdiff.mp (md v)).2 u
  have card : P.card = l := by
    rw [card_union_of_disjoint dis,count,size]
    omega
  have inside : P ⊆ C := union_subset sub (fun _ x ↦ (mem_sdiff.mp (md x)).1)
  have ex : ∃ T ∈ F, P ⊆ T := ⟨C,mem,inside⟩
  have found : finish F P = C := by
    rw [finish,dite_eq_left ex]
    exact lv.recover _ ex.choose_spec.1 _ mem P ex.choose_spec.2 inside card.ge
  exact mem_image.mpr ⟨P,mem_biUnion.mpr ⟨V,mv,mem_biUnion.mpr ⟨T,mt,mem_image.mpr
    ⟨D,mem_placements.mpr size,by simp [P,L,insert_union]⟩⟩⟩,found⟩

theorem restricted_count {P : Finset (Probe n)} (lv : Design r l U F) (sub : P ⊆ F) (lr : l≤r)
    (slack : h+1≤l) (th : t ≤ h) (lab : Probe n → Fin n → Fin B) (L R : Lists n B)
    (small : ∀ i a, (L i a).card ≤ k) (large : ∀ i a, (R i a).card ≤ w)
    (wit : ∀ C ∈ P, ∃ i ∈ C, C ∈ pairsBucket r h t i
      (L i (lab C i)) (R i (lab C i))) :
    P.card ≤ n * (B * (k^t * (w^(h-t) * n^(l-1-h)))) := by
  let row (i : Fin n) (a : Fin B) :=
    (pairsBucket l h t i (L i a) (R i a)).image (finish F)
  let part (i) := univ.biUnion (row i)
  have cap : P ⊆ univ.biUnion part := by
    intro T m
    obtain ⟨j,_,bin⟩ := wit T m
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr
      ⟨lab T j,mem_univ _,save lv (sub m) slack th bin lr⟩⟩
  have bound (i) : (part i).card ≤ B*(k^t*(w^(h-t)*n^(l-1-h))) := by
    have q := card_biUnion_le_card_mul univ (row i) (k^t*(w^(h-t)*n^(l-1-h)))
      (fun a _ ↦ card_image_le.trans (two_bound (r := l) (small i a) (large i a)))
    simpa only [part,card_fin] using q
  exact (card_le_card cap).trans (by
    simpa only [card_fin] using card_biUnion_le_card_mul univ part _ (fun i _ ↦ bound i))


end Evaluation
end LocalChoice
