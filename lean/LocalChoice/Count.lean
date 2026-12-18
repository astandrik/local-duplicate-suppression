module

public import LocalChoice.Graph
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

variable {n r h B p W : ℕ}

def placements (n r : ℕ) : Finset (Probe n) := powersetCard r univ

@[simp] theorem mem_placements {C : Probe n} : C ∈ placements n r ↔ C.card = r := by
  simp [placements,mem_powersetCard]

theorem placements_card (n r : ℕ) : (placements n r).card = n.choose r := by
  simp [placements,card_powersetCard]

/-- Recover h names, allow the rest of the placement to be arbitrary. -/
def bucket (r h : ℕ) (i : Fin n) (L : Probe n) : Finset (Probe n) :=
  (powersetCard h L).biUnion fun A ↦
    (placements n (r - 1 - h)).image fun X ↦ insert i (A ∪ X)

theorem bucket_bound (i : Fin n) {L : Probe n} (lim : L.card ≤ W) :
    (bucket r h i L).card ≤ W ^ h * n ^ (r - 1 - h) := by
  have hc : (powersetCard h L).card ≤ W ^ h := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left lim h)
  unfold bucket
  refine (card_biUnion_le_card_mul _ _ (n ^ (r - 1 - h)) ?_).trans (Nat.mul_le_mul_right _ hc)
  intro A _
  refine card_image_le.trans ?_
  rw [placements_card]
  exact Nat.choose_le_pow _ _

theorem in_bucket {C L : Probe n} (hc : C.card = r) {i : Fin n} (hi : i ∈ C)
    (many : h ≤ ((L ∩ C).erase i).card) : C ∈ bucket r h i L := by
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq many
  have inside : insert i A ⊆ C := by
    refine insert_subset hi (fun j hj ↦ ?_)
    exact (mem_inter.mp (mem_erase.mp (hA hj)).2).2
  have ni : i ∉ A := fun m ↦ (mem_erase.mp (hA m)).1 rfl
  refine mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨?_, ha⟩, ?_⟩
  · exact fun j hj ↦ (mem_inter.mp (mem_erase.mp (hA hj)).2).1
  refine mem_image.mpr ⟨C \ insert i A, mem_placements.mpr ?_, ?_⟩
  · rw [card_sdiff_of_subset inside,hc,card_insert_of_notMem ni,ha]
    omega
  · ext j
    simp only [mem_insert, mem_union, mem_sdiff]
    have inc : j ∈ A → j ∈ C := fun m ↦ inside (mem_insert_of_mem m)
    have eq : j = i → j ∈ C := fun e ↦ e.symm ▸ hi
    tauto

/-- The bounded lists may contain names not in the placement. -/
theorem count_lists {pool : Finset (Probe n)} (f : Code n B)
    (L : Fin n → Fin B → Probe n) (lim : ∀ i z, (L i z).card ≤ W)
    (wit : ∀ C ∈ pool, C.card = r ∧
      ∃ i ∈ C, h ≤ ((L i (f.label C i) ∩ C).erase i).card) :
    pool.card ≤ n * (B * (W ^ h * n ^ (r - 1 - h))) := by
  let part (i : Fin n) := (univ : Finset (Fin B)).biUnion fun z ↦ bucket r h i (L i z)
  let S := (univ : Finset (Fin n)).biUnion part
  have sub : pool ⊆ S := by
    intro C hc
    obtain ⟨he,i,hi,hm⟩ := wit C hc
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨f.label C i,mem_univ _,in_bucket he hi hm⟩⟩
  refine (card_le_card sub).trans ?_
  have bound (i : Fin n) :
      (univ.biUnion fun z ↦ bucket r h i (L i z)).card ≤ B * (W^h*n^(r-1-h)) := by
    have bc := card_biUnion_le_card_mul (univ : Finset (Fin B))
      (fun z ↦ bucket r h i (L i z)) (W^h*n^(r-1-h))
      (fun z _ ↦ bucket_bound _ (lim i z))
    simpa only [card_fin] using bc
  have c := card_biUnion_le_card_mul univ part _ (fun i _ ↦ bound i)
  simpa only [S,card_fin] using c

theorem average_count {α β : Type} [Fintype β] [Nonempty β] (A : Finset α)
    (good : α → β → Prop) {d t : ℕ}
    (freq : ∀ a ∈ A, Fintype.card β ≤ d * (univ.filter (good a)).card)
    (few : ∀ b, (A.filter fun a ↦ good a b).card ≤ t) :
    A.card ≤ d * t := by
  have count : ∑ a ∈ A, (univ.filter (good a)).card =
      ∑ b : β, (A.filter fun a ↦ good a b).card := by
    simp only [card_filter]
    exact sum_comm
  have hx : ∑ b : β, (A.filter fun a ↦ good a b).card ≤ Fintype.card β * t := by
    simpa using sum_le_sum (s := univ) (fun b _ ↦ few b)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := β))
  calc
    A.card * Fintype.card β = ∑ _ ∈ A, Fintype.card β := by simp
    _ ≤ ∑ a ∈ A, d * (univ.filter (good a)).card := sum_le_sum freq
    _ = d * ∑ b : β, (A.filter fun a ↦ good a b).card := by rw [← mul_sum,count]
    _ ≤ d * (Fintype.card β * t) := Nat.mul_le_mul_left _ hx
    _ = d * t * Fintype.card β := by ring

theorem count_to_power {d k u : ℕ} (hn : 2 * r < n) (hh : h < r)
    (bound : n.choose r ≤ d * (n * (B * ((k*u)^h * n ^ (r - 1 - h))))) :
    n^h ≤ (2^r * r.factorial * d * k^h) * u^h * B := by
  have hn' : 0 < n := by omega
  have basic : n^r ≤ 2^r * r.factorial * n.choose r := by
    calc
      n^r ≤ (2 * (n+1-r))^r := Nat.pow_le_pow_left (by omega) _
      _ = 2^r * (n+1-r)^r := mul_pow _ _ _
      _ ≤ 2^r * n.descFactorial r := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n r)
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn' (r-h))
  calc
    n^h * n^(r-h) = n^r := by rw [← pow_add, Nat.add_sub_of_le hh.le]
    _ ≤ _ := basic
    _ ≤ _ := Nat.mul_le_mul_left _ bound
    _ = _ := by
      rw [show r-h = r-1-h+1 by omega, pow_succ, mul_pow]
      ring

end LocalChoice
