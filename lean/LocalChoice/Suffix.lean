module

public import LocalChoice.Vector

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Shallow

variable {n r b k : ℕ} (F : Finset (Probe n))

def tracesAt (W : Probe n) := F.image fun C ↦ C ∩ W

def pool (W : Probe n) (i : Fin n) := (tracesAt F W).filter fun T ↦ i ∈ T

def Budget (r b : ℕ) : Prop :=
  (∀ C ∈ F, C.card ≤ r) ∧
  ∀ W : Probe n, W.Nonempty → r * (tracesAt F W).card ≤ W.card * b

theorem cheap (fits : Budget F r b) (W : Probe n) (live : W.Nonempty) :
    ∃ i ∈ W, (pool F W i).card ≤ b := by
  by_contra! huge
  have low : W.card*b < ∑ i ∈ W, (pool F W i).card := by
    simpa using sum_lt_sum_of_nonempty live huge
  have flip : ∑ i ∈ W, (pool F W i).card =
      ∑ T ∈ tracesAt F W, (W.filter fun i ↦ i ∈ T).card := by
    simp only [pool,card_filter]
    exact sum_comm
  have cap (T : Probe n) (mem : T ∈ tracesAt F W) :
      (W.filter fun i ↦ i ∈ T).card ≤ r := by
    obtain ⟨C,m,h⟩ := mem_image.mp mem
    subst T
    rw [filter_mem_eq_inter]
    exact (card_le_card (inter_subset_right)).trans
      ((card_le_card inter_subset_left).trans (fits.1 _ m))
  apply low.not_ge
  rw [flip]
  apply (sum_le_sum cap).trans
  simpa [mul_comm] using fits.2 W live

def IsLast (D : Fin n → Probe n) (T : Probe n) (i : Fin n) : Prop :=
  i ∈ T ∧ ∀ j ∈ T, j ∈ D i → j = i

structure Schedule (W : Probe n) (D : Fin n → Probe n) (b : ℕ) : Prop where
  cost : ∀ i ∈ W, (pool F (D i) i).card ≤ b
  contains : ∀ i ∈ W, i ∈ D i
  sub : ∀ i ∈ W, D i ⊆ W
  last : ∀ T ⊆ W, T.Nonempty → ∃! i, IsLast D T i

theorem schedule (fits : Budget F r b) (W : Probe n) :
    ∃ D, Schedule F W D b := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases pos : W.Nonempty
    · obtain ⟨i,hi,hcheap⟩ := cheap F fits W pos
      obtain ⟨P,hP⟩ := ih _ (erase_ssubset hi)
      let D := fun j ↦ if j = i then W else P j
      have here : D i = W := by simp [D]
      have later (j) (ne : j ≠ i) : D j = P j := ite_eq_right ne
      have part (j) (m : j ∈ W) (ne : j ≠ i) := mem_erase.mpr ⟨ne,m⟩
      refine ⟨D,?_,?_,?_,?_⟩
      · intro j m
        by_cases ne : j = i
        · subst j; rwa [here]
        rw [later j ne]
        exact hP.cost j (part j m ne)
      · intro j m
        by_cases ne : j = i
        · subst j; rwa [here]
        rw [later j ne]
        exact hP.contains j (part j m ne)
      · intro j m
        by_cases ne : j = i
        · subst j; rw [here]
        rw [later j ne]
        exact (hP.sub j (part j m ne)).trans (erase_subset _ _)
      intro T hT live
      by_cases rest : (T.erase i).Nonempty
      · have sub : T.erase i ⊆ W.erase i :=
          fun j m ↦ mem_erase.mpr ⟨(mem_erase.mp m).1,hT (mem_erase.mp m).2⟩
        obtain ⟨j,⟨jm,jlast⟩,unique⟩ := hP.last _ sub rest
        have ne := (mem_erase.mp jm).1
        refine ⟨j,⟨(mem_erase.mp jm).2,?_⟩,?_⟩
        · intro x mx dx
          rw [later _ ne] at dx
          have nxi := (mem_erase.mp (hP.sub j (sub jm) dx)).1
          exact jlast x (mem_erase.mpr ⟨nxi,mx⟩) dx
        · rintro x ⟨mx,dx⟩
          have nxi : x ≠ i := by
            intro e
            subst x
            rw [here] at dx
            exact ne (dx j (mem_erase.mp jm).2 (hT (mem_erase.mp jm).2))
          rw [later _ nxi] at dx
          exact unique x ⟨mem_erase.mpr ⟨nxi,mx⟩,
            fun y my ↦ dx y (mem_erase.mp my).2⟩
      · have singleton (j) (m : j ∈ T) : j = i := by
          by_contra ne
          exact rest ⟨j,mem_erase.mpr ⟨ne,m⟩⟩
        obtain ⟨j,mj⟩ := live
        exact ⟨i,⟨(singleton j mj) ▸ mj,fun j m _ ↦ singleton j m⟩,
          fun j h ↦ singleton j h.1⟩
    · refine ⟨fun _ ↦ ∅,fun i hi ↦ (pos ⟨i,hi⟩).elim,fun i hi ↦ (pos ⟨i,hi⟩).elim,
        fun i hi ↦ (pos ⟨i,hi⟩).elim,?_⟩
      rintro T h ⟨i,m⟩
      exact (pos ⟨i,h m⟩).elim

end Shallow
end LocalChoice
