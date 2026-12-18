module

public import LocalChoice.Circulant
public import LocalChoice.Asymptotic

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

open Filter Topology

variable {p r : ℕ}

theorem ShortFree.sink {D : Relation (Fin r)} (free : ShortFree p D)
    (T : Finset (Fin r)) (ht : T.Nonempty) (small : T.card ≤ p) :
    ∃ i ∈ T, ∀ j ∈ T, ¬D i j := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨s,hs,src⟩ := free T ht small
    by_cases ne : (T.erase s).Nonempty
    · obtain ⟨a,ha,sink⟩ := ih _ (erase_ssubset hs) ne
        ((card_le_card (erase_subset _ _)).trans small)
      have mem := (mem_erase.mp ha).2
      refine ⟨a,mem,fun b hb ↦ ?_⟩
      by_cases eq : b = s
      · subst b; exact src a mem
      · exact sink b (mem_erase.mpr ⟨eq,hb⟩)
    refine ⟨s,hs,fun b hb ↦ ?_⟩
    by_cases eq : b = s
    · subst b; exact src _ hs
    · exact (ne ⟨b,mem_erase.mpr ⟨eq,hb⟩⟩).elim

theorem min_exp (hp : 1 ≤ p) (pr : p ≤ r) : p-1 ≤ exponent r p := by
  obtain ⟨D,free,cap⟩ := realize r p hp
  have enough : p ≤ (univ : Finset (Fin r)).card := by simpa using pr
  obtain ⟨T,_,size⟩ := exists_subset_card_eq enough
  obtain ⟨a,ha,sink⟩ := free.sink T (card_pos.mp (by omega)) size.le
  have sub : T.erase a ⊆ known D a := by
    intro b hb
    obtain ⟨ne,mem⟩ := mem_erase.mp hb
    exact mem_known.mpr ⟨ne,sink b mem⟩
  have h := (card_le_card sub).trans (cap a)
  rwa [card_erase_of_mem ha,size] at h

namespace Paper

def limitValue (r : ℕ) (legal : ℕ → Prop) (h : ℕ) : Prop :=
  Tendsto (fun n : ℕ ↦ Real.log (optimum n r legal) / Real.log n) atTop (𝓝 (h : ℝ))

theorem ch_equivalence (hp : p = 3 ∨ p = 4) (pr : p ≤ r)
    {legal : ℕ → Prop} (bound : limitValue r legal (r-1-maxOut r p)) :
    limitValue r legal (r-1-((r-1)/p)) ↔ Cyclic.CH r p := by
  have hr : 0 < r := by omega
  rw [Cyclic.threshold_iff hr hp]
  constructor
  · intro h
    have e : r-1-maxOut r p = r-1-((r-1)/p) := by
      exact_mod_cast tendsto_nhds_unique bound h
    rw [maxOut_eq r hp] at e ⊢
    have hl := min_exp (by omega : 1 ≤ p) pr
    unfold exponent at hl
    omega
  · intro h
    rwa [h] at bound

theorem triangle_iff (r : ℕ) (hr : 3 ≤ r) :
    limitValue r (fun k ↦ k = 3) (r-1-((r-1)/3)) ↔ Cyclic.CH r 3 :=
  ch_equivalence (.inl rfl) hr (triples_limit r hr)

theorem four_iff (r : ℕ) (hr : 4 ≤ r) :
    limitValue r (fun k ↦ k ≤ 4) (r-1-((r-1)/4)) ↔ Cyclic.CH r 4 :=
  ch_equivalence (.inr rfl) hr (quadruples_limit r hr)

theorem four_copy_example :
    limitValue 4 (fun k ↦ k = 3) 2 ∧ limitValue 4 (fun k ↦ k ≤ 4) 3 := by
  have a := min_exp (by decide : 1 ≤ 3) (by decide : 3 ≤ 4)
  have b := min_exp (by decide : 1 ≤ 4) (by decide : 4 ≤ 4)
  have d := Cyclic.lower_extremal (by decide : 0 < 4) (Or.inl rfl : 3 = 3 ∨ 3 = 4)
  unfold exponent at a b
  have first : limitValue 4 (fun k ↦ k = 3) (4-1-maxOut 4 3) := triples_limit 4 (by decide)
  have last : limitValue 4 (fun k ↦ k ≤ 4) (4-1-maxOut 4 4) := quadruples_limit 4 (by decide)
  rw [maxOut_eq 4 (.inl rfl),show 4-1-extremal 4 3 = 2 by omega] at first
  rw [maxOut_eq 4 (.inr rfl),show 4-1-extremal 4 4 = 3 by omega] at last
  exact ⟨first,last⟩

end Paper
end LocalChoice
