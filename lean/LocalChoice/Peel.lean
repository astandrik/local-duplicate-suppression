module

public import LocalChoice.WalkCount

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Walk

def budget (m : ℕ) := 8 * ((Nat.log 2 m).sqrt + 1)

theorem budget_mono {m n : ℕ} (h : m ≤ n) : budget m ≤ budget n :=
  Nat.mul_le_mul_left 8 (Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.log_mono_right h)))

namespace System

variable {V I E : Type} [Fintype I] (G : System V I E) (A : Finset V)

theorem low (ne : A.Nonempty) :
    ∃ v ∈ A, (G.links A v).card ≤ budget (A.image G.tab).card := by
  by_contra! h
  let m := (A.image G.tab).card
  let q := (Nat.log 2 m).sqrt + 1
  have many : 2^(q*q) ≤ m := G.quadratic A q (Nat.succ_pos _) ne
    (fun v j ↦ (h v j).le)
  have far := Nat.le_log_of_pow_le (by decide : 1 < 2) many
  exact (Nat.lt_succ_sqrt (Nat.log 2 m)).not_ge far

def Pays (A : Finset V) (L : V → Finset I) : Prop :=
  (∀ v, (L v).card ≤ budget (A.image G.tab).card) ∧
  ∀ v ∈ A, ∀ w ∈ A, G.step v w → G.loc w ∈ L v ∨ G.loc v ∈ L w

theorem pay_exists (symm : ∀ {x y}, G.step x y → G.step y x) :
    ∃ L, G.Pays A L := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨v,hv,bound⟩ := G.low A ne
      obtain ⟨L,cap,pay⟩ := ih _ (erase_ssubset hv)
      let M := fun w ↦ if w = v then (G.links A v).image G.loc else L w
      refine ⟨M, ?_, ?_⟩
      · intro w
        unfold M
        split
        · exact card_image_le.trans bound
        exact (cap w).trans (budget_mono (card_le_card (image_subset_image (erase_subset v A))))
      intro x hx y hy step
      by_cases a : x = v
      · subst x
        left
        have link : y ∈ G.links A v := mem_filter.mpr ⟨hy,step⟩
        simpa only [M,ite_true] using mem_image_of_mem G.loc link
      by_cases b : y = v
      · subst y
        right
        have link : x ∈ G.links A v := mem_filter.mpr ⟨hx,symm step⟩
        simpa only [M,ite_true] using mem_image_of_mem G.loc link
      simpa [a,b,M] using pay x (mem_erase.mpr ⟨a,hx⟩) y (mem_erase.mpr ⟨b,hy⟩) step
    exact ⟨fun _ ↦ ∅,fun _ ↦ by simp,fun x m ↦ (ne ⟨x,m⟩).elim⟩

end System
end Walk
end LocalChoice
