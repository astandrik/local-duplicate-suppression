module

public import LocalChoice.Shade

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Shallow
variable {I : Type} [Fintype I] {d r : ℕ} {V : Space I} {b : I → ℝ} {T : Finset I}

/-- Count all short subsets. -/
theorem count_short (m : 0 < Fintype.card I) (F : Finset (Finset I))
    (h : ∀ T ∈ F, T.card ≤ r) : F.card ≤ (r+1)*(Fintype.card I)^r := by
  let pool := (range (r+1)).biUnion fun j ↦ powersetCard j (univ : Finset I)
  have sub : F ⊆ pool := by
    intro T mt
    exact mem_biUnion.mpr ⟨T.card,mem_range.mpr (Nat.lt_succ_of_le (h _ mt)),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  refine (card_le_card sub).trans ?_
  unfold pool
  nth_rw 2 [← card_range (r+1)]
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro j hj
  rw [card_powersetCard,card_univ]
  exact (Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_right m (Nat.le_of_lt_succ (mem_range.mp hj)))

def cutCost (r d : ℕ) := 3^(r+d)*(2*(d/2+1))

/-- A shallow sign-pattern bound for an arbitrary linear score space.
No simpliciality or general position is needed in the input. -/
theorem count_strict (m : 0 < Fintype.card I) (V : Space I)
    (rank : Module.finrank ℝ V ≤ d) (F : Finset (Finset I))
    (small : ∀ T ∈ F, T.card ≤ r) (a : I → ℝ)
    (has : ∀ T : ↥F, ∃ x : ↥V, Strict a x.val T.val) :
    F.card ≤ cutCost r d * (Fintype.card I)^(d/2) := by
  obtain ⟨b,strict,cap⟩ := offset_choice V rank F a has
  choose X ok spans using fun T ↦ vertex (strict T)
  let A (T : ↥F) := tight b (X T)
  obtain ⟨f,sep⟩ := separate X
  choose P E sub short optimal using fun T ↦ support (spans T) (cap _) f
  let good (T : ↥F) := Fits T.val (A T)
  let G := univ.filter fun T : Finset I ↦ T.card ≤ d/2
  have size := count_short m G (r := d/2) (fun _ h ↦ (mem_filter.mp h).2)
  let tag (T : ↥F) : Bool × ↥G := ⟨P T,⟨E T,mem_filter.mpr ⟨mem_univ _,short T⟩⟩⟩
  have few (χ : Shade I) :
      (univ.filter fun T ↦ good T χ).card ≤ 2 * ((d/2+1) * Fintype.card I^(d/2)) := by
    have le (T U : ↥F) (ht : good T χ) (hu : good U χ) (eq : tag T = tag U) :
        signed (P T) (f (X U)) ≤ signed (P T) (f (X T)) := by
      apply optimal T _ _ (compare ht hu (ok U))
      intro i mi
      have m' : E T = E U := congrArg (fun z ↦ z.2.val) eq
      exact (mem_tight.mp (sub U (m' ▸ mi))).trans (mem_tight.mp (sub T mi)).symm
    have inj : Function.Injective (fun t : ↥(univ.filter fun T ↦ good T χ) ↦ tag t.val) := by
      rintro ⟨T,ht⟩ ⟨U,hu⟩ (eq : tag T = tag U)
      have ht' := (mem_filter.mp ht).2
      have hu' := (mem_filter.mp hu).2
      have p : P T = P U := congrArg Prod.fst eq
      have h₁ := le T U ht' hu' eq
      have h₂ := le U T hu' ht' eq.symm
      rw [← p] at h₂
      have same := le_antisymm h₂ h₁
      have ex : X T = X U := by
        apply sep
        cases e : P T <;> simpa [signed,e] using same
      have wu := ok U
      unfold good A at hu'
      rw [← ex] at hu' wu
      exact Subtype.ext (Subtype.ext (recover ht' hu' (ok T) wu))
    have bound := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at bound
    exact bound.trans (Nat.mul_le_mul_left _ size)
  have freq (T : ↥F) (_ : T ∈ univ) := frequent (small _ T.property) (cap (X T))
  have result := average_count univ good freq few
  rw [card_univ,Fintype.card_coe] at result
  simpa only [cutCost,Nat.mul_assoc] using result

end Shallow
end LocalChoice
