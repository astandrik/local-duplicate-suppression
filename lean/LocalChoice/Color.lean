module

public import LocalChoice.Middle

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

abbrev Palette (r : ℕ) := Option (Fin r)
abbrev Painting (n r : ℕ) := Fin n → Palette r

variable {r n B : ℕ} {C : Probe n} {f : Code n B} {χ : Painting n r}

structure Good (f : Code n B) (r : ℕ) (C : Probe n) (χ : Painting n r) : Prop where
  bright : ∀ i ∈ C, χ i ≠ none
  separate : ∀ i ∈ C, ∀ j ∈ C, χ i = χ j → i = j
  dark : ∀ x ∉ C, x ∈ exceptions f r C → χ x = none

def recolor (f : Code n B) (hc : C.card = r) (χ : Painting n r) (x : Fin n) : Palette r :=
  if hx : x ∈ C then some (equivFinOfCardEq hc ⟨x,hx⟩)
  else if x ∈ exceptions f r C then none else χ x

theorem recolor_good (f : Code n B) (hc : C.card = r) (χ : Painting n r) :
    Good f r C (recolor f hc χ) where
  bright i hi := by simp [recolor,hi]
  separate i hi j hj eq := by
    simp only [recolor,dite_eq_left hi,dite_eq_left hj,Option.some.injEq] at eq
    exact congrArg Subtype.val ((equivFinOfCardEq hc).injective eq)
  dark x hx he := by simp [recolor,hx,he]

def colorCost (r : ℕ) := (r+1)^(r + exceptionalBound r)

/-- The probability bound is a finite injection, with no distributional assumptions. -/
theorem good_many (f : Code n B) (hc : C.card = r) :
    Fintype.card (Painting n r) ≤ colorCost r * (univ.filter (Good f r C)).card := by
  let support := C ∪ exceptions f r C
  let family : Finset (Painting n r) := univ.filter (Good f r C)
  let enc : Painting n r → (↥support → Palette r) × ↥family := fun χ ↦
    ⟨fun x ↦ χ x,⟨recolor f hc χ, mem_filter.mpr ⟨mem_univ _,recolor_good f hc χ⟩⟩⟩
  have inj : Function.Injective enc := by
    intro u v eq
    funext i
    by_cases h : i ∈ support
    · exact congrArg (fun z ↦ z.1 ⟨i,h⟩) eq
    have hi : i ∉ C := fun m ↦ h (mem_union_left _ m)
    have hE : i ∉ exceptions f r C := fun m ↦ h (mem_union_right _ m)
    have shade : recolor f hc u i = recolor f hc v i :=
      congrArg (fun z ↦ z.2.val i) eq
    simpa [recolor,hi,hE] using shade
  have cap : support.card ≤ r + exceptionalBound r :=
    (card_union_le _ _).trans (Nat.add_le_add hc.le (exceptions_size f hc))
  have w := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun (α := ↥support),
    Fintype.card_coe,
    Fintype.card_option,Fintype.card_fin] at w
  exact w.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) cap))

theorem Good.eq_or_out (ok : Good f r C χ) {i x : Fin n}
    (hi : i ∈ C) (eq : χ x = χ i) :
    x = i ∨ (x ∉ C ∧ x ∉ exceptions f r C) := by
  by_cases hx : x ∈ C
  · exact Or.inl (ok.separate _ hx _ hi eq)
  exact Or.inr ⟨hx,fun e ↦ ok.bright _ hi (eq.symm.trans (ok.dark x hx e))⟩

end LocalChoice
