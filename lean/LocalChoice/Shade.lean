module

public import LocalChoice.Support

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Shallow
variable {I : Type} [Fintype I] {d r : ℕ} {V : Space I} {b : I → ℝ} {T : Finset I}

abbrev Shade (I : Type) := I → Option Bool

def Fits (T A : Finset I) (χ : Shade I) : Prop :=
  ∀ i ∈ T ∪ A, χ i = if i ∈ A then some (decide (i ∈ T)) else none

theorem frequent {A : Finset I} (small : T.card ≤ r) (few : A.card ≤ d) :
    Fintype.card (Shade I) ≤ 3^(r+d) * (univ.filter (Fits T A)).card := by
  let U := T ∪ A
  let set (χ : Shade I) (i : I) :=
    if i ∈ U then (if i ∈ A then some (decide (i ∈ T)) else none) else χ i
  have good (χ : Shade I) : Fits T A (set χ) := by
    intro i m
    exact ite_eq_left m
  let add (χ : Shade I) : (↥U → Option Bool) × ↥(univ.filter (Fits T A)) :=
    ⟨fun i ↦ χ i,⟨set χ,mem_filter.mpr ⟨mem_univ _,good χ⟩⟩⟩
  have inj : Function.Injective add := by
    intro u v e
    funext i
    by_cases m : i ∈ U
    · exact congrArg (fun z ↦ z.1 ⟨i,m⟩) e
    have eq : set u i = set v i := congrArg (fun z ↦ z.2.val i) e
    simpa only [set,ite_eq_right m] using eq
  have N := Fintype.card_le_of_injective add inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun (α := ↥U),
    Fintype.card_coe,Fintype.card_option,Fintype.card_bool] at N
  exact N.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3)
    ((card_union_le _ _).trans (Nat.add_le_add small few))))

theorem compare {U : Finset I} {x y : I → ℝ} {χ : Shade I}
    (fx : Fits T (tight b x) χ) (fy : Fits U (tight b y) χ)
    (ok : Weak b y U) (i) (hi : i ∈ tight b x) : y i ≤ x i := by
  rw [mem_tight.mp hi]
  by_cases m : i ∈ U
  · by_cases t : i ∈ tight b y
    · exact (mem_tight.mp t).le
    have e := (fx i (mem_union_right T hi)).symm.trans (fy i (mem_union_left _ m))
    simp [hi,t] at e
  exact (ok i).2 m

theorem recover {U : Finset I} {x : I → ℝ} {χ : Shade I}
    (fx : Fits T (tight b x) χ) (fy : Fits U (tight b x) χ)
    (ok : Weak b x T) (ok' : Weak b x U) : T = U := by
  ext i
  by_cases hi : i ∈ tight b x
  · have e := (fx i (mem_union_right T hi)).symm.trans (fy i (mem_union_right U hi))
    simpa only [ite_eq_left hi, Option.some.injEq, decide_eq_decide] using e
  have ne : x i ≠ b i := mt mem_tight.mpr hi
  constructor
  · intro m
    by_contra n
    exact ne (le_antisymm ((ok' i).2 n) ((ok i).1 m))
  · intro m
    by_contra n
    exact ne (le_antisymm ((ok i).2 n) ((ok' i).1 m))

end Shallow
end LocalChoice
