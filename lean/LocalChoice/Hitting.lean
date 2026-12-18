module

public import LocalChoice.Odd

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Near
open Match
variable {I : Type} [Fintype I] {n r B q k p : ℕ}

theorem twice (D a b : ℕ) (pos : 0 < D) (mass : a+b ≤ D*a) :
    2*b^D ≤ (a+b)^D := by
  have aux (k : ℕ) : b^(k+1) + (k+1) * a * b^k ≤ (a+b)^(k+1) := by
    induction k with
    | zero => simp [add_comm]
    | succ k ih =>
      calc
        _ = (b^(k+1) + (k+1) * a * b^k)*b + b^(k+1)*a := by ring
        _ ≤ (a+b)^(k+1)*b + (a+b)^(k+1)*a :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih)
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))
        _ = _ := by ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have h : b ≤ (k+1)*a := (Nat.le_add_left _ _).trans mass
  calc
    _ = b^(k+1) + b*b^k := by rw [Nat.succ_eq_add_one];ring
    _ ≤ _ := (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _).trans (aux k)

theorem tuples {J : Type} [Fintype J] {D k : ℕ} (good : J → Prop)
    (pos : 0 < D) (freq : Fintype.card J ≤ D * (univ.filter good).card) :
    2^k * (univ.filter fun h : Fin (D*k) → J ↦ ∀ j, ¬ good (h j)).card ≤
      Fintype.card (Fin (D*k) → J) := by
  let U := univ.filter fun j ↦ ¬good j
  let F := univ.filter fun h : Fin (D*k) → J ↦ ∀ j, ¬ good (h j)
  let enc (u : ↥F) (j) : ↥U :=
    ⟨u.val j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u.property).2 j⟩⟩
  have inj : Function.Injective enc := by
    intro u v eq
    exact Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun eq j))
  have count := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at count
  have add : (univ.filter good).card + U.card = Fintype.card J :=
    (card_filter_add_card_filter_not good).trans card_univ
  have half := twice D _ _ pos (add.le.trans freq)
  rw [add] at half
  rw [Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul_left (2^k) count).trans ?_
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left half _

theorem hitting {X J : Type} [Fintype J] [Nonempty J] {D k : ℕ}
    (F : Finset X) (good : X → J → Prop) (bound : F.card < 2^k)
    (pos : 0 < D) (freq : ∀ x ∈ F, Fintype.card J ≤ D*(univ.filter (good x)).card) :
    ∃ h : Fin (D*k) → J, ∀ x ∈ F, ∃ j, good x (h j) := by
  let Y := Fin (D*k) → J
  let bad x := univ.filter fun h : Y ↦ ∀ j, ¬ good x (h j)
  have small : 2^k * (F.biUnion bad).card < 2^k * Fintype.card Y := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans_lt ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ F, Fintype.card Y := sum_le_sum fun x hx ↦ tuples _ pos (freq x hx)
      _ = F.card * Fintype.card Y := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right bound Fintype.card_pos
  have few := (Nat.mul_lt_mul_left (by positivity : 0 < 2^k)).mp small
  rw [← card_univ] at few
  obtain ⟨h,_,miss⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨h,?_⟩
  intro x hx
  by_contra! none
  exact miss (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,none⟩⟩)

end Near
end LocalChoice
