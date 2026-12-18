module

public import LocalChoice.Ends
public import LocalChoice.DimensionFour

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Boundary
open Geometry
variable {n k r m d B : ℕ}

open Intervals

theorem universal {c : Fin n → Vec d} (hr : 0<r) (rn : r<n)
    (sys : System c (r-1)) (norm : ∀ i, dot (c i) (c i) = 1) :
    Universal c r := by
  refine ⟨norm,?_⟩
  intro T live size
  obtain ⟨i,mi⟩ := live
  have lim : (T.erase i).card ≤ r-1 := by rw [card_erase_of_mem mi];omega
  have h := sys i.val 1 (T.erase i) lim zero_lt_one i.isLt (by omega)
  rwa [alone,singleton_union,insert_erase mi] at h

theorem full_query {c : Fin n → Vec d} (hr : 2≤r) (rn : r<n) (u : Universal c r) :
    ¬ vectorWorks c r 1 (fun k ↦ k=n) := by
  rintro ⟨l,answer,ok⟩
  let v := c ⟨0,by omega⟩
  apply Ends.no_one hr rn
  refine ⟨fun T ↦ l (canonical u T) T,fun i a ↦ answer i a v,?_⟩
  intro T S count all
  have eq : S = univ := eq_univ_of_card S (by simpa)
  obtain ⟨q,top⟩ := canonical_spec u (card_pos.mp (by omega : 0<T.card)) count.le
  exact ok _ _ q (u.norm _) T S count all top (by rw [eq];simp [Geometry.Top])

/-- The maximizing *order* of the basic-model chart can be witnessed by a
single codebook even across the full change of regime. -/
theorem common_book (hr : 2≤r) (hn : 8*r ≤ n) :
    ∃ c : Fin n → Vec (2*r), Function.Injective c ∧ Universal c r ∧
      (∀ B legal, (∀ k, legal k → k ≤ r) →
        (vectorWorks c r B legal ↔ Paper.works n r B legal)) ∧
      (∀ s, r ≤ s → s+r ≤ n → ∀ B, vectorWorks c r B (fun k ↦ k=s) →
        n^(r-1) ≤ (8*r)^r * B) ∧
      (∀ q, 0<q → q<r → ∀ B, vectorWorks c r B (fun k ↦ k=n-q) →
        n-q+1 ≤ (r-q)*2^B) ∧ ¬ vectorWorks c r 1 (fun k ↦ k=n) := by
  obtain ⟨c,inj,norm,sys⟩ := ordered (by omega : 1<n) (r-1)
  have rp : 0<r := by omega
  have u := universal rp (by omega) sys norm
  obtain ⟨m,ev,space,width⟩ := even_width rp hn
  have hard (s) (rs : r ≤ s) (sn : s+r ≤ n) (B)
      (works : vectorWorks c r B (fun k ↦ k=s)) :
      n^(r-1) ≤ (8*r)^r * B := by
    have bound := grid sys (by omega : r-1+1 ≤ r) ev
      (by rwa [Nat.sub_add_cancel rp]) (by omega : r-1+1 ≤ s) sn works
    rw [Nat.sub_add_cancel rp] at bound
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n)
    calc
      n^(r-1)*n = n^r := by rw [← pow_succ,Nat.sub_add_cancel rp]
      _ ≤ (8*r*m)^r := Nat.pow_le_pow_left width _
      _ = (8*r)^r*m^r := mul_pow _ _ _
      _ ≤ (8*r)^r*(n*B) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring
  have old : ∃ v : Fin n → Vec (2*(r-1+1)), Function.Injective v ∧ Universal v r ∧
      (∀ B legal, (∀ k, legal k → k ≤ r) →
        (vectorWorks v r B legal ↔ Paper.works n r B legal)) ∧
      (∀ s, r ≤ s → s+r ≤ n → ∀ B, vectorWorks v r B (fun k ↦ k=s) →
        n^(r-1) ≤ (8*r)^r * B) ∧
      (∀ q, 0<q → q<r → ∀ B, vectorWorks v r B (fun k ↦ k=n-q) →
        n-q+1 ≤ (r-q)*2^B) ∧ ¬ vectorWorks v r 1 (fun k ↦ k=n) :=
    ⟨c,inj,u,fun _ _ sm ↦ transfer u rp sm,hard,
      fun _ p q _ ↦ complement u p q (by omega),full_query hr (by omega) u⟩
  rwa [Nat.sub_add_cancel rp] at old

end Boundary
end LocalChoice
