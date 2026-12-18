module

public import LocalChoice.Odd
public import LocalChoice.Intervals

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Near
open Match
variable {I : Type} [Fintype I] {n r B q k p : ℕ}

theorem hit_forced {C S : Probe n} (hc : C.card = r) (hs : S.card = n-q)
    (lt : q < r) : C ∩ S ≠ ∅ := by
  intro e
  have sub : C ⊆ Sᶜ := by
    intro i m
    apply mem_compl.mpr
    intro h
    have bad := mem_inter.mpr ⟨m,h⟩
    exact notMem_empty i (e ▸ bad)
  have lim := card_le_card sub
  rw [hc,card_compl,Fintype.card_fin,hs] at lim
  omega

theorem restrict {F : Probe n} (pos : 0 < q) (lt : q < r) (rn : r ≤ n)
    (size : F.card = q-1)
    (lab : Probe n → Fin n → Fin B) (a : Fin n → Fin B → Probe n → Bool)
    (ok : ∀ C S : Probe n, C.card = r → S.card = n-q → F ⊆ C → F ⊆ Sᶜ →
      ((C ∩ S).filter fun i ↦ a i (lab C i) S = true).card = 1) :
    n-q+1 ≤ (r-q)*2^B := by
  let A := Fᶜ
  have count : A.card = n-q+1 := by
    rw [card_compl,Fintype.card_fin,size]
    omega
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < A.card by omega)
  let x' (x) := if x ∈ A then x else j
  let P (x) := (insert (x' x) F)ᶜ
  have inP (x) : F ⊆ (P x)ᶜ := by
    simp [P]
  have Psize (x) : (P x).card = n-q := by
    have m : x' x ∈ A := by by_cases h : x ∈ A <;> simp [x',h,mj]
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem (mem_compl.mp m),size]
    omega
  let f (i : Fin n) (z : Fin B) (x : Fin n) : Bit :=
    if i ∈ P x ∧ a i z (P x) = true then 1 else 0
  have skip (i z) : f i z i = 0 := by
    by_cases h : i ∈ A
    · simp [f,P,x',h]
    · have m : i ∈ F := by simpa [A] using h
      simp [f,P,m]
  rw [← count]
  apply ramp A f skip
  intro T sub card
  let C := T ∪ F
  have disj : Disjoint T F := disjoint_left.mpr (fun _ m ↦ mem_compl.mp (sub m))
  have hc : C.card = r := by
    rw [card_union_of_disjoint disj,card,size]
    omega
  refine ⟨T,Subset.refl _,lab C,?_⟩
  intro x
  have one := ok C (P x) hc (Psize x) subset_union_right (inP x)
  have eq : C ∩ P x = T ∩ P x := by
    ext i
    constructor
    · intro h
      obtain ⟨m,k⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨(mem_union.mp m).resolve_right (fun g ↦
        mem_compl.mp (inP x g) k),k⟩
    exact fun h ↦ mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  have split : (C ∩ P x).filter (fun i ↦ a i (lab C i) (P x) = true) =
      T.filter (fun i ↦ i ∈ P x ∧ a i (lab C i) (P x) = true) := by
    rw [eq]
    ext i
    simp [and_assoc]
  rw [split] at one
  simp only [f, sum_boole,one,Nat.cast_one]

theorem lower (pos : 0 < q) (lt : q < r) (rn : r ≤ n)
    (works : Paper.works n r B (fun k ↦ k=n-q)) :
    n-q+1 ≤ (r-q)*2^B := by
  obtain ⟨l,a,h⟩ := works
  obtain ⟨F,_,sz⟩ := exists_subset_card_eq (s := (univ : Probe n))
    (show q-1 ≤ _ by rw [card_fin];omega)
  apply restrict pos lt rn sz l a
  intro C S hc hs _ _
  rw [h C S hc hs,ite_eq_right (hit_forced hc hs lt)]

end Near
end LocalChoice
