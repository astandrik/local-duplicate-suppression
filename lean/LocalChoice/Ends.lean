module

public import LocalChoice.Pairs
public import LocalChoice.Hash

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Ends
variable {n r : ℕ}

theorem one (n r : ℕ) : Paper.works n r 1 (fun k ↦ k=1) := by
  refine ⟨fun _ _ ↦ 0,fun _ _ _ ↦ true,?_⟩
  intro C S _ size
  obtain ⟨j,rfl⟩ := card_eq_one.mp size
  by_cases m : j ∈ C <;> simp [m]

theorem all (n r : ℕ) : Paper.works n r 2 (fun k ↦ k=n) := by
  let first (C : Probe n) (i : Fin n) := ∃ h : C.Nonempty, C.min' h = i
  refine ⟨fun C i ↦ if first C i then 1 else 0,fun _ a _ ↦ decide (a=1),?_⟩
  intro C S _ size
  have h : S = univ := eq_univ_of_card S (by simpa)
  subst S
  rw [inter_univ]
  by_cases ne : C.Nonempty
  · rw [ite_eq_right (nonempty_iff_ne_empty.mp ne)]
    apply card_eq_one.mpr
    refine ⟨C.min' ne,?_⟩
    ext i
    simp only [mem_filter,decide_eq_true_eq,mem_singleton]
    constructor
    · rintro ⟨_,e⟩
      split at e
      · rename_i cond
        obtain ⟨_,eq⟩ := cond
        exact eq.symm
      contradiction
    · rintro rfl
      exact ⟨min'_mem _ _,ite_eq_left ⟨ne,rfl⟩⟩
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem no_one (hr : 2 ≤ r) (hn : r < n) : ¬ Paper.works n r 1 (fun k ↦ k=n) := by
  rintro ⟨l,out,ok⟩
  let f := fun i ↦ out i 0 univ = true
  have count (C : Probe n) (size : C.card = r) : (C.filter f).card = 1 := by
    have eq := ok C univ size (card_fin n)
    rw [inter_univ,ite_eq_right (nonempty_iff_ne_empty.mp (card_pos.mp (by omega)))] at eq
    have z (i) : l C i = 0 := Subsingleton.elim _ _
    simpa only [z,f] using eq
  let U := univ.filter f
  by_cases small : U.card ≤ 1
  · obtain ⟨C,sub,hc⟩ := exists_subset_card_eq (s := Uᶜ)
      (show r ≤ _ by rw [card_compl,Fintype.card_fin]; omega)
    have e : C.filter f = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i m
      exact mem_compl.mp (sub (mem_filter.mp m).1) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)
    have bad := count C hc
    rw [e,card_empty] at bad
    contradiction
  obtain ⟨P,sub,hp⟩ := exists_subset_card_eq (s := U) (show 2 ≤ U.card by omega)
  obtain ⟨R,rest,hR⟩ := exists_subset_card_eq (s := Pᶜ)
    (show r-2 ≤ _ by rw [card_compl,Fintype.card_fin,hp]; omega)
  have disj : Disjoint P R := disjoint_left.mpr fun _ m h ↦ mem_compl.mp (rest h) m
  have c := count (P ∪ R) (by rw [card_union_of_disjoint disj,hp,hR];omega)
  have few : P ⊆ (P ∪ R).filter f := fun _ h ↦ mem_filter.mpr
    ⟨mem_union_left _ h,(mem_filter.mp (sub h)).2⟩
  have := card_le_card few
  omega

end Ends

namespace Geometry
variable {n d r q B : ℕ} {c : Fin n → Vec d}

theorem complement (u : Universal c r) (pos : 0<q) (lt : q<r) (rn : r≤n)
    (works : vectorWorks c r B (fun k ↦ k=n-q)) :
    n-q+1 ≤ (r-q)*2^B := by
  apply Near.lower pos lt rn
  obtain ⟨label,out,good⟩ := works
  refine ⟨fun C ↦ label (canonical u C) C,
    fun i z S ↦ out i z ((-1:ℝ) • canonical u Sᶜ) S,?_⟩
  intro C S hc hs
  have card : Sᶜ.card = q := by rw [card_compl,Fintype.card_fin,hs];omega
  obtain ⟨a,b⟩ := canonical_spec u (card_pos.mp (by omega : 0<C.card)) hc.le
  obtain ⟨m,v⟩ := canonical_spec u (card_pos.mp (by omega : 0<Sᶜ.card))
    (card.le.trans lt.le)
  apply good _ _ a _ C S hc hs b
  · intro i hi j hj
    rw [mul_left,mul_left]
    simpa using v j (mem_compl.mpr hj) i (by simpa)
  rw [mul_left,mul_right,m]
  norm_num

end Geometry
end LocalChoice
