module

public import LocalChoice.Graph

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

variable {α : Type} {p : ℕ} {D : Relation α} {P K L : Finset α}

structure Kernel (D : Relation α) (P K : Finset α) : Prop where
  sub : K ⊆ P
  stable : ∀ i ∈ K, ∀ j ∈ K, ¬D i j
  dom : ∀ i ∈ P, i ∉ K → ∃ j ∈ K, D j i

theorem kernel_exists (free : ShortFree p D) (small : P.card ≤ p) :
    ∃ K, Kernel D P K := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases e : P.Nonempty
    · obtain ⟨s, hs, src⟩ := free P e small
      let Q := P.filter fun j ↦ j ≠ s ∧ ¬ D s j
      have sub : Q ⊆ P := filter_subset _ _
      have ne : s ∉ Q := by simp [Q]
      have lt : Q ⊂ P := ⟨sub, fun h ↦ ne (h hs)⟩
      obtain ⟨K, hK⟩ := ih Q lt ((card_le_card sub).trans small)
      refine ⟨insert s K, insert_subset hs (hK.sub.trans sub), ?_, ?_⟩
      · intro i hi j hj
        rcases mem_insert.mp hi with rfl | hiK
        · rcases mem_insert.mp hj with rfl | hj
          · exact src _ hs
          · exact (mem_filter.mp (hK.sub hj)).2.2
        · rcases mem_insert.mp hj with rfl | hj
          · exact src _ (sub (hK.sub hiK))
          · exact hK.stable i hiK j hj
      · intro i hi h
        by_cases hit : D s i
        · exact ⟨s, mem_insert_self _ _,hit⟩
        have hini : i ≠ s := fun he ↦ h (mem_insert.mpr (.inl he))
        obtain ⟨j,hj,edge⟩ := hK.dom i (mem_filter.mpr ⟨hi,hini,hit⟩)
          (fun m ↦ h (mem_insert_of_mem m))
        exact ⟨j,mem_insert_of_mem hj,edge⟩
    · exact ⟨∅, empty_subset _, by simp, fun i hi ↦ (e ⟨i,hi⟩).elim⟩

theorem Kernel.unique (free : ShortFree p D) (small : P.card ≤ p)
    (h : Kernel D P K) (g : Kernel D P L) : K = L := by
  by_contra ne
  let T := (K \ L) ∪ (L \ K)
  have sub : T ⊆ P := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact h.sub (mem_sdiff.mp a).1
    · exact g.sub (mem_sdiff.mp a).1
  have ht : T.Nonempty := by
    by_contra z
    apply ne
    ext x
    exact ⟨fun a ↦ Classical.byContradiction fun b ↦ z ⟨x, mem_union.mpr (.inl (mem_sdiff.mpr ⟨a,b⟩))⟩,
      fun b ↦ Classical.byContradiction fun a ↦ z ⟨x, mem_union.mpr (.inr (mem_sdiff.mpr ⟨b,a⟩))⟩⟩
  obtain ⟨x,hx,src⟩ := free T ht ((card_le_card sub).trans small)
  rcases mem_union.mp hx with a|a
  · obtain ⟨hk,hn⟩ := mem_sdiff.mp a
    obtain ⟨y,hy,arc⟩ := g.dom x (h.sub hk) hn
    exact src y (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hy,
      fun m ↦ h.stable y m x hk arc⟩))) arc
  · obtain ⟨hl,hn⟩ := mem_sdiff.mp a
    obtain ⟨y,hy,arc⟩ := h.dom x (g.sub hl) hn
    exact src y (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hy,
      fun m ↦ g.stable y m x hl arc⟩))) arc

def view (D : Relation α) (P : Finset α) (i : α) := P.filter fun j ↦ ¬D i j

theorem kernel_view {i : α} (hi : i ∈ K) :
    Kernel D (view D P i) K ↔ Kernel D P K := by
  constructor
  · intro h
    refine ⟨h.sub.trans (filter_subset _ _), h.stable, fun j hj hnot ↦ ?_⟩
    by_cases e : D i j
    · exact ⟨i, hi, e⟩
    exact h.dom j (mem_filter.mpr ⟨hj,e⟩) hnot
  · intro h
    exact ⟨fun j hj ↦ mem_filter.mpr ⟨h.sub hj,h.stable _ hi _ hj⟩,
      h.stable,fun j hj ↦ h.dom j (mem_filter.mp hj).1⟩

def pick (K : Finset α) (i : α) : Prop := ∃ h : K.Nonempty, h.choose = i

def selected (D : Relation α) (P : Finset α) (i : α) : Prop :=
  ∃ K, Kernel D P K ∧ i ∈ K ∧ pick K i

theorem selected_view (D : Relation α) (P : Finset α) (i : α) :
    selected D (view D P i) i ↔ selected D P i := by
  constructor
  · rintro ⟨K,h,hi,pick⟩
    exact ⟨K,(kernel_view hi).mp h,hi,pick⟩
  · rintro ⟨K,h,hi,pick⟩
    exact ⟨K,(kernel_view hi).mpr h,hi,pick⟩

theorem selected_unique (free : ShortFree p D) (small : P.card ≤ p)
    (live : P.Nonempty) : ∃! i, i ∈ P ∧ selected D P i := by
  obtain ⟨K,k⟩ := kernel_exists free small
  have ne : K.Nonempty := by
    obtain ⟨i,hi⟩ := live
    by_cases h : i ∈ K
    · exact ⟨i,h⟩
    obtain ⟨j,hj,_⟩ := k.dom i hi h
    exact ⟨j,hj⟩
  refine ⟨ne.choose,⟨k.sub ne.choose_spec, K, k, ne.choose_spec, ne, rfl⟩,?_⟩
  rintro j ⟨_,L,g,_,a,hj⟩
  have eq := Kernel.unique free small k g
  subst L
  exact hj.symm

end LocalChoice
