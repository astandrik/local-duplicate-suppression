module

public import LocalChoice.Suffix

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Shallow

variable {n d r b k : ℕ} (F : Finset (Probe n))

theorem encode (fits : Budget F r b) (hb : 0 < b) :
    ∃ f : Code n b, ∀ C ∈ F, ∀ S : Probe n,
      (∃ i, i ∈ C ∧ i ∈ S) → ∃! i, Wins f C S i := by
  obtain ⟨D,plan⟩ := schedule F fits univ
  let T (i) := pool F (D i) i
  have fits' (i) : Nonempty (↥(T i) ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_fin];exact plan.cost _ (mem_univ i))
  let e (i) := Classical.choice (fits' i)
  let lab (C : Probe n) (i : Fin n) :=
    if h : C ∩ D i ∈ T i then e i ⟨_,h⟩ else ⟨0,hb⟩
  let out (i : Fin n) (z : Fin b) (S : Probe n) :=
    ∃ u : ↥(T i), e i u = z ∧ ∀ j ∈ u.val, j ∈ S → j = i
  let f : Code n b := ⟨lab,out⟩
  refine ⟨f,?_⟩
  rintro C hc S ⟨x,hx,hs⟩
  have convert (i : Fin n) : Wins f C S i ↔ IsLast D (C ∩ S) i := by
    by_cases mem : i ∈ C
    · have h : C ∩ D i ∈ T i := mem_filter.mpr
        ⟨mem_image.mpr ⟨C,hc,rfl⟩,mem_inter.mpr ⟨mem,plan.contains i (mem_univ i)⟩⟩
      have tag : lab C i = e i ⟨_,h⟩ := by simp only [lab,dite_eq_left h]
      change i ∈ C ∧ i ∈ S ∧ out i (lab C i) S ↔ _
      rw [tag]
      constructor
      · rintro ⟨_,hS,A,eq,last⟩
        have st := (e i).injective eq
        subst A
        exact ⟨mem_inter.mpr ⟨mem,hS⟩,fun j m hj ↦
          last j (mem_inter.mpr ⟨(mem_inter.mp m).1,hj⟩) (mem_inter.mp m).2⟩
      · rintro ⟨m,last⟩
        exact ⟨mem,(mem_inter.mp m).2,⟨_,h⟩,rfl,fun j mj js ↦
          last j (mem_inter.mpr ⟨(mem_inter.mp mj).1,js⟩) (mem_inter.mp mj).2⟩
    · simp [Wins,IsLast,mem]
  simp only [convert]
  exact plan.last _ (subset_univ _) ⟨x,mem_inter.mpr ⟨hx,hs⟩⟩

open Geometry

def possible (c : Fin n → Vec d) (r : ℕ) : Finset (Probe n) :=
  (placements n r).filter fun C ↦ ∃ x, Top c x C

theorem upper_from_trace (c : Fin n → Vec d) (legal : ℕ → Prop)
    (hb : 0 < b) (bound : ∀ W : Probe n, W.Nonempty →
      r * (tracesAt (possible c r) W).card ≤ W.card * b) :
    vectorWorks c r b legal := by
  have fits : Budget (possible c r) r b :=
    ⟨fun _ mem ↦ (mem_placements.mp (mem_filter.mp mem).1).le,bound⟩
  obtain ⟨f,ok⟩ := encode _ fits hb
  refine ⟨fun _ ↦ f.label,fun i z _ S ↦ decide (f.emit i z S),?_⟩
  intro u q _ _ C S hc _ route _
  have mem : C ∈ possible c r := mem_filter.mpr ⟨mem_placements.mpr hc, u, route⟩
  simpa only [decide_eq_true_eq] using (Paper.winners_card f C S).mpr (ok C mem S)

end Shallow
end LocalChoice
