module

public import LocalChoice.Veronese

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Lines
open Geometry
variable {n r k d q B : ℕ}

/-- The two finite planar hypotheses from the collinearity construction.
This file does not assume a geometric existence principle as an axiom. -/
structure Configuration (P : Fin n → Pt) (r k : ℕ) : Prop where
  inj : Function.Injective P
  few : ∀ a : Vec 3, a ≠ 0 → (univ.filter fun i ↦ dot a (lift (P i)) = 0).card ≤ r
  many : ∀ U : Probe n, U.card = k+1 →
    ∃ a : Vec 3, a ≠ 0 ∧ r ≤ (U.filter fun i ↦ dot a (lift (P i)) = 0).card

theorem routed {P : Fin n → Pt} (config : Configuration P r k) (U : Probe n)
    (size : U.card = k+1) :
    ∃ T ⊆ U, T.card = r ∧ ∃ q, dot q q = 1 ∧
      (∀ i ∈ T, dot q (atPoint (P i)) = 1/2) ∧
      ∀ j ∉ T, dot q (atPoint (P j)) < 1/2 := by
  obtain ⟨a,na,lo⟩ := config.many U size
  let onLine (i) := dot a (lift (P i)) = 0
  have sub : U.filter onLine ⊆ univ.filter onLine := filter_subset_filter _ (subset_univ _)
  have hi := config.few a na
  have eq := eq_of_subset_of_card_le sub (hi.trans lo)
  refine ⟨univ.filter onLine, eq ▸ filter_subset _ _,
    le_antisymm hi (lo.trans (card_le_card sub)),direction a,line_norm na,?_,?_⟩
  · intro i m
    exact (lies na _).mpr (mem_filter.mp m).2
  intro j miss
  exact off na (fun h ↦ miss (mem_filter.mpr ⟨mem_univ _,h⟩))

/-- Finite reduction from planar collinearity to the near-full cosine problem. -/
theorem five {P : Fin n → Pt} (config : Configuration P r k) (rn : r ≤ n)
    (hd : 5 ≤ d) :
    ∃ c : Fin n → Vec d, Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      ∀ q, 0 < q → q < r → ∀ B, vectorWorks c r B (fun s ↦ s=n-q) →
        n ≤ k * 2^B := by
  let c (i) := padTo hd (atPoint (P i))
  have norm (i) : dot (c i) (c i) = 1 := by simp [c,pad_dot]
  have inj : Function.Injective c := by
    intro i j eq
    apply config.inj
    apply distinct
    funext x
    have h := congrFun eq ((Fin.castLEEmb hd) x)
    unfold c padTo at h
    rwa [(Fin.castLEEmb hd).injective.extend_apply,
      (Fin.castLEEmb hd).injective.extend_apply] at h
  have bound : Near.Bounded c r k := by
    intro U size
    obtain ⟨T,sub,ct,q,hq,inside,outside⟩ := routed config U size
    refine ⟨T,sub,ct,padTo hd q,by rwa [pad_dot],?_⟩
    intro i hi j hj
    simp only [c,pad_dot,inside i hi]
    exact outside j hj
  exact ⟨c,inj,norm,fun _ pos lt _ ↦ Near.independent pos lt rn norm inj bound⟩

end Lines
end LocalChoice
