module

public import LocalChoice.PartialTriangle

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Extension
variable {n r s B : ℕ} {F : Finset (Probe n)} {P : Probe n → Prop}
  {f : Code n B} {T S : Probe n} {i j k : Fin n}

theorem visible (m : T ∈ F) (mi : i ∈ T) :
    T ∩ (S ∩ J F P f r T i) = view (D F P f r T) (T ∩ S) i := by
  have self : i ∈ J F P f r T i := included (spec (f := f) m mi).2.1
  ext j
  simp only [mem_inter,view,mem_filter]
  constructor
  · rintro ⟨mj,inS,inside⟩
    exact ⟨⟨mj,inS⟩,fun h ↦ h.out inside⟩
  rintro ⟨⟨mj,inS⟩,no⟩
  refine ⟨mj,inS,?_⟩
  by_cases e : i=j
  · exact e ▸ self
  by_contra out
  exact no ⟨mi,mj,e,out⟩

def overhead (r : ℕ) := 2^(2^(firstBound r))

/-- Extend to all queries through four without changing legal decisions.
The finite truth table is a counting device. -/
theorem extend (ok : Works F P f r s) (two : 2≤s) (four : s≤4) :
    ∃ g : Code n (B * overhead r),
      (∀ T ∈ F, ∀ S : Probe n, S.card ≤ s →
        (∃ i, i ∈ T ∧ i ∈ S) → ∃! i, Wins g T S i) ∧
      (∀ T S, P S → ∀ i, g.emit i (g.label T i) S ↔ f.emit i (f.label T i) S) := by
  let K := 2^(firstBound r)
  let L (i y) := list F P f r i y
  have fit (i y) : Nonempty (↥(L i y).powerset ↪ Fin K) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,card_powerset,Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide : 0<2) (ok.bound i y))
  let idx (i y) := Classical.choice (fit i y)
  let arg (i y) (S : Probe n) : ↥(L i y).powerset :=
    ⟨S ∩ L i y, mem_powerset.mpr inter_subset_right⟩
  let hint (T : Probe n) (i : Fin n) (a : Fin K) :=
    decide (∃ V : ↥(L i (f.label T i)).powerset,
      idx i (f.label T i) V = a ∧ selected (D F P f r T) (T ∩ V.val) i)
  let Z := Fin B × (Fin K → Bool)
  let e : Z ≃ Fin (B*overhead r) := Fintype.equivFinOfCardEq (by
    simp [Z,K,overhead])
  let ans (i : Fin n) (z : Z) (S : Probe n) :=
    if P S then f.emit i z.1 S else z.2 (idx i z.1 (arg i z.1 S)) = true
  let g : Code n (B*overhead r) := ⟨fun T i ↦ e (f.label T i,hint T i),
    fun i z S ↦ ans i (e.symm z) S⟩
  have same (T S) (legal : P S) (i) : g.emit i (g.label T i) S ↔ f.emit i (f.label T i) S := by
    simp [g,ans,legal]
  refine ⟨g,?_,same⟩
  intro C mc Q sm hit
  by_cases legal : P Q
  · simpa only [Wins,same C Q legal] using ok.correct C mc Q sm legal hit
  have recovers (j) (mj : j ∈ C) :
      g.emit j (g.label C j) Q ↔ selected (D F P f r C) (C ∩ Q) j := by
    simp only [g,Equiv.symm_apply_apply,ans,ite_eq_right legal,hint,decide_eq_true_eq]
    let b := arg j (f.label C j) Q
    have v : C ∩ b.val = view (D F P f r C) (C ∩ Q) j := visible mc mj
    rw [← selected_view,← v]
    constructor
    · rintro ⟨u,same,h⟩
      have eq : u = b := (idx _ _).injective same
      exact eq ▸ h
    exact fun h ↦ ⟨b,rfl,h⟩
  have obs (j) : Wins g C Q j ↔ j ∈ C ∩ Q ∧ selected (D F P f r C) (C ∩ Q) j := by
    by_cases mj : j ∈ C
    · simp only [Wins,mem_inter,mj,true_and,recovers j mj]
    simp [Wins,mj]
  obtain ⟨j,mcj,mqj⟩ := hit
  simp only [obs]
  exact selected_unique (ok.safe two mc) (ok.short mc sm four legal)
    ⟨j,mem_inter.mpr ⟨mcj,mqj⟩⟩

end Extension
end LocalChoice
