module

public import LocalChoice.Model

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

variable {r p n : ℕ}

/-- Addresses known to a vertex in the directed template. -/
def known (D : Relation (Fin r)) (i : Fin r) : Finset (Fin r) :=
  univ.filter fun j ↦ j ≠ i ∧ ¬D i j

@[simp] theorem mem_known {D : Relation (Fin r)} {i j : Fin r} :
    j ∈ known D i ↔ j ≠ i ∧ ¬D i j := by
  simp [known]

theorem ShortFree.irrefl {α : Type} {D : Relation α} (hD : ShortFree p D)
    (hp : 1 ≤ p) (i : α) : ¬D i i := by
  obtain ⟨j,hj,h⟩ := hD {i} (singleton_nonempty _) (by simpa)
  rw [mem_singleton] at hj
  subst j
  exact h i (mem_singleton_self _)

theorem known_card {D : Relation (Fin r)} (hD : ShortFree p D)
    (hp : 1 ≤ p) (i : Fin r) : (known D i).card + degree D i + 1 = r := by
  let out := univ.filter (D i)
  have hd : Disjoint (known D i) out := by
    refine disjoint_left.mpr ?_
    intro j hj he
    exact (mem_known.mp hj).2 (mem_filter.mp he).2
  have hnot : i ∉ known D i ∪ out := by
    simp [out, hD.irrefl hp i]
  have heq : insert i (known D i ∪ out) = univ := by
    ext j
    simp only [mem_insert, mem_union, mem_known, out, mem_filter, mem_univ, true_and,
      iff_true]
    by_cases e : j = i
    · exact Or.inl e
    by_cases a : D i j
    · exact Or.inr (.inr a)
    · exact Or.inr (.inl ⟨e,a⟩)
  have h := congrArg Finset.card heq
  rw [card_insert_of_notMem hnot, card_union_of_disjoint hd, card_fin] at h
  exact h

theorem realize (r p : ℕ) (hp : 1 ≤ p) :
    ∃ D : Relation (Fin r), ShortFree p D ∧ ∀ i, (known D i).card ≤ exponent r p := by
  have zero : degreePossible r p 0 := by
    refine ⟨fun _ _ ↦ False, ?_, fun _ ↦ Nat.zero_le _⟩
    intro S hs _
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,hi,by simp⟩
  obtain ⟨D,hD,hdeg⟩ : degreePossible r p (extremal r p) :=
    Nat.findGreatest_spec (Nat.zero_le r) zero
  refine ⟨D, hD, fun i ↦ ?_⟩
  have hc := known_card hD hp i
  have hd := hdeg i
  unfold exponent
  omega

theorem witness_of_extremal (hr : 0 < r) (hp : 1 ≤ p) {D : Relation (Fin r)}
    (hD : ShortFree p D) : ∃ i, exponent r p ≤ (known D i).card := by
  by_contra! small
  let i : Fin r := ⟨0,hr⟩
  have hh := small i
  unfold exponent at hh
  have possible : degreePossible r p (extremal r p + 1) := by
    refine ⟨D, hD, fun j ↦ ?_⟩
    have hc := known_card hD hp j
    have hs := small j
    unfold exponent at hs
    omega
  have bad : extremal r p + 1 ≤ extremal r p :=
    Nat.le_findGreatest (by omega) possible
  omega

theorem exponent_lt (hr : 0 < r) (p : ℕ) : exponent r p < r := by
  unfold exponent
  omega

/-- A graph pulled back from names missing from the bounded local lists. -/
def missing (v : Fin r → Fin n) (L : Fin n → Finset (Fin n)) : Relation (Fin r) :=
  fun i j ↦ i ≠ j ∧ v j ∉ L (v i)

theorem biUnionBound {α β : Type} {U : Finset α} {W : α → Finset β} {k : ℕ}
    (h : ∀ i ∈ U, (W i).card ≤ k) : (U.biUnion W).card ≤ U.card * k := by
  refine card_biUnion_le.trans ?_
  simpa using (sum_le_sum h)

theorem lift_witness (hr : 0 < r) (hp : 1 ≤ p) {C : Probe n}
    (hc : C.card = r) {L : Fin n → Finset (Fin n)}
    (sf : ∀ v : Fin r → Fin n, Function.Injective v →
      (∀ i, v i ∈ C) → ShortFree p (missing v L)) :
    ∃ i ∈ C, exponent r p ≤ ((L i ∩ C).erase i).card := by
  let e := (equivFinOfCardEq hc).symm
  let v : Fin r → Fin n := fun j ↦ e j
  have hv : Function.Injective v := fun _ _ a ↦ e.injective (Subtype.ext a)
  have hm : ∀ j, v j ∈ C := fun j ↦ (e j).property
  obtain ⟨i,hi⟩ := witness_of_extremal hr hp (sf v hv hm)
  refine ⟨v i,hm i,hi.trans (card_le_card_of_injOn v ?_ hv.injOn)⟩
  intro j hj
  obtain ⟨hne,hn⟩ := mem_known.mp hj
  have hjl : v j ∈ L (v i) := by
    by_contra miss
    exact hn ⟨hne.symm,miss⟩
  exact mem_erase.mpr ⟨hv.ne hne,mem_inter.mpr ⟨hjl,hm j⟩⟩

end LocalChoice
