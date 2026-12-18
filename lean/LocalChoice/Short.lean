module

public import LocalChoice.Graph

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

variable {α : Type} {D : Relation α}

structure NoThree (D : Relation α) : Prop where
  loop : ∀ i, ¬D i i
  digon : ∀ {i j}, D i j → ¬D j i
  tri : ∀ {i j k}, D i j → D j k → ¬D k i

theorem NoThree.ne (ok : NoThree D) {i j} (e : D i j) : i ≠ j := by
  rintro rfl
  exact ok.loop _ e

theorem NoThree.two (ok : NoThree D) {i j k} (e : D i j) (f : D j k) : i ≠ k := by
  rintro rfl
  exact ok.digon e f

theorem NoThree.three (ok : NoThree D) {i j k l}
    (e : D i j) (f : D j k) (g : D k l) : i ≠ l := by
  rintro rfl
  exact ok.tri e f g

theorem NoThree.free (ok : NoThree D) : ShortFree 3 D := by
  intro P live small
  by_contra! no
  obtain ⟨a,ha⟩ := live
  obtain ⟨b,hb,ba⟩ := no a ha
  obtain ⟨c,hc,cb⟩ := no b hb
  obtain ⟨d,hd,dc⟩ := no c hc
  have sub : ({d,c,b,a} : Finset α) ⊆ P :=
    insert_subset hd (insert_subset hc (insert_subset hb (singleton_subset_iff.mpr ha)))
  have cap := (card_le_card sub).trans small
  simp [ok.ne dc, ok.ne cb, ok.ne ba, ok.two dc cb, ok.two cb ba,
    ok.three dc cb ba] at cap

theorem freeFour (ok : NoThree D)
    (sq : ∀ {i j k l}, D i j → D j k → D k l → ¬D l i) :
    ShortFree 4 D := by
  intro P live small
  by_contra! no
  obtain ⟨a,ha⟩ := live
  obtain ⟨b,hb,ba⟩ := no a ha
  obtain ⟨c,hc,cb⟩ := no b hb
  obtain ⟨d,hd,dc⟩ := no c hc
  obtain ⟨e,he,ed⟩ := no d hd
  have en : e ≠ a := by
    rintro rfl
    exact sq ed dc cb ba
  have sub : ({e,d,c,b,a} : Finset α) ⊆ P :=
    insert_subset he (insert_subset hd (insert_subset hc
      (insert_subset hb (singleton_subset_iff.mpr ha))))
  have cap := (card_le_card sub).trans small
  simp [ok.ne ed, ok.ne dc, ok.ne cb, ok.ne ba, ok.two ed dc, ok.two dc cb, ok.two cb ba,
    ok.three ed dc cb, ok.three dc cb ba, en] at cap

theorem NoThree.subrel (ok : NoThree D) {E : Relation α}
    (le : ∀ {i j}, E i j → D i j) : NoThree E where
  loop _ e := ok.loop _ (le e)
  digon a b := ok.digon (le a) (le b)
  tri a b c := ok.tri (le a) (le b) (le c)

end LocalChoice
