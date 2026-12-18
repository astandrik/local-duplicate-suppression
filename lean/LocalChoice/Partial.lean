module

public import LocalChoice.EvalFew

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Extension
variable {n r s B : ℕ} {F : Finset (Probe n)} {P : Probe n → Prop}
  {f : Code n B} {T S : Probe n} {i j k : Fin n}

structure Works (F : Finset (Probe n)) (P : Probe n → Prop) (f : Code n B)
    (r s : ℕ) : Prop where
  size : ∀ T ∈ F, T.card = r
  localProbes : ∀ T ∈ F, ∀ S ⊆ T, S.card ≤ s → P S
  correct : ∀ T ∈ F, ∀ S, S.card ≤ s → P S →
    (∃ i, i ∈ T ∧ i ∈ S) → ∃! i, Wins f T S i

def rep (F : Finset (Probe n)) (f : Code n B) (i : Fin n) (a : Fin B) :=
  if e : ∃ T ∈ F, i ∈ T ∧ f.label T i = a then e.choose else ∅

abbrev R (F : Finset (Probe n)) (f : Code n B) (T : Probe n) :=
  localLists f (rep F f) T

theorem spec (m : T ∈ F) (mi : i ∈ T) :
    R F f T i ∈ F ∧ i ∈ R F f T i ∧ f.label (R F f T i) i = f.label T i := by
  have e : ∃ C ∈ F, i ∈ C ∧ f.label C i = f.label T i := ⟨T,m,mi,rfl⟩
  unfold R localLists rep
  rw [dite_eq_left e]
  exact e.choose_spec

theorem Works.limit (ok : Works F P f r s) (i y) : (rep F f i y).card ≤ r := by
  unfold rep
  split
  · rename_i e
    exact (ok.size _ e.choose_spec.1).le
  simp

theorem Works.alone (ok : Works F P f r s) (m : T ∈ F)
    (mi : i ∈ T) (si : i ∈ S) (sz : S.card ≤ s) (legal : P S)
    (only : ∀ j ∈ S, j ∈ R F f T i → j=i) : f.emit i (f.label T i) S := by
  obtain ⟨mr,ir,same⟩ := spec (f := f) m mi
  obtain ⟨j,⟨jr,js,win⟩,_⟩ := ok.correct _ mr _ sz legal ⟨i,ir,si⟩
  have e := only j js jr
  subst j
  rwa [same] at win

theorem Works.different (ok : Works F P f r s) (m : T ∈ F)
    (sz : S.card ≤ s) (legal : P S) (mi : i ∈ T) (si : i ∈ S)
    (mj : j ∈ T) (sj : j ∈ S) (ne : i ≠ j) (a : f.emit i (f.label T i) S) :
    ¬ f.emit j (f.label T j) S :=
  fun b ↦ ne ((ok.correct _ m _ sz legal ⟨i,mi,si⟩).unique ⟨mi,si,a⟩ ⟨mj,sj,b⟩)

theorem Works.pair (ok : Works F P f r s) (two : 2≤s) (m : T ∈ F) (mi : i ∈ T)
    (mj : j ∈ T) (ne : i ≠ j) (miss : j ∉ R F f T i) : i ∈ R F f T j := by
  by_contra other
  let S : Probe n := {i,j}
  have si : i ∈ S := by simp [S]
  have sj : j ∈ S := by simp [S]
  have sz : S.card ≤ s := by simpa [S,ne]
  have legal := ok.localProbes T m S (insert_subset mi (singleton_subset_iff.mpr mj)) sz
  apply ok.different m sz legal mi si mj sj ne
  · apply ok.alone m mi si sz legal
    intro x hx good
    simp only [S,mem_insert,mem_singleton] at hx
    exact hx.resolve_right (fun e ↦ miss (e ▸ good))
  · apply ok.alone m mj sj sz legal
    intro x hx good
    simp only [S,mem_insert,mem_singleton] at hx
    exact hx.resolve_left (fun e ↦ other (e ▸ good))

def validThird (P : Probe n → Prop) (f : Code n B) (i : Fin n) (y : Fin B) (k : Fin n) :=
  (third f i y k).filter fun j ↦ P {i,k,j}

def list (F : Finset (Probe n)) (P : Probe n → Prop) (f : Code n B) (r : ℕ)
    (i : Fin n) (y : Fin B) :=
  rep F f i y ∪ (rep F f i y).biUnion fun k ↦ cut r (validThird P f i y k)

abbrev J (F : Finset (Probe n)) (P : Probe n → Prop) (f : Code n B) (r : ℕ)
    (T : Probe n) := localLists f (list F P f r) T

theorem included : R F f T i ⊆ J F P f r T i := subset_union_left

theorem Works.bound (ok : Works F P f r s) (i y) :
    (list F P f r i y).card ≤ firstBound r := by
  unfold list firstBound
  have b := ok.limit i y
  refine (card_union_le _ _).trans (Nat.add_le_add b ?_)
  exact (card_biUnion_le_card_mul _ _ r (fun _ _ ↦ cut_size _ _)).trans
    (Nat.mul_le_mul_right _ b)

end Extension
end LocalChoice
