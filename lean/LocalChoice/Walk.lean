module

public import LocalChoice.Cube
public import LocalChoice.Count

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Walk

/-! Moving-head edges. The vertex set need not itself be finite. -/
structure System (V I E : Type) where
  loc : V → I
  tab : V → Cube.Table E
  step : V → V → Prop
  cell : V → V → E
  touch : E → I → Prop
  few : ∀ e, ∃ i j, ∀ x, touch e x → x = i ∨ x = j
  ends : ∀ {v w}, step v w → ∀ x, touch (cell v w) x ↔ x = loc v ∨ x = loc w
  diff : ∀ {v w}, step v w → Cube.Diff (tab v) (tab w) (cell v w)
  byPos : ∀ {v w y}, step v w → step v y → loc w = loc y → w = y
  byCell : ∀ {v w y}, step v w → step v y → cell v w = cell v y → w = y

namespace System

variable {V I E : Type} (G : System V I E) (A : Finset V) (q : ℕ)

def links (v : V) := A.filter (G.step v)

def incident (U : Finset E) (x : I) := U.filter fun e ↦ G.touch e x

def used (U : Finset E) (x : I) := (G.incident U x).card

def Legal (v : V) (U : Finset E) : Prop :=
  (∀ x, G.used U x ≤ 2*q) ∧ G.used U (G.loc v) < 2*q

def next (v : V) (U : Finset E) :=
  (G.links A v).filter fun w ↦ G.cell v w ∉ U ∧ G.used U (G.loc w) + 1 < 2*q

theorem extend {v w : V} {U : Finset E} (ok : G.Legal q v U)
    (m : w ∈ G.next A q v U) : G.Legal q w (insert (G.cell v w) U) := by
  obtain ⟨h,_,limit⟩ := mem_filter.mp m
  have step := (mem_filter.mp h).2
  have inc (x) : G.used (insert (G.cell v w) U) x ≤ G.used U x + 1 := by
    unfold used incident
    rw [filter_insert]
    split
    · exact card_insert_le _ _
    · omega
  have loc := inc (G.loc w)
  refine ⟨fun x ↦ ?_,by omega⟩
  by_cases t : G.touch (G.cell v w) x
  · rcases (G.ends step x).mp t with e|e <;> subst x
    · exact (inc _).trans ok.2
    · omega
  · simpa [used,incident,filter_insert,t] using ok.1 x

variable [Fintype I]

def saturated (U : Finset E) := univ.filter fun x ↦ 2*q ≤ G.used U x + 1

theorem saturated_bound (pos : 0 < q) {U : Finset E} (small : U.card ≤ q*q) :
    (G.saturated q U).card ≤ 2*q := by
  have count : ∑ x ∈ G.saturated q U, G.used U x =
      ∑ e ∈ U, ((G.saturated q U).filter (G.touch e)).card := by
    simp only [used,incident,card_filter]
    exact sum_comm
  have two (e : E) (_ : e ∈ U) : ((G.saturated q U).filter (G.touch e)).card ≤ 2 := by
    obtain ⟨i,j,h⟩ := G.few e
    have sub : (G.saturated q U).filter (G.touch e) ⊆ ({i,j} : Finset I) := by
      intro x m
      simpa only [mem_insert,mem_singleton] using h x (mem_filter.mp m).2
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ _ ∈ G.saturated q U, q := by simp
    _ ≤ ∑ x ∈ G.saturated q U, G.used U x := by
      refine sum_le_sum ?_
      intro x m
      have bound := (mem_filter.mp m).2
      omega
    _ = _ := count
    _ ≤ ∑ _ ∈ U, 2 := sum_le_sum two
    _ = U.card * 2 := by simp
    _ ≤ q*q*2 := Nat.mul_le_mul_right _ small
    _ = _ := by ring

theorem branching {v : V} {U : Finset E} (pos : 0 < q) (enough : 8*q ≤ (G.links A v).card)
    (small : U.card ≤ q*q) (ok : G.Legal q v U) : 4*q ≤ (G.next A q v U).card := by
  let X := (G.links A v).filter fun w ↦ G.cell v w ∈ U
  let Y := (G.links A v).filter fun w ↦ G.loc w ∈ G.saturated q U
  have xlim : X.card ≤ 2*q := by
    refine le_trans (card_le_card_of_injOn (G.cell v) ?_ ?_) ok.2.le
    · intro w m
      obtain ⟨h,mem⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem,(G.ends (mem_filter.mp h).2 _).mpr (.inl rfl)⟩
    · intro w mw y my eq
      exact G.byCell (mem_filter.mp (mem_filter.mp mw).1).2
        (mem_filter.mp (mem_filter.mp my).1).2 eq
  have ylim : Y.card ≤ 2*q := by
    refine le_trans (card_le_card_of_injOn G.loc ?_ ?_) (G.saturated_bound q pos small)
    · exact fun _ m ↦ (mem_filter.mp m).2
    · intro w mw y my eq
      exact G.byPos (mem_filter.mp (mem_filter.mp mw).1).2
        (mem_filter.mp (mem_filter.mp my).1).2 eq
  have all : G.links A v ⊆ G.next A q v U ∪ (X ∪ Y) := by
    intro w m
    by_cases hit : G.cell v w ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨m,hit⟩))
    by_cases sat : 2*q ≤ G.used U (G.loc w)+1
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
        ⟨m,mem_filter.mpr ⟨mem_univ _,sat⟩⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨m,hit,lt_of_not_ge sat⟩)
  have c := (card_le_card all).trans (card_union_le _ _)
  have u := card_union_le X Y
  omega

end System
end Walk
end LocalChoice
