module

public import LocalChoice.Four

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Paper

/-- Independently stated cycle exclusions. No minimality or distinctness convention on walks. -/
def Avoid {r : ℕ} (p : ℕ) (D : Fin r → Fin r → Prop) : Prop :=
  (∀ x, ¬ D x x) ∧ (∀ i j, D i j → ¬D j i) ∧
  (∀ i j k, D i j → D j k → ¬ D k i) ∧
  (p = 4 → ∀ i j k l, D i j → D j k → D k l → ¬D l i)

def maxOut (r p : ℕ) : ℕ :=
  Nat.findGreatest (fun d ↦ ∃ D : Fin r → Fin r → Prop, Avoid p D ∧
    ∀ i, d ≤ (univ.filter fun j ↦ D i j).card) r

def works (n r B : ℕ) (legal : ℕ → Prop) : Prop :=
  ∃ label : Finset (Fin n) → Fin n → Fin B,
  ∃ answers : Fin n → Fin B → Finset (Fin n) → Bool,
  ∀ C S : Finset (Fin n), C.card = r → legal S.card →
    ((C ∩ S).filter fun i ↦ answers i (label C i) S = true).card =
      if C ∩ S = ∅ then 0 else 1

def sandwich (r p : ℕ) (legal : ℕ → Prop) (loss : ℕ → ℕ) : Prop :=
  let h := r-1-maxOut r p
  ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 2*r < n →
    (∃ B, works n r B legal ∧ B ≤ r*n^h) ∧
    ∀ B, works n r B legal → n^h ≤ c * loss n ^ h * B

theorem avoid_iff {r p : ℕ} (hp : p = 3 ∨ p = 4) {D : Relation (Fin r)} :
    ShortFree p D ↔ Avoid p D := by
  constructor
  · intro free
    refine ⟨free.irrefl (by omega),?_,?_,?_⟩
    · intro a b ab ba
      have small : ({a,b} : Finset (Fin r)).card ≤ p :=
        (card_insert_le _ _).trans (by rw [card_singleton]; omega)
      obtain ⟨x,hx,forbid⟩ := free {a,b} ⟨a,by simp⟩ small
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with e | e <;> subst x
      · exact forbid b (by simp) ba
      · exact forbid a (by simp) ab
    · intro a b c ab bc ca
      have small : ({a,b,c} : Finset (Fin r)).card ≤ p := by
        have h := card_insert_le a ({b,c} : Finset (Fin r))
        have g := card_insert_le b ({c} : Finset (Fin r))
        rw [card_singleton] at g
        omega
      obtain ⟨x,hx,forbid⟩ := free {a,b,c} ⟨a,by simp⟩ small
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with e | e | e <;> subst x
      · exact forbid c (by simp) ca
      · exact forbid a (by simp) ab
      · exact forbid b (by simp) bc
    · intro eq a b c d ab bc cd da
      have cap : ({a,b,c,d} : Finset (Fin r)).card ≤ p := by
        rw [eq]
        exact (card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (by simp)))))
      obtain ⟨x,hx,forbid⟩ := free {a,b,c,d} ⟨a,by simp⟩ cap
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with e | e | e | e <;> subst x
      · exact forbid d (by simp) da
      · exact forbid a (by simp) ab
      · exact forbid b (by simp) bc
      · exact forbid c (by simp) cd
  · rintro ⟨loop,dig,tri,sq⟩
    have q : NoThree D := ⟨loop,fun h ↦ dig _ _ h, fun h g ↦ tri _ _ _ h g⟩
    rcases hp with rfl|rfl
    · exact q.free
    · exact freeFour q (fun h g e ↦ sq rfl _ _ _ _ h g e)

theorem maxOut_eq (r : ℕ) {p : ℕ} (hp : p = 3 ∨ p = 4) : maxOut r p = extremal r p := by
  have e : degreePossible r p = (fun d ↦ ∃ D : Relation (Fin r), Avoid p D ∧
      ∀ i, d ≤ (univ.filter fun j ↦ D i j).card) := by
    funext d
    simp only [degreePossible,degree,avoid_iff hp]
  unfold extremal
  simp only [e,maxOut]

theorem winners_card {n B : ℕ} (f : Code n B) (C S : Probe n) :
    ((C ∩ S).filter fun i ↦ f.emit i (f.label C i) S).card =
        (if C ∩ S = ∅ then 0 else 1) ↔
      ((∃ i, i ∈ C ∧ i ∈ S) → ∃! i, Wins f C S i) := by
  let A := (C ∩ S).filter fun i ↦ f.emit i (f.label C i) S
  have mem (i) : i ∈ A ↔ Wins f C S i := by
    simp [A,Wins,and_assoc]
  by_cases he : C ∩ S = ∅
  · rw [he]
    simp only [filter_empty,card_empty,ite_true,true_iff]
    rintro ⟨i,hi,hj⟩
    have no : i ∈ C ∩ S := mem_inter.mpr ⟨hi,hj⟩
    rw [he] at no
    exact (notMem_empty i no).elim
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have hit : ∃ j, j ∈ C ∧ j ∈ S := ⟨i,mem_inter.mp hi⟩
  change A.card = 1 ↔ _
  rw [card_eq_one]
  constructor
  · rintro ⟨u,hu⟩ _
    refine ⟨u,(mem u).mp (by simp [hu]),fun v hv ↦ ?_⟩
    simpa only [hu,mem_singleton] using (mem v).mpr hv
  · intro h
    obtain ⟨u,hu,uniq⟩ := h hit
    refine ⟨u,?_⟩
    ext v
    rw [mem,mem_singleton]
    exact ⟨uniq v,fun e ↦ e.symm ▸ hu⟩

theorem works_iff {n r B : ℕ} (hn : 0 < n) (legal : ℕ → Prop) :
    works n r B legal ↔ Feasible n r B legal := by
  constructor
  · rintro ⟨lab,yes,ok⟩
    let f : Code n B := ⟨lab,fun i z S ↦ yes i z S = true⟩
    refine ⟨lt_of_le_of_lt (Nat.zero_le _) (lab ∅ ⟨0,hn⟩).isLt,f,?_⟩
    intro C S hc hs
    apply (winners_card f C S).mp
    refine Eq.trans ?_ (ok C S hc hs)
    apply congrArg Finset.card
    ext i
    simp [f]
  · rintro ⟨_,f,ok⟩
    refine ⟨f.label,fun i z S ↦ decide (f.emit i z S),?_⟩
    intro C S hc hs
    simpa only [decide_eq_true_eq] using (winners_card f C S).mpr (ok C S hc hs)

theorem translate {r p : ℕ} {legal : ℕ → Prop} {loss : ℕ → ℕ}
    (hp : p = 3 ∨ p = 4) (result : Bounds r p legal loss) : sandwich r p legal loss := by
  obtain ⟨c,hc,h⟩ := result
  unfold sandwich
  rw [maxOut_eq r hp]
  refine ⟨c,hc,fun n hn ↦ ?_⟩
  have pos : 0 < n := by omega
  simp only [works_iff pos]
  exact h n hn

theorem triples (r : ℕ) (hr : 3 ≤ r) : sandwich r 3 (fun m ↦ m = 3) (fun _ ↦ 1) :=
  translate (.inl rfl) (three r hr)

theorem quadruples (r : ℕ) (hr : 4 ≤ r) :
    sandwich r 4 (fun m ↦ m ≤ 4) (fun n ↦ Nat.log 2 n + 1) :=
  translate (.inr rfl) (four r hr)

end Paper
end LocalChoice
