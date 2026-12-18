module

public import LocalChoice.Short

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

variable {n r B : ℕ} {f : Code n B} {allow : ℕ → Prop} {C R S : Probe n}
  {i j k : Fin n} {z : Fin B}

abbrev Lists (n B : ℕ) := Fin n → Fin B → Probe n

def localLists (f : Code n B) (L : Lists n B) (C : Probe n) (i : Fin n) :=
  L i (f.label C i)

structure Outside (C : Probe n) (L : Fin n → Probe n) (i j : Fin n) : Prop where
  start : i ∈ C
  stop : j ∈ C
  ne : i ≠ j
  out : j ∉ L i

theorem Outside.weaken {L M : Fin n → Probe n} (inc : ∀ x, L x ⊆ M x)
    (e : Outside C M i j) : Outside C L i j :=
  ⟨e.start,e.stop,e.ne,fun h ↦ e.out (inc _ h)⟩

theorem NoThree.pull {L : Fin n → Probe n} (ok : NoThree (Outside C L))
    {v : Fin r → Fin n} (inj : Function.Injective v) (hv : ∀ i, v i ∈ C) :
    NoThree (missing v L) := by
  have step {a b} (e : missing v L a b) : Outside C L (v a) (v b) :=
    ⟨hv a,hv b,inj.ne e.1,e.2⟩
  exact ⟨fun _ e ↦ e.1 rfl,fun e d ↦ ok.digon (step e) (step d),
    fun e d g ↦ ok.tri (step e) (step d) (step g)⟩

theorem Correct.exclude (hf : Correct f r allow) (hc : C.card = r)
    (hs : allow S.card) (hi : i ∈ C) (hiS : i ∈ S) (hj : j ∈ C) (hjS : j ∈ S)
    (ne : i ≠ j) (a : f.emit i (f.label C i) S) : ¬f.emit j (f.label C j) S :=
  fun b ↦ ne ((hf C S hc hs ⟨i,hi,hiS⟩).unique ⟨hi,hiS,a⟩ ⟨hj,hjS,b⟩)

/-- One representative world for each used symbol. No input placement in this choice. -/
def realizes (f : Code n B) (r : ℕ) (i : Fin n) (z : Fin B) (R : Probe n) :=
  R.card = r ∧ i ∈ R ∧ f.label R i = z

def rep (f : Code n B) (r : ℕ) (i : Fin n) (z : Fin B) : Probe n :=
  if h : ∃ R, realizes f r i z R then h.choose else ∅

theorem rep_size (f : Code n B) (r : ℕ) (i : Fin n) (z : Fin B) :
    (rep f r i z).card ≤ r := by
  unfold rep
  split
  · rename_i h
    exact le_of_eq h.choose_spec.1
  · simp

theorem rep_spec (hc : C.card = r) (hi : i ∈ C) :
    realizes f r i (f.label C i) (localLists f (rep f r) C i) := by
  have h : ∃ R, realizes f r i (f.label C i) R := ⟨C,hc,hi,rfl⟩
  unfold localLists rep
  rw [dite_eq_left h]
  exact h.choose_spec

theorem Correct.sole (hf : Correct f r allow) (hc : C.card = r) (hi : i ∈ C)
    (hs : allow S.card) (his : i ∈ S)
    (only : ∀ j ∈ S, j ∈ localLists f (rep f r) C i → j = i) :
    f.emit i (f.label C i) S := by
  obtain ⟨hr,mem,same⟩ := rep_spec (f := f) hc hi
  obtain ⟨k,⟨hk,hs',a⟩,_⟩ := hf _ S hr hs ⟨i,mem,his⟩
  have e := only k hs' hk
  subst k
  rwa [same] at a

/-- Keep the set if it is small, otherwise keep nothing. -/
def cut {α : Type} (r : ℕ) (A : Finset α) := if A.card ≤ r then A else ∅

theorem cut_size {α : Type} (r : ℕ) (A : Finset α) : (cut r A).card ≤ r := by
  unfold cut
  split <;> simp_all

theorem cut_keep {α : Type} {A : Finset α} (h : A.card ≤ r) : cut r A = A :=
  ite_eq_left h

theorem three_size (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ({i,j,k} : Probe n).card = 3 := by
  simp [ij,ik,jk]

theorem Correct.pair (hf : Correct f r allow) (hn : 2*r < n) (ha : allow 3)
    (hc : C.card = r) (hi : i ∈ C) (hj : j ∈ C) (ne : i ≠ j)
    (miss : j ∉ localLists f (rep f r) C i) :
    i ∈ localLists f (rep f r) C j := by
  let L := localLists f (rep f r) C
  by_contra none
  obtain ⟨t,ht⟩ : ∃ t, t ∉ L i ∪ L j := by
    by_contra! full
    have sub : univ ⊆ L i ∪ L j := fun t _ ↦ full t
    have cap := (card_le_card sub).trans ((card_union_le (L i) (L j)).trans
      (Nat.add_le_add (rep_size f r i _) (rep_size f r j _)))
    rw [card_fin] at cap
    omega
  have ti : t ∉ L i := fun m ↦ ht (mem_union_left _ m)
  have tj : t ∉ L j := fun m ↦ ht (mem_union_right _ m)
  have ineq : i ≠ t := fun e ↦ ti (e ▸ (rep_spec (f := f) hc hi).2.1)
  have jneq : j ≠ t := fun e ↦ tj (e ▸ (rep_spec (f := f) hc hj).2.1)
  let S : Probe n := {i,j,t}
  have hs : allow S.card := (three_size ne ineq jneq).symm ▸ ha
  have isS : i ∈ S := by simp [S]
  have js : j ∈ S := by simp [S]
  apply hf.exclude hc hs hi isS hj js ne
  · apply hf.sole hc hi hs isS
    intro x hx m
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rfl
    · exact (miss m).elim
    · exact (ti m).elim
  · apply hf.sole hc hj hs js
    intro x hx m
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (none m).elim
    · rfl
    · exact (tj m).elim

end LocalChoice
