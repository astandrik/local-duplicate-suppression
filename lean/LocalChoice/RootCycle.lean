module

public import LocalChoice.RootCharge

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Refined
open Squares
variable {n r B : ℕ} {f : Code n B} {χ : Painting n r} {C : Probe n}
  {a b c d : Fin n}

/-- This is only a witness for a fixed placement. The two lists from which
we will actually count candidates are functions of the symbol alone. -/
def enough (C : Probe n) (L : Probe n) (i : Fin n) : Prop :=
  2 ≤ ((L ∩ C).erase i).card

def usable (f : Code n B) (χ : Painting n r) (C : Probe n) (i : Fin n) : Probe n :=
  if enough C (second f r C i) i then enlarged f χ i (f.label C i) else second f r C i

theorem base_sub (i : Fin n) : second f r C i ⊆ usable f χ C i := by
  unfold usable
  split
  · exact subset_union_left
  · exact Subset.rfl

theorem usable_to_second (e : Outside C (usable f χ C) a b) :
    Outside C (second f r C) a b := e.weaken base_sub

theorem two_known {L : Probe n} (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (ci : c ∈ C) (di : d ∈ C) (cl : c ∈ L) (dl : d ∈ L) : enough C L a := by
  have sub : ({c,d} : Probe n) ⊆ (L ∩ C).erase a :=
    insert_subset (mem_erase.mpr ⟨ac.symm,mem_inter.mpr ⟨cl,ci⟩⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨ad.symm,mem_inter.mpr ⟨dl,di⟩⟩))
  unfold enough
  simpa [cd] using card_le_card sub

theorem rooted_endpoint (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (good : Good f r C χ)
    (ab : Outside C (usable f χ C) a b) (bc : Outside C (usable f χ C) b c)
    (cd : Outside C (usable f χ C) c d) (da : Outside C (usable f χ C) d a) :
    f.emit a (f.label C a) {a,c,b,d} ∨ f.emit c (f.label C c) {a,c,b,d} := by
  by_contra! neither
  have e := usable_to_second ab
  have h := usable_to_second bc
  have g := usable_to_second cd
  have u := usable_to_second da
  have free := on_second hf hn hc
  have ca : c ∈ second f r C a := by
    by_contra miss
    exact free.tri g u ⟨e.start,g.start,free.two e h,miss⟩
  have ac : a ∈ second f r C c := by
    by_contra miss
    exact free.tri e h ⟨g.start,e.start,free.two g u,miss⟩
  have diff := single_difference hf hn hc good e h g u neither.1 neither.2
  have ad : d ∈ second f r C a := by
    by_contra miss
    exact free.digon u ⟨e.start,u.start,u.ne.symm,miss⟩
  have cb : b ∈ second f r C c := by
    by_contra miss
    exact free.digon h ⟨g.start,h.start,h.ne.symm,miss⟩
  have useA := two_known (free.two e h) u.ne.symm g.ne g.start u.start ca ad
  have useC := two_known (free.two g u) h.ne.symm e.ne e.start h.start ac cb
  have ax := ab.out
  have cx := cd.out
  rw [usable,ite_eq_left useA] at ax
  rw [usable,ite_eq_left useC] at cx
  exact (charged f χ ca ad ac cb diff).elim ax cx

theorem rooted_no_square (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (good : Good f r C χ)
    (ab : Outside C (usable f χ C) a b) (bc : Outside C (usable f χ C) b c)
    (cd : Outside C (usable f χ C) c d) (da : Outside C (usable f χ C) d a) :
    False := by
  have h := rooted_endpoint hf hn hc good ab bc cd da
  have g := rooted_endpoint hf hn hc good bc cd da ab
  rw [show ({b,d,c,a} : Probe n) = {a,c,b,d} by ext; simp; tauto] at g
  let S : Probe n := {a,c,b,d}
  have cap : S.card ≤ 4 := by
    unfold S
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))))
  rcases h with ha|hc'
  · rcases g with hb|hd
    · exact hf.exclude hc cap ab.start (by simp [S]) ab.stop (by simp [S]) ab.ne ha hb
    · exact hf.exclude hc cap da.stop (by simp [S]) da.start (by simp [S]) da.ne.symm ha hd
  · rcases g with hb|hd
    · exact hf.exclude hc cap bc.stop (by simp [S]) bc.start (by simp [S]) bc.ne.symm hc' hb
    · exact hf.exclude hc cap cd.start (by simp [S]) cd.stop (by simp [S]) cd.ne hc' hd

theorem usable_witness (hr : 0 < r) (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (good : Good f r C χ) :
    ∃ i ∈ C, exponent r 4 ≤ ((usable f χ C i ∩ C).erase i).card := by
  apply lift_witness hr (by decide : 1 ≤ 4) hc
  intro v inj hv
  have q : NoThree (Outside C (usable f χ C)) :=
    (on_second hf hn hc).subrel fun e ↦ usable_to_second e
  have step {x y} (e : missing v (usable f χ C) x y) :
      Outside C (usable f χ C) (v x) (v y) :=
    ⟨hv x,hv y,inj.ne e.1,e.2⟩
  apply freeFour (q.pull inj hv)
  exact fun e h g u ↦ rooted_no_square hf hn hc good (step e) (step h) (step g) (step u)

end Refined
end LocalChoice
