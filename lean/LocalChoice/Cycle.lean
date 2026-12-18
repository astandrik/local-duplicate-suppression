module

public import LocalChoice.Rectangle

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Squares

variable {n r B : ℕ} {f : Code n B} {χ : Painting n r} {C : Probe n}
  {a b c d : Fin n}

abbrev finalLists (f : Code n B) (χ : Painting n r) (C : Probe n) :=
  localLists f (large f χ) C

theorem final_to_second (ab : Outside C (finalLists f χ C) a b) :
    Outside C (second f r C) a b := ab.weaken (second_sub f χ C)

theorem on_second (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) : NoThree (Outside C (second f r C)) :=
  (hf.triangles hn (by decide) hc).subrel fun e ↦ e.weaken first_sub

/-- Either the first or the third vertex must emit. Rotating will force a second emitter. -/
theorem endpoint (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (good : Good f r C χ)
    (ab : Outside C (finalLists f χ C) a b) (bc : Outside C (finalLists f χ C) b c)
    (cd : Outside C (finalLists f χ C) c d) (da : Outside C (finalLists f χ C) d a) :
    f.emit a (f.label C a) {a,c,b,d} ∨ f.emit c (f.label C c) {a,c,b,d} := by
  by_contra! neither
  have e := final_to_second ab
  have h := final_to_second bc
  have g := final_to_second cd
  have u := final_to_second da
  have free := on_second hf hn hc
  have ca : c ∈ second f r C a := by
    by_contra miss
    exact free.tri g u ⟨e.start,g.start,free.two e h,miss⟩
  have ac : a ∈ second f r C c := by
    by_contra miss
    exact free.tri e h ⟨g.start,e.start,free.two g u,miss⟩
  have diff := single_difference hf hn hc good e h g u neither.1 neither.2
  exact (assigned f χ ca ac diff).elim ab.out cd.out

theorem no_square (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (good : Good f r C χ)
    (ab : Outside C (finalLists f χ C) a b) (bc : Outside C (finalLists f χ C) b c)
    (cd : Outside C (finalLists f χ C) c d) (da : Outside C (finalLists f χ C) d a) :
    False := by
  have h := endpoint hf hn hc good ab bc cd da
  have g := endpoint hf hn hc good bc cd da ab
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

theorem four_witness (hr : 0 < r) (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (good : Good f r C χ) :
    ∃ i ∈ C, exponent r 4 ≤ ((finalLists f χ C i ∩ C).erase i).card := by
  apply lift_witness hr (by decide : 1 ≤ 4) hc
  intro v inj hv
  have q : NoThree (Outside C (finalLists f χ C)) :=
    (on_second hf hn hc).subrel fun e ↦ final_to_second e
  have step {x y} (e : missing v (finalLists f χ C) x y) :
      Outside C (finalLists f χ C) (v x) (v y) :=
    ⟨hv x,hv y,inj.ne e.1,e.2⟩
  apply freeFour (q.pull inj hv)
  exact fun e h g u ↦ no_square hf hn hc good (step e) (step h) (step g) (step u)

end Squares
end LocalChoice
