module

public import LocalChoice.Charge

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Squares

variable {n r B : ℕ} {f : Code n B} {χ : Painting n r} {C : Probe n}
  {a b c d x y : Fin n}

/-- Possible fourth names in the two color classes, except for the special pair. -/
theorem grid_agree (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (good : Good f r C χ)
    (ab : Outside C (second f r C) a b) (bc : Outside C (second f r C) b c)
    (cd : Outside C (second f r C) c d) (da : Outside C (second f r C) d a)
    (xb : χ x = χ b) (yd : χ y = χ d) (ne : (b,d) ≠ (x,y)) :
    f.emit a (f.label C a) {a,c,x,y} ↔ ¬ f.emit c (f.label C c) {a,c,x,y} := by
  let S : Probe n := {a,c,x,y}
  have na : a ≠ c := (hf.triangles hn (by decide) hc).two
    (ab.weaken first_sub) (bc.weaken first_sub)
  have small : S.card ≤ 4 := by
    unfold S
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))))
  have ma : a ∈ S := by simp [S]
  have mc : c ∈ S := by simp [S]
  have nx : x ∈ C → ¬f.emit x (f.label C x) S := by
    intro hx
    have ex := good.separate _ hx _ ab.stop xb
    have outside := (good.eq_or_out cd.stop yd).resolve_left
      (fun ey ↦ ne (by rw [ex,ey]))
    subst x
    have eq : S = {a,b,c,y} := by ext; simp [S]; tauto
    rw [eq]
    exact hf.middle_loses hn hc ab bc outside.1 outside.2
  have ny : y ∈ C → ¬f.emit y (f.label C y) S := by
    intro hy
    have ey := good.separate _ hy _ cd.stop yd
    have outside := (good.eq_or_out ab.stop xb).resolve_left
      (fun ex ↦ ne (by rw [ex,ey]))
    subst y
    have eq : S = {c,d,a,x} := by ext; simp [S]; tauto
    rw [eq]
    exact hf.middle_loses hn hc cd da outside.1 outside.2
  refine ⟨fun w ↦ hf.exclude hc small ab.start ma cd.start mc na w,?_⟩
  intro nc
  obtain ⟨i,⟨mi,mis,win⟩,_⟩ := hf C S hc small ⟨a,ab.start,ma⟩
  simp only [S,mem_insert,mem_singleton] at mis
  rcases mis with e|e|e|e
  · subst i; exact win
  · subst i; exact (nc win).elim
  · subst i; exact (nx mi win).elim
  · subst i; exact (ny mi win).elim

theorem single_difference (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (good : Good f r C χ)
    (ab : Outside C (second f r C) a b) (bc : Outside C (second f r C) b c)
    (cd : Outside C (second f r C) c d) (da : Outside C (second f r C) d a)
    (na : ¬ f.emit a (f.label C a) {a,c,b,d}) (nc : ¬ f.emit c (f.label C c) {a,c,b,d}) :
    Cube.Diff (left f χ a c (χ b,χ d) (f.label C a))
      (right f χ a c (χ b,χ d) (f.label C c)) (b,d) := by
  constructor
  · simp [left,right,na,nc]
  · rintro ⟨x,y⟩ ne
    by_cases xb : χ x = χ b
    · by_cases yd : χ y = χ d
      · simpa [left,right,xb,yd] using propext (grid_agree hf hn hc good ab bc cd da xb yd ne)
      · simp [left,right,yd]
    · simp [left,right,xb]

end Squares
end LocalChoice
