module

public import LocalChoice.Independence

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Lines
open Geometry
variable {n r k d q B : ℕ}

abbrev Pt := ℝ × ℝ

def lift (p : Pt) : Vec 3 := ![p.1, p.2, 1]

theorem lift_ne (p : Pt) : lift p ≠ 0 := by
  intro z
  have h := congrFun z 2
  norm_num [lift] at h

/-- Orthonormal coordinates of the traceless rank-one projector, scaled to the sphere. -/
def raw (x : Vec 3) : Vec 5 :=
  ![Real.sqrt 3 / 2 * (x 0 ^ 2 - x 1 ^ 2),
    Real.sqrt 3 * x 0 * x 1, Real.sqrt 3 * x 0 * x 2, Real.sqrt 3 * x 1 * x 2,
    (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2) / 2]

theorem inner (x y : Vec 3) :
    dot (raw x) (raw y) = 3/2 * (dot x y)^2 - 1/2 * dot x x * dot y y := by
  simp [raw,dot,Fin.sum_univ_succ]
  have sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [sq]
  ring

def sphere (x : Vec 3) := (dot x x)⁻¹ • raw x

theorem on_sphere {x : Vec 3} (hx : x ≠ 0) :
    dot (sphere x) (sphere x) = 1 := by
  rw [sphere,mul_left,mul_right,inner]
  have h := norm_pos hx
  field_simp
  ring

def atPoint (p : Pt) := sphere (lift p)
def direction (a : Vec 3) := (-1 : ℝ) • sphere a

@[simp] theorem point_norm (p : Pt) : dot (atPoint p) (atPoint p) = 1 :=
  on_sphere (lift_ne p)

theorem line_norm {a : Vec 3} (ha : a ≠ 0) : dot (direction a) (direction a) = 1 := by
  rw [direction,mul_left,mul_right,on_sphere ha]
  norm_num

theorem score {a : Vec 3} (ha : a ≠ 0) (p : Pt) :
    dot (direction a) (atPoint p) =
      1/2 - 3/2 * (dot a (lift p))^2 / (dot a a * dot (lift p) (lift p)) := by
  rw [direction,atPoint,sphere,sphere,mul_left,mul_left,mul_right,inner]
  have u := norm_pos ha
  have v := norm_pos (lift_ne p)
  field_simp
  ring

theorem lies {a : Vec 3} (ha : a ≠ 0) (p : Pt) :
    dot (direction a) (atPoint p) = 1/2 ↔ dot a (lift p) = 0 := by
  rw [score ha]
  have u := norm_pos ha
  have v := norm_pos (lift_ne p)
  simp [div_eq_zero_iff,u.ne',v.ne']

theorem off {a : Vec 3} (ha : a ≠ 0) {p : Pt} (miss : dot a (lift p) ≠ 0) :
    dot (direction a) (atPoint p) < 1/2 := by
  rw [score ha]
  exact sub_lt_self _ (div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero miss))
    (mul_pos (norm_pos ha) (norm_pos (lift_ne p))))

theorem distinct : Function.Injective atPoint := by
  intro p z eq
  have test (a) (na : a ≠ 0) (onP : dot a (lift p) = 0) : dot a (lift z) = 0 :=
    (lies na z).mp (by rw [← eq];exact (lies na p).mpr onP)
  have hx : (![1,0,-p.1] : Vec 3) ≠ 0 := by
    intro bad
    simpa using congrFun bad 0
  have hy : (![0,1,-p.2] : Vec 3) ≠ 0 := by
    intro bad
    simpa using congrFun bad 1
  apply Prod.ext
  · have e := test _ hx (by simp [dot,lift,Fin.sum_univ_succ])
    simp [dot,lift,Fin.sum_univ_succ] at e
    linarith
  · have e := test _ hy (by simp [dot,lift,Fin.sum_univ_succ])
    simp [dot,lift,Fin.sum_univ_succ] at e
    linarith

end Lines
end LocalChoice
