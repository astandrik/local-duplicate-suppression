module

public import LocalChoice.Late

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Intervals
open Geometry
variable {n m d h r p B a l : ℕ}

/-- A single ordered system works for every probe size in the useful range. -/
theorem grid {c : Fin n → Vec d} (sys : System c h) (hr : h+1 ≤ r)
    (ev : 2 ∣ m) (space : (h+1)*m + r ≤ n/2) (hp : h+1 ≤ p) (small : p+r ≤ n)
    (works : vectorWorks c r B (fun k ↦ k=p)) : m^(h+1) ≤ n*B := by
  let R := r-h
  let L := min p (n-p)-h
  have rEq : R+h = r := by unfold R; omega
  have lEq : L+h = min p (n-p) := by unfold L; omega
  have area : m+R+L+h*m ≤ n := by
    rw [add_mul,one_mul] at space
    omega
  obtain ⟨F⟩ := storage area
  by_cases early : 2*p ≤ n
  · apply F.lower_early sys (by omega) (by omega) (by omega) ev (by omega) (by omega)
    rwa [rEq,lEq,min_eq_left (by omega : p ≤ n-p)]
  · apply F.lower_late sys (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [rEq,lEq,min_eq_right (by omega : n-p ≤ p),Nat.sub_sub_self (by omega : p ≤ n)]

theorem even_width (hr : 0 < r) (hn : 8*r ≤ n) :
    ∃ m, 2 ∣ m ∧ r*m+r ≤ n/2 ∧ n ≤ 8*r*m := by
  let m := 2 * (n/(8*r))
  have large : 1 ≤ n/(8*r) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have prod : 8*r*(n/(8*r)) ≤ n := Nat.mul_div_le _ _
  have one := Nat.mul_le_mul_left (8*r) large
  have rem := Nat.mod_lt n (show 0 < 8*r by omega)
  have eq := Nat.mod_add_div n (8*r)
  refine ⟨m,dvd_mul_right 2 _,?_,?_⟩
  · have e : 4*(r*m) = 8*r*(n/(8*r)) := by unfold m;ring
    omega
  have e : 8*r*m = 2*(8*r*(n/(8*r))) := by unfold m;ring
  omega

theorem many (hr : h+1 ≤ r) (hd : 2*(h+1) ≤ d) (hn : 8*r ≤ n) :
    ∃ c : Fin n → Vec d, Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      ∀ p, h+1 ≤ p → p+r ≤ n → ∀ B, vectorWorks c r B (fun k ↦ k=p) →
        n^h ≤ (8*r)^(h+1)*B := by
  obtain ⟨v,inj,norm,sys⟩ := ordered (by omega : 1 < n) h
  obtain ⟨m,ev,space,wide⟩ := even_width (by omega : 0 < r) hn
  have slack : (h+1)*m + r ≤ n/2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _).trans space
  have inj' : Function.Injective (fun i ↦ padTo hd (v i)) := by
    intro i j eq
    apply inj
    funext u
    have e := congrFun eq ((Fin.castLEEmb hd) u)
    change padTo hd (v i) _ = padTo hd (v j) _ at e
    unfold padTo at e
    rwa [(Fin.castLEEmb hd).injective.extend_apply,
      (Fin.castLEEmb hd).injective.extend_apply] at e
  refine ⟨_,inj',fun i ↦ by rw [pad_dot,norm],?_⟩
  intro p hp small B works
  have bound := grid sys hr ev slack hp small (dimension_mono hd works)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n)
  calc
    n^h * n = n^(h+1) := (pow_succ _ _).symm
    _ ≤ (8*r*m)^(h+1) := Nat.pow_le_pow_left wide _
    _ = (8*r)^(h+1)*m^(h+1) := mul_pow _ _ _
    _ ≤ (8*r)^(h+1)*(n*B) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

end Intervals
end LocalChoice
