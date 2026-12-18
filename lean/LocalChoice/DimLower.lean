module

public import LocalChoice.Exposed

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Geometry

variable {n d k r t p : ℕ}

def padTo (le : d ≤ k) (x : Vec d) : Vec k :=
  Function.extend (Fin.castLEEmb le) x 0

theorem pad_dot (le : d ≤ k) (x y : Vec d) :
    dot (padTo le x) (padTo le y) = dot x y := by
  let e : Fin d ↪ Fin k := Fin.castLEEmb le
  have re (v : Vec d) (i : Fin d) : padTo le v (e i) = v i :=
    e.injective.extend_apply v 0 i
  symm
  unfold dot
  calc
    _ = ∑ j ∈ univ.map e, padTo le x j * padTo le y j := by
      rw [sum_map]
      simp only [re]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro j _ outside
      have miss : ¬ ∃ i, e i = j := by simpa using outside
      have h : padTo le x j = 0 := Function.extend_apply' (f := e) x (0 : Vec k) j miss
      rw [h,zero_mul]

theorem dimension_mono {c : Fin n → Vec d} (le : d ≤ k)
    {B : ℕ} {legal : ℕ → Prop} :
    vectorWorks (fun i ↦ padTo le (c i)) r B legal → vectorWorks c r B legal := by
  rintro ⟨lab,resp,correct⟩
  refine ⟨fun x ↦ lab (padTo le x),fun i z q ↦ resp i z (padTo le q),?_⟩
  intro x q nx nq C S hc hs hx hq
  apply correct (padTo le x) (padTo le q) (by rwa [pad_dot]) (by rwa [pad_dot]) C S hc hs
  · simpa only [Top,pad_dot] using hx
  · simpa only [Top,pad_dot] using hq

def Hard (n d r p e : ℕ) (K : ℕ) : Prop :=
  ∃ c : Fin n → Vec d, Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
    ∀ B, vectorWorks c r B (fun m ↦ m = p) → n^e ≤ K*B

theorem dimension_lower (pos : 0 < t) (tp : t ≤ p) (pr : p ≤ r)
    (enough : 2*t ≤ d) (hn : 2*r ≤ n) : Hard n d r p (t-1) ((2*r)^t) := by
  let m := 2 * (n/(2*r))
  have rp : 0 < r := by omega
  have np : 0 < n := by omega
  have space : r*m ≤ n := by
    unfold m
    rw [← mul_assoc,mul_comm r 2]
    exact Nat.mul_div_le _ _
  obtain ⟨c,inj,norm,low⟩ := Groups.vector_grid (by omega : r < n)
    pr tp pos (show 2 ∣ m from dvd_mul_right 2 _) space
  have inj' : Function.Injective (fun i ↦ padTo enough (c i)) := by
    intro i j eq
    apply inj
    funext u
    have h := congrFun eq ((Fin.castLEEmb enough) u)
    change padTo enough (c i) _ = padTo enough (c j) _ at h
    unfold padTo at h
    rwa [(Fin.castLEEmb enough).injective.extend_apply,
      (Fin.castLEEmb enough).injective.extend_apply] at h
  refine ⟨_,inj',fun i ↦ by rw [pad_dot,norm],fun B works ↦ ?_⟩
  have gross : n ≤ 2*r*m := by
    have h : 1 ≤ n/(2*r) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
    have lt := Nat.mod_lt n (show 0 < 2*r by omega)
    have e := Nat.mod_add_div n (2*r)
    unfold m
    have z := Nat.mul_le_mul_left (2*r) h
    rw [← mul_assoc (2*r) 2, mul_comm (2*r) 2, mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_right _ np
  calc
    n^(t-1) * n = n^t := by rw [← pow_succ,Nat.sub_add_cancel pos]
    _ ≤ (2*r*m)^t := Nat.pow_le_pow_left gross t
    _ = (2*r)^t*m^t := mul_pow _ _ _
    _ ≤ (2*r)^t*(n*B) := Nat.mul_le_mul_left _ (low B (dimension_mono enough works))
    _ = _ := by ring

end Geometry
end LocalChoice
