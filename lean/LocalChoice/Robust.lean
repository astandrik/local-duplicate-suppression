module

public import LocalChoice.Box

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

theorem padded {k : ℕ} {c : Fin n → Vec d} (le : d ≤ k)
    {g : ℝ} (works : informed (fun i ↦ padTo le (c i)) r s B g) :
    informed c r s B g := by
  obtain ⟨lab,rank,out,good⟩ := works
  refine ⟨fun u ↦ lab (padTo le u), fun u ↦ rank (padTo le u),
    fun i z a v M q ↦ out i z a v M (padTo le q),?_⟩
  intro u q hu hq C S hc hs up ask
  have step (x : Vec d) (T : Probe n) (h : Gap c g x T) :
      Gap (fun i ↦ padTo le (c i)) g (padTo le x) T := by
    simpa only [Gap,pad_dot] using h
  have eq := good _ _ (by rwa [pad_dot]) (by rwa [pad_dot])
    C S hc hs (step _ _ up) (step _ _ ask)
  refine Eq.trans ?_ eq
  congr 1
  apply filter_congr
  intro i _
  simp only [scores,pad_dot]

theorem long_range (e : Slot n t ≃ Fin n) (ht : 0<t) (tr : t ≤ r) (hn : 8*r ≤ n)
    (ts : t ≤ s) (sn : s+r ≤ n)
    (works : informed (book e) r s B (margin n t)) :
    n^(t-1) ≤ (4*t)^t * r^2 * B := by
  let m := length n t r
  obtain ⟨_,size,len⟩ := space ht tr hn
  have roomFor {p : ℕ} (small : 2*p ≤ n) (i : Fin t) :
      m+quota r i+quota p i ≤ sides n i+1 := by
    have le := qmono (show p ≤ n/2 by omega) i
    have := len i
    unfold sides m
    omega
  have count : m^t ≤ n*(B*(r*r)) := by
    by_cases small : 2*s ≤ n
    · exact box e ht tr (by omega) ts small false (by simp) (roomFor small) works
    apply box e ht tr (by omega) (show t ≤ n-s by omega) (by omega) true
      (fun _ ↦ by omega) (roomFor (by omega))
    simpa [Nat.sub_sub_self (show s ≤ n by omega)] using works
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n)
  calc
    n^(t-1)*n = n^t := by rw [← pow_succ,Nat.sub_add_cancel ht]
    _ ≤ (4*t*m)^t := Nat.pow_le_pow_left size _
    _ = (4*t)^t*m^t := mul_pow _ _ _
    _ ≤ (4*t)^t*(n*(B*(r*r))) := Nat.mul_le_mul_left _ count
    _ = _ := by ring

/-- One codebook works even if the scheme gets all score values without names,
the exact local score and an arbitrary auxiliary symbol in Fin r for free.
Only inputs separated on both sides of the cutoff are required. -/
theorem strong_lower (ht : 0<t) (tr : t ≤ r) (hd : 2*t ≤ d) (hn : 8*r ≤ n) :
    ∃ c : Fin n → Vec d, Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      ∀ s, t ≤ s → s+r ≤ n → ∀ B, informed c r s B (margin n t) →
        n^(t-1) ≤ (4*t)^t * r^2 * B := by
  let e := names n ht
  let c (i) := padTo hd (book e i)
  have inj : Function.Injective c := by
    intro i j eq
    apply book_injective e (by omega)
    funext x
    have h := congrFun eq ((Fin.castLEEmb hd) x)
    unfold c padTo at h
    rwa [(Fin.castLEEmb hd).injective.extend_apply,
      (Fin.castLEEmb hd).injective.extend_apply] at h
  refine ⟨c,inj,fun i ↦ by simp [c,pad_dot,book_norm],?_⟩
  intro p tp pr B works
  exact long_range e ht tr hn tp pr (padded hd works)

theorem strong_upper (hd : 2 ≤ d) (hr : 0 < r) (hn : 0 < n) (c : Fin n → Vec d)
    (s : ℕ) {g : ℝ} (pos : 0 < g) :
    informed c r s (cost r d * n^(min r (d/2)-1)) g := by
  obtain ⟨lab,a,good⟩ := dimension_upper hd hr hn c
  refine ⟨lab,fun _ _ _ ↦ ⟨0,hr⟩,fun i z _ _ _ ↦ a i z,?_⟩
  intro u q hu hq C S hc _ up ask
  exact good _ _ hu hq C S hc trivial (up.strict pos) (ask.strict pos)

end Regular
end LocalChoice
