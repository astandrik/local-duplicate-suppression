module

public import LocalChoice.TransRows

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Transversal
open Geometry Match Regular
variable {n m d r s p B : ℕ}

variable (e : Slot n r ≃ Fin n)

theorem row_data (hr : 0<r) (hn : 8*r≤n) (T) (mt : T∈F e) :
    ∃ x, T.card=r ∧ dot x x = 1 ∧ Gap (book e) (margin n r) x T ∧
      scores (book e) x = scores (book e) (aim n r (0 : Fin r → ℕ)) ∧
      ∀ i ∈ T, ∃ z : Fin r, dot x (book e i) = projection n r 0 (e.symm i).1 z.val := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp mt
  exact ⟨aim n r (offsets a),window_size e hr (inside hn a),aim_norm hr le_rfl (by omega) _,
    window_gap e hr le_rfl (by omega) (inside hn a),same_scores e le_rfl (inside hn a),
    fun _ m ↦ offset e hr m⟩

theorem query_data (hn : 8*r ≤ n) (pp : 0<p) (pr : p≤r)
    (S : Probe n) (ok : separate e S ∧ S.card ≤ p) :
    ∃ (Q : Probe n) (v : Vec (2*r)), Q.card=p ∧ dot v v = 1 ∧
      Gap (book e) (margin n r) v Q ∧ ∀ T ∈ F e, T ∩ Q = T ∩ S := by
  obtain ⟨dummy,loc,spare⟩ := dummies e hn
  obtain ⟨Q,size,same,inters⟩ := complete e dummy loc (F e) spare pr S ok.1 ok.2
  obtain ⟨v,nv,good⟩ := realize e hn same (card_pos.mp (by omega))
  exact ⟨Q,v,size,nv,good,inters⟩

/-- Collapse all free observations into a constant number of alternatives
on the transversal subfamily. Keep the exact public padded query. -/
theorem scheme (hn : 8*r≤n) (pp : 0<p) (pr : p≤r)
    (works : informed (book e) r p B (margin n r)) :
    ∃ f : Code n (B*(r*r)), Extension.Works (F e) (separate e) f r p := by
  have hr : 0<r := by omega
  obtain ⟨label,advice,out,good⟩ := works
  let u (T : Probe n) := if m : T∈F e then (row_data e hr hn T m).choose else 0
  let A (S : Probe n) := separate e S ∧ S.card ≤ p
  let Q (S : Probe n) := if m : A S then (query_data e hn pp pr S m).choose else ∅
  let v (S : Probe n) :=
    if m : A S then (query_data e hn pp pr S m).choose_spec.choose else 0
  let value (i : Fin n) (z : Fin r) := projection n r 0 (e.symm i).1 z.val
  let off (T : Probe n) (i : Fin n) :=
    if h : ∃ z, dot (u T) (book e i) = value i z then h.choose else ⟨0,hr⟩
  let Z := Fin B × Fin r × Fin r
  let code : Z ≃ Fin (B*(r*r)) := Fintype.equivFinOfCardEq (by simp [Z])
  let pack (T) (i) := (label (u T) T i, advice (u T) T i, off T i)
  let M := scores (book e) (aim n r (0 : Fin r → ℕ))
  let test (i) (z : Z) S :=
    out i z.1 z.2.1 (value i z.2.2) M (v S) (Q S) = true
  let f : Code n (B*(r*r)) := ⟨fun T i ↦ code (pack T i),fun i z ↦ test i (code.symm z)⟩
  refine ⟨f,fun T m ↦ (row_data e hr hn T m).choose_spec.1,?_,?_⟩
  · intro T m S sub _
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact Set.InjOn.mono (show ↑S ⊆ (↑(C e x) : Set (Fin n)) from sub) (sep e x)
  intro T mem S sm can
  have recd : T.card=r ∧ dot (u T) (u T) = 1 ∧ Gap (book e) (margin n r) (u T) T ∧
      scores (book e) (u T) = M ∧ ∀ i ∈ T, ∃ z, dot (u T) (book e i) = value i z := by
    unfold u
    rw [dite_eq_left mem]
    exact (row_data e hr hn T mem).choose_spec
  have query : (Q S).card=p ∧ dot (v S) (v S) = 1 ∧
      Gap (book e) (margin n r) (v S) (Q S) ∧ T ∩ Q S = T ∩ S := by
    have m : A S := ⟨can,sm⟩
    unfold Q v
    rw [dite_eq_left m,dite_eq_left m]
    obtain ⟨a,b,c,d⟩ := (query_data e hn pp pr S m).choose_spec.choose_spec
    exact ⟨a,b,c,d T mem⟩
  apply (Paper.winners_card f T S).mp
  obtain ⟨hT,hu,gu,same,few⟩ := recd
  obtain ⟨hS,hv,gv,eq⟩ := query
  have result := good _ _ hu hv _ _ hT hS gu gv
  rw [eq] at result
  refine Eq.trans ?_ result
  congr 1
  ext i
  simp only [mem_filter]
  apply and_congr_right
  intro mi
  have x := few i (mem_inter.mp mi).1
  simp only [f,test,Equiv.symm_apply_apply,pack,off,dite_eq_left x]
  rw [same,← x.choose_spec]

end Transversal
end LocalChoice
