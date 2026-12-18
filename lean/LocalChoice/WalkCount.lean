module

public import LocalChoice.Walk

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Walk.System

variable {V I E : Type} (G : System V I E) (A : Finset V) (q : ℕ)

/-- Count restricted walks by length, start, used cells, and final table. -/
def ways : ℕ → V → Finset E → Cube.Table E → ℕ
  | 0, v, _, t => if G.tab v = t then 1 else 0
  | k+1, v, U, t =>
    ∑ w ∈ G.next A q v U, ways k w (insert (G.cell v w) U) t

structure Trace (v : V) (U : Finset E) (t : Cube.Table E) (F : Finset E) : Prop where
  agree : ∀ i ∈ U, G.tab v i = t i
  sub : U ⊆ F
  changes : ∀ i, G.tab v i ≠ t i → i ∈ F
  load : ∀ x, G.used F x ≤ 2*q

theorem trace_exists (k : ℕ) {v : V} {U : Finset E} {t : Cube.Table E}
    (ok : G.Legal q v U) (nonzero : G.ways A q k v U t ≠ 0) :
    ∃ F, G.Trace q v U t F := by
  induction k generalizing v U with
  | zero =>
    have eq : G.tab v = t := by
      by_contra h
      simp [ways,h] at nonzero
    subst t
    exact ⟨U,fun _ _ ↦ rfl,Subset.rfl,fun _ h ↦ (h rfl).elim,ok.1⟩
  | succ k ih =>
    rw [ways] at nonzero
    obtain ⟨w,hw,cont⟩ : ∃ w ∈ G.next A q v U,
        G.ways A q k w (insert (G.cell v w) U) t ≠ 0 := by
      by_contra! dead
      exact nonzero (sum_eq_zero dead)
    obtain ⟨F,finished⟩ := ih (G.extend A q ok hw) cont
    have step := (mem_filter.mp (mem_filter.mp hw).1).2
    have dif := G.diff step
    have fresh := (mem_filter.mp hw).2.1
    refine ⟨F,?_,fun i m ↦ finished.sub (mem_insert_of_mem m),?_,finished.load⟩
    · intro i m
      have ne : G.cell v w ≠ i := fun eq ↦ fresh (eq.symm ▸ m)
      exact (dif.2 i ne).trans (finished.agree i (mem_insert_of_mem m))
    · intro i ne
      by_cases h : G.cell v w = i
      · subst i
        exact finished.sub (mem_insert_self _ _)
      · exact finished.changes i (fun eq ↦ ne ((dif.2 i h).trans eq))

/-- Given the final table, all feasible first flips must lie among at most 2q
cells incident with the current position on a single witness path. -/
theorem per_table (k : ℕ) {v : V} {U : Finset E} (ok : G.Legal q v U) (t : Cube.Table E) :
    G.ways A q k v U t ≤ (2*q)^k := by
  induction k generalizing v U with
  | zero => simp only [ways,pow_zero]; split <;> simp
  | succ k ih =>
    by_cases dead : G.ways A q (k+1) v U t = 0
    · rw [dead]; exact Nat.zero_le _
    obtain ⟨F,tr⟩ := G.trace_exists A q _ ok dead
    let count := fun w ↦ G.ways A q k w (insert (G.cell v w) U) t
    let live := (G.next A q v U).filter fun w ↦ count w ≠ 0
    have lim : live.card ≤ 2*q := by
      refine (card_le_card_of_injOn (G.cell v) ?_ ?_).trans (tr.load (G.loc v))
      · intro w mw
        obtain ⟨h,z⟩ := mem_filter.mp mw
        have step := (mem_filter.mp (mem_filter.mp h).1).2
        obtain ⟨F',tail⟩ := G.trace_exists A q k (G.extend A q ok h) z
        have stay := tail.agree (G.cell v w) (mem_insert_self _ _)
        have flip := (G.diff step).1
        exact mem_filter.mpr ⟨tr.changes _ (fun e ↦ flip (e.trans stay.symm)),
          (G.ends step _).mpr (.inl rfl)⟩
      · intro w mw y my eq
        exact G.byCell (mem_filter.mp (mem_filter.mp (mem_filter.mp mw).1).1).2
          (mem_filter.mp (mem_filter.mp (mem_filter.mp my).1).1).2 eq
    calc
      _ = ∑ w ∈ live, count w := by
        rw [ways]
        unfold live
        rw [sum_filter]
        apply sum_congr rfl
        intro w _
        change count w = _
        split <;> simp_all only [not_not]
      _ ≤ ∑ _ ∈ live, (2*q)^k := sum_le_sum fun w m ↦
        ih (G.extend A q ok (mem_filter.mp m).1)
      _ = live.card * (2*q)^k := by simp
      _ ≤ 2*q * (2*q)^k := Nat.mul_le_mul_right _ lim
      _ = _ := (pow_succ' _ _).symm

variable [Fintype I]

theorem all_tables (pos : 0 < q) (deg : ∀ v ∈ A, 8*q ≤ (G.links A v).card)
    (k : ℕ) {v : V} {U : Finset E} (mem : v ∈ A) (ok : G.Legal q v U)
    (length : U.card+k ≤ q*q) :
    (4*q)^k ≤ ∑ t ∈ A.image G.tab, G.ways A q k v U t := by
  induction k generalizing v U with
  | zero =>
    have h : G.tab v ∈ A.image G.tab := mem_image_of_mem _ mem
    simp [ways,h]
  | succ k ih =>
    have sz := G.branching A q pos (deg v mem) (by omega : U.card ≤ q*q) ok
    simp only [ways]
    rw [sum_comm]
    calc
      _ = 4*q * (4*q)^k := pow_succ' _ _
      _ ≤ (G.next A q v U).card * (4*q)^k := Nat.mul_le_mul_right _ sz
      _ = ∑ _ ∈ G.next A q v U, (4*q)^k := by simp
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro w hw
        have member := (mem_filter.mp (mem_filter.mp hw).1).1
        have inc := card_insert_le (G.cell v w) U
        exact ih member (G.extend A q ok hw) (by omega)

theorem quadratic (pos : 0 < q) (ne : A.Nonempty)
    (deg : ∀ v ∈ A, 8*q ≤ (G.links A v).card) :
    2^(q*q) ≤ (A.image G.tab).card := by
  obtain ⟨v,mem⟩ := ne
  have ok : G.Legal q v ∅ := by
    simp [Legal,used,incident]; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < 2*q) (q*q))
  calc
    2^(q*q) * (2*q)^(q*q) = (4*q)^(q*q) := by rw [← mul_pow]; ring
    _ ≤ _ := G.all_tables A q pos deg (q*q) mem ok (by simp)
    _ ≤ ∑ _ ∈ A.image G.tab, (2*q)^(q*q) := sum_le_sum fun t _ ↦
      G.per_table A q _ ok t
    _ = _ := by simp

end Walk.System
end LocalChoice
