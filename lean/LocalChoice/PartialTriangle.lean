module

public import LocalChoice.Partial

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Extension
variable {n r s B : ℕ} {F : Finset (Probe n)} {P : Probe n → Prop}
  {f : Code n B} {T S : Probe n} {i j k : Fin n}

abbrev D (F : Finset (Probe n)) (P : Probe n → Prop) (f : Code n B) (r : ℕ)
    (T : Probe n) := Outside T (J F P f r T)

theorem Works.tri (ok : Works F P f r s) (three : 3≤s) (m : T ∈ F)
    (ab : D F P f r T i j) (bc : D F P f r T j k) (ca : D F P f r T k i)
    (legal : P {i,k,j}) : ¬ f.emit i (f.label T i) {i,k,j} := by
  intro win
  have no : i ∉ R F f T k := fun h ↦ ca.out (included h)
  have known := ok.pair (by omega) m ca.start ca.stop ca.ne no
  have sub : validThird P f i (f.label T i) k ⊆ R F f T k := by
    intro t mt
    obtain ⟨mem,can⟩ := mem_filter.mp mt
    obtain ⟨_,ti,tk,w⟩ := mem_filter.mp mem
    by_contra miss
    have hs : ({i,k,t} : Probe n).card ≤ s := by
      rw [three_size ca.ne.symm ti.symm tk.symm];exact three
    have isS : i ∈ ({i,k,t} : Probe n) := by simp
    have ks : k ∈ ({i,k,t} : Probe n) := by simp
    apply ok.different m hs can ab.start isS ca.start ks ca.ne.symm w
    apply ok.alone m ca.start ks hs can
    intro v hv inside
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (no inside).elim
    · rfl
    · exact (miss inside).elim
  have lim := (card_le_card sub).trans (ok.limit k (f.label T k))
  apply ab.out
  apply mem_union.mpr
  refine .inr (mem_biUnion.mpr ⟨k,known,?_⟩)
  rw [cut_keep lim]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ab.ne.symm,bc.ne,win⟩,legal⟩

theorem Works.safe (ok : Works F P f r s) (two : 2≤s) (m : T ∈ F) :
    ShortFree (min 3 s) (D F P f r T) := by
  have anti (i j) (e : D F P f r T i j) (h : D F P f r T j i) : False :=
    h.out (included (ok.pair two m e.start e.stop e.ne (fun a ↦ e.out (included a))))
  by_cases small : s=2
  · rw [small,min_eq_right (by decide : 2≤3)]
    exact Pair.two anti
  have three : 3≤s := by omega
  rw [min_eq_left three]
  apply NoThree.free
  refine ⟨fun _ h ↦ h.ne rfl, fun e h ↦ anti _ _ e h,?_⟩
  intro i j k ab bc ca
  let S : Probe n := {i,k,j}
  have sz : S.card ≤ s := by
    unfold S
    rw [three_size ca.ne.symm ab.ne bc.ne.symm];exact three
  have legal := ok.localProbes T m S (insert_subset ab.start
    (insert_subset ca.start (singleton_subset_iff.mpr bc.start))) sz
  obtain ⟨w,⟨_,mem,win⟩,_⟩ := ok.correct T m S sz legal ⟨i,ab.start,by simp [S]⟩
  simp only [S,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact ok.tri three m ab bc ca legal win
  · rw [show S = {w,j,i} by ext; simp [S]; tauto] at win legal
    exact ok.tri three m ca ab bc legal win
  · rw [show S = {w,i,k} by ext; simp [S]; tauto] at win legal
    exact ok.tri three m bc ca ab legal win

/-- Any new probe has at most three active copies. -/
theorem Works.short (ok : Works F P f r s) (m : T ∈ F) (size : S.card ≤ s)
    (four : s≤4) (missing : ¬P S) : (T ∩ S).card ≤ min 3 s := by
  have ss : T ∩ S ⊂ S := by
    refine ⟨inter_subset_right,?_⟩
    intro sub
    exact missing (ok.localProbes T m S (sub.trans inter_subset_left) size)
  have := card_lt_card ss
  omega

end Extension
end LocalChoice
