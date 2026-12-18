module

public import LocalChoice.Hitting
public import LocalChoice.Omissions

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Near
open Match
variable {I : Type} [Fintype I] {n r B q k p : ℕ}

abbrev Coloring (n r : ℕ) := Fin n → Fin r

def Rain (C : Probe n) (f : Coloring n r) := Set.InjOn f C

theorem chance {C : Probe n} (size : C.card = r) :
    Fintype.card (Coloring n r) ≤ r^r * (univ.filter (Rain C : Coloring n r → Prop)).card := by
  let e : ↥C ≃ Fin r := Fintype.equivFinOfCardEq (by rwa [Fintype.card_coe])
  let G := univ.filter (Rain C : Coloring n r → Prop)
  let dye (f : Coloring n r) (i : Fin n) := if h : i ∈ C then e ⟨i,h⟩ else f i
  have rainbow (f) : Rain C (dye f) := by
    intro i hi j hj eq
    have qi : i ∈ C := hi
    have qj : j ∈ C := hj
    simp only [dye,dite_eq_left qi,dite_eq_left qj] at eq
    exact congrArg Subtype.val (e.injective eq)
  let enc (f : Coloring n r) : (↥C → Fin r) × ↥G :=
    ⟨fun i ↦ f i,⟨dye f,mem_filter.mpr ⟨mem_univ _,rainbow f⟩⟩⟩
  have inj : Function.Injective enc := by
    intro f g h
    funext i
    by_cases hi : i ∈ C
    · exact congrArg (fun z ↦ z.1 ⟨i,hi⟩) h
    have eq : dye f i = dye g i := congrArg (fun z ↦ z.2.val i) h
    simpa [dye,hi] using eq
  have cap := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod,Fintype.card_fun (α := ↥C),Fintype.card_coe,
    Fintype.card_coe,Fintype.card_fin,size] at cap
  exact cap

def hashSize (r n : ℕ) := r^r * ((Nat.log 2 n + 1) * r)

theorem family (hr : 0 < r) (n : ℕ) :
    ∃ f : Fin (hashSize r n) → Coloring n r,
      ∀ C : Probe n, C.card = r → ∃ z, Rain C (f z) := by
  have count : (placements n r).card < 2^((Nat.log 2 n + 1)*r) := by
    rw [placements_card,pow_mul]
    exact (Nat.choose_le_pow _ _).trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) n) hr.ne')
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨f,ok⟩ := hitting (placements n r) (fun C g ↦ Rain C (g : Coloring n r))
    count (Nat.pow_pos (n := r) hr) (fun _ h ↦ chance (mem_placements.mp h))
  exact ⟨f,fun C h ↦ ok C (mem_placements.mpr h)⟩

/-- All probed sets missing fewer than r names can use the same family. -/
theorem use_family (hk : 0 < k) (f : Fin k → Coloring n r)
    (rainbow : ∀ C : Probe n, C.card = r → ∃ z, Rain C (f z)) :
    Paper.works n r k (fun p ↦ n-p < r) := by
  let label (C : Probe n) := if h : C.card = r then (rainbow C h).choose else ⟨0,hk⟩
  let absent (z) (P : Probe n) := (Pᶜ.image (f z))ᶜ
  have present (z) (P : Probe n) (sm : n-P.card < r) : (absent z P).Nonempty := by
    have c : (Pᶜ.image (f z)).card ≤ n-P.card := by
      simpa only [card_compl,Fintype.card_fin] using (card_image_le (f := f z) (s := Pᶜ))
    unfold absent
    rw [← card_pos,card_compl,Fintype.card_fin]
    omega
  let ans i z (P : Probe n) := ∃ h : n-P.card < r, f z i = (absent z P).min' (present z P h)
  refine ⟨fun C _ ↦ label C,fun i z P ↦ decide (ans i z P),?_⟩
  intro C P hc hp
  let z := label C
  let color := (absent z P).min' (present z P hp)
  have inj : Set.InjOn (f z) C := by
    unfold z label
    rw [dite_eq_left hc]
    exact (rainbow _ hc).choose_spec
  obtain ⟨i,mi,eq⟩ := surjOn_of_injOn_of_card_le (f z) (fun _ _ ↦ mem_univ _) inj
    (by rw [card_fin,hc]) (mem_univ color)
  have inP : i ∈ P := by
    by_contra no
    exact mem_compl.mp (min'_mem _ (present z P hp))
      (mem_image.mpr ⟨i,mem_compl.mpr no,eq⟩)
  have both : i ∈ C ∩ P := mem_inter.mpr ⟨mi,inP⟩
  rw [ite_eq_right (nonempty_iff_ne_empty.mp ⟨i,both⟩)]
  apply card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  simp only [mem_filter,mem_singleton,decide_eq_true_eq]
  constructor
  · rintro ⟨m,_,e⟩
    exact inj (mem_inter.mp m).1 mi (e.trans eq.symm)
  rintro rfl
  exact ⟨both,hp,eq⟩

theorem upper (hr : 0 < r) (n : ℕ) :
    Paper.works n r (hashSize r n) (fun p ↦ n-p < r) := by
  obtain ⟨f,h⟩ := family hr n
  exact use_family (by unfold hashSize;positivity) f h

end Near
end LocalChoice
