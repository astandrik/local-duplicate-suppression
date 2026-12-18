module

public import LocalChoice.EvalFour

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

open Intervals Refined

def rate (r s : ℕ) := if s=2 then r/2 else r-1-Paper.maxOut r s

def charge (r s k : ℕ) :=
  if s=4 then factor4 r k else volume r k ^ k * firstBound r ^ rate r s

def loss (n s h : ℕ) := if s=4 then ((Nat.log 2 n).sqrt+1)^(h-2) else 1

theorem rate_eq (hr : 0<r) (sel : s=2 ∨ s=3 ∨ s=4) : rate r s = exponent r s := by
  rcases sel with rfl|rest
  · rw [rate,ite_eq_left rfl,Pair.pair_exp hr]
  rw [rate,ite_eq_right (by omega),Paper.maxOut_eq r rest]
  rfl

/-- Simultaneous lower bounds at a prescribed dimension r+k. -/
theorem transfer (hr : 2≤r) (hk : 0<k) (kr : k≤r) (hn : 2*r+6 ≤ n) :
    ∃ c : Fin n → Vec (r+k), Function.Injective c ∧
      (∀ i, dot (c i) (c i) = 1) ∧
      ∀ s, (s=2 ∨ s=3 ∨ s=4) → s<r → rate r s + 1 ≤ k →
      ∀ B, vectorWorks c r B (fun j ↦ j=s) →
        n^(rate r s) ≤ charge r s k * loss n s (rate r s) * B := by
  obtain ⟨c,F,inj,norm,lv,valid,probes⟩ := codebook hr hk kr hn
  refine ⟨c,inj,norm,?_⟩
  intro p sel pr room B works
  have rp : 0<r := by omega
  have sm := min_exp (by omega : 1≤p) pr.le
  rw [rate_eq rp sel] at room
  have q (S : Probe n) (h : S.card=p) : Route c S :=
    probes S (card_pos.mp (by omega)) (by omega)
  obtain ⟨l,a,ok⟩ := localize lv (by omega) valid q works
  by_cases large : p=4
  · subst p
    rw [rate_eq rp sel,charge,ite_eq_left rfl,loss,ite_eq_left rfl]
    exact four lv (by omega) pr kr room l a ok
  rw [charge,ite_eq_right large,loss,ite_eq_right large,mul_one,rate_eq rp sel]
  exact few lv (by omega) kr room (by omega : p=2 ∨ p=3) l a ok

theorem positive (r s k : ℕ) (hr : 0<r) : 0 < charge r s k := by
  unfold charge
  split
  · exact Nat.succ_pos _
  unfold volume budget firstBound
  positivity

/-- Put k=h+1. Since h=r-1-d_s(r), the ambient dimension is 2r-d_s(r).
The lower inequality applies to arbitrary full-query decoders. -/
theorem reduced (r s : ℕ) (sel : s=2 ∨ s=3 ∨ s=4) (sr : s<r) :
    let h := rate r s
    ∃ K : ℕ, 0<K ∧ ∀ n : ℕ, 2*r+6 ≤ n →
      ∃ c : Fin n → Vec (r+h+1), Function.Injective c ∧
        (∀ i, dot (c i) (c i) = 1) ∧
        (∀ B, vectorWorks c r B (fun k ↦ k=s) → n^h ≤ K * loss n s h * B) ∧
        (∃ B, vectorWorks c r B (fun k ↦ k=s) ∧ B ≤ r*n^h) := by
  have rp : 0<r := by omega
  let h := rate r s
  have lt : h < r := (rate_eq rp sel).trans_lt (exponent_lt rp s)
  refine ⟨charge r s (h+1),positive _ _ _ rp,?_⟩
  intro n hn
  obtain ⟨c,inj,norm,all⟩ := transfer (by omega : 2≤r) (Nat.succ_pos h) lt hn
  refine ⟨c,inj,norm,all s sel sr le_rfl,?_⟩
  have np : 0<n := by omega
  obtain ⟨B,good,cap⟩ := upper rp (by omega : 1≤s) np
    (allow := fun k ↦ k=s) (fun _ m ↦ le_of_eq m)
  exact ⟨B,vector_upper ((Paper.works_iff np _).mpr good) c,by rwa [rate_eq rp sel]⟩

end Evaluation
end LocalChoice
