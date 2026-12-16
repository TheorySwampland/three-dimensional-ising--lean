module

public import UniqueCFT.Analysis.Rigidity.Approx.Stable
public import UniqueCFT.Analysis.Rigidity.Approx.Coordinate

/-! Correct one coordinate at a time. The loss of two powers per
equation is paid in advance, so the final map retains any prescribed
finite jet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries
open scoped Classical

variable {τ δ : Type} [Finite δ] [Finite τ] {n k m N : ℕ}
    {g : Fin n → MvPowerSeries δ ℂ} {j : Fin n ↪ δ}
    {p : δ → MvPowerSeries τ ℂ} {a : MvPowerSeries τ ℂ}

theorem Ready.step (h : Ready g j a p k (m+2))
    (ha : constantCoeff a = 0) (hn : a ≠ 0)
    (hc : ∀ i, Conv (g i)) (ht : ∀ i l, i < l → pderiv (j l) (g i) = 0)
    (hm : 2 ≤ m) (hk : k < n) :
    ∃ q, Ready g j a q (k+1) m ∧ ∀ i, Same m (q i) (p i) := by
  let i : Fin n := ⟨k,hk⟩
  let d := subst p (pderiv (j i) (g i))
  have hd : d ∣ a := h.divisor i
  have hd' : d ≠ 0 := fun he => hn (zero_dvd_iff.mp (he ▸ hd))
  obtain ⟨c,hz,hdc,he⟩ := square_residual ha hd (h.error i) (by omega)
  obtain ⟨t,_,_,hct,hw,hw₀,hs⟩ := (hc i).hensel_at (j i) h.conv h.centered rfl hd' hz he
  let q := Function.update p (j i) (p (j i)+d*t)
  have ho (u) (hu : u ≠ j i) : q u = p u := Function.update_of_ne hu _ _
  have he' (u) : a^m ∣ q u - p u := by
    by_cases hu : u = j i
    · rw [hu,show q (j i) = _ from Function.update_self _ _ _,add_sub_cancel_left]
      exact (hdc.trans hct).trans (dvd_mul_left _ _)
    rw [ho u hu,sub_self]
    exact dvd_zero _
  refine ⟨q,h.advance ha hm hk ht ?_ ?_ he' ho hs,fun u => Same.of_dvd ha (he' u)⟩
  · intro u
    by_cases hu : u = j i
    · rw [hu,show q (j i) = _ from Function.update_self _ _ _]
      exact hw
    rw [ho u hu]
    exact h.conv _
  intro u
  by_cases hu : u = j i
  · rw [hu,show q (j i) = _ from Function.update_self _ _ _]
    exact hw₀
  rw [ho u hu]
  exact h.centered _

theorem Ready.finish (h : Ready g j a p 0 (N+2+2*n))
    (ha : constantCoeff a = 0) (hn : a ≠ 0)
    (hc : ∀ i, Conv (g i)) (ht : ∀ i l, i < l → pderiv (j l) (g i) = 0) :
    ∃ q : δ → MvPowerSeries τ ℂ, (∀ i, Conv (q i)) ∧
      (∀ i, constantCoeff (q i) = 0) ∧ (∀ i, subst q (g i) = 0) ∧
      ∀ i, Same N (q i) (p i) := by
  have pass (k : ℕ) (hk : k ≤ n) :
      ∃ q, Ready g j a q k (N+2+2*(n-k)) ∧ ∀ i, Same N (q i) (p i) := by
    induction k with
    | zero => exact ⟨p,h,fun _ => Same.refl _ _⟩
    | succ k ih =>
      obtain ⟨q,hq,he⟩ := ih (by omega)
      rw [show N+2+2*(n-k) = (N+2+2*(n-(k+1)))+2 by omega] at hq
      obtain ⟨r,hr,hq'⟩ := hq.step ha hn hc ht (by omega) hk
      exact ⟨r,hr,fun i => ((hq' i).mono (by omega : N ≤ _)).trans (he i)⟩
  obtain ⟨q,hq,he⟩ := pass n le_rfl
  exact ⟨q,hq.conv,hq.centered,fun i => hq.solved i i.isLt,he⟩

end UniqueCFT.Rigidity.Approx
end
