module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpanPrice
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The variation along a balanced packet can be measured in
elapsed path length. One additional angular error suffices to
replace the chord logarithms, including on collapsed intervals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] {p V : ℕ → E} {n : ℕ}
    {J : Fin (n+1) → E} {w α : Fin (n+1) → ℝ} {ε C : ℝ} {u : ℝ → ℝ}

theorem time_charge (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hu : Blend u C ε) (t : ℕ → X) :
    (∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,chord p q⟫) ≤
      charge p J w (fun q => u (log ‖chord t q‖)) +
        ε * timePrice t (sites Fin.val w) (residual p Fin.val J w α) := by
  obtain ⟨h,hh,hb⟩ := timePrice_bounds hu t (sites Fin.val w) (residual p Fin.val J w α)
  have he := weighted_work (p := p) (z := Fin.val) hw ha hJ hm
    (fun q => u (log ‖chord t q‖)-1)
    (fun _ _ => sub_nonneg.mpr (hu.bounds _).1) h hh
  simp only [sub_mul,one_mul,sum_sub_distrib] at he
  simp only [charge,chord] at hb he ⊢
  linarith only [he,hb]

theorem span_charge (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hu : Blend u C ε) :
    (∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,chord p q⟫) ≤
      charge p J w (fun q => u (log (duration p q))) + ε * spanPrice p J w α := by
  refine (time_charge hw ha hJ hm hu (clock p)).trans_eq ?_
  apply congrArg (· + ε * spanPrice p J w α)
  exact sum_congr rfl fun q hq => by simp only [clock_duration p hq]

theorem span_work (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hε : 0 ≤ ε) (hf : Blend u C ε)
    (hv : ∀ q ∈ gaps (sites Fin.val w),
      ‖chord V q - Blend.ray u (chord p q)‖ ≤ 2*ε*‖chord p q‖) :
    (∑ i, ⟪w i • J i,V i⟫) ≤ (∑ i, ⟪w i • J i,p i⟫) +
      ε * (3 * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w + spanPrice p J w α) := by
  have hp := span_charge hw ha hJ hm hf
  have ht := (abs_le.mp (gap_time hJ hf hε p)).1
  have hg := (gap_error hJ p V (fun q => u (log ‖chord p q‖)) (by positivity) hv).1
  rw [gap_sum hJ V,gap_sum hJ p]
  simp only [charge,chord] at hp ht hg
  linarith only [hp,ht,hg]

end UniqueCFT.Rigidity.Velocity.Circuit
end
