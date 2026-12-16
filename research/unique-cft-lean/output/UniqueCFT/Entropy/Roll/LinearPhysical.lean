module

public import UniqueCFT.Entropy.Roll.LinearResult
public import UniqueCFT.Entropy.Collar.TrailRoot
import Mathlib.Tactic.Linarith

/-! Upper bound for the physical interior arc. Its angular cutoff
stays fixed as the root travels and the radius decreases. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Real Metric MeasureTheory ArcLoop Geometry.Roll.Linear

variable {S : Finset Site → ℝ} {M N R r ψ ℓ κ β η y φ : ℝ} {P : Set ℂ}

private theorem interior_sin (hb : β ∈ Ioo 0 π) (hφ : φ ∈ Ioc (β/2) (π-β/2)) :
    sin (β/2) ≤ sin φ := by
  have hh : -(π/2) ≤ β/2 := by linarith only [hb.1,pi_pos]
  rcases le_total φ (π/2) with he|he
  · exact sin_le_sin_of_le_of_le_pi_div_two hh he hφ.1.le
  rw [← sin_pi_sub φ]
  exact sin_le_sin_of_le_of_le_pi_div_two hh (by linarith only [he]) (by linarith only [hφ.2])

theorem linearPhysical (hs : StripEntropy S M) (hn : 0 < N) (g : Run r κ ℓ)
    (hg : r ≤ 2*R) (hp : ψ ∈ Icc 0 (π/2)) (hβ : β ∈ Ioo 0 π)
    (ha : 0 < η) (he : κ+η < sin (β/2)) (hy : 4*ℓ ≤ y*r)
    (hw : Window P)
    (hd : Disjoint (Geometry.Roll.Linear.swept (N*r) κ (N*ℓ) \ closedBall 0 (N*r)) P)
    (hi : ∀ s ∈ Ioo 0 ℓ, ∀ z ∈ trail true (N*R+N*r) (N*(r-κ*s)) ψ,
      z+((N*s:ℝ):ℂ) ∈ Geometry.Roll.Linear.swept (N*r) κ (N*s) ∪ P) :
    (1-κ/sin (β/2))*(∫ s in (0:ℝ)..ℓ, interior S N (R+κ*s) (r-κ*s) ψ β) ≤
      Geometry.conditional (Geometry.planeReading S) (ball 0 (N*r))
        (Geometry.Roll.Linear.swept (N*r) κ (N*ℓ)) P +
      π*(∫ s in (0:ℝ)..ℓ, N^2*(r-κ*s)*Guard.remoteLoss S y η (N*(r-κ*s))) := by
  have hb : β/2 ≤ π-β/2 := by linarith only [hβ.2]
  have ht (φ : ℝ) (hφ : φ ∈ Ioc (β/2) (π-β/2)) : φ ∈ Ioo (0:ℝ) π :=
    ⟨by linarith only [hφ.1,hβ.1],by linarith only [hφ.2,hβ.1]⟩
  refine g.samples (a := 0) (f := id) (A := fun s => trail true (N*R+N*r) (N*(r-κ*s)) ψ)
    hs hn hg hp ha hy hw hd (fun _ _ => (window_trail _ _ _ _).measurable) hi
    measurable_id hb (fun φ hφ => Ioo_subset_Icc_self (ht φ hφ)) ?_ ?_ ?_
  · intro φ hφ
    rw [zero_add]
    exact ⟨ht φ hφ,he.trans_le (interior_sin hβ hφ)⟩
  · intro φ hφ
    have hu := (add_pos g.slope.1 ha).trans he
    have hv := mul_le_mul_of_nonneg_left (interior_sin hβ hφ) (div_nonneg g.slope.1.le hu.le)
    rw [div_mul_cancel₀ _ hu.ne'] at hv
    rw [zero_add]
    linarith only [hv]
  intro s hs' φ hφ
  rw [zero_add,id_eq]
  exact (angular_trail_true (g.scaled_gap hn hg (Ioo_subset_Icc_self hs')) hs hp
    (Ioo_subset_Icc_self (ht φ hφ))).symm

end UniqueCFT.Entropy.Sweep.Roll
end
