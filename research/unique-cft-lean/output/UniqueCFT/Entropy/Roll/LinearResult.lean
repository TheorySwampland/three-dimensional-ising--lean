module

public import UniqueCFT.Entropy.Roll.LinearTest

/-! Physical angular tests of a straight shrinking sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear.Run

open Set Real MeasureTheory Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open UniqueCFT.Entropy.Sweep.Roll.Guard ArcLoop

variable {R r κ h η y N M a L B ψ c : ℝ} {A : ℝ → Set ℂ} {W : Set ℂ}
  {S : Finset Site → ℝ} {f : ℝ → ℝ}

theorem samples (g : Run r κ h) (hs : StripEntropy S M) (hn : 0 < N) (hg : r ≤ 2*R)
    (hp : ψ ∈ Icc 0 (π/2)) (hη : 0 < η) (hy : 4*h ≤ y*r)
    (hw : Window W) (hd : Disjoint (swept (N*r) κ (N*h) \ closedBall 0 (N*r)) W)
    (ha : ∀ s ∈ Ioo 0 h, MeasurableSet (A s))
    (hi : ∀ s ∈ Ioo 0 h, ∀ z ∈ A s, z+((N*s:ℝ):ℂ) ∈ swept (N*r) κ (N*s) ∪ W)
    (hf : Measurable f) (hL : L ≤ B)
    (hu : ∀ φ ∈ Ioc L B, f φ ∈ Icc 0 π)
    (hT : ∀ φ ∈ Ioc L B, a+φ ∈ sector κ η)
    (hv : ∀ φ ∈ Ioc L B, c*sin φ ≤ sin (a+φ)-κ)
    (hr : ∀ s ∈ Ioo 0 h, ∀ φ ∈ Ioc L B, rootCost S (A s) (capPoint (N*live r κ s) 0 (a+φ)) =
      angular S (N*R+N*r) (N*live r κ s) ψ (f φ)) :
    c*(∫ s in (0:ℝ)..h, ∫ φ in Ioc L B, capSample S N (R+κ*s) (live r κ s) f ψ φ) ≤
      conditional (planeReading S) (ball 0 (N*r)) (swept (N*r) κ (N*h)) W +
      π*(∫ s in (0:ℝ)..h, N^2*live r κ s*remoteLoss S y η (N*live r κ s)) := by
  have hj := (g.sample_integrable hs hf N R ψ L B).const_mul c
  rw [← intervalIntegral.integral_const_mul]
  exact g.control hs hn hη hw hd hj fun s ht =>
    g.cap_test hs hn hg hp ht hη hy hw hd (ha _ ht) (hi _ ht) hf hL hu hT hv (hr _ ht)

end UniqueCFT.Geometry.Roll.Linear.Run
end
