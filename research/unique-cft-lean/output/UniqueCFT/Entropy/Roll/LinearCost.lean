module

public import UniqueCFT.Entropy.Roll.LinearNormalize

/-! The extra closed initial disk in the fixed probe has no charge.
The terminal CMI is exactly the normalized curve reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Metric Geometry Geometry.Roll

variable {S : Finset Site → ℝ} {N M r x d ψ κ : ℝ} {U V : Set ℂ}

theorem erase_disk (hs : StripEntropy S M) (r : ℝ) (hu : Window U) (hv : Window V) :
    conditional (planeReading S) (ball 0 r) U (closedBall 0 r ∪ V) =
      conditional (planeReading S) (ball 0 r) U V := by
  rw [swap_conditional,swap_conditional S _ U V,
    strip_disk hs r ((window_closedBall _ _).union hv) hu,strip_disk hs r hv hu]
  have he : (closedBall 0 r ∪ V) \ closedBall 0 r = V \ closedBall 0 r := by
    ext z
    simp only [mem_sdiff,mem_union]
    tauto
  rw [he]

theorem normalized_payment (hs : StripEntropy S M) (hn : 0 < N) (hr : 0 < r)
    (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (hk : 0 ≤ κ) (ℓ ψ : ℝ) :
    conditional (planeReading S) (ball 0 (N*r)) (Geometry.Roll.Linear.swept (N*r) κ (N*ℓ))
        (magnify (N*r) (extendedRear x d ψ)) =
      Curve.reading S (N*r) (ball 0 1) (linear κ (ℓ/r)) (g x '' rear d ψ) := by
  have hN := mul_pos hn hr
  have hw := extend_window hd hx ψ
  have hu : Window (linearSweep κ (ℓ/r)) := Geometry.Roll.Linear.window_swept 1 hk _
  have he : magnify (N*r) (extendedRear x d ψ) =
      closedBall 0 (N*r) ∪ magnify (N*r) (g x '' rear d ψ) := by
    rw [extendedRear,magnify,image_union,Metric.smul_image_closedBall hN.ne',
      smul_zero,Real.norm_eq_abs,abs_of_pos hN,mul_one]
    rfl
  rw [he,← magnify_linear hn hr,erase_disk hs _ (hu.magnify hN) (hw.magnify hN)]
  exact rescale_conditional hs hN hu hw

end UniqueCFT.Entropy.Sweep.Roll
end
