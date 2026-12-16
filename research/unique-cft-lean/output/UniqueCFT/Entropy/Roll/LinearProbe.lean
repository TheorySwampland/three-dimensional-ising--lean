module

public import UniqueCFT.Entropy.Roll.LinearCollar
public import UniqueCFT.Entropy.Roll.LinearRotate
public import UniqueCFT.Entropy.Collar.Scale
public import UniqueCFT.Entropy.Collar.Wing
public import UniqueCFT.Entropy.Curve.Pair
import Mathlib.Tactic.Linarith

/-! The tilted working frame drops out of the terminal charge. Both
wings may be enlarged to the actual curved cuts, at the same scale
and with the full conditioning disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Real Metric Geometry.Collar Geometry.Collar.Probe ArcLoop

variable {S : Finset Site → ℝ} {M N R r ψ ℓ y b δ : ℝ} {U V : Set ℂ}

theorem probe_payment (hs : StripEntropy S M) (hn : 0 < N) (g : Short r b δ ℓ) :
    Geometry.conditional (Geometry.planeReading S) (ball 0 (N*r))
        (Geometry.Roll.Linear.swept (N*r) (slope b δ) (N*ℓ)) (probe (N*r) b δ) =
      Curve.reading S N (ball 0 r) (reserve r b δ \ closedBall 0 r) (crown r b δ ℓ) := by
  have ha := Geometry.Roll.Linear.window_swept (N*r) g.run.slope.1.le (N*ℓ)
  have hp := window_probe (N*r) b δ
  have hw := window_rotation hp (pole b δ)
  rw [rotate_probe] at hw
  have hq := ha.sdiff (window_closedBall 0 (N*r))
  have hx : Window (crown (N*r) b δ (N*ℓ)) := window_rotation hq (pole b δ)
  rw [strip_disk hs _ ha hp,swap_conditional,rotate_conditional S _ hp hq (pole b δ),
    rotate_probe,Curve.reading,magnify_disk hn,magnify_strip hn,magnify_reserve hn,
    magnify_crown hn]
  exact strip_disk hs _ hw hx

theorem probe_charge (hs : StripEntropy S M) (hn : 0 < N) (g : Short r b δ ℓ)
    (hu : Window U) (hv : Window V)
    (ha : reserve r b δ \ closedBall 0 r ⊆ U) (hb : U ⊆ Chart.rear r (8*b) 68)
    (hx : crown r b δ ℓ ⊆ V) (hy : V ⊆ Chart.front r (8*b) 68 (ℓ/r)) :
    Geometry.conditional (Geometry.planeReading S) (ball 0 (N*r))
        (Geometry.Roll.Linear.swept (N*r) (slope b δ) (N*ℓ)) (probe (N*r) b δ) ≤
      Curve.reading S N (ball 0 r) U V := by
  have hw := window_rotation (window_probe r b δ) (pole b δ)
  rw [rotate_probe] at hw
  have ht := Geometry.Roll.Linear.window_swept r g.run.slope.1.le ℓ
  have hk : Window (crown r b δ ℓ) :=
    window_rotation (ht.sdiff (window_closedBall 0 r)) (pole b δ)
  have hd : Disjoint U V := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have hg := Chart.gap_pos (hb hz).1
    linarith only [hg,(hb hz).2.2,(hy hz').2.2.1]
  rw [probe_payment hs hn g]
  exact Curve.reading_mono hs.submod hn (window_ball _ _)
    (hw.sdiff (window_closedBall _ _)) hk hu hv hd ha hx

theorem probeCollar (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hn : 0 < N) (hg : r ≤ 2*R) (hg' : R ≤ 2*r) (hp : ψ ∈ Icc 0 (π/2))
    (i : Bool) (g : Short r b δ ℓ) (hy : 4*ℓ ≤ y*r)
    (hu : Window U) (hv : Window V)
    (ha : reserve r b δ \ closedBall 0 r ⊆ U) (hb : U ⊆ Chart.rear r (8*b) 68)
    (hx : crown r b δ ℓ ⊆ V) (hy' : V ⊆ Chart.front r (8*b) 68 (ℓ/r)) :
    b/16*(∫ s in (0:ℝ)..ℓ, ∫ φ in Ioc δ b, capSample S N (R+slope b δ*s)
      (r-slope b δ*s) (fun φ => if i then φ else π-φ) ψ φ) ≤
      Curve.reading S N (ball 0 r) U V +
      π*(∫ s in (0:ℝ)..ℓ, N^2*(r-slope b δ*s)*Guard.remoteLoss S y
        (Geometry.Collar.Probe.margin b δ) (N*(r-slope b δ*s))) :=
  (shortCollar hs hf hn hg hg' hp i g hy).trans
    (add_le_add (probe_charge hs hn g hu hv ha hb hx hy') le_rfl)

end UniqueCFT.Entropy.Sweep.Roll
end
