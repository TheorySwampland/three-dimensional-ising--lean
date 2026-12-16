module

public import UniqueCFT.Entropy.Roll.LinearResult
public import UniqueCFT.Entropy.Collar.Short
import Mathlib.Tactic.Linarith

/-! One tilted motion charges an entire contact collar. The same
formula applies at the inner and outer ends after reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Real Metric MeasureTheory ArcLoop Geometry.Roll.Linear Geometry.Collar.Probe

variable {S : Finset Site → ℝ} {M N R r ψ ℓ y b δ : ℝ} {P : Set ℂ}

theorem linearCollar (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hn : 0 < N) (hg : r ≤ 2*R) (hp : ψ ∈ Icc 0 (π/2)) (i : Bool)
    (hv : Valid b δ) (g : Run r (slope b δ) ℓ) (hy : 4*ℓ ≤ y*r)
    (hw : Window P) (hd : Disjoint (Geometry.Roll.Linear.swept (N*r) (slope b δ) (N*ℓ) \
      closedBall 0 (N*r)) P)
    (hi : ∀ s ∈ Ioo 0 ℓ, ∀ z ∈ aligned i (axis b) (N*R+N*r) (N*(r-slope b δ*s)) ψ,
      z+((N*s:ℝ):ℂ) ∈ Geometry.Roll.Linear.swept (N*r) (slope b δ) (N*s) ∪ P) :
    b/16*(∫ s in (0:ℝ)..ℓ, ∫ φ in Ioc δ b, capSample S N (R+slope b δ*s)
      (r-slope b δ*s) (fun φ => if i then φ else π-φ) ψ φ) ≤
      Geometry.conditional (Geometry.planeReading S) (ball 0 (N*r))
        (Geometry.Roll.Linear.swept (N*r) (slope b δ) (N*ℓ)) P +
      π*(∫ s in (0:ℝ)..ℓ, N^2*(r-slope b δ*s)*Guard.remoteLoss S y (Geometry.Collar.Probe.margin b δ)
        (N*(r-slope b δ*s))) := by
  have hm : Measurable (fun φ : ℝ => if i then φ else π-φ) := by
    cases i
    · exact measurable_const.sub measurable_id
    exact measurable_id
  have hb : δ ≤ b := by linarith only [hv.cut.2,hv.width.1]
  have ht (φ : ℝ) (hφ : φ ∈ Ioc δ b) : φ ∈ Icc (0:ℝ) π :=
    ⟨(hv.cut.1.trans hφ.1).le, by linarith only [hφ.2,hv.width.2,two_le_pi]⟩
  refine g.samples (a := axis b)
    (A := fun s => aligned i (axis b) (N*R+N*r) (N*(r-slope b δ*s)) ψ)
    hs hn hg hp hv.margin_pos hy hw hd (fun _ _ => (window_aligned _ _ _ _ _).measurable) hi
    hm hb ?_ (fun _ hφ => hv.sector (Ioc_subset_Icc_self hφ))
    (fun _ hφ => hv.speed (Ioc_subset_Icc_self hφ)) ?_
  · intro φ hφ
    split
    · exact ht φ hφ
    exact ⟨sub_nonneg.mpr (ht φ hφ).2,sub_le_self _ (ht φ hφ).1⟩
  intro s hs' φ hφ
  have hj : axis b + φ - axis b ∈ Icc (0:ℝ) π := by
    rw [add_sub_cancel_left]
    exact ht φ hφ
  have he := aligned_root (g.scaled_gap hn hg (Ioo_subset_Icc_self hs')) hs hf hp hj i
  rwa [add_sub_cancel_left] at he

theorem shortCollar (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hn : 0 < N) (hg : r ≤ 2*R) (hg' : R ≤ 2*r) (hp : ψ ∈ Icc 0 (π/2))
    (i : Bool) (g : Short r b δ ℓ) (hy : 4*ℓ ≤ y*r) :
    b/16*(∫ s in (0:ℝ)..ℓ, ∫ φ in Ioc δ b, capSample S N (R+slope b δ*s)
      (r-slope b δ*s) (fun φ => if i then φ else π-φ) ψ φ) ≤
      Geometry.conditional (Geometry.planeReading S) (ball 0 (N*r))
        (Geometry.Roll.Linear.swept (N*r) (slope b δ) (N*ℓ)) (probe (N*r) b δ) +
      π*(∫ s in (0:ℝ)..ℓ, N^2*(r-slope b δ*s)*Guard.remoteLoss S y (Geometry.Collar.Probe.margin b δ)
        (N*(r-slope b δ*s))) :=
  linearCollar hs hf hn hg hp i g.toValid g.run hy (window_probe _ _ _)
    (g.scale hn).probe_separated (g.scaled_history hn hg hg' hp i)

end UniqueCFT.Entropy.Sweep.Roll
end
