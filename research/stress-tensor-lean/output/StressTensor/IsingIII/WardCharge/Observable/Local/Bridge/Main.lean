module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Bridge.Fubini
public import StressTensor.IsingIII.WardCharge.Observable.Local.Bridge.Moving

/-! The two ordered tube boundaries in the real relative window.
The coefficient is evaluated at complex time before taking the limit,
and only its real-coordinate restriction enters the boundary test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Bridge

open Filter MeasureTheory OPE.Buffered.Tube
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open scoped Topology ContDiff

variable {n : ℕ} {Λ : Type*} {W : JointDistribution 2 Λ} {z : Position n}

/-- In either order, smearing the spatial displacement and then taking
the time boundary gives the original joint distribution with a relative test. -/
theorem window_limit (hS : JointSpectralSupport W) (l : Fin n → Λ) (a : Λ)
    (i : Fin n) (b : Bool) (hz : z ∈ forwardTube 2 n)
    {h : Current.Time} {η : Current.Space}
    (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η)
    {B : (Fin 3 → ℂ) → ℂ} (hB : ContDiff ℝ ∞ B)
    {G : Current.Test} (hG : ∀ w, G w = B (fun j => (w j : ℂ)) * Current.window h η w) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, h t • ∫ y : Fin 2 → ℝ,
      (η y : ℂ) * B ![(t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I, (y 0 : ℂ), (y 1 : ℂ)] *
        kernel W l a i z ((t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I) y)
      (𝓝[>] 0) (𝓝 (point (relative (Separation.branch W l a i b) b i G) z)) := by
  obtain ⟨g,hg,hc⟩ := moving_window b (Current.window_compact hh hη) hB hG
  have hlim := moving_limit (D := Separation.branch W l a i b) (joint_spectrum hS _ _) b i
    hg (hc.mono fun _ hε => hε.1) hz
  refine hlim.congr' ?_
  filter_upwards [hc, window_formula W l a i b hz hh hη hB.continuous] with ε he hf
  refine Eq.trans ?_ hf.2.2
  apply integral_congr_ae
  filter_upwards with w
  rw [he.2]

#check @window_limit
#print axioms window_limit

end StressTensor.IsingIII.WardCharge.Observable.Local.Bridge
end
