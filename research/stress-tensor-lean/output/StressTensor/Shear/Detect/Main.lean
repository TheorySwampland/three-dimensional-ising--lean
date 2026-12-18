module

public import StressTensor.Shear.Detect.Vanishing
public import StressTensor.Lower.Readout

/-!
Visibility of the tilted antipodal difference follows from one
separated Ward measurement.  No stress three-point formula or prior
fusion coefficient is assumed.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open UniqueCFT.Radial Fusion Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ τ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) {D : ShellData μ} {u : Space μ}
    {hm : Lower.Magnetic μ Δ} {w : ℝ → Ambient μ} {B : Lower.Insertion μ}

theorem visible_of_pair (ht : PairTest hm D τ) (hf : PairFrame hμ hcf.1 D)
    (hs : Sector hμ u) (hu : Mode hcf.1 3 u) {f g : RealTest}
    (he : Lower.Exterior 1 f g) (hn : ⟪u.val,hm.vector f g⟫ ≠ 0) :
    Visible hcf.1 D := by
  obtain ⟨f,g,hi,hx⟩ := inward hμ hcf hm he hn
  obtain ⟨x,hx,y,hy,hne,a,b,ha,hb,hn⟩ := extract hm hi hx
  by_contra hz
  exact hn (vanishing hcf ht hf hz hs hu hx hy hne ha hb)

theorem visible_of_reading (ht : PairTest hm D τ) (hf : PairFrame hμ hcf.1 D)
    (hw : LocalReading hμ w) (he : Exclusion hμ hcf.1)
    {f g : RealTest} (hfg : Lower.Exterior 1 f g) (hn : ⟪w 1,hm.vector f g⟫ ≠ 0) :
    Visible hcf.1 D := by
  refine visible_of_pair hcf ht hf ((hw.character 1 one_pos).on_shell hcf.1 1)
    (hw.mode hcf he one_pos) hfg ?_
  rw [sphere_reading hμ hcf hm (hw.supported 1 one_pos) hfg]
  exact hn

/-- A local separated Ward reading forces a nonzero projection of the
tilted magnetic difference at dimension three. -/
theorem visible (ht : PairTest hm D τ) (hf : PairFrame hμ hcf.1 D)
    (hw : LocalReading hμ w) (he : Exclusion hμ hcf.1)
    (hl : Lower.Linear B) (ho : Lower.ShearOrbit B w) (hr : Lower.Reads B) :
    Visible hcf.1 D := by
  obtain ⟨f,g,hfg,hn⟩ := Lower.unit_vector hm hl ho hr
  exact visible_of_reading hcf ht hf hw he hfg hn

end StressTensor.Shear.Detect
