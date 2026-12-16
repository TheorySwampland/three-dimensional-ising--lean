module

public import UniqueCFT.Conformal.Diamond.DilationAction
public import UniqueCFT.Conformal.Diamond.Rescaling

/-! One fixed profile suffices for the entire family of small windows.
The derivative of a boost or a dilation is transported by the same
weighted isometry as the initial vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (p : Profile) (K : Point 2 → Point 2 → GNS.space R)

/-- The generator readings at unit width. -/
def unitReading : Reading (GNS.space R) :=
  let x := GNS.one R p.test
  ⟨K, Complex.I • Domain.energy (scaleGroup hR hs) x, GNS.tangent R p.test,
    fun j => Complex.I • Domain.energy (boostGroup R j) x⟩

/-- Coordinate change of the measured modular derivative. -/
def widthReading (h : ℝ) : Reading (GNS.space R) :=
  (unitReading hR hs p K).rescale (changeWidth hR hs h).toLinearMap h

def profileWindow : ℝ → Window (GNS.space R) :=
  standardWindow hR hs p fun h => (widthReading hR hs p K h).K

theorem profileWindow_orbit : ProfileOrbit R p (profileWindow hR hs p K) Δ :=
  standardWindow_profileOrbit hR hs p _

theorem profileWindow_source {h : ℝ} (hh : 0 < h) :
    (profileWindow hR hs p K h).v = changeWidth hR hs h (GNS.one R p.test) :=
  (changeWidth_one hR hs hh p.test).symm

private theorem scale_pushScale {h : ℝ} (hh : 0 < h) (t : ℝ) (f : RealTest) :
    scaleTest Δ t (pushScale h f) = pushScale h (scaleTest Δ t f) := by
  ext x
  simp only [scaleTest_apply, pushScale_apply hh, smul_smul]
  rw [mul_comm h⁻¹ (Real.exp _)]
  ring

private theorem boost_pushScale {h : ℝ} (hh : 0 < h) (j : Fin 2) (t : ℝ) (f : RealTest) :
    boostTest j t (pushScale h f) = pushScale h (boostTest j t f) := by
  ext x
  rw [boostTest_apply, pushScale_apply hh, pushScale_apply hh, boostTest_apply, map_smul (boostEquiv j t).symm]

private theorem scale_generator {h : ℝ} (hh : 0 < h) :
    Complex.I • Domain.energy (scaleGroup hR hs) (GNS.one R (pushScale h p.test)) =
      changeWidth hR hs h (Complex.I • Domain.energy (scaleGroup hR hs) (GNS.one R p.test)) := by
  have ha := Domain.hasDerivAt_energy _ (scale_mem hR hs (pushScale_compact hh p.compact))
  have hb := (changeWidth hR hs h).hasFDerivAt.comp_hasDerivAt 0
    (Domain.hasDerivAt_energy _ (scale_mem hR hs p.compact))
  simp only [Function.comp_def, scaleGroup_one, changeWidth_one hR hs hh,
    scale_pushScale hh] at ha hb
  exact ha.unique hb

private theorem boost_generator {h : ℝ} (hh : 0 < h) (j : Fin 2) :
    Complex.I • Domain.energy (boostGroup R j) (GNS.one R (pushScale h p.test)) =
      changeWidth hR hs h (Complex.I • Domain.energy (boostGroup R j) (GNS.one R p.test)) := by
  have ha := Domain.hasDerivAt_energy _ (boost_mem R j (pushScale_compact hh p.compact))
  have hb := (changeWidth hR hs h).hasFDerivAt.comp_hasDerivAt 0
    (Domain.hasDerivAt_energy _ (boost_mem R j p.compact))
  simp only [Function.comp_def, boostGroup_one, changeWidth_one hR hs hh,
    boost_pushScale hh] at ha hb
  exact ha.unique hb

theorem profileWindow_reading {h : ℝ} (hh : 0 < h) :
    (profileWindow hR hs p K h).r = widthReading hR hs p K h := by
  have ht : GNS.tangent R (pushScale h p.test) =
      h⁻¹ • (changeWidth hR hs h).toLinearMap.comp (GNS.tangent R p.test) :=
    LinearMap.ext fun v => changeWidth_tangent hR hs hh v p.test
  simp only [profileWindow, standardWindow, gnsWindow, widthReading, Reading.rescale,
    unitReading, scale_generator hR hs p hh, boost_generator hR hs p hh, ht]
  rfl

end UniqueCFT.Diamond
end
