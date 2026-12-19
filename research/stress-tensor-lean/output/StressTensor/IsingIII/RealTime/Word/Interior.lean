module

public import StressTensor.IsingIII.RealTime.Word.Heat
public import StressTensor.IsingIII.RealTime.Tube.Regular

/-! A smeared field at a positive complex spacetime displacement. At
every interior point one can remove a fixed positive heat step on a
whole neighborhood. This proves operator norm holomorphy with values
in each energy graph. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.PointMatrix

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} (A : PointMatrix R) (f : 𝓢(Point 2, ℂ))
    {ε : ℝ} {z : Tube.PointC}

theorem smooth_heated (hε : 0 < ε) (x : GNS.space R) : Smooth R (A.heated f hε x) :=
  A.smooth f (smooth_heat (spectrum R) hε x)

def heatedPower (hε : 0 < ε) (k : ℕ) : GNS.space R →L[ℂ] GNS.space R :=
  LinearMap.mkContinuous
    { toFun := fun x => Tube.power R k (A.heated f hε x)
      map_add' := fun x y => by
        rw [map_add, Tube.power_add R (A.smooth_heated f hε x) (A.smooth_heated f hε y)]
      map_smul' := fun c x => by
        rw [map_smul, RingHom.id_apply, Tube.power_smul R (A.smooth_heated f hε x)] }
    (A.constant k * Oscillation.testSize (k+5) f * (1 + (((k+3 : ℕ) : ℝ)+1) / ε)^(k+3))
    (A.heated_graph f hε k)

theorem heatedPower_apply (hε : 0 < ε) (k : ℕ) (x : GNS.space R) :
    A.heatedPower f hε k x = Tube.power R k (A.field f ((timeHeat R).T ε x)) := rfl

/-- A bounded graph coordinate of the interior field. The value outside
the open tube is unused. -/
def tubePower (k : ℕ) (z : Tube.PointC) : GNS.space R →L[ℂ] GNS.space R := by
  classical
  exact if hz : z ∈ Tube.region then
    (A.heatedPower f (Tube.margin hz).choose_spec.1 k).comp
      (Tube.Z R (z - Tube.timeAxis (vertical (Tube.margin hz).choose)))
  else 0

theorem tubePower_apply (hz : z ∈ Tube.region) (k : ℕ) (x : GNS.space R) :
    A.tubePower f k z x = Tube.power R k (A.field f (Tube.Z R z x)) := by
  rw [tubePower, dite_eq_left hz, ContinuousLinearMap.comp_apply, heatedPower_apply,
    Tube.Z_factor R (Tube.margin hz).choose_spec.1.le
      (Tube.region_closed (Tube.margin hz).choose_spec.2)]

theorem tubePower_factor (hε : 0 < ε)
    (hz : z - Tube.timeAxis (vertical ε) ∈ Tube.closed) (k : ℕ) :
    A.tubePower f k z = (A.heatedPower f hε k).comp
      (Tube.Z R (z - Tube.timeAxis (vertical ε))) := by
  have hi := Tube.region_add (Tube.heat_region hε) hz
  rw [add_sub_cancel] at hi
  ext x
  rw [tubePower_apply A f hi, Tube.Z_factor R hε.le hz,
    ContinuousLinearMap.comp_apply, heatedPower_apply]

theorem tubePower_norm (hε : 0 < ε)
    (hz : z - Tube.timeAxis (vertical ε) ∈ Tube.closed) (k : ℕ) :
    ‖A.tubePower f k z‖ ≤ A.constant k * Oscillation.testSize (k+5) f *
      (1 + (((k+3 : ℕ) : ℝ)+1) / ε)^(k+3) := by
  have hn := mul_nonneg (A.constant_nonneg k) (Oscillation.testSize_nonneg (k+5) f)
  have hp : 0 ≤ (1 + (((k+3 : ℕ) : ℝ)+1) / ε)^(k+3) := by positivity
  rw [A.tubePower_factor f hε hz]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn hp) fun x => ?_
  rw [ContinuousLinearMap.comp_apply, heatedPower_apply]
  exact (A.heated_graph f hε k _).trans
    (mul_le_mul_of_nonneg_left (Tube.norm_Z R hz x) (mul_nonneg hn hp))

theorem differentiableAt_tubePower (hz : z ∈ Tube.region) (k : ℕ) :
    DifferentiableAt ℂ (A.tubePower f k) z := by
  obtain ⟨δ, hd, hs⟩ := Tube.margin hz
  let q := Tube.timeAxis (vertical δ)
  have hf : DifferentiableAt ℂ (fun w => w - q) z :=
    (differentiable_id (𝕜 := ℂ) z).sub_const q
  have hm := (Tube.differentiableAt_Z R hs).comp z hf
  refine ((differentiableAt_const (𝕜 := ℂ) (x := z) (A.heatedPower f hd k)).clm_comp hm
    ).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (Tube.region_open.mem_nhds hs)] with w hw
  exact A.tubePower_factor f hd (z := w) (Tube.region_closed hw) k

theorem differentiable_tubePower (k : ℕ) :
    DifferentiableOn ℂ (A.tubePower f k) Tube.region :=
  fun _ hz => (A.differentiableAt_tubePower f hz k).differentiableWithinAt

theorem differentiable_field_moving {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {s : Set D} {w : D → Tube.PointC} {v : D → GNS.space R}
    (hw : DifferentiableOn ℂ w s) (hm : Set.MapsTo w s Tube.region)
    (hv : DifferentiableOn ℂ v s) (k : ℕ) :
    DifferentiableOn ℂ (fun i => Tube.power R k (A.field f (Tube.Z R (w i) (v i)))) s := by
  refine (((A.differentiable_tubePower f k).comp hw hm).clm_apply hv).congr fun i hi => ?_
  exact (A.tubePower_apply f (hm hi) k _).symm

end StressTensor.IsingIII.RealTime.PointMatrix
end
