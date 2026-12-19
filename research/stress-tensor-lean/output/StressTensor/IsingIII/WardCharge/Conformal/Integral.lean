module

public import StressTensor.IsingIII.WardCharge.Conformal.Basic
import StressTensor.Conservation.Inversion.Kernel
import UniqueCFT.Conformal.Flow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The charge depends continuously on all spectator positions while the
closed strain support stays separated. The compact set is fixed, even
when stress and magnetic points move simultaneously. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology
open Conservation.Inversion (component first_apply first_expansion)

variable {k m : ℕ} {K : MixedKernel} {g : Generator} {χ : RealTest}
    {x : Config 2 k} {y : Config 2 m} {u : Point 2}

private theorem positions_continuous :
    Continuous (fun z : (Config 2 k × Config 2 m) × Point 2 =>
      ((Fin.cons z.2 z.1.1 : Config 2 (k + 1)), z.1.2)) :=
  (continuous_snd.finCons (A := fun _ : Fin (k + 1) => Point 2) continuous_fst.fst).prodMk
    continuous_fst.snd

private theorem separated_nhds (hs : IsSeparated (Fin.cons u x) y) :
    ∀ᶠ z : (Config 2 k × Config 2 m) × Point 2 in 𝓝 ((x, y), u),
      IsSeparated (Fin.cons z.2 z.1.1) z.1.2 :=
  ((Fin.continuous_append _ _).comp positions_continuous).tendsto ((x, y), u)
    ((UniqueCFT.isOpen_distinct_config _).mem_nhds hs)

/-- The same neighborhood of the background works over the whole window. -/
theorem window_joint_nhds (hc : IsTensorTest (strainWindow g χ))
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) y) :
    ∀ᶠ z : Config 2 k × Config 2 m in 𝓝 (x, y),
      ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u z.1) z.2 :=
  hc.1.isCompact.eventually_forall_of_forall_eventually fun u hu => separated_nhds (hw u hu)

theorem window_nhds (hc : IsTensorTest (strainWindow g χ))
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) y) :
    ∀ᶠ z in 𝓝 y, ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) z :=
  ((continuous_const (y := x) |>.prodMk continuous_id).tendsto y).eventually
    (window_joint_nhds hc hw)

theorem integrand_zero (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (hu : u ∉ tsupport (strainWindow g χ)) :
    integrand K x y A g χ u = 0 :=
  (K (k+1) m (Fin.cons u x) y).map_coord_zero 0
    (show strainWindow g χ u = 0 from image_eq_zero_of_notMem_tsupport hu)

/-- The varying polarization is read through nine fixed matrix components.
Off the closed support the integrand is locally zero, including collisions. -/
theorem integrand_joint (hK : IsSmoothOffDiagonal K) (hc : IsTensorTest (strainWindow g χ))
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) y)
    (A : Fin k → Tensor) (u : Point 2) :
    ContinuousAt (fun z : (Config 2 k × Config 2 m) × Point 2 =>
      integrand K z.1.1 z.1.2 A g χ z.2) ((x, y), u) := by
  by_cases hu : u ∈ tsupport (strainWindow g χ)
  · have h := hw u hu
    have hcomp (i j : Fin 3) : ContinuousAt (fun z : (Config 2 k × Config 2 m) × Point 2 =>
        component K z.1.1 z.1.2 A i j z.2) ((x, y), u) :=
      ((hK (k+1) m (Fin.cons (Matrix.single i j 1) A)).continuousOn (Fin.cons u x, y) h).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨positions_continuous.tendsto ((x, y), u), separated_nhds h⟩)
    simp only [integrand, ← first_apply, first_expansion, ContinuousAt]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (((hc.2.2 i j).continuous.comp continuous_snd).tendsto ((x, y), u)).mul (hcomp i j)
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto ((x, y), u))
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hu)] with z hz
    exact integrand_zero _ _ _ _ hz

theorem integrand_integrable (hK : IsSmoothOffDiagonal K)
    (hc : IsTensorTest (strainWindow g χ))
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) y)
    (A : Fin k → Tensor) : Integrable (integrand K x y A g χ) volume := by
  have hcont : Continuous (integrand K x y A g χ) :=
    continuous_iff_continuousAt.mpr fun u => (integrand_joint hK hc hw A u).comp
      (f := fun u => ((x,y),u)) (continuous_const.prodMk continuous_id).continuousAt
  exact hcont.integrable_of_hasCompactSupport
    (hc.1.mono' fun _ hu => by_contra fun hn => hu (integrand_zero _ _ _ _ hn))

/-- Joint continuity in the mixed configuration at fixed polarizations. -/
theorem charge_joint (hK : IsSmoothOffDiagonal K) (hc : IsTensorTest (strainWindow g χ))
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) y)
    (A : Fin k → Tensor) :
    ContinuousAt (fun z : Config 2 k × Config 2 m => charge K z.1 z.2 A g χ) (x, y) := by
  let S := {z : Config 2 k × Config 2 m |
    ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u z.1) z.2}
  have hS : S ∈ 𝓝 (x, y) := window_joint_nhds hc hw
  refine (continuousOn_integral_of_compact_support (μ := volume)
    (f := fun z : Config 2 k × Config 2 m => integrand K z.1 z.2 A g χ)
    hc.1.isCompact ?_ (fun _ _ _ hu => integrand_zero _ _ _ _ hu)).continuousAt hS
  exact fun z hz => (integrand_joint hK hc hz.1 A z.2).continuousWithinAt

theorem charge_continuousAt (hK : IsSmoothOffDiagonal K) (hc : IsTensorTest (strainWindow g χ))
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) y)
    (A : Fin k → Tensor) :
    ContinuousAt (fun z => charge K x z A g χ) y :=
  (charge_joint hK hc hw A).comp (f := fun z => (x, z))
    (continuous_const.prodMk continuous_id).continuousAt

end StressTensor.IsingIII.WardCharge.Conformal
end
