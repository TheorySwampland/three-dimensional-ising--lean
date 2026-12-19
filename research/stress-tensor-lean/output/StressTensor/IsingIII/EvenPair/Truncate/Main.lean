module

public import StressTensor.IsingIII.EvenPair.Truncate.Decay

/-! The two bounded disk operators converge in their joint action on
the vacuum before any heat regularization. No separation of the two
windows is needed for the truncation estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Truncate

open Filter MeasureTheory Metric UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le
open UniqueCFT.Coupling UniqueCFT.Entropy.Planar

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {K : CorrelationKernel}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

theorem pair_error_sq (X Y : Plane.Place) (n : ℕ) :
    let f := F.limit hμ (Point.window X n)
    let g := F.limit hμ (Point.window Y n)
    let b := Plane.logHeight K (HeatField.scale n)
    ‖operator M hμ F hK X n (operator M hμ F hK Y n (GNS.vacuum R)) -
      Point.pair M hμ F (Point.window X n) (Point.window Y n)‖^2 =
      ∫ ω, |Modular.truncate b (f ω) * Modular.truncate b (g ω) - f ω * g ω|^2
        ∂(Probe.law μ p).toMeasure := by
  intro f g b
  let v := operator M hμ F hK Y n (GNS.vacuum R)
  let u := Point.pair M hμ F (Point.window X n) (Point.window Y n)
  have h₁ := operator_ae M hμ F hK Y n (GNS.vacuum R)
  have h₂ := operator_ae M hμ F hK X n v
  have h₃ := Point.pair_first M hμ F (Point.window Y n)
  have h₄ := Point.pair_second M hμ F (Point.window X n) (Point.window Y n)
  rw [M.identification_vacuum] at h₁ h₃
  unfold Plane.Product at h₃ h₄
  rw [← (M.identification hμ).norm_map, map_sub]
  change ‖(M.identification hμ (operator M hμ F hK X n v)).val -
    (M.identification hμ u).val‖^2 = _
  rw [Plane.norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (M.identification hμ (operator M hμ F hK X n v)).val
    (M.identification hμ u).val, h₁, h₂, h₃, h₄, vacuum_ae globalGerm (Probe.law μ p).toMeasure]
    with ω hsub ha hb hc hd hv
  rw [hsub, Pi.sub_apply, hb]
  unfold v u
  rw [ha, hd, hc, hv, Complex.real_smul, Complex.real_smul, mul_one, mul_one,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

theorem pair_convergence (X Y : Plane.Place) :
    Tendsto (fun n => ‖operator M hμ F hK X n (operator M hμ F hK Y n (GNS.vacuum R)) -
      Point.pair M hμ F (Point.window X n) (Point.window Y n)‖) atTop (𝓝 0) := by
  obtain ⟨r, hr, h⟩ := cost_decay M hμ F hK
  have ht := ((h X).add (h Y)).sqrt
  rw [add_zero, Real.sqrt_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  apply Real.le_sqrt_of_sq_le
  rw [pair_error_sq M hμ F hK X Y n]
  have hx := (cost_bound M hμ F hK (r n) X n).1
  have hy := (cost_bound M hμ F hK (r n) Y n).1
  rw [← integral_add hx hy]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hx.add hy)
    (Eventually.of_forall fun _ => product_error (Plane.logHeight_nonneg K _) (hr n) _ _)

include hK in
theorem exists_pair (D : Records (Probe.law μ p)) (X Y : Plane.Place) :
    ∃ A B : ℕ → GNS.space R →L[ℂ] GNS.space R,
      (∀ n, A n ∈ planeNet M hμ D (ball (Plane.planar X) (3 * HeatField.scale n))) ∧
      (∀ n, B n ∈ planeNet M hμ D (ball (Plane.planar Y) (3 * HeatField.scale n))) ∧
      (∀ n, ‖A n‖ ≤ Plane.logHeight K (HeatField.scale n)) ∧
      (∀ n, ‖B n‖ ≤ Plane.logHeight K (HeatField.scale n)) ∧
      Tendsto (fun n => ‖A n (B n (GNS.vacuum R)) -
        Point.pair M hμ F (Point.window X n) (Point.window Y n)‖) atTop (𝓝 0) :=
  ⟨operator M hμ F hK X, operator M hμ F hK Y, operator_mem M hμ F hK D X,
    operator_mem M hμ F hK D Y, operator_norm M hμ F hK X, operator_norm M hμ F hK Y,
    pair_convergence M hμ F hK X Y⟩

#check @pair_error_sq
#print axioms pair_error_sq
#check @pair_convergence
#print axioms pair_convergence
#check @exists_pair
#print axioms exists_pair

end StressTensor.IsingIII.EvenPair.Truncate
end
