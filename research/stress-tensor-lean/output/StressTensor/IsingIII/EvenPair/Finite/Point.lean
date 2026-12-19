module

public import StressTensor.IsingIII.EvenPair.Finite.Vacuum
public import StressTensor.IsingIII.EvenPair.Finite.Limit
public import StressTensor.IsingIII.EvenPair.Point.Symmetry
import IsingI.Auxiliary

/-! Application to the actual magnetic plane. A centered detector for
the shrinking windows detects the projection of the limiting point wave.
The four-point construction also supplies off-diagonal continuity and
exchange of the endpoints. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Finite

open Filter UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology InnerProductSpace ComplexConjugate

open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (P : GNS.space R →L[ℂ] GNS.space R)

/-- Only one positive time with a nonzero centered pairing is used. -/
theorem detect_point (hself : IsSelfAdjoint P) (hn : Nonzero M hμ F P)
    (x y : Plane.Place) (hxy : x ≠ y) :
    ∃ (t : ℝ) (ξ : GNS.space R), 0 < t ∧ ⟪ξ,GNS.vacuum R⟫_ℂ = 0 ∧
      ⟪ξ,P (Point.point M hμ F t x y)⟫_ℂ ≠ 0 := by
  obtain ⟨ξ,t,ht,hξ,hc,hne⟩ := hn x y hxy
    (fun n => Point.single M hμ F (Point.window y n))
    (fun n => Point.pair M hμ F (Point.window x n) (Point.window y n))
    (fun n => Point.pair_first M hμ F (Point.window y n))
    (fun n => Point.pair_second M hμ F (Point.window x n) (Point.window y n))
  refine ⟨t,ξ,ht,hc,fun he => hne ?_⟩
  rw [← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself).apply_clm, hξ] at he
  simpa only [he] using (tendsto_const_nhds (x := ξ)).inner (𝕜 := ℂ)
    (Point.point_limit M hμ F ht hxy)

variable {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

theorem fixed_point (S : Plane.Place → K →ₗ[ℝ] (ℝ → GNS.space R)) (w : ℝ → ℝ)
    (hself : IsSelfAdjoint P) (hid : ∀ v, P (P v) = P v)
    (hfix : P (GNS.vacuum R) = GNS.vacuum R) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hn : Nonzero M hμ F P)
    (hcenter : ∀ x b t, 0 < t → ⟪GNS.vacuum R,S x b t⟫_ℂ = 0)
    (hd : ∀ x b, Decays w (S x b) (S x b) → ∀ t, 0 < t → S x b t = 0)
    (hSS : ∀ x y, x ≠ y → ∀ b c, Decays w (S x b) (S y c))
    (hYS : ∀ x y, x ≠ y → ∀ z b,
      Decays w (fun t => Point.point M hμ F t x y) (S z b))
    (hYY : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → Decays w
      (fun t => Point.point M hμ F t x y) (fun t => Point.point M hμ F t x z))
    (hdec : ∀ x y, x ≠ y → ∃ (a : ℂ) (b c : K) (d : ℂ), ∀ t, 0 < t →
      P (Point.point M hμ F t x y) =
        a • Point.point M hμ F t x y + S x b t + S y c t + d • GNS.vacuum R)
    (x y : Plane.Place) (hxy : x ≠ y) (t : ℝ) (ht : 0 < t) :
    P (Point.point M hμ F t x y) = Point.point M hμ F t x y := by
  refine fixed_vacuum P (fun u v d => Point.point M hμ F d u v) S w (GNS.vacuum R)
    hself hid (GNS.vacuum_normalized R) hfix hw (fun _ => Point.continuousOn_point M hμ F)
    (fun _ _ huv _ hd => Point.point_symm M hμ F hd huv) (detect_point M hμ F P hself hn)
    ?_ hcenter hd hSS hYS hYY hdec x y hxy t ht
  intro u v huv d hd'
  obtain ⟨L,hL⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a _ hμ
  exact (Point.vacuum_point M hμ F hL hd' huv).trans
    (Point.vacuum_point M hμ F hL one_pos huv).symm

#check @detect_point
#print axioms detect_point
#check @fixed_point
#print axioms fixed_point

end StressTensor.IsingIII.EvenPair.Finite
end
