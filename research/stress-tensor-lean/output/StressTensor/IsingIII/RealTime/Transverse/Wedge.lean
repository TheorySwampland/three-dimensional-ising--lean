module

public import StressTensor.IsingIII.RealTime.Transverse.Geometry
public import StressTensor.IsingIII.RealTime.Transverse.Window
public import StressTensor.IsingIII.RealTime.Band.Plane

/-! Each generator of the opposite magnetic wedge determines a single
pair of half-plane cores and one time margin on the whole compact support.
The same cores and margin work for all tensor entries and all positive
endpoint heat times. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Planar Wick.Locality
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join planar lift_planar)
open scoped InnerProductSpace ComplexConjugate Topology

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p)
    {S : Set (Point 2)} {e : Circle} {b : Point 2} {δ : ℝ}
    {X : GNS.space R →L[ℂ] GNS.space R}

theorem wedge_generator (hc : IsCompact S) (hk : S ⊆ Schur.region e b)
    (hX : X ∈ M.generator (tangent h p ha) δ (Schur.opposite e b)) :
    ∃ (s : ℝ) (B : GNS.space R →L[ℂ] GNS.space R) (g L P : ℝ),
      0 < g ∧ IsSelfAdjoint B ∧ X = (evolution R).U s * B * (evolution R).U (-s) ∧
      ∀ (t : ℝ) (y : Place), join t y ∈ S →
        ∃ d : ℝ, |t-s| + g < d ∧ ∀ (i j : Fin 3) (ξ η : GNS.space R),
          Band.halfReading M (tangent h p ha) (-(normal e)) L ξ →
          Band.halfReading M (tangent h p ha) (normal e) P η →
          ∀ H K : ℝ, ∀ hH : 0 < H, 0 < K → ∃ F : ℂ → ℂ,
            Glued D M y i j B ξ η hH K d F := by
  obtain ⟨s,o,ρ,hρ,_,hd,_,⟨m,hm,hl,rfl⟩,rfl⟩ := hX
  obtain ⟨g,L,P,hg,hP,hs⟩ := separation hc hk hρ hd
  let B := M.planeOp (tangent h p ha) 0 hm.op
  refine ⟨s,B,g,L,P,hg,?_,?_,?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact plane_symmetric M _ hm x v
  · unfold B Unit.Model.planeOp
    rw [neg_zero, (Edge.clock R).zero, one_mul, mul_one]
  intro t y hy
  obtain ⟨α,β,hy',hL,hβ,hg'⟩ := hs t y hy
  refine ⟨β-α,hg',?_⟩
  intro i j ξ η hξ hη H K hH hK
  have hp : 0 < β-α := (add_pos_of_nonneg_of_pos (abs_nonneg _) hg).trans hg'
  apply exists_glued D M (normal e) y i j hH hK hg hp hy' _ _ hm
  · exact hl.mono (localGerm_mono fun z hz => by
      change β+g < height (normal e) z
      rw [hβ]
      exact hP z hz)
  · have he : {z : ℂ | L < height (-(normal e)) z} ⊆
        {z : ℂ | -(α-g) < height (-(normal e)) z} :=
      fun _ hz => hL.trans_lt hz
    exact complex_lpMeas_le (lpMeas_mono _ (localGerm_mono he)) hξ.1
  · rw [hβ]
    exact hη.1

end StressTensor.IsingIII.RealTime.Transverse
end
