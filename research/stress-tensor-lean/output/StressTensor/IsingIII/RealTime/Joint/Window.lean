module

public import StressTensor.IsingIII.RealTime.Joint.Magnetic

/-! A compact complex tensor window has one graph on the smooth
domain. The same averaged generators work for every component at once.
Taking the closure after summation yields affiliation for the full
window, even when the nine tests are independent. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

open QFTInfra.WightmanAxiom (IsAffiliated)
open scoped ContDiff

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (F : Index → 𝓢(Point 2, ℂ))

def windowBlock (m n : ℕ) : GNS.space R →L[ℂ] GNS.space R :=
  ∑ a : Index, (D.matrix M a.1 a.2).smear (F a) m n

def windowSize (N : ℕ) :=
  ∑ a : Index, (D.matrix M a.1 a.2).size (F a) N

theorem window_controlled :
    Schur.Controlled (evolution R) (D.windowBlock M F) (D.windowSize M F) where
  nonneg N := Finset.sum_nonneg fun a _ =>
    ((D.matrix M a.1 a.2).controlled (F a)).nonneg N
  output m n ξ := by
    rw [windowBlock, sum_apply]
    exact Submodule.sum_mem _ fun a _ =>
      ((D.matrix M a.1 a.2).controlled (F a)).output m n ξ
  input m n ξ := by
    simp only [windowBlock, sum_apply]
    exact Finset.sum_congr rfl fun a _ =>
      ((D.matrix M a.1 a.2).controlled (F a)).input m n ξ
  bound N m n := by
    rw [windowSize, Finset.sum_mul, Finset.sum_div]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      ((D.matrix M a.1 a.2).controlled (F a)).bound N m n)

theorem window_apply {x : GNS.space R} (hx : Smooth R x) :
    Schur.reconstruct (D.windowBlock M F) x = ∑ a : Index, D.stress M a.1 a.2 (F a) x := by
  refine Band.eq_of_proj (spectrum R) fun m => ?_
  rw [(D.window_controlled M F).project (spectrum R) hx, map_sum]
  simp only [windowBlock, sum_apply]
  rw [Summable.tsum_finsetSum (fun a _ =>
    ((D.matrix M a.1 a.2).controlled (F a)).row_sum m x)]
  exact Finset.sum_congr rfl fun a _ =>
    (((D.matrix M a.1 a.2).controlled (F a)).project (spectrum R) hx m).symm

theorem smear_operator :
    (D.joint M).smearTensor stressLabel F = (D.window_controlled M F).op (spectrum R) := by
  refine LinearPMap.ext rfl ?_
  intro x hx _
  let J := D.joint M
  change (∑ k : Index, J.domain.subtype.comp (J.act (stressLabel k.1 k.2) (F k)))
    (⟨x,hx⟩ : J.domain) = Schur.reconstruct (D.windowBlock M F) x
  rw [LinearMap.sum_apply]
  exact (D.window_apply M F hx).symm

theorem window_affiliated (e : Circle) (b : Point 2)
    (hf : ∀ a, HasCompactSupport ⇑(F a) ∧ tsupport ⇑(F a) ⊆ Schur.region e b) :
    Schur.SymmetricGraph.Affiliated ((D.window_controlled M F).closedGraph (spectrum R))
      (Edge.localAlg R (Schur.region e b)) := by
  let S := ⋃ a, tsupport ⇑(F a)
  have hs : IsCompact S := isCompact_iUnion fun a => (hf a).1
  have hw : S ⊆ Schur.region e b := Set.iUnion_subset fun a => (hf a).2
  apply (D.window_controlled M F).wedge_affiliated h M ha e b one_pos
  intro X hX
  obtain ⟨g,hg,hp⟩ := Boundary.on_support D M hs hw hX
  have hx := M.generator_selfAdjoint (tangent h p ha) X hX
  apply Average.smoothLimit_pairing (evolution R) X (spectrum R)
  intro y hy
  refine ⟨g,hg,?_⟩
  intro χ hχ hc hχg x hx'
  let V := Average.op (evolution R) X hχ.continuous hc
  have hv : V.adjoint = V := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (Average.selfAdjoint (evolution R) X hx hχ.continuous hc).star_eq
  have hu : Smooth R (V x) := Average.smooth (evolution R) X hχ hc hx'
  have ht : Smooth R (V y) := Average.smooth (evolution R) X hχ hc hy
  change ⟪x, Schur.reconstruct (D.windowBlock M F) (V y)⟫_ℂ =
    ⟪x, V (Schur.reconstruct (D.windowBlock M F) y)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left V, hv, D.window_apply M F ht,
    D.window_apply M F hy, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D.stress_integral M a.1 a.2 _ hx' ht, D.stress_integral M a.1 a.2 _ hu hy]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : F a q = 0
  · simp only [hq,zero_mul]
  have hq' : q ∈ S := Set.mem_iUnion.mpr ⟨a, subset_tsupport ⇑(F a) hq⟩
  exact congrArg (F a q * ·) (hp χ hχ hc hχg q hq' a.1 a.2 x y hx' hy).symm

theorem smear_affiliated (e : Circle) (b : Point 2)
    (hf : ∀ a, HasCompactSupport ⇑(F a) ∧ tsupport ⇑(F a) ⊆ Schur.region e b) :
    IsAffiliated ((D.joint M).smearTensor stressLabel F) (Edge.localAlg R (Schur.region e b)) := by
  rw [D.smear_operator, (D.window_controlled M F).affiliated_iff]
  exact D.window_affiliated M F e b hf

end Source
end StressTensor.IsingIII.RealTime
end
