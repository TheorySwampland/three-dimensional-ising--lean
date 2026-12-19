module

public import StressTensor.IsingIII.RealTime.Boundary.Pairing
public import StressTensor.IsingIII.RealTime.PointLimit.Core
public import StressTensor.IsingIII.RealTime.Transverse.Wedge
public import StressTensor.IsingIII.RealTime.Average.Graph
public import StressTensor.IsingIII.RealTime.Average.Limit
public import StressTensor.IsingIII.RealTime.Tensor
public import StressTensor.IsingIII.RealTime.Integral

/-! Locality in the original magnetic wedge. A time average of each
opposite generator has a common support margin on all nine components.
The point identity extends through the two half-plane cores and then
integrates to a commutator on the smooth domain. The unaveraged
generator preserves the closed graph by strong approximation. -/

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
open Transverse
open scoped Topology
open scoped ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p)
    {δ : ℝ}
    {X B : GNS.space R →L[ℂ] GNS.space R}
    {x y : GNS.space R} {χ : ℝ → ℝ}

namespace Boundary

variable {e : Circle} {b : Point 2}

theorem shift (s t : ℝ) (he : X = (evolution R).U s * B * (evolution R).U (-s))
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (x : GNS.space R) :
    Average.op (evolution R) B (shiftTest_continuous t s hχ) (shiftTest_compact t s hc)
      ((evolution R).U (-t) x) = (evolution R).U (-t) (Average.op (evolution R) X hχ hc x) := by
  have ht : (evolution R).U t ((evolution R).U (-t) x) = x := by
    rw [← ContinuousLinearMap.comp_apply, ← (evolution R).add, add_neg_cancel,
      (evolution R).zero, one_apply_eq_self]
  rw [shift_average he t hχ hc, ht]

/-- Uniform in every stress component and every smooth pair of vectors. -/
theorem on_support {S : Set (Point 2)} (hs : IsCompact S) (hw : S ⊆ Schur.region e b)
    (hX : X ∈ M.generator (tangent h p ha) δ (Schur.opposite e b)) :
    ∃ g : ℝ, 0 < g ∧ ∀ (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ),
      (∀ t ∈ tsupport χ, |t| < g) →
      ∀ q ∈ S, ∀ i j : Fin 3, ∀ x y : GNS.space R, Smooth R x → Smooth R y →
        D.point M (foot q) i j
          ((evolution R).U (-(q 0)) (Average.op (evolution R) X hχ.continuous hc x))
          ((evolution R).U (-(q 0)) y) =
        D.point M (foot q) i j
          ((evolution R).U (-(q 0)) x)
          ((evolution R).U (-(q 0)) (Average.op (evolution R) X hχ.continuous hc y)) := by
  obtain ⟨s,B,g,L,P,hg,hB,he,hf⟩ := wedge_generator D M hs hw hX
  refine ⟨g,hg,?_⟩
  intro χ hχ hc hχg q hq i j x y hx hy
  obtain ⟨d,hd,hG⟩ := hf (q 0) (foot q) (by rwa [join_foot])
  obtain ⟨r,hg',hd'⟩ := exists_between hd
  have hr := (add_pos_of_nonneg_of_pos (abs_nonneg _) hg).trans hg'
  have hk : r < r+r := lt_add_of_pos_right _ hr
  have hH : r < r+r+r := hk.trans (lt_add_of_pos_right _ hr)
  rw [← shift s (q 0) he hχ.continuous hc x, ← shift s (q 0) he hχ.continuous hc y]
  refine D.point_commute_of_half M (foot q) i j B (shiftTest_smooth (q 0) s hχ)
    (shiftTest_compact (q 0) s hc) (hr.trans hH) (-(normal e)) L (normal e) P ?_
    (Average.time_smooth hx _) (Average.time_smooth hy _)
  intro ξ η hξ hη
  exact pairing D M (foot q) i j B ξ η hB (shiftTest_smooth (q 0) s hχ)
    (shiftTest_compact (q 0) s hc) hr (shiftTest_support hg' hχg) hH hk hd'
    (fun w hw' => hG i j ξ η hξ hη _ _ _ (add_pos (hr.trans hw') hr))

end Boundary

namespace Source

variable (f : Window) (e : Circle) (b : Point 2)

/-- A single regularizing sequence preserves the entire smooth domain. -/
theorem wedge_generator_limit (hf : ∀ a, Edge.Supported (Schur.region e b) (f a))
    (hX : X ∈ M.generator (tangent h p ha) δ (Schur.opposite e b)) :
    Schur.SmoothLimit (evolution R) (D.tensorBlock M f) X := by
  let S := ⋃ a, tsupport ⇑(f a)
  have hs : IsCompact S := isCompact_iUnion fun a => (hf a).1
  have hw : S ⊆ Schur.region e b := Set.iUnion_subset fun a => (hf a).2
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
  change ⟪x, D.tensorField M f (V y)⟫_ℂ = ⟪x, V (D.tensorField M f y)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left V, hv, D.tensor_apply M f ht,
    D.tensor_apply M f hy, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D.stress_integral M a.1 a.2 _ hx' ht, D.stress_integral M a.1 a.2 _ hu hy]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : f a q = 0
  · have hz : coordinate a f q = 0 := by
      change (f a q : ℂ) = 0
      rw [hq, Complex.ofReal_zero]
    simp only [hz, zero_mul]
  have hq' : q ∈ S := Set.mem_iUnion.mpr ⟨a, subset_tsupport ⇑(f a) hq⟩
  exact congrArg (coordinate a f q * ·) (hp χ hχ hc hχg q hq' a.1 a.2 x y hx' hy).symm

/-- The closed real stress operator is affiliated with the original
magnetic algebra of every translated and rotated wedge containing the test. -/
theorem wedge_affiliated (hf : ∀ a, Edge.Supported (Schur.region e b) (f a)) :
    Schur.SymmetricGraph.Affiliated ((D.tensor_controlled M f).closedGraph (spectrum R))
      (Edge.localAlg R (Schur.region e b)) :=
  (D.tensor_controlled M f).wedge_affiliated h M ha e b one_pos
    (fun _ hX => D.wedge_generator_limit M f e b hf hX)

theorem wedge_commutes (hf : ∀ a, Edge.Supported (Schur.region e b) (f a))
    (hX : X ∈ Edge.localAlg R (Schur.opposite e b))
    (hx : x ∈ (D.tensorOp M f).closure.domain) :
    X x ∈ (D.tensorOp M f).closure.domain ∧ D.tensorField M f (X x) = X (D.tensorField M f x) := by
  rw [← Schur.duality h e b] at hX
  exact (D.tensor_controlled M f).closure_commutes (spectrum R)
    (D.wedge_affiliated M f e b hf X hX) hx

theorem wedge_vacuum (hf : ∀ a, Edge.Supported (Schur.region e b) (f a)) :
    D.tensorField M f (GNS.vacuum R) ∈
      Modular.localSpace (Edge.localAlg R (Schur.region e b)) (GNS.vacuum R) :=
  (D.tensor_controlled M f).vacuum (spectrum R) (D.tensor_hermitian M f)
    (D.wedge_affiliated M f e b hf) (GNS.vector_smooth R Diamond.time [])

/-- The same self-adjoint approximants work for all enclosing wedges
and for every vector of the closed operator domain. -/
theorem wedge_approx :
    ∃ F : ℕ → GNS.space R →L[ℂ] GNS.space R, (∀ n, IsSelfAdjoint (F n)) ∧
      (∀ e b, (∀ a, Edge.Supported (Schur.region e b) (f a)) →
        ∀ n, F n ∈ Edge.localAlg R (Schur.region e b)) ∧
      ∀ x ∈ (D.tensorOp M f).closure.domain,
        Tendsto (fun n => F n x) atTop (𝓝 (D.tensorField M f x)) := by
  obtain ⟨F,hs,hm,hl⟩ := (D.tensor_controlled M f).simultaneous (spectrum R)
    (D.tensor_hermitian M f)
  exact ⟨F,hs,fun e b hf => hm _ (D.wedge_affiliated M f e b hf),hl⟩

end Source
end StressTensor.IsingIII.RealTime
end
