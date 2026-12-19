module

public import StressTensor.IsingIII.Generation.Parity.Plane
public import StressTensor.IsingIII.Generation.Basic
public import StressTensor.IsingIII.RealTime.Joint.Locality
import UniqueCFT.Conformal.Radial.ParityInsertion
import UniqueCFT.Conformal.Modular.Locality.Sample
import StressTensor.IsingIII.RealTime.Oscillation.Field.Shift

/-! The spin-even sphere multiplet gives spin-even shell readings.
Transport through the energy bands and Schwartz smearing then fixes
the entire closed space of pure stress words in the original GNS space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Parity

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
open StressTensor.IsingIII.RealTime
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join)
open scoped SchwartzMap
attribute [local instance] Wick.plane_le

variable {p : NormalizationTest} {a : ℕ → ℝ} {ha : IsVanishingMesh a}

section Bulk

variable {η : FieldLaw} (hη : IsSubsequentialScalingLimit ν p a η)

theorem spin_cube (ρ : ℝ) (x : Radial.Ambient η) :
    Radial.spinLp hη (Shear.cube ρ x) = Shear.cube ρ (Radial.spinLp hη x) := by
  let V := KernelScale.space η {q : Point 2 | ρ < ‖q‖}
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := V)
    (Radial.spinLp_local hη (V.starProjection_apply_mem x)) ?_
  intro y hy
  rw [← map_sub, ← (Radial.spinLp hη).inner_map_map _ y, Radial.spinLp_twice]
  exact Submodule.starProjection_inner_eq_zero x _ (Radial.spinLp_local hη hy)

theorem pull_sample (t : ℝ) (x : Bulk η) :
    pull hη (Wick.sampleShift hη t x) = Wick.sampleShift hη t (pull hη x) := by
  apply Lp.ext
  refine ((pull_ae hη _).trans
    ((Radial.neg_preserving hη).quasiMeasurePreserving.ae_eq_comp
      (Wick.Locality.sample_ae hη t x))).trans ?_
  refine EventuallyEq.trans ?_ ((Wick.Locality.sample_ae hη t _).trans
    ((Wick.Locality.tick_preserving hη t).quasiMeasurePreserving.ae_eq_comp (pull_ae hη x))).symm
  exact Eventually.of_forall fun ω => congrArg x (map_neg (Wick.Locality.tick t) ω)

theorem pull_multiplier {f : Radial.Ambient η} (hf : Joint.Capped (μ := η) f)
    (he : Radial.spinLp hη f = f) (x : Bulk η) :
    pull hη (multiplier hf x) = multiplier hf (pull hη x) := by
  apply Lp.ext
  have hs := Radial.spinLp_ae hη f
  rw [he] at hs
  refine ((pull_ae hη _).trans
    ((Radial.neg_preserving hη).quasiMeasurePreserving.ae_eq_comp
      (multiplier_ae hf x))).trans ?_
  refine EventuallyEq.trans ?_ (multiplier_ae hf _).symm
  filter_upwards [hs, pull_ae hη x] with ω h₁ h₂
  rw [h₁, h₂]
  rfl

end Bulk

section Segment

variable (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem receive_flip (t : ℝ) (x : GNS.space R) :
    M.receiveIso hμ t (flip h x) = pull hμ (M.receiveIso hμ t x) := by
  rw [M.receiveIso_apply, M.receiveIso_apply, identification, pull_sample]

theorem flip_segment {f : Radial.Ambient (Probe.law μ p)}
    (hf : Joint.Capped (μ := Probe.law μ p) f) (he : Radial.spinLp hμ f = f)
    (l r : ℝ) (x : GNS.space R) :
    flip h (segment M hμ hf l r x) = segment M hμ hf l r (flip h x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨y, rfl⟩ := (flip h).surjective y
  rw [(flip h).inner_map_map, segment_inner, segment_inner, receive_flip, receive_flip,
    ← pull_multiplier hμ hf he, LinearIsometry.inner_map_map]

end Segment

theorem flip_time :
    Diamond.Domain.PreservesTime (evolution R) (flip h).toContinuousLinearEquiv.toContinuousLinearMap :=
  fun t x => flip_translation h (t • Diamond.time) x

theorem flip_smooth {x : GNS.space R} (hx : Smooth R x) : Smooth R (flip h x) :=
  PointMatrix.smooth_map (flip_time h) hx

theorem flip_evolution (t : ℝ) (x : GNS.space R) :
    flip h ((evolution R).U t x) = (evolution R).U t (flip h x) :=
  flip_time h t x

theorem flip_project (m : ℕ) (x : GNS.space R) :
    flip h (project R m x) = project R m (flip h x) :=
  (Band.proj_commute (flip_time h) m x).symm

theorem flip_undo (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : GNS.space R) :
    flip h (undo R m t x) = undo R m t (flip h x) := by
  apply Band.heat_injective (spectrum R) ht
  change (timeHeat R).T t _ = (timeHeat R).T t _
  rw [← flip_heat h ht, heat_undo m ht, heat_undo m ht, flip_project]

variable (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)

theorem spin_shell (q : Point 2) (ρ : ℝ) (A : Tensor) :
    Radial.spinLp (tangent h p ha) (D.data.stress q ρ A) = D.data.stress q ρ A := by
  have he : Radial.spinLp (tangent h p ha) (D.W A).val = (D.W A).val :=
    congrArg Subtype.val (D.tensor.even A)
  change Radial.spinLp (tangent h p ha) (Coupling.shiftLp (tangent h p ha) q
    (Shear.cube ρ (Shear.profile (Probe.scale h p) (D.W A) ρ))) =
      Coupling.shiftLp (tangent h p ha) q
        (Shear.cube ρ (Shear.profile (Probe.scale h p) (D.W A) ρ))
  rw [Radial.spinLp_shift, spin_cube, Shear.profile, map_smul, Radial.spinLp_move, he]

theorem flip_bare (y : Place) (A : Tensor) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : GNS.space R) :
    flip h (D.bare M y A hs ht x) = D.bare M y A hs ht (flip h x) :=
  flip_segment h M (tangent h p ha) (D.capped (join 0 y) A (lt_min hs ht))
    (spin_shell h D _ _ A) (-s) t x

theorem flip_gap (y : Place) (i j : Fin 3) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : GNS.space R) :
    flip h (D.gap M y i j hs ht x) = D.gap M y i j hs ht (flip h x) := by
  simp only [Source.gap, smul_apply, map_smul, flip_bare]

theorem flip_block (y : Place) (i j : Fin 3) (m n : ℕ) (x : GNS.space R) :
    flip h (D.block M y i j m n x) = D.block M y i j m n (flip h x) := by
  apply ext_inner_left ℂ
  intro v
  obtain ⟨v, rfl⟩ := (flip h).surjective v
  rw [(flip h).inner_map_map, D.block_inner, D.block_inner,
    ← flip_undo h m (width_pos m n).le, ← flip_undo h n (width_pos m n).le,
    ← flip_gap, (flip h).inner_map_map]

theorem flip_smear (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (m n : ℕ) (x : GNS.space R) :
    flip h ((D.matrix M i j).smear f m n x) =
      (D.matrix M i j).smear f m n (flip h x) := by
  have hb (y : Place) (w : GNS.space R) :
      flip h ((D.matrix M i j).block y m n w) =
        (D.matrix M i j).block y m n (flip h w) := flip_block h D M y i j m n w
  apply ext_inner_left ℂ
  intro v
  obtain ⟨v, rfl⟩ := (flip h).surjective v
  rw [(flip h).inner_map_map, PointMatrix.smear_inner, PointMatrix.smear_inner]
  simp only [← flip_project, ← flip_evolution, ← hb, LinearIsometryEquiv.inner_map_map]

/-- The double series commutes with the isometric equivalence. This
includes the smooth domain of the physical stress operator. -/
theorem flip_stress (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : GNS.space R) :
    flip h (D.stress M i j f x) = D.stress M i j f (flip h x) := by
  have hc (g : ℕ → GNS.space R) : flip h (∑' n, g n) = ∑' n, flip h (g n) :=
    (flip h).toContinuousLinearEquiv.map_tsum
  simp only [Source.stress, PointMatrix.field, Schur.reconstruct, hc, flip_smear]

theorem flip_joint_stress (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : (D.joint M).domain) :
    flip h ((D.joint M).act (stressLabel i j) f x).val =
      ((D.joint M).act (stressLabel i j) f ⟨flip h x, flip_smooth h x.property⟩).val :=
  flip_stress h D M i j f x.val

theorem flip_stress_word (w : Generation.Word) :
    flip h (Generation.vector (D.joint M) stressLabel w) =
      Generation.vector (D.joint M) stressLabel w := by
  induction w with
  | nil => exact flip_vacuum h
  | cons l w ih =>
    obtain ⟨⟨i,j⟩,f⟩ := l
    rw [Generation.vector_cons]
    change flip h (D.stress M i j f (Generation.vector (D.joint M) stressLabel w)) =
      D.stress M i j f (Generation.vector (D.joint M) stressLabel w)
    rw [flip_stress, ih]

theorem flip_space {x : GNS.space R} (hx : x ∈ Generation.space (D.joint M) stressLabel) :
    flip h x = x := by
  refine space_induction (D.joint M) stressLabel (P := fun y => flip h y = y)
    (isClosed_eq (flip h).continuous continuous_id) (flip_stress_word h D M)
    (map_zero _) ?_ ?_ hx
  · intro y w hy hw
    rw [map_add, hy, hw]
  · intro c y hy
    rw [map_smul, hy]

theorem flip_projection (x : GNS.space R) :
    flip h (projection (D.joint M) stressLabel x) = projection (D.joint M) stressLabel x :=
  flip_space h D M (projection_mem _ _ _)

theorem projection_flip (x : GNS.space R) :
    projection (D.joint M) stressLabel (flip h x) = projection (D.joint M) stressLabel x := by
  apply ext_inner_left ℂ
  intro y
  rw [← projection_inner, ← projection_inner, ← flip_projection h D M y,
    (flip h).inner_map_map, flip_projection]

end StressTensor.IsingIII.Generation.Parity
end
