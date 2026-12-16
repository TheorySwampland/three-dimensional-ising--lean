module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryEuclidean
public import UniqueCFT.Conformal.Domain.PlaneBoundarySymmetry

/-! Identification on every joint Minkowski test. Move the insertion
to the left on both sides, identify it there on ordered words, and
use totality. The argument needs neither a tensor-density statement
for Fourier-Laplace preimages nor a bound in any quotient test norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Coupling OSReconstruction
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Reading Estimate Trace)
open Diamond.Domain.Magnetic (mem_core)
open scoped InnerProductSpace Topology

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {n m : ℕ} {c b : ℝ} {E : Euclidean 2} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Plane μ)
    (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)
    {F : Reading globalGerm μ.toMeasure}
    (P : Estimate F (D.receiving hμ h hE)) (Q : Trace F) (J : Insertion)

include P Q

theorem Plane.inserted_joint {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hc : 0 < c) (hb : 0 < b) (ψ : Test 2 m) :
    (timeHeat R).T c (F.field (D.identification hμ h hE) f s
      ((timeHeat R).T b (h.joint m ψ))) = h.joint (m+1) (J.test f s 0 c b ψ) := by
  have ht (r : ℝ) (hr : 0 < r) (x y : space R) :
      ⟪(timeHeat R).T r x,y⟫_ℂ = ⟪x,(timeHeat R).T r y⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) hr.le _ _
  have hs := (P.spatial (D.transfer hμ h hE)).symmetric f hf s
  apply ext_inner_left ℂ
  refine h.total_words.induction
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (fun u => ?_) (by simp) (fun _ _ hx hy => by rw [inner_add_left, inner_add_left, hx, hy])
    (fun _ _ hx => by rw [inner_smul_left, inner_smul_left, hx])
  obtain ⟨φ,hφ⟩ := matches_exists (orderedSource u.2)
  have he : h.word u.2 = h.joint u.1 φ := (h.joint_eq_ket hφ).symm
  rw [Pair.words, ← ht c hc, ← hs _ (mem_core (timeHeat R) hc _) _ (mem_core (timeHeat R) hb _),
    ← ht b hb, D.inserted_word hμ h hE P Q J hf s hb hc u.2 hφ, he,
    J.symmetric h hf s hc hb φ ψ]

theorem Plane.inserted_motion {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hc : 0 < c) (hb : 0 < b) (ψ : Test 2 m) :
    (timeHeat R).T c (Diamond.Domain.Magnetic.evolved (timeGroup R Diamond.time)
      (F.field (D.identification hμ h hE) f) ((timeHeat R).T b (h.joint m ψ)) s) =
      h.joint (m+1) (J.test f s s c b ψ) := by
  have he : (timeGroup R Diamond.time).U (-s) (h.joint m ψ) =
      h.joint m (timeShiftSchwartzNPoint (d := 2) (-s) ψ) := by
    rw [timeGroup_apply, physical_time_vec, h.translation_time]
  rw [J.motion h f s hc hb, Diamond.Domain.Magnetic.evolved,
    (timeHeat R).commute _ hc.le, ← (timeHeat R).commute _ hb.le, he,
    D.inserted_joint hμ h hE P Q J hf s hc hb]

end UniqueCFT.GNS.Spectrum.Wick
end
