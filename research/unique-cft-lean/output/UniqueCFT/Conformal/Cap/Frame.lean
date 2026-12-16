module

public import UniqueCFT.Conformal.Cap.Geometry
public import UniqueCFT.Conformal.Cap.Shift
public import UniqueCFT.Conformal.Spectrum.RotationAction
import Mathlib.Tactic.Linarith

/-! Move the standard flat and parabolic cuts to the physical wedge
and cap with the given lower endpoint. The same motion sends the
reflected cuts to the opposite endpoint, reversing the null angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open UniqueCFT.Geometry Geometry.Wedge Geometry.Sector Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum UniqueCFT.Modular.Bisognano

def domain (t θ : ℝ) (S : Set Point) := shifted (t,0,-t) (rotate θ '' S)

theorem domain_eq (t θ : ℝ) (S : Set Point) :
    domain t θ S = rotate θ '' shifted (t,0,-t) S := by
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [domain,rotate_mem_image_iff]
  change rotate θ q + (t,0,-t) ∈ rotate θ '' S ↔ _
  rw [← rotate_time_shift,rotate_mem_image_iff]
  rfl

theorem domain_reflect (t θ : ℝ) (S : Set Point) :
    domain (-t) θ (reflect ⁻¹' S) = reflect ⁻¹' domain t (-θ) S := by
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [domain_eq,domain_eq,mem_preimage,reflect_rotate,rotate_mem_image_iff,rotate_mem_image_iff]
  simp only [shifted,mem_ofPred_eq,mem_preimage,reflect,Prod.fst_add,Prod.snd_add,
    neg_add,neg_neg]
  rfl

theorem flat_domain (t θ : ℝ) : domain t θ (region (const (-t))) = wedge t 0 θ := by
  rw [domain_eq,← wedge_rotate,region_const,wedge_zero]
  apply congrArg (Set.image (rotate θ))
  ext p
  simp only [shifted,mem_ofPred_eq,Prod.fst_add,Prod.snd_add]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem curved_domain {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    domain t θ (region (const (-t) + quad t⁻¹)) = cap t θ := by
  rw [domain_eq,cut_zero ht,cap_rotate]

def frame (R : WightmanFamily 2) (t θ : ℝ) : Motion (GNS.space R) :=
  GNS.translationUnitary R (t • Diamond.time) * SpatialRotation.unitary R (Circle.exp (-θ))

def frameVector (R : WightmanFamily 2) (s θ : ℝ) (ξ : GNS.space R) :=
  (frame R s θ)⁻¹ ξ

theorem frame_fixed (R : WightmanFamily 2) (t θ : ℝ) :
    frame R t θ (GNS.vacuum R) = GNS.vacuum R := by
  change GNS.translationUnitary R _ (SpatialRotation.unitary R _ (GNS.vacuum R)) = _
  rw [SpatialRotation.vacuum_fixed,GNS.translationUnitary_vacuum]

theorem frame_shift (R : WightmanFamily 2) (T t θ : ℝ) (ξ : GNS.space R) :
    frame R t θ (frameVector R (T+t) θ ξ) = shiftVector R T ξ := by
  apply (GNS.translationUnitary R (T • Diamond.time)).injective
  rw [shiftVector_apply]
  have he : GNS.translationUnitary R (T • Diamond.time) * frame R t θ = frame R (T+t) θ := by
    rw [frame,frame,← mul_assoc,← GNS.translationUnitary_add,← add_smul]
  change (GNS.translationUnitary R _ * frame R t θ) _ = _
  rw [he]
  exact LinearIsometryEquiv.apply_symm_apply _ _

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem frame_image (t θ : ℝ) (S : Set Point) :
    conjugate (frame R t θ) ((completedGround hμ hR).net.alg S) =
      (completedGround hμ hR).net.alg (domain t θ S) := by
  have h : conjugate (SpatialRotation.unitary R (Circle.exp (-θ)))
      ((completedGround hμ hR).net.alg S) =
        (completedGround hμ hR).net.alg (rotate θ '' S) :=
    Completion.conjugate_net (N := (ground hμ hR).net) (e := rotate θ)
      (SpatialRotation.spacelike_turn _) (fun T _ => SpatialRotation.image R _ T) S
  rw [frame,conjugate_mul,h,Diamond.conjugate_net R (completed_covariant hμ hR)]
  have ht : -Diamond.nullFrame (t • Diamond.time) = (t,0,-t) := by
    ext <;> simp [Diamond.nullFrame,Diamond.time,ofSpaceTime]
  rw [ht]
  rfl

end UniqueCFT.Cap
end
