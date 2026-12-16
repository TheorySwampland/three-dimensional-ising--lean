module

public import UniqueCFT.Conformal.Spectrum.CompletedGround
public import UniqueCFT.Conformal.Diamond.FutureStandard
public import UniqueCFT.Conformal.Diamond.FutureCore
import Mathlib.Tactic.Linarith

/-! Canonical additive completion in physical coordinates. Its finite
diamonds and future cone have the same vacuum, spacetime translations
and positive energy as the Wightman representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry GNS.Spectrum Filter UniqueCFT.Modular UniqueCFT.Modular.Inclusion Set

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R)

def completedRegion (O : Set (Point 2)) : VonNeumannAlgebra (GNS.space R) :=
  (completedGround hμ hR).net.alg (nullFrame '' O)

def completed (T a : ℝ) := completedRegion hμ hR (region T a)

def whole := completedRegion hμ hR (openFutureCone 2)

theorem completed_mono {U V : Set (Point 2)} (h : U ⊆ V) :
    completedRegion hμ hR U ≤ completedRegion hμ hR V :=
  (completedGround hμ hR).net.mono (image_mono h)

theorem original_le_completed (O : Set (Point 2)) :
    Edge.localAlg R O ≤ completedRegion hμ hR O := by
  have h := ground_le hμ hR (nullFrame '' O)
  change Edge.localAlg R (nullFrame ⁻¹' (nullFrame '' O)) ≤ _ at h
  rwa [preimage_image_eq _ nullFrame.injective] at h

theorem completed_translate (x : Point 2) (O : Set (Point 2)) :
    Wedge.conjugate (GNS.translationUnitary R x) (completedRegion hμ hR O) =
      completedRegion hμ hR ((fun y => y+x) '' O) := by
  unfold completedRegion
  rw [conjugate_net R (completed_covariant hμ hR)]
  apply congrArg (completedGround hμ hR).net.alg
  apply Set.preimage_injective.mpr nullFrame.surjective
  rw [Edge.shift_nullFrame, map_neg, neg_neg, ContinuousLinearEquiv.symm_apply_apply,
    preimage_image_eq _ nullFrame.injective, preimage_image_eq _ nullFrame.injective]

theorem completed_apart {U V : Set (Point 2)} (ho : IsOpen U) (hv : IsOpen V)
    (hs : ∀ x ∈ U, ∀ y ∈ V, Spacelike (x-y)) :
    Entropy.PulseWord.Algebra.Apart (completedRegion hμ hR U) (completedRegion hμ hR V) := by
  apply (completedGround hμ hR).locality _ _ (nullFrame.isOpenMap _ hv) (nullFrame.isOpenMap _ ho)
  rintro _ ⟨y,hy,rfl⟩ _ ⟨x,hx,rfl⟩
  rw [nullFrame_spacelike]
  have hh := hs x hx y hy
  rw [Spacelike, square_eq, Fin.sum_univ_two] at hh
  simp only [Pi.sub_apply,Fin.succ_zero_eq_one,show (1 : Fin 2).succ = 2 from rfl] at hh
  linarith only [hh]

theorem completed_cyclic (T : ℝ) {a : ℝ} (ha : 0 < a) :
    Cyclic (completed hμ hR T a) (GNS.vacuum R) := by
    intro x
    refine closure_mono ?_ (cyclic_region hR T ha x)
    rintro _ ⟨A,rfl⟩
    exact ⟨⟨_,original_le_completed hμ hR _ A.property⟩,rfl⟩

theorem completed_beside (T a : ℝ) :
    completedRegion hμ hR (beside T a) ≤ (completed hμ hR T a).commutant :=
  (completed_apart hμ hR (isOpen_region T a) (isOpen_beside T a)
    (fun _ hx _ hy => separated hx hy)).symm

theorem completed_standardAt (T : ℝ) {a : ℝ} (ha : 0 < a) :
    StandardAt (completed hμ hR T a) (GNS.vacuum R) := by
  have hc := Bisognano.cyclic_localAlg (Wick.actualPair hR) (isOpen_beside T a) (beside_nonempty T a)
  have hh := (original_le_completed hμ hR _).trans (completed_beside hμ hR T a)
  refine ⟨completed_cyclic hμ hR T ha, fun x => closure_mono ?_ (hc x)⟩
  rintro _ ⟨A,rfl⟩
  exact ⟨⟨_,hh A.property⟩,rfl⟩

theorem whole_cyclic : Cyclic (whole hμ hR) (GNS.vacuum R) := by
    intro x
    refine closure_mono ?_ (cyclic hR x)
    rintro _ ⟨A,rfl⟩
    exact ⟨⟨_,original_le_completed hμ hR _ A.property⟩,rfl⟩

theorem completed_le_whole (a : ℝ) : completed hμ hR 0 a ≤ whole hμ hR :=
  completed_mono hμ hR fun _ hx => by simpa only [zero_smul, sub_zero] using hx.1

theorem completed_core {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop) :
    CoreFor (eventual (fun i => completed hμ hR 0 (r i)) l) (whole hμ hR) := by
  apply LocalLower.core (P := (completedGround hμ hR).net) _ (nullFrame.isOpenMap _ isOpen_cone)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨K,hk,hi,hs⟩ := exists_compact_subset isOpen_cone hx
  exact ⟨_, nullFrame.isOpenMap _ isOpen_interior, mem_image_of_mem _ hi,
    (hr.eventually (eventually_contains hk hs)).mono fun _ h =>
      completed_mono hμ hR (interior_subset.trans h)⟩

end UniqueCFT.Diamond.Future
end
