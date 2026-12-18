module

public import StressTensor.Cone.Projection
public import StressTensor.Cone.Insertion
import Mathlib.Tactic.Positivity

/-! A concrete cone on the unit sphere. Positivity is tested against
weighted exterior words. Locality is imposed only on the full weighted
reading. This permits the same test class after an annular insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Shear
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {r : Realization ν p b μ} {x y : Ambient μ} {z : Space μ}

def Positive (r : Realization ν p b μ) (Δ : ℝ) (x : Ambient μ) : Prop :=
  ∀ y ∈ localSpace μ (outside 1), Weighted r Δ y → 0 ≤ ⟪x,y⟫

def chamberCone (hμ : IsSubsequentialScalingLimit ν p a μ) (r : Realization ν p b μ)
    (Δ : ℝ) : Set (Space μ) :=
  {z | Sector hμ z ∧ Positive r Δ z.val}

theorem Positive.add (hx : Positive r Δ x) (hy : Positive r Δ y) :
    Positive r Δ (x+y) := by
  intro w hw hp
  rw [inner_add_left]
  exact add_nonneg (hx w hw hp) (hy w hw hp)

theorem Positive.smul (hx : Positive r Δ x) {c : ℝ} (hc : 0 ≤ c) :
    Positive r Δ (c • x) := by
  intro w hw hp
  rw [real_inner_smul_left]
  exact mul_nonneg hc (hx w hw hp)

theorem Positive.turn (hx : Positive r Δ x) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {v : Point 2} {e : Equiv.Perm (Fin 4)}
    (hv : Turn v e) : Positive r Δ (reflectLp hμ v x) := by
  intro w hw hp
  rw [← (reflectLp hμ v).inner_map_map _ w,reflectLp_twice]
  exact hx _ (reflectLp_outside hμ v hw) (hp.change hs (.turn hv) (reflectLp_ae hμ v w))

theorem Positive.complete (hx : Positive r Δ x) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) : Positive r Δ (Cone.complete hμ x) := by
  have hy : Positive r Δ (half hμ (axis 2) x) :=
    (hx.add (hx.turn hμ hs Turn.third)).smul (by norm_num : (0:ℝ) ≤ 1/2)
  exact (hy.add (hy.turn hμ hs Turn.swap)).smul (by norm_num : (0:ℝ) ≤ 1/2)

theorem complete_inside (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hx : x ∈ localSpace μ (inside 1)) : complete hμ x ∈ localSpace μ (inside 1) := by
  have h {y : Ambient μ} (hy : y ∈ localSpace μ (inside 1)) (v : Point 2) :
      half hμ v y ∈ localSpace μ (inside 1) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hy (reflectLp_inside hμ v hy))
  exact h (h hx _) _

theorem Positive.project (hx : Positive r Δ x) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (hi : x ∈ localSpace μ (inside 1)) :
    Positive r Δ ((sphere μ).orthogonalProjectionOnto x).val := by
  intro w hw hp
  have he := separation hμ hcf x hi w hw
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr ((sphere μ).starProjection_apply_mem x)] at he
  exact (hx _ hw hp).trans_eq he

theorem Positive.shell (hx : Positive r Δ x) (hcf : IsConformalField μ Δ)
    (hi : x ∈ localSpace μ (inside 1)) (h : Character hμ x) :
    UniqueCFT.Radial.shell hcf.1 1 (Cone.complete hμ x) ∈ chamberCone hμ r Δ := by
  refine ⟨h.complete.on_shell hcf.1 1,?_⟩
  rw [unit_shell]
  exact (hx.complete hμ hcf.1).project hμ hcf (complete_inside hμ hi)

theorem Positive.inward (hx : Positive r Δ x) (hs : IsScaleCovariant μ Δ)
    (ht : 0 ≤ t) : Positive r Δ (move hs t x) := by
  intro w hw hp
  rw [move_inner]
  exact hx _ (outward hs ht hw) (hp.change hs (.scale (-t)) (move_ae hs (-t) w))

theorem source (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (r : Realization ν p b μ) : Source hμ hcf (chamberCone hμ r Δ) := by
  refine ⟨⟨(lowest_zero hμ hcf).1,fun w _ _ => ?_⟩,?_,?_,fun h => h.1,?_⟩
  · change 0 ≤ ⟪(0 : Ambient μ),w⟫
    rw [inner_zero_left]
  · intro u v hu hv
    have he : Sector hμ (u+v) := by
      have hz := (lowest_zero hμ hcf).1
      simpa only [zero_sub,sub_neg_eq_add] using
        (show Sector hμ u from hu.1).sub (hz.sub hv.1)
    exact ⟨he,(show Positive r Δ u.val from hu.2).add hv.2⟩
  · intro u hu c hc
    exact ⟨(show Sector hμ u from hu.1).smul c,(show Positive r Δ u.val from hu.2).smul hc⟩
  intro u hu t ht
  have h : Sector hμ u := hu.1
  have hp : Positive r Δ u.val := hu.2
  refine ⟨?_,(hp.inward hcf.1 ht).project hμ hcf (inward hcf.1 ht u.property.1)⟩
  constructor
  · rw [UniqueCFT.Radial.Even,spin_S,show spin hμ u = u from h.even]
  · rw [reflect_S,h.first,map_neg]
  · rw [reflect_S,h.second,map_neg]
  · rw [reflect_S,h.third]
  · rw [reflect_S,h.swap]

end StressTensor.Cone
end
