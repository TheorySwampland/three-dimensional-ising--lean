module

public import UniqueCFT.Conformal.Spectrum.Reflection
public import UniqueCFT.Conformal.Spectrum.Net

/-! Reflection covariance of the magnetic net. The antiunitary transports
closed field graphs and their bounded commutants. Neither cyclicity of
a wedge nor the Bisognano-Wichmann identity enters this argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open Entropy.PulseWord.Algebra
open scoped InnerProductSpace ComplexConjugate

variable {O : Set (Point 2)} {f : RealTest}

theorem preimage_reflection (O : Set (Point 2)) :
    reflection ⁻¹' (reflection ⁻¹' O) = O := by
  ext x
  simp [Set.mem_preimage]

theorem Supported.reflection (hf : Supported O f) :
    Supported (Spectrum.reflection ⁻¹' O) (reflectionTest f) := by
  let e := (signed realSign).toHomeomorph
  have he : ⇑(reflectionTest f) = ⇑f ∘ ⇑e := rfl
  constructor
  · rw [he]
    exact hf.1.comp_homeomorph e
  · rw [he, tsupport_comp_eq_preimage]
    intro x hx
    change Spectrum.reflection x ∈ O
    rw [← signed_real]
    exact hf.2 hx

variable (R : WightmanFamily 2)

def mirrorPair (z : Double.Space (space R)) : Double.Space (space R) :=
  Double.pair (reflectionMap R z.fst) (reflectionMap R z.snd)

theorem mirrorPair_continuous : Continuous (mirrorPair R) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (space R) (space R)).symm.continuous.comp
    ((((reflectionMap R).continuous.comp (Double.proj true).continuous)).prodMk
      ((reflectionMap R).continuous.comp (Double.proj false).continuous))

theorem mirrorPair_mem {z : Double.Space (space R)} (hz : z ∈ graph R f) :
    mirrorPair R z ∈ graph R (reflectionTest f) := by
  refine graph_induction R (P := fun v => mirrorPair R v ∈ graph R (reflectionTest f))
    ((graph_closed R _).preimage (mirrorPair_continuous R)) (fun u => ?_) ?_ ?_ ?_ hz
  · change Double.pair (reflectionMap R (vector R u))
      (reflectionMap R (vector R (f :: u))) ∈ _
    rw [reflectionMap_vector, reflectionMap_vector, List.map_cons]
    exact letter_mem R _ _
  · have he : mirrorPair R 0 = 0 := by simp [mirrorPair,Double.pair]
    rw [he]
    exact Submodule.zero_mem _
  · intro x y hx hy
    have he : mirrorPair R (x+y) = mirrorPair R x + mirrorPair R y := by
      simp only [mirrorPair,WithLp.add_fst,WithLp.add_snd,map_add]
      rfl
    rw [he]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    have he : mirrorPair R (c • x) = conj c • mirrorPair R x := by
      simp only [mirrorPair,WithLp.smul_fst,WithLp.smul_snd,map_smulₛₗ]
      rfl
    rw [he]
    exact Submodule.smul_mem _ _ hx

theorem guard_reflection {B : space R →L[ℂ] space R} (hB : B ∈ guards R O) :
    (wedgeConjugation R).push B ∈ guards R (reflection ⁻¹' O) := by
  refine ⟨?_,fun g hg z hz => ?_⟩
  · change star ((wedgeConjugation R).push B) = _
    rw [← Conjugation.push_star, hB.1.star_eq]
  have hg' := hg.reflection
  rw [preimage_reflection] at hg'
  have h := mirrorPair_mem R (hB.2 _ hg' _ (mirrorPair_mem R hz))
  rw [reflectionTest_twice] at h
  exact h

theorem localAlg_reflection_le :
    (wedgeConjugation R).image (localAlg R O) ≤ localAlg R (reflection ⁻¹' O) := by
  intro A hA
  rw [Conjugation.mem_image, mem_localAlg] at hA
  apply (mem_localAlg R).mpr
  intro B hB
  have h := guard_reflection R hB
  rw [preimage_reflection] at h
  simpa only [Conjugation.push_twice] using (wedgeConjugation R).push_commute
    (hA _ h)

theorem localAlg_reflection (O : Set (Point 2)) :
    (wedgeConjugation R).image (localAlg R O) = localAlg R (reflection ⁻¹' O) := by
  apply le_antisymm (localAlg_reflection_le R)
  have h := (wedgeConjugation R).image_mono
    (localAlg_reflection_le R (O := reflection ⁻¹' O))
  rwa [Conjugation.image_twice, preimage_reflection] at h

theorem localAlg_mirror (O : Set Geometry.Wedge.Point) :
    (wedgeConjugation R).image (localAlg R (Diamond.nullFrame ⁻¹' O)) =
      localAlg R (Diamond.nullFrame ⁻¹' (Geometry.Wedge.reflect ⁻¹' O)) := by
  rw [localAlg_reflection]
  congr 1
  ext x
  simp only [Set.mem_preimage,nullFrame_reflection]

end UniqueCFT.GNS.Spectrum.Edge
end
