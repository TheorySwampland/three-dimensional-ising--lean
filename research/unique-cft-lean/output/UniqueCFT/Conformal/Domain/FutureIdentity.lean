module

public import UniqueCFT.Conformal.Magnetic.WholeScale
public import UniqueCFT.Conformal.Spectrum.ScaleImage
public import UniqueCFT.Field.Scale

/-! The geometric unitary of the completed future cone is exactly
the dilation of the original Wightman field. The argument retains
the vector identities obtained during the recovery of the field law,
so no uniqueness assumption on extensions of an algebra is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum GNS.Spectrum.Wick Entropy.Planar Entropy.PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Bisognano
open Diamond.Future Diamond.Domain.Magnetic.Plane
open UniqueCFT.Geometry
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {K : CorrelationKernel}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)
    (hp : Completion.PlaneLocal (ground hμ hR).net (represent (orientedPlane hμ hR) ∘ D.openNet))
    (hd : Modular.Cyclic (whole hμ hR).commutant (GNS.vacuum R))
    (hH : WindowHeights hμ hR)

theorem WindowHeights.cyclic {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : WindowHeights hμ hR) :
    Modular.Cyclic (whole hμ hR).commutant (GNS.vacuum R) := by
  obtain ⟨u,⟨L,hL,hl,_,h'⟩,(hu : 0 < u)⟩ :=
    (h.and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))).exists
  exact h'.separating (by positivity) hl

include hK hp hH

theorem whole_dilation :
    ∃ Δ : ℝ, IsScaleCovariant μ Δ ∧
      ∀ s : ℝ, Edge.Relabel R (wholeMotion hμ hR hd s) (Edge.scaleLetter Δ s) := by
  let P := Profile.standard
  obtain ⟨_,ha⟩ := whole_approximation P hμ hK hR D hp hd hH
  obtain ⟨Δ,_,ho⟩ := exists_common_dimension (fun _ => heatPoint_derivative P hμ hK hR)
    ha (heatPoint_ne_zero P hμ hK hR zero_lt_one) zero_lt_one
  have hV := wholeMotion_translation hμ hR hd
  have hv := wholeMotion_vacuum hμ hR hd
  have hs := wholeMotion_conjugate hμ hR hd
  have hm := future_le_whole hμ hR
  exact ⟨Δ,scale_of_words hμ hK hR (heat_scale_preserves P hμ hK hR hm hd hV hv hs ho),
    heat_scale_word P hμ hK hR hm hd hV hv hs ho⟩

theorem wholeMotion_eq {Δ : ℝ} (hs : IsScaleCovariant μ Δ) (s : ℝ) :
    wholeMotion hμ hR hd s = Diamond.dilationUnitary hR hs (Real.exp s) := by
  obtain ⟨δ,hδ,hv⟩ := whole_dilation hμ hK hR D hp hd hH
  have hδΔ := scale_dimension_unique hR.1 hδ hs
  subst δ
  have he : (wholeMotion hμ hR hd s).toLinearIsometry.toContinuousLinearMap =
      (Diamond.scaleGroup hR hs).U s := by
    apply GNS.Family.ext_on_vectors
    intro u
    exact (hv s u).trans (Diamond.scaleGroup_vector hR hs s u).symm
  apply LinearIsometryEquiv.ext
  intro x
  change wholeMotion hμ hR hd s x = (Diamond.scaleGroup hR hs).U (Real.log (Real.exp s)) x
  rw [Real.log_exp]
  exact DFunLike.congr_fun he x

theorem wholeMotion_graph_iff {Δ : ℝ} (hs : IsScaleCovariant μ Δ)
    (s : ℝ) (f : RealTest) (x y : GNS.space R) :
    Double.pair (wholeMotion hμ hR hd s x) (wholeMotion hμ hR hd s y) ∈
      Edge.graph R (Diamond.scaleTest Δ s f) ↔ Double.pair x y ∈ Edge.graph R f := by
  obtain ⟨δ,hδ,hv⟩ := whole_dilation hμ hK hR D hp hd hH
  have hδΔ := scale_dimension_unique hR.1 hδ hs
  subst δ
  let U := wholeMotion hμ hR hd s
  let σ := Edge.scaleLetter Δ s
  constructor
  · intro h
    have hh := (hv s).symm.graph_map (f := σ f) (z := Double.pair (U x) (U y)) h
    change Double.pair (U.symm (U x)) (U.symm (U y)) ∈ Edge.graph R (σ.symm (σ f)) at hh
    rwa [U.symm_apply_apply,U.symm_apply_apply,Equiv.symm_apply_apply] at hh
  · exact fun h => (hv s).graph_map h

theorem wholeMotion_net (s : ℝ) (S : Set Wedge.Point) :
    Wedge.conjugate (wholeMotion hμ hR hd s) ((completedGround hμ hR).net.alg S) =
      (completedGround hμ hR).net.alg ((fun p => Real.exp s • p) '' S) := by
  obtain ⟨_,_,hv⟩ := whole_dilation hμ hK hR D hp hd hH
  exact Completion.scale _ (hv s) hμ hR S

end UniqueCFT.Magnetic
end
