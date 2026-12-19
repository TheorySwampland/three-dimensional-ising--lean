module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Plane
public import StressTensor.IsingIII.RealTime.Chain.Euclidean
import Mathlib.Tactic.Linarith

/-! Ordered point vectors as plane traces and as products of the
magnetic letters of the time evolution. The end cuts and every
intermediate cut may be fixed before choosing a shell radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ}
    {X : Config 2 n} {Y : Config 2 m}

open RealTime (tangent)
open RealTime.Chain (bundle)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)
open UniqueCFT.Entropy.Kosaki (complexVector)
open scoped ComplexConjugate

attribute [local instance] Wick.plane_le

variable {p : NormalizationTest} {a : ℕ → ℝ} {ρ : ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : RealTime.Unit.Model μ R p)

/-- Any sufficiently fine common radius gives the original magnetic
vector, including its physical scale, under the plane unitary. -/
theorem identification_vector (hX : Ordered X) (hρ : 0 < ρ)
    (ht : ∀ i, 3 * ρ < X i 0) (hd : ∀ i j, i ≠ j → 4 * ρ < dist (X i) (X j)) :
    M.identification (tangent h p ha) (vector h X) =
      (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto
        (complexVector (bundle (η := Probe.law μ p) (fun i => Probe.representative h p (X i) ρ))) := by
  obtain ⟨u,hu⟩ := hX.exists_narrowing
  exact tendsto_nhds_unique (identification_tendsto h M (tangent h p ha) hX hu)
    (tendsto_record h p ha hu hρ ht hd)

private theorem segment_vacuum_plane {F : Radial.Ambient (Probe.law μ p)}
    (hF : Joint.Capped (μ := Probe.law μ p) F) (u : ℝ) :
    M.identification (tangent h p ha)
        (RealTime.segment M (tangent h p ha) hF 0 u (GNS.vacuum R)) =
      (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto (complexVector F) := by
  let hμ := tangent h p ha
  have hv : RealTime.multiplier hF (M.receiveIso hμ u (GNS.vacuum R)) = complexVector F := by
    apply Lp.ext
    filter_upwards [RealTime.multiplier_ae hF (M.receiveIso hμ u (GNS.vacuum R)),
      RealTime.Chain.receive_vacuum M hμ u, Complex.ofRealCLM.coeFn_compLp F] with ω he h₁ h₂
    simp only [he,h₁,mul_one,complexVector,h₂,Complex.ofRealCLM_apply]
  apply ext_inner_left ℂ
  intro ξ
  obtain ⟨η,rfl⟩ := (M.identification hμ).surjective ξ
  rw [LinearIsometryEquiv.inner_map_map, RealTime.segment_inner, hv, M.receiveIso_apply,
    RealTime.shift_zero]
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

private theorem ordered_of_cuts (X : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : RealTime.Chain.Between X (Equiv.refl _) b) (h₀ : b 0 = 0) : Ordered X := by
  refine ⟨fun i => ?_,hb.ordered⟩
  rw [← h₀]
  exact lt_of_le_of_lt (hb.increasing.monotone (Fin.zero_le i.castSucc)) (hb i).1

private theorem small_radius (X : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : RealTime.Chain.Between X (Equiv.refl _) b) (hX : Ordered X) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i, 3 * ρ < X i 0) ∧
      (∀ i j, i ≠ j → 4 * ρ < dist (X i) (X j)) ∧
      ∀ i : Fin n, ρ < X i 0 - b i.castSucc ∧ ρ < b i.succ - X i 0 := by
  have hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, 3*r < X i 0 := by
    refine eventually_all.mpr fun i => ?_
    have hp : 0 < X i 0 / 3 := by linarith only [hX.1 i]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with r hr
    linarith only [show r < X i 0 / 3 from hr]
  have hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 4*r < dist (X i) (X j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h' => (h' hij).elim
    have hpos := dist_pos.mpr (hX.injective.ne hij)
    have hp : 0 < dist (X i) (X j) / 4 := by linarith only [hpos]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with r hr _
    linarith only [show r < dist (X i) (X j) / 4 from hr]
  have hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin n,
      r < X i 0 - b i.castSucc ∧ r < b i.succ - X i 0 :=
    eventually_all.mpr fun i => Eventually.and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr (hb i).1)))
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr (hb i).2)))
  exact ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    (hi.and (hd.and hg))).exists

/-- Any choice of strictly intermediate planes starting at time zero
gives the same point vector. The empty product is the vacuum. -/
theorem vector_eq_chain (X : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : RealTime.Chain.Between X (Equiv.refl _) b) (h₀ : b 0 = 0) :
    vector h X =
      (List.ofFn fun i : Fin n => RealTime.Chain.magnetic h ha M (foot (X i))
        (sub_pos.mpr (hb i).1) (sub_pos.mpr (hb i).2)).prod (GNS.vacuum R) := by
  have hX := ordered_of_cuts X b hb h₀
  obtain ⟨ρ,hρ,ht,hd,hg⟩ := small_radius X b hb hX
  let F (i : Fin n) := Probe.representative h p (X i) ρ
  have hf (i : Fin n) : Joint.Capped (μ := Probe.law μ p) (F i) :=
    RealTime.Chain.magnetic_cap h p (X i) hρ
  have he : (List.ofFn fun i : Fin n => RealTime.Chain.magnetic h ha M (foot (X i))
      (sub_pos.mpr (hb i).1) (sub_pos.mpr (hb i).2)).prod =
      RealTime.Chain.word M (tangent h p ha) hf b := by
    unfold RealTime.Chain.word
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    exact RealTime.Chain.magnetic_at h ha M (X i) (hb i).1 (hb i).2 hρ
      (le_min (hg i).1.le (hg i).2.le)
  rw [he, RealTime.Chain.word_eq M _ hf hb.increasing.monotone
    (fun i => RealTime.Chain.shell_above (Probe.representative_shell h p (X i)) hρ (hg i).1)
    (fun i => RealTime.Chain.shell_below (Probe.representative_shell h p (X i)) hρ (hg i).2), h₀]
  apply (M.identification (tangent h p ha)).injective
  rw [identification_vector h ha M hX hρ ht hd, segment_vacuum_plane h ha M]

#check @identification_vector
#print axioms identification_vector
#check @vector_eq_chain
#print axioms vector_eq_chain

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
