module

public import StressTensor.IsingIII.FieldIdentity.Candidate
public import StressTensor.IsingIII.FieldIdentity.Pairing
public import StressTensor.IsingIII.FieldIdentity.Cyclic.Main

/-! # Complex components on the intersection of the two domains -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

theorem conjugate_compact {f : 𝓢(Point 2, ℂ)} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(JointField.conjugate f) :=
  hf.comp_left (g := conj) (map_zero _)

theorem letter_formal (hr : J.IsRegular) {l : Λ} (hl : J.adjoint l = l)
    (f : 𝓢(Point 2, ℂ)) :
    (J.letterOp (l,JointField.conjugate f)).IsFormalAdjoint (J.letterOp (l,f)) := by
  apply LinearPMap.IsFormalAdjoint.symm
  intro x y
  have he := hr.adjoint l f x y
  rw [hl] at he
  exact he

variable (s : Candidate J S) (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    {c : ℂ} (hd : Detects h s.points (bT D M) c)

include hd in
/-- Moving the conjugate test across the inner product conjugates the
coefficient once. No energy estimate on the candidate is involved. -/
theorem Candidate.component_intersection (i j : Fin 3) {f : 𝓢(Point 2, ℂ)}
    (hf : HasCompactSupport ⇑f) (x : J.domain) (hx : Smooth R x.val) :
    (J.act (S i j) f x).val = conj c • D.stress M i j f x.val := by
  have hc := conjugate_compact hf
  obtain ⟨e,b,hb⟩ := wedge_contains hc.isCompact
  have hs := s.wedge e b i j _ hc hb
  have ht := D.joint_wedge M e b (some (i,j)) _ hc hb
  refine affiliated_formal_intersection (letter_formal s.regular (s.self i j) f)
    (letter_formal (D.joint_regular M) (l := some (i,j)) rfl f)
    hs ht (wedge_cyclic h e b) (v := D.stress M i j (JointField.conjugate f) (GNS.vacuum R))
    ?_ ((D.joint M).letterOp _ |>.mem_graph (D.joint M).vacuum)
    ((J.letterOp _).mem_graph x) ((D.joint M).letterOp _ |>.mem_graph ⟨x.val,hx⟩)
  rw [← s.component_vacuum D M hd i j hc, ← s.vacuum]
  exact (J.letterOp _).mem_graph J.vacuum

end StressTensor.IsingIII.FieldIdentity
