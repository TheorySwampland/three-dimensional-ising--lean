module

public import StressTensor.IsingIII.FieldIdentity.Candidate
public import StressTensor.IsingIII.FieldIdentity.Pairing
public import StressTensor.IsingIII.FieldIdentity.Cyclic.Main
public import StressTensor.IsingIII.StarCore.Magnetic.Basic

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

theorem letter_real_formal (hr : J.IsRegular) {l : Λ} (hl : J.adjoint l = l) (f : RealTest) :
    (J.letterOp (l,JointField.complexify f)).IsFormalAdjoint
      (J.letterOp (l,JointField.complexify f)) := by
  simpa only [StarCore.magnetic_real] using letter_formal hr hl (JointField.complexify f)

variable (s : Candidate J S) (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    {c : ℂ} (hd : Detects h s.points (bT D M) c)

include hd in
/-- The commutant orbit is used only for the real tests. -/
theorem Candidate.real_intersection (i j : Fin 3) {f : RealTest}
    (hf : HasCompactSupport ⇑f) (x : J.domain) (hx : Smooth R x.val) :
    (J.act (S i j) (JointField.complexify f) x).val =
      conj c • D.stress M i j (JointField.complexify f) x.val := by
  have hc : HasCompactSupport ⇑(JointField.complexify f) :=
    hf.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨e,b,hb⟩ := wedge_contains hf.isCompact
  have hs := s.wedge e b i j f hf hb
  have ht := D.joint_wedge M e b (some (i,j)) _ hc (by rwa [StarCore.magnetic_tsupport])
  refine affiliated_formal_intersection (letter_real_formal s.regular (s.self i j) f)
    (letter_real_formal (D.joint_regular M) (l := some (i,j)) rfl f)
    hs ht (wedge_cyclic h e b) (v := D.stress M i j (JointField.complexify f) (GNS.vacuum R))
    ?_ ((D.joint M).letterOp _ |>.mem_graph (D.joint M).vacuum)
    ((J.letterOp _).mem_graph x) ((D.joint M).letterOp _ |>.mem_graph ⟨x.val,hx⟩)
  rw [← s.component_vacuum D M hd i j hc, ← s.vacuum]
  exact (J.letterOp _).mem_graph J.vacuum

include hd in
/-- Real and imaginary parts act on the same original input. No
affiliation of the closed complex sum is required. -/
theorem Candidate.component_intersection (i j : Fin 3) {f : 𝓢(Point 2, ℂ)}
    (hf : HasCompactSupport ⇑f) (x : J.domain) (hx : Smooth R x.val) :
    (J.act (S i j) f x).val = conj c • D.stress M i j f x.val := by
  let r : RealTest := SchwartzMap.postcompCLM Complex.reCLM f
  let t : RealTest := SchwartzMap.postcompCLM Complex.imCLM f
  have hr : HasCompactSupport ⇑r := hf.comp_left (g := Complex.re) Complex.zero_re
  have ht : HasCompactSupport ⇑t := hf.comp_left (g := Complex.im) Complex.zero_im
  have he : f = JointField.complexify r + Complex.I • JointField.complexify t := by
    ext q
    change f q = ((f q).re : ℂ) + Complex.I * ((f q).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [he, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, s.real_intersection D M hd i j hr x hx,
    s.real_intersection D M hd i j ht x hx]
  change _ = conj c • (D.matrix M i j).field _ x.val
  rw [(D.matrix M i j).test_add _ _ hx, (D.matrix M i j).test_smul _ _ hx,
    smul_add, smul_comm Complex.I (conj c)]

end StressTensor.IsingIII.FieldIdentity
