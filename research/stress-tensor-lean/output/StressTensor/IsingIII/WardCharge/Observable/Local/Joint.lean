module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Magnetic
public import StressTensor.IsingIII.WardCharge.Observable.Local.Cut.Main

/-! Real and strict tube words belong to the same generator graph.
A common local charge suffices on each compact family of real tests.
After passage through the closed graph only the relative insertions
remain in the formula. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (ExtendsStress IsContinuation SeparatedKernel doubleCone)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology SchwartzMap InnerProductSpace

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {mesh : ℕ → ℝ} {p : NormalizationTest}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh mesh}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {V : JointDistribution 2 Λ} {K : SeparatedKernel Λ}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)
    (hY : ExtendsStress (D.joint M) Y σ τ V) (hK : IsContinuation V K) (hr : Reads V K)

variable {U : Fin 10 → OneParameterUnitaryGroup (GNS.space R)}
    (hU : ∀ k, MagneticFlow.Acts R Δ k (U k))

include hℓ hC hT hY hK hr hU

theorem word_action : HasWordAction Y (Edge.localAlg R) (fun k => (U k).U) := by
  refine hasWordAction h hY.regular (MagneticFlow.extension_magnetic D M hY) U
    (fun k => (hU k).2.2) ?_
  intro k b c _
  obtain ⟨u,η,hu⟩ := Contract.exists_doubleCone_window b c
  exact ⟨_,Contract.charge_paired hY.regular hY.tensor k u η,
    magnetic_action D M hℓ hC hT hY hK hr (hU k) hu⟩

variable {n : ℕ} {l : Fin n → Λ} {u : Current.Time} {η : Current.Space}
    (hl : LocalLabels Y (Edge.localAlg R) l) (hu : Current.Admissible {0} u η)

include hl hu

/-- The sum of all relative insertions is the strong derivative of
the original compact real word, for every prescribed real generator. -/
theorem real_graph (k : Fin 10) (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    (Y.wordVector l (fun i => JointField.complexify (f i)),
      ∑ i, Insertion.tested hY.regular hY.represents τ l i u η k f) ∈ generatorGraph (U k) := by
  obtain ⟨b,c,hbc,hsub⟩ := exists_word_doubleCone f hf
  obtain ⟨v,θ,hv⟩ := Contract.exists_doubleCone_window b c
  have hq := Contract.charge_paired hY.regular hY.tensor k v θ
  have ha := magnetic_action D M hℓ hC hT hY hK hr (hU k) hv
  have ho := StarCore.doubleCone_core h hbc
  obtain ⟨hop,hne⟩ := (StarCore.ConeImage.interval hbc).open_nonempty
  have hm := MagneticFlow.extension_magnetic D M hY
  have hlocal := localSlots_of_labels hY.regular hl hf hbc hsub
  have hd := derivative_sum h hY.regular hm ho ((hU k).2.2 _ hop hne) hq ha
    l (fun i => JointField.complexify (f i)) hlocal
  refine (mem_generatorGraph _ _ _).mpr (hd.congr_deriv ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Insertion.tested_eq_variation hY.regular hY.represents
    (MagneticFlow.extension_conserved D M hY) hY.locality l i k f (hf i) hu
    (Contract.admissible_mono (hsub i) hv)).symm

/-- Differentiability in the physical Hilbert space is proved through
the closed orbit graph, with no energy bound for the new letters. -/
theorem tube_action (k : Fin 10) {w : Position n} (hw : w ∈ forwardTube 2 n) (L : GNS.space R) :
    HasDerivAt (fun t => ⟪L,(U k).U t (vectors hY.regular hY.represents n l w)⟫_ℂ)
      ⟪L,∑ i, Insertion.vector hY.regular hY.represents τ l i u η k w⟫_ℂ 0 := by
  have hv := Insertion.word_edge hY.regular hY.represents hY.spectral l
  have he := WeakEdge.sum Finset.univ (fun i _ =>
    Insertion.vector_edge hY.regular hY.represents hY.spectral τ l i u η k)
  exact hv.hasDerivAt_right he (U k) (real_graph D M hℓ hC hT hY hK hr hU hl hu k) hw L

omit hl hu in
/-- All separating cuts, including the two exterior cuts, are evaluated
with the same ten unitary groups and the same slot response. -/
theorem cut_action :
    CutAction Y (Edge.localAlg R) (fun k => (U k).U) K
      (vectors hY.regular hY.represents) (Flux.response K τ) := by
  intro n m l hl x hx a hL hR
  let L := vectors hY.regular hY.represents n (fun j => Y.adjoint (l (Fin.castAdd m j.rev)))
    (wickRotate fun j : Fin n =>
      let y := x (Fin.castAdd m j.rev)
      ![a - y 0, y 1, y 2])
  let w := wickRotate (Block.future a (x ∘ Fin.natAdd n))
  have hw : w ∈ forwardTube 2 m :=
    Block.After.mem (A := ⟨m,l ∘ Fin.natAdd n,x ∘ Fin.natAdd n⟩)
      ⟨fun _ _ hij => hx (Nat.add_lt_add_left hij n),hR⟩
  have hs : LocalLabels Y (Edge.localAlg R) (l ∘ Fin.natAdd n) := fun j =>
    hl (Fin.natAdd n j)
  obtain ⟨η,_,_,hn⟩ := Contract.exists_shrinking_window
  obtain ⟨u,hu,_⟩ := hn 1 one_pos
  have hd (k : Fin 10) := tube_action D M hℓ hC hT hY hK hr hU hs hu k hw L
  refine ⟨cut_reading hY.regular hY.represents hY.spectral hK n m l x hx a hL hR,?_⟩
  rw [cut_future (fun j : Fin m => x (Fin.natAdd n j)) a]
  refine ⟨fun k => (hd k).differentiableAt,fun g => ?_⟩
  change cutDerivative U (coefficient g a) L
    (vectors hY.regular hY.represents m (l ∘ Fin.natAdd n) w) = _
  unfold cutDerivative
  simp only [fun k => (hd k).deriv,inner_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Insertion.cut_flux hY.regular hY.represents hY.spectral
    (MagneticFlow.extension_conserved D M hY) hY.locality hK hr hu n m l x hx a hL hR j g

end StressTensor.IsingIII.WardCharge.Observable.Local
end
