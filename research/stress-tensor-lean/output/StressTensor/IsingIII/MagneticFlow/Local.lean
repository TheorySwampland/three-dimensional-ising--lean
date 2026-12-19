module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Transfer
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Geometry

/-! # Local support and magnetic normalization of a single flow -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.WardCharge.Observable.Local (LocalOrbits)
open StressTensor.IsingIII.FieldIdentity (LocalWord)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open scoped ContDiff
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {k : Fin 10}

/-- The magnetic calibration and local word action of one specified
real one-parameter group. -/
def Acts (R : WightmanFamily 2) (Δ : ℝ) (k : Fin 10)
    (U : OneParameterUnitaryGroup (GNS.space R)) : Prop :=
  (∀ t, U.U t (GNS.vacuum R) = GNS.vacuum R) ∧
    (∀ (n : ℕ) (f : Fin n → RealTest), (∀ i, HasCompactSupport ⇑(f i)) →
      ∃ d : Fin n → RealTest,
        (∀ i x, d i x = (Δ - 3) * Ward.weight k x * f i x -
          fderiv ℝ (f i) x (Ward.velocity k x)) ∧
        HasDerivAt (fun t => U.U t (GNS.vector R (List.ofFn f)))
          (∑ i, GNS.vector R (List.ofFn (Function.update f i (d i)))) 0) ∧
    ∀ O : Set (Point 2), IsOpen O → O.Nonempty → LocalOrbits U O

/-- A single small ball and a common time interval work for all
words, including those of arbitrarily large length. -/
theorem local_orbits (U : OneParameterUnitaryGroup (GNS.space R))
    (F : ℝ → RealTest → RealTest) (L : ℝ → Point 2 → Point 2) (a : ℝ → ℝ)
    (hu : ∀ t v, U.U t (GNS.vector R v) = GNS.vector R (v.map (F t)))
    (hf : ∀ t f x, F t f x = a t * f (L t x))
    (h₀ : ∀ x, L 0 x = x) (hi : ∀ t x, L (-t) (L t x) = x)
    (hl : Continuous (fun z : ℝ × Point 2 => L z.1 z.2))
    (O : Set (Point 2)) (ho : IsOpen O) (hn : O.Nonempty) : LocalOrbits U O := by
  obtain ⟨p,hp⟩ := hn
  have hc : Continuous (fun z : ℝ × Point 2 => L (-z.1) z.2) :=
    hl.comp (continuous_fst.neg.prodMk continuous_snd)
  have hm : (0,p) ∈ (fun z : ℝ × Point 2 => L (-z.1) z.2) ⁻¹' O := by
    simpa only [Set.mem_preimage, neg_zero, h₀] using hp
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hc).mem_nhds hm)
  refine ⟨Metric.ball p δ, Metric.isOpen_ball, ⟨p,Metric.mem_ball_self hδ⟩,δ,hδ,?_⟩
  intro v hv t ht
  refine ⟨v.map (F t),?_,hu t v⟩
  intro g hg
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hg
  have hc' : Continuous (L (-t)) := hl.comp (continuous_const.prodMk continuous_id)
  have hk := (hv f hf').1.isCompact.image hc'
  have he : tsupport ⇑(F t f) ⊆ L (-t) '' tsupport ⇑f := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    refine ⟨L t x, subset_tsupport f ?_, hi t x⟩
    intro hz
    exact hx (by rw [hf, hz, mul_zero])
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) he, he.trans ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply hs (a := (t,x))
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt ht ((hv f hf').2 hx)

end StressTensor.IsingIII.MagneticFlow
