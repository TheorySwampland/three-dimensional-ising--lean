module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Window.Joint

/-! Radial extraction for a physically scaling joint field. A single
point is obtained for all compact tests of mass one. Signed tests give
the same point multiplied by their integral. No radial vector, radial
transformation law, or energy bound for the field is an input. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory
open QFTInfra.WightmanAxiom (JointField)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (RealAffiliatedOn)
open QuarterTurn (toSphere)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)


variable {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

/-- These are the physical components before multiplying by the Wick
phases. The graph uses the original vacuum of the joint field. -/
structure RadialLimit (s : FieldIdentity.Candidate J S) (O : Set (Point 2))
    (u : Fin 3 → Fin 3 → Sphere (Probe.law η p)) : Prop where
  energy : ∀ i j, Energy (Probe.scale h p) 3 (u i j)
  pairing : ∀ i j, ∀ n, ∀ Y ∈ box n, ∀ t : ℝ, 0 < t → (∀ k, t < -(Y k 0)) →
    ⟪embed (exterior h p ha Y), u i j⟫_ℂ =
      ⟪OPE.Buffered.Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - t • Radial.axis 0),
        (FieldIdentity.VacuumMap.ofJoint J s.regular (S i j)).damped t⟫_ℂ
  scale : ∀ i j, ∀ f : RealTest, Edge.Supported O f →
    ∃ x : Sphere (Probe.law η p),
      ((J.act (S i j) (JointField.complexify f) J.vacuum).val, x) ∈ (toSphere h p ha).graph ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 →
        ((J.act (S i j) (JointField.complexify (Diamond.scaleTest 0 (Real.log r) f)) J.vacuum).val,
          cubic (Probe.scale h p) x r) ∈ (toSphere h p ha).graph) ∧
      (∀ d : ℝ, d < 3 → extend (component (Probe.scale h p) d) x = 0) ∧
      Tendsto (cubic (Probe.scale h p) x) (𝓝[>] 0) (𝓝 ((((∫ y, f y) : ℝ) : ℂ) • u i j))

theorem RadialLimit.unit_pair {s : FieldIdentity.Candidate J S} {O : Set (Point 2)}
    {u : Fin 3 → Fin 3 → Sphere (Probe.law η p)} (hu : RadialLimit h p ha s O u)
    (i j : Fin 3) {n : ℕ} {Y : Config 2 n} (hY : Y ∈ box n) :
    ⟪embed (exterior h p ha Y), u i j⟫_ℂ =
      ⟪OPE.Buffered.Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0),
        s.points i j⟫_ℂ := by
  simpa only [one_smul, FieldIdentity.Candidate.points] using
    hu.pairing i j n Y hY 1 one_pos (fun k => one_lt_two.trans (box_time hY k))

theorem RadialLimit.unique {s : FieldIdentity.Candidate J S} {O O' : Set (Point 2)}
    {u v : Fin 3 → Fin 3 → Sphere (Probe.law η p)}
    (hu : RadialLimit h p ha s O u) (hv : RadialLimit h p ha s O' v) : u = v := by
  funext i j
  apply detect (outer h p ha) (total h p ha)
  rintro ⟨n, Y, hY⟩
  exact (hu.unit_pair h p ha i j hY).trans (hv.unit_pair h p ha i j hY).symm

theorem exists_unique_radial_limit (s : FieldIdentity.Candidate J S)
    {O : Set (Point 2)} {N : VonNeumannAlgebra (GNS.space R)}
    (ho : IsOpen O) (hz : (0 : Point 2) ∈ O)
    (hN : Geometry.Wedge.conjugate (DoubleCone.Vh h) N ≤ Modular.Bisognano.right R)
    (hl : ∀ i j, RealAffiliatedOn J (S i j) O N)
    (hs : ∀ i j, ∀ r : ℝ, 0 < r →
      J.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r 3 (S i j)) :
    ∃! u, RadialLimit h p ha s O u := by
  obtain ⟨g, hg, hm⟩ := unit_window ho hz
  let v := jointWindow h p ha s hN hl hg
  let u := fun i j => point h p ha (v i j)
  have hv := jointWindow_unit h p ha s hN hl hg hs hm
  have hu : RadialLimit h p ha s O u := by
    refine ⟨fun i j => point_energy h p ha (v i j), ?_, ?_⟩
    · intro i j n Y hY t ht hc
      apply point_pair_at h p ha (v i j) (hv i j) hY ht.le hc
      simpa only [hm, Complex.ofReal_one, one_smul] using
        jointWindow_damped h p ha s hN hl hg hs i j ht
    intro i j f hf
    let x := jointWindow h p ha s hN hl hf i j
    have hx := jointWindow_damped h p ha s hN hl hf hs i j one_pos
    have he : point h p ha x = (((∫ y, f y) : ℝ) : ℂ) • u i j :=
      point_eq_smul h p ha x (v i j) _ hx (hv i j)
    refine ⟨toSphere h p ha x, (toSphere h p ha).mem_graph x,
      fun _ hr hr' => jointWindow_graph h p ha s hN hl hf hs i j hr hr',
      (contraction_limit h p ha (QuarterTurn.toSphere_apply h p ha x) hx).1, ?_⟩
    rw [← he]
    exact point_limit h p ha x hx
  exact ⟨u, hu, fun _ hw => hw.unique h p ha hu⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
