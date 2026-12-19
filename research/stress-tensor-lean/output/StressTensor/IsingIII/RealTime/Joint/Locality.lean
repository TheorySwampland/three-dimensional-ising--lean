module

public import QFTInfra.WightmanAxiom.Affiliation
public import QFTInfra.WightmanAxiom.CovariantTensor
public import StressTensor.IsingIII.RealTime.Joint.Field
public import StressTensor.IsingIII.RealTime.Local.Separated

/-! The joint field is local for all spacelike separated Schwartz
tests. Magnetic letters are affiliated with the original net in every
open set. All the tensor letters are affiliated with each containing
magnetic wedge. For complex tests we control the actual graph closure
on the common domain, including possible cancellations between parts. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
open QFTInfra.WightmanAxiom (IsAffiliated)
open UniqueCFT.Geometry UniqueCFT.Entropy.PulseWord.Algebra
open scoped ContDiff

def stressLabel : JointField.TensorLabel 2 Label := fun i j => some (i,j)

theorem Schur.Controlled.affiliated_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {A : ℕ → ℕ → E →L[ℂ] E} {K : ℕ → ℝ}
    (hA : Schur.Controlled U A K) (hU : PositiveSpectrum U) (N : VonNeumannAlgebra E) :
    IsAffiliated (hA.op hU) N ↔ Schur.SymmetricGraph.Affiliated (hA.closedGraph hU) N := by
  constructor
  · exact fun h X hX p hp => h.2 X hX p.ofLp hp
  exact fun h => ⟨hA.closable hU, fun X hX p hp => h X hX (WithLp.toLp 2 p) hp⟩

namespace Local

open _root_.StressTensor.IsingIII.RealTime.Oscillation (complexify)

/-- The same time interval works for all commutant elements. -/
theorem average_margin (R : WightmanFamily 2) {S O : Set (Point 2)} (ho : IsOpen O)
    (hs : IsCompact S) (hw : S ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X ∈ (Edge.localAlg R O).commutant,
      ∀ (χ : ℝ → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ),
      (∀ t ∈ tsupport χ, |t| < δ) →
        Average.op (evolution R) X hχ hc ∈ (Edge.localAlg R S).commutant := by
  let F (q : ℝ × Point 2) := q.2 + q.1 • Diamond.time
  have hF : Continuous F := continuous_snd.add (continuous_fst.smul continuous_const)
  have hm : {(0 : ℝ)} ×ˢ S ⊆ F ⁻¹' O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    change x + t • Diamond.time ∈ O
    rw [ht, zero_smul, add_zero]
    exact hw hx
  obtain ⟨u,v,hu,_,hu₀,hv,hs'⟩ := generalized_tube_lemma isCompact_singleton hs
    (ho.preimage hF) hm
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hu₀ rfl))
  refine ⟨δ,hδ,?_⟩
  intro X hX χ hχ hc hk
  apply Average.mem_commutant
  intro t ht
  have htu : t ∈ u := hd (by simpa [Metric.mem_ball, Real.dist_eq] using hk t ht)
  have hS : (fun x => x + t • Diamond.time) '' S ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    exact hs' (show (t,x) ∈ u ×ˢ v from ⟨htu,hv hx⟩)
  have hY : X ∈ (Edge.localAlg R ((fun x => x + t • Diamond.time) '' S)).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
      VonNeumannAlgebra.mem_commutant_iff.mp hX A (Edge.localAlg_mono R hS hA)
  rw [← Edge.localAlg_translation, Wedge.conjugate_commutant, Wedge.mem_conjugate] at hY
  change GNS.translation R (-(t • Diamond.time)) * X * GNS.translation R (t • Diamond.time)
    ∈ (Edge.localAlg R S).commutant at hY
  rw [← neg_smul] at hY
  exact hY

/-- Passing from two real parts to a single complex test requires a
common approximating sequence in the commutant. -/
theorem complex_average (P : PointMatrix R) (f : 𝓢(Point 2, ℂ)) {O : Set (Point 2)}
    (ho : IsOpen O) (hc : HasCompactSupport ⇑f) (hw : tsupport ⇑f ⊆ O)
    (ha : ∀ u : RealTest, Edge.Supported (tsupport ⇑f) u →
      Schur.SymmetricGraph.Affiliated ((P.controlled (complexify u)).closedGraph (spectrum R))
        (Edge.localAlg R (tsupport ⇑f))) :
    IsAffiliated (P.operator f) (Edge.localAlg R O) := by
  obtain ⟨δ,hδ,hmem⟩ := average_margin R ho hc.isCompact hw
  apply ((P.controlled f).affiliated_iff (spectrum R) _).mpr
  intro X hX
  apply (P.controlled f).preserve_limit (spectrum R)
  apply Average.smoothLimit
  intro x hx
  refine ⟨δ,hδ,?_⟩
  intro χ hχ hχc hχs
  let V := Average.op (evolution R) X hχ.continuous hχc
  have hv := hmem X hX χ hχ.continuous hχc hχs
  have hy : Smooth R (V x) := Average.smooth (evolution R) X hχ hχc hx
  have hpart (L : ℂ →L[ℝ] ℝ) :
      P.field (complexify (SchwartzMap.postcompCLM L f)) (V x) =
        V (P.field (complexify (SchwartzMap.postcompCLM L f)) x) := by
    let u : RealTest := SchwartzMap.postcompCLM L f
    have hu : Edge.Supported (tsupport ⇑f) u :=
      ⟨hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (part_support L f), part_support L f⟩
    exact ((P.controlled (complexify u)).closure_commutes (spectrum R)
      (ha u hu V hv) ((P.operator (complexify u)).le_closure.1 hx)).2
  have he : f = complexify (SchwartzMap.postcompCLM Complex.reCLM f) +
      Complex.I • complexify (SchwartzMap.postcompCLM Complex.imCLM f) := by
    ext q
    change f q = ((f q).re : ℂ) + Complex.I * ((f q).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  change P.field f (V x) = V (P.field f x)
  conv_lhs => rw [he, P.test_add _ _ hy, P.test_smul _ _ hy]
  conv_rhs => rw [he, P.test_add _ _ hx, P.test_smul _ _ hx, map_add, map_smul]
  rw [hpart, hpart]

end Local

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) {n : ℕ}

theorem joint_local : (D.joint M).IsLocal := by
  intro l k f g hs x
  apply Subtype.ext
  cases l with
  | none =>
    cases k with
    | none => exact Local.magnetic_magnetic h ha M f g hs x.property
    | some b => exact Local.magnetic_stress D M b.1 b.2 f g hs x.property
  | some a =>
    cases k with
    | none => exact Local.stress_magnetic D M a.1 a.2 f g hs x.property
    | some b => exact Local.stress_stress D M a.1 a.2 b.1 b.2 f g hs x.property

theorem joint_conservation : (D.joint M).ConservedTensor stressLabel :=
  ⟨D.joint_symmetric M, D.joint_traceless M, D.joint_conserved M⟩

theorem joint_preserves (a : Point 2) :
    (D.joint M).Preserves (GNS.translationUnitary R a) := by
  have ht (u : Point 2) (x : GNS.space R) (hx : Smooth R x) :
      Smooth R (GNS.translationUnitary R u x) := by
    rw [GNS.translationUnitary_apply, ← Tube.Z_real]
    exact Tube.smooth_Z R (Tube.real_closed _) hx
  refine ⟨GNS.translationUnitary_vacuum R a, fun x => ⟨fun hx => ?_, ht a x⟩⟩
  have he := ht (-a) _ hx
  rw [GNS.translationUnitary_neg, LinearIsometryEquiv.symm_apply_apply] at he
  exact he

theorem joint_translates (a : Point 2) (l : Label) :
    (D.joint M).Translates (GNS.translationUnitary R a) a l := by
  intro f g hg x y hxy
  have he : g = f.compSubConstCLM ℂ a := SchwartzMap.ext hg
  rw [he, D.joint_act M l _ y, ← hxy]
  exact D.joint_translation M l f a x

theorem joint_letterOp (l : Label) (f : 𝓢(Point 2, ℂ)) :
    (D.joint M).letterOp (l,f) = (D.letter M l).operator f := rfl

theorem tensor_affiliated (f : Window) (e : Circle) (b : Point 2)
    (hf : ∀ a, Edge.Supported (Schur.region e b) (f a)) :
    IsAffiliated (D.tensorOp M f) (Edge.localAlg R (Schur.region e b)) :=
  ((D.tensor_controlled M f).affiliated_iff (spectrum R) _).mpr (D.wedge_affiliated M f e b hf)

theorem magnetic_affiliated_on {O : Set (Point 2)} (ho : IsOpen O) :
    (D.joint M).AffiliatedOn none O (Edge.localAlg R O) := by
  intro f hc hw
  rw [D.joint_letterOp]
  exact Local.complex_average (Chain.magneticMatrix h ha M) f ho hc hw
    (fun _ hu => Chain.magnetic_affiliated h ha M hu)

theorem stress_affiliated_on (i j : Fin 3) (e : Circle) (b : Point 2) :
    (D.joint M).AffiliatedOn (some (i,j)) (Schur.region e b)
      (Edge.localAlg R (Schur.region e b)) := by
  intro f hc hw
  rw [D.joint_letterOp]
  let P := D.matrix M i j
  apply ((P.controlled f).affiliated_iff (spectrum R) _).mpr
  apply (P.controlled f).wedge_affiliated h M ha e b one_pos
  intro X hX
  obtain ⟨g,hg,hp⟩ := Boundary.on_support D M hc.isCompact hw hX
  have hx := M.generator_selfAdjoint (tangent h p ha) X hX
  apply Average.smoothLimit_pairing (evolution R) X (spectrum R)
  intro y hy
  refine ⟨g,hg,?_⟩
  intro χ hχ hχc hχs x hx'
  let V := Average.op (evolution R) X hχ.continuous hχc
  have hv : V.adjoint = V := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (Average.selfAdjoint (evolution R) X hx hχ.continuous hχc).star_eq
  have hu : Smooth R (V x) := Average.smooth (evolution R) X hχ hχc hx'
  have ht : Smooth R (V y) := Average.smooth (evolution R) X hχ hχc hy
  change ⟪x, D.stress M i j f (V y)⟫_ℂ = ⟪x, V (D.stress M i j f y)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left V, hv, D.stress_integral M i j f hx' ht,
    D.stress_integral M i j f hu hy]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : f q = 0
  · simp only [hq, zero_mul]
  exact congrArg (f q * ·) (hp χ hχ hχc hχs q (subset_tsupport ⇑f hq) i j x y hx' hy).symm

theorem joint_wedge (e : Circle) (b : Point 2) (l : Label) :
    (D.joint M).AffiliatedOn l (Schur.region e b) (Edge.localAlg R (Schur.region e b)) := by
  cases l with
  | none => exact D.magnetic_affiliated_on M (Separate.open_region e b)
  | some a => exact D.stress_affiliated_on M a.1 a.2 e b

end Source
end StressTensor.IsingIII.RealTime
end
