module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Word
public import StressTensor.IsingIII.WardCharge.Observable.Local.Orbit.Main
public import StressTensor.IsingIII.StarCore.Prefix

/-! The two graph arguments for one local charge. The adjoint graph
propagates only the vacuum identity. A separate generator argument
then gives the strong derivative of an arbitrary local word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open StarCore (Magnetic magneticWord pairSpan HasPairCore LocalSlot)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {R : WightmanFamily 2} {Label : Type*} {O : Set (Point 2)}
    {J : JointField 2 (GNS.space R) Label} {σ : Label}
    {U : OneParameterUnitaryGroup (GNS.space R)} {Q : Module.End ℂ J.domain}
    {w : List (JointField.Letter 2 Label)}

/-- A vacuum pairing passes to simultaneous approximants of a word and
its adjoint. The charge enters only through its fixed vacuum vector. -/
theorem pair_closure {q x y : GNS.space R}
    (hq : ∀ v : List RealTest, LocalWord O v →
      ⟪q, GNS.vector R v⟫_ℂ = ⟪GNS.vector R v.reverse, q⟫_ℂ)
    (hxy : (x,y) ∈ (pairSpan R O).topologicalClosure) : ⟪q,x⟫_ℂ = ⟪y,q⟫_ℂ := by
  let S : Set (GNS.space R × GNS.space R) :=
    {p | ⟪q,p.1⟫_ℂ = ⟪p.2,q⟫_ℂ}
  have hc : IsClosed S := isClosed_eq (continuous_const.inner continuous_fst)
    (continuous_snd.inner continuous_const)
  have hs : (pairSpan R O : Set (GNS.space R × GNS.space R)) ⊆ S := by
    intro p hp
    change ⟪q,p.1⟫_ℂ = ⟪p.2,q⟫_ℂ
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨c,u,hu,rfl⟩ := hp
      simp only [inner_smul_right,inner_smul_left,starRingEnd_apply,star_star,hq u hu]
    | zero => simp
    | add p r _ _ hp hr =>
      simp only [Prod.fst_add,Prod.snd_add,inner_add_right,inner_add_left,hp,hr]
    | smul c p _ hp =>
      change ⟪q,c • p.1⟫_ℂ = ⟪c • p.2,q⟫_ℂ
      rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hp]
  exact closure_minimal hs hc hxy

/-- Small geometric motions of words from a fixed smaller open set
are still magnetic words in the charge region. -/
def LocalOrbits (U : OneParameterUnitaryGroup (GNS.space R)) (O : Set (Point 2)) : Prop :=
  ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (v : List RealTest), LocalWord V v → ∀ t, |t| < δ →
      ∃ u : List RealTest, LocalWord O u ∧ U.U t (GNS.vector R v) = GNS.vector R u

/-- The geometric derivative is tested here only on the original
real magnetic polynomials supported in the chosen region. -/
def MagneticAction (J : JointField 2 (GNS.space R) Label) (σ : Label)
    (O : Set (Point 2)) (U : OneParameterUnitaryGroup (GNS.space R))
    (Q : Module.End ℂ J.domain) : Prop :=
  ∀ (u : List RealTest), LocalWord O u →
    HasDerivAt (fun t => U.U t (GNS.vector R u))
      (variation Q (J.word (magneticWord σ u)) J.vacuum).val 0

/-- The empty word already forces the vacuum derivative to vanish. -/
theorem MagneticAction.vacuum (ha : MagneticAction J σ O U Q) :
    (GNS.vacuum R,0) ∈ generatorGraph U := by
  rw [mem_generatorGraph]
  simpa only [magneticWord,List.map_nil,JointField.word,List.prod_nil,variation,
    mul_one,one_mul,sub_self,smul_zero,LinearMap.zero_apply,Submodule.coe_zero,GNS.vacuum]
    using ha [] (by simp [LocalWord])

theorem magnetic_vacuum_pair (hJ : J.IsRegular) (hm : Magnetic J σ)
    (hq : Paired Q Q) (ha : MagneticAction J σ O U Q)
    (u : List RealTest) (hu : LocalWord O u) :
    ⟪(Q J.vacuum).val, GNS.vector R u⟫_ℂ =
      ⟪GNS.vector R u.reverse, (Q J.vacuum).val⟫_ℂ := by
  have hd := (generatorGraph_iff_pairing U _ _).mp
    ((mem_generatorGraph U _ _).mpr (ha u hu)) _ _ ha.vacuum
  rw [inner_zero_left,neg_zero,← hm.vacuum] at hd
  rw [← hm.2 u, ← hm.2 u.reverse]
  exact (vacuum_zero_iff hq (magnetic_paired hJ hm.1 u)).mp hd

/-- The derivative of a local joint word on the vacuum. The weak
identity on a total family is integrated over one common orbit interval,
so no estimates on differentiated polynomial approximants enter. -/
theorem derivative_of_local_word (h : IsMagneticCFTLimit ν z μ R Δ)
    (hJ : J.IsRegular) (hm : Magnetic J σ) (ho : HasPairCore R O)
    (hu : LocalOrbits U O) (hq : Paired Q Q) (ha : MagneticAction J σ O U Q)
    (hw : ∀ a ∈ w, LocalSlot J (Edge.localAlg R O) a) :
    HasDerivAt (fun t => U.U t (J.vector w)) (variation Q (J.word w) J.vacuum).val 0 := by
  obtain ⟨V,hV,hne,δ,hδ,hmove⟩ := hu
  let D : Set (GNS.space R) := {p | ∃ u, LocalWord V u ∧ p = GNS.vector R u}
  refine derivative_of_total_pairing U (D := D) ?_ ⟨δ,hδ,?_⟩
  · intro x hx
    exact (Wick.actualPair h.2.1.reconstruction).zero_of_local_orthogonal hV hne
      (fun u hu => hx _ ⟨u,hu,rfl⟩)
  rintro _ ⟨v,hv,rfl⟩ t ht
  obtain ⟨u,hu,he⟩ := hmove v hv t ht
  rw [he]
  refine ⟨_,(mem_generatorGraph U _ _).mpr (ha u hu),?_⟩
  have hp := pair_closure (magnetic_vacuum_pair hJ hm hq ha) (ho.prefix_apply h hJ hm hu hw)
  rw [← hm.2 u]
  exact skew_of_pair hq (magnetic_paired hJ hm.1 u) (word_paired hJ w) hp

end StressTensor.IsingIII.WardCharge.Observable.Local
end
