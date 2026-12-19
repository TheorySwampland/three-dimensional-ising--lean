module

public import StressTensor.IsingIII.Generation.Parity.Basic
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Unit
public import UniqueCFT.Conformal.Radial.Parity
import UniqueCFT.Entropy.Planar.RigidGerm
import IsingI.Cluster

/-! Spin reversal of a Wightman word agrees with negating every
field evaluation on the actual time-zero record. The transfer to
the variance law keeps its factor at every word length. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Parity

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)

open StressTensor.IsingIII.OPE.Buffered
open UniqueCFT.Coupling (globalGerm)
attribute [local instance] Wick.plane_le

variable {p : NormalizationTest} {a : ℕ → ℝ} {n : ℕ}

/-- The parity of every joint test is determined by its arity. -/
theorem flip_joint {E : Wick.Euclidean 2} (P : Wick.Pair E R) (φ : Test 2 n) :
    flip h (P.joint n φ) = (-1 : ℂ) ^ n • P.joint n φ := by
  let A := (flip h).toContinuousLinearEquiv.toContinuousLinearMap.comp (P.joint n)
  let B := (-1 : ℂ) ^ n • P.joint n
  change A φ = B φ
  refine (isClosed_eq A.continuous B.continuous).closure_subset_iff.mpr
    ?_ (IsingI.schwartzTensorDensity n φ)
  intro ψ hψ
  change A ψ = B ψ
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨f, hf⟩ := hψ
    change flip h (P.joint n ψ) = (-1 : ℂ) ^ n • P.joint n ψ
    rw [P.joint_ofFn f ψ hf, flip_vector, List.length_ofFn]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

theorem flip_word {E : Wick.Euclidean 2} (P : Wick.Pair E R) (u : OrderedTest n) :
    flip h (P.word u) = (-1 : ℂ) ^ n • P.word u := by
  obtain ⟨φ, hφ⟩ := Wick.matches_exists (Wick.orderedSource u)
  rw [Wick.Pair.word, ← P.joint_eq_ket hφ, flip_joint]

section Pullback

variable {η : FieldLaw} (hη : IsSubsequentialScalingLimit ν p a η)

/-- Simultaneous spin reversal on the complex L² space of the whole law. -/
def pull : Lp ℂ 2 η.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 η.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (Radial.neg_preserving hη)

theorem pull_ae (x : Lp ℂ 2 η.toMeasure) :
    pull hη x =ᵐ[η.toMeasure] fun ω => x (-ω) :=
  Lp.coeFn_compMeasurePreserving x (Radial.neg_preserving hη)

theorem pull_twice (x : Lp ℂ 2 η.toMeasure) : pull hη (pull hη x) = x := by
  apply Lp.ext
  refine ((pull_ae hη _).trans
    ((Radial.neg_preserving hη).quasiMeasurePreserving.ae_eq_comp (pull_ae hη x))).trans ?_
  exact Eventually.of_forall fun ω => congrArg x (neg_neg ω)

theorem measurable_neg_germ (U : Set ℂ) :
    Measurable[Coupling.localGerm U, Coupling.localGerm U] (fun ω : TemperedField => -ω) :=
  Coupling.measurable_localGerm_of_motion (F := Homeomorph.refl (Point 2))
    (g := Homeomorph.refl ℂ) uniformContinuous_id (fun _ => rfl) Radial.neg_local U

theorem pull_plane {x : Lp ℂ 2 η.toMeasure} (hx : x ∈ Wick.plane η) :
    pull hη x ∈ Wick.plane η := by
  have hx' : AEStronglyMeasurable[globalGerm] x η.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hx
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine ⟨hx'.mk x ∘ (fun ω => -ω),
    hx'.stronglyMeasurable_mk.comp_measurable (measurable_neg_germ Set.univ), ?_⟩
  exact (pull_ae hη x).trans
    ((Radial.neg_preserving hη).quasiMeasurePreserving.ae_eq_comp hx'.ae_eq_mk)

theorem pull_project (x : Lp ℂ 2 η.toMeasure) :
    pull hη ((Wick.plane η).starProjection x) =
      (Wick.plane η).starProjection (pull hη x) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (pull_plane hη ((Wick.plane η).starProjection_apply_mem x)) ?_
  intro y hy
  rw [← map_sub, ← (pull hη).inner_map_map _ y, pull_twice]
  exact Submodule.starProjection_inner_eq_zero x _ (pull_plane hη hy)

theorem pull_ordered (u : OrderedTest n) :
    pull hη (u.vector hη) = (-1 : ℂ) ^ n • u.vector hη := by
  apply Lp.ext
  have he := (pull_ae hη (u.vector hη)).trans
    ((Radial.neg_preserving hη).quasiMeasurePreserving.ae_eq_comp (u.vector_ae hη))
  filter_upwards [he, u.vector_ae hη, Lp.coeFn_smul ((-1 : ℂ) ^ n) (u.vector hη)]
    with ω h₁ h₂ h₃
  have hn (i : Fin n) : (-ω) (u.f i) = (-1 : ℝ) * ω (u.f i) := by
    rw [neg_one_mul]
    rfl
  rw [h₁, h₃, Pi.smul_apply, h₂]
  change u.eval (-ω) = (-1 : ℂ) ^ n • u.eval ω
  simp only [OrderedTest.eval, hn, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, smul_eq_mul]

theorem pull_record (u : OrderedTest n) :
    pull hη (Wick.record hη ⟨n, u⟩).val = (-1 : ℂ) ^ n • (Wick.record hη ⟨n, u⟩).val := by
  change pull hη ((Wick.plane η).starProjection (u.vector hη)) =
    (-1 : ℂ) ^ n • (Wick.plane η).starProjection (u.vector hη)
  rw [pull_project, pull_ordered, map_smul]

end Pullback

variable (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem identification (x : GNS.space R) :
    (M.identification hμ (flip h x)).val = pull hμ (M.identification hμ x).val := by
  let J := (Wick.plane (Probe.law μ p)).subtypeₗᵢ.comp (M.identification hμ).toLinearIsometry
  let P := Wick.actualPair h.2.1.reconstruction
  change J (flip h x) = pull hμ (J x)
  refine P.total_words.induction (P := fun y => J (flip h y) = pull hμ (J y))
    (isClosed_eq (J.continuous.comp (flip h).continuous) ((pull hμ).continuous.comp J.continuous))
    ?_ ?_ ?_ ?_ x
  · rintro ⟨n, u⟩
    change (M.identification hμ (flip h (P.word u))).val =
      pull hμ (M.identification hμ (P.word u)).val
    rw [flip_word, map_smul, Magnetic.identification_word h M hμ]
    change (-1 : ℂ) ^ n • ((Joint.probeScale μ p : ℂ) ^ n • (Wick.record hμ ⟨n, u⟩).val) =
      pull hμ ((Joint.probeScale μ p : ℂ) ^ n • (Wick.record hμ ⟨n, u⟩).val)
    rw [map_smul, pull_record, smul_comm]
  · simp only [map_zero]
  · intro y w hy hw
    simp only [map_add, hy, hw]
  · intro c y hy
    simp only [map_smul, hy]

theorem identification_ae (x : GNS.space R) :
    (M.identification hμ (flip h x)).val =ᵐ[(Probe.law μ p).toMeasure]
      fun ω => (M.identification hμ x).val ((-1 : ℝ) • ω) := by
  rw [identification h M hμ]
  refine (pull_ae hμ (M.identification hμ x).val).trans ?_
  exact Eventually.of_forall fun ω => congrArg (M.identification hμ x).val (neg_one_smul ℝ ω).symm

/-- The original fixed vectors are exactly the actual plane records
unchanged by spin reversal in the variance law. -/
theorem flip_iff (x : GNS.space R) :
    flip h x = x ↔ (M.identification hμ x).val =ᵐ[(Probe.law μ p).toMeasure]
      fun ω => (M.identification hμ x).val ((-1 : ℝ) • ω) := by
  have he := identification_ae h M hμ x
  constructor
  · intro hx
    rwa [hx] at he
  · intro hx
    exact (M.identification hμ).injective (Subtype.ext (Lp.ext (he.trans hx.symm)))

end StressTensor.IsingIII.Generation.Parity
end
