module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Propagation
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Translation
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Schwartz
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Glue
public import StressTensor.IsingIII.OPE.Buffered.Tube.Section
public import StressTensor.IsingIII.Tilt.Main
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

/-! Construct one separated Euclidean kernel before choosing the external
word or its compact parameter set. The extension uses only the local
finite-component boost law and the joint Wightman conditions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel ExtendsStress)
open UniqueCFT.Radial (axis)

variable {Λ : Type*} {J : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    {X : Config 2 n}

theorem ordered_boundary (hs : JointSpectralSupport W) (n : ℕ) (l : Fin n → Λ) :
    HasBoundaryValue (orderedValue (W n l)) (W n l) := by
  intro f η hη
  refine (point_hasBoundaryValue (joint_spectrum hs n l) f η hη).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply integral_congr_ae
  filter_upwards with x
  rw [orderedValue_eq (joint_spectrum hs n l) (IsingI.approach_mem_forwardTube hη hε x)]

theorem wick_future (X : Config 2 n) (a : ℝ) :
    (fun k => wickRotate X k + Block.correction 0 a) = wickRotate (Block.future a X) := by
  funext k j
  by_cases hj : j = 0 <;>
    simp [Block.correction, Block.future, wickRotate, axis, hj]
  ring

/-- Strict Euclidean data read in absolute coordinates at any admissible origin. -/
theorem wick_at (hs : JointSpectralSupport W) (l : Fin n → Λ) (X : Config 2 n)
    (a : ℝ) (hp : ∀ k, a < X k 0) (hm : StrictMono fun k => X k 0) :
    orderedValue (W n l) (wickRotate X) = point (W n l) (wickRotate (Block.future a X)) := by
  rw [← wick_future]
  apply orderedValue_at (joint_spectrum hs _ _)
  rw [wick_future]
  exact Block.After.mem (A := ⟨n,l,X⟩) ⟨hm,hp⟩

theorem ordered_read (hs : JointSpectralSupport W) (A : Block Λ) (hA : A.Strict) :
    orderedValue (W A.size A.label) (wickRotate A.x) = Block.read W A :=
  wick_at hs A.label A.x _ (Block.origin_lt _) hA

private theorem slice_analytic (a : ℝ) (X : Config 2 n) :
    AnalyticAt ℝ (fun Y : Config 2 n => wickRotate (Block.future a Y)) X := by
  let v : Config 2 n := fun _ => a • axis 0
  exact ((UniqueCFT.Tube.wickLinear n).analyticAt (X-v)).comp_of_eq
    ((analyticAt_id (𝕜 := ℝ) (z := X)).sub (analyticAt_const (v := v))) rfl

private theorem order_stable (X : Config 2 n) :
    ∀ᶠ Y in 𝓝 X, ∀ i j, X i 0 < X j 0 → Y i 0 < Y j 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : X i 0 < X j 0
  · have hc (i : Fin n) : ContinuousAt (fun Y : Config 2 n => Y i 0) X :=
      ((continuous_apply (0 : Fin 3)).comp (continuous_apply i)).continuousAt
    exact ((hc i).eventually_lt (hc j) hij).mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => (hij h).elim

/-- A neighborhood of each separated real configuration has a single
analytic germ agreeing with every strict ordering found there. -/
theorem joint_germ (hJ : J.IsRegular) (hL : J.IsLocal) (hw : J.Represents W)
    (hs : JointSpectralSupport W) (hc : Tilt.Covariant J) (l : Fin n → Λ)
    (hx : Function.Injective X) :
    ∃ G : Config 2 n → ℂ, AnalyticAt ℝ G X ∧ ∀ᶠ Y in 𝓝 X, ∀ π : Equiv.Perm (Fin n),
      StrictMono (fun i => Y (π i) 0) →
        G Y = orderedValue (W n (l ∘ π)) (wickRotate (Y ∘ π)) := by
  let a := Block.origin X
  have hp (i : Fin n) : 0 < Block.future a X i 0 := by
    rw [Block.future_time]
    exact sub_pos.mpr (Block.origin_lt X i)
  have hi : Function.Injective (Block.future a X) :=
    fun _ _ h => hx (sub_left_inj.mp h)
  obtain ⟨π,hπ,U,F,ho,hv,hu,hF,he⟩ := Tilt.exists_branch hJ hw hs hc l hi hp
  have hall := propagate hL hw hs l hi hp hπ ho hv hu hF he
  have ha := analyticAt_of_differentiableOn_product ho hF hu
  refine ⟨fun Y => F (wickRotate (Block.future a Y)),
    (ha.restrictScalars (𝕜 := ℝ)).comp_of_eq (slice_analytic a X) rfl, ?_⟩
  have hpos : ∀ᶠ Y in 𝓝 X, ∀ i, a < Y i 0 := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply (0 : Fin 3)).comp (continuous_apply i)).continuousAt.eventually
      (lt_mem_nhds (Block.origin_lt X i))
  filter_upwards [order_stable X, hpos, (slice_analytic a X).continuousAt.eventually
    (ho.mem_nhds hu)] with Y hord hY hV ρ hρ
  have hcomp : Compatible (Block.future a X) ρ := by
    intro i j hij
    simp only [Block.future_time, sub_le_sub_iff_right]
    exact le_of_not_gt fun hgt => (hρ.monotone hij).not_gt (hord _ _ hgt)
  have ht : wickRotate (Block.future a Y) ∈ chamber ρ := by
    apply chamber_wick
    · intro i
      rw [Block.future_time]
      exact sub_pos.mpr (hY i)
    intro i j hij
    simp only [Block.future_time]
    exact sub_lt_sub_right (hρ hij) _
  exact (hall ρ hcomp ⟨hV,ht⟩).trans
    (wick_at hs (l ∘ ρ) (Y ∘ ρ) a (fun i => hY (ρ i)) hρ).symm

/-- Strict ordered readings used by the two-cut argument. -/
def Reads (W : JointDistribution 2 Λ) (K : SeparatedKernel Λ) : Prop :=
  ∀ A : Block Λ, A.Strict → K A.size A.label A.x = Block.read W A

theorem joint_continuation (hJ : J.IsRegular) (hL : J.IsLocal) (hw : J.Represents W)
    (hs : JointSpectralSupport W) (hc : Tilt.Covariant J) :
    ∃ K : SeparatedKernel Λ, IsContinuation W K ∧ Reads W K := by
  obtain ⟨K,ha,hp,ho⟩ := glue_kernel (fun n l X => orderedValue (W n l) (wickRotate X))
    (fun _ l _ hx => joint_germ hJ hL hw hs hc l hx)
  refine ⟨K,⟨ha,hp,fun n l => ⟨orderedValue (W n l),
    orderedValue_holomorphic (joint_spectrum hs n l),ordered_boundary hs n l,ho n l⟩⟩,?_⟩
  exact fun A hA => (ho A.size A.label A.x hA).trans (ordered_read hs A hA)

theorem extension_continuation {J₀ : JointField 2 H RealTime.Label} {σ : Λ}
    {τ : JointField.TensorLabel 2 Λ} (hY : ExtendsStress J₀ J σ τ W) :
    ∃ K : SeparatedKernel Λ, IsContinuation W K ∧ Reads W K :=
  joint_continuation hY.regular hY.locality hY.represents hY.spectral
    (Tilt.covariant_of_extension hY)

#check @ordered_boundary
#print axioms ordered_boundary
#check @ordered_read
#print axioms ordered_read
#check @joint_germ
#print axioms joint_germ
#check @joint_continuation
#print axioms joint_continuation
#check @extension_continuation
#print axioms extension_continuation

end StressTensor.IsingIII.OPE.Buffered.Tube
end
