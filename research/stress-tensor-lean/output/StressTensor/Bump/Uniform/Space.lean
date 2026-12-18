module

public import StressTensor.Mollifier.Jet
public import OSReconstruction.SCV.SchwartzComplete

/-! Symmetric tensor tests on one compact support form a closed subset
of nine copies of Schwartz space. A switch also allows us to work
entirely on the traceless subspace. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter TopologicalSpace QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mollifier (test_sub support_sub)
open scoped Topology

abbrev Rows := Fin 3 → Fin 3 → RealTest
abbrev Window := Point 2 → Tensor
abbrev Reading := Window → ℝ

/-- The parameter tf imposes the trace restriction only when requested. -/
structure Test (K : Set (Point 2)) (tf : Bool) (H : Window) : Prop where
  smooth : IsTensorTest H
  support : tsupport H ⊆ K
  trace : tf = true → ∀ x, (H x).trace = 0

variable {K : Set (Point 2)} {tf : Bool} {F G H : Window}

theorem Test.zero (K : Set (Point 2)) (tf : Bool) : Test K tf 0 :=
  ⟨⟨HasCompactSupport.zero, fun _ => Matrix.isSymm_zero, fun _ _ => contDiff_const⟩,
    by simp, fun _ _ => Matrix.trace_zero _ _⟩

theorem Test.sub (hF : Test K tf F) (hG : Test K tf G) (c : ℝ) :
    Test K tf (fun x => F x - c • G x) := by
  refine ⟨test_sub hF.smooth hG.smooth c, support_sub hF.support hG.support c, ?_⟩
  intro ht x
  rw [Matrix.trace_sub, Matrix.trace_smul, hF.trace ht, hG.trace ht, smul_zero, sub_zero]

def read (u : Rows) : Window := fun x => Matrix.of fun i j => u i j x

def carrier (K : Set (Point 2)) (tf : Bool) : Set Rows :=
  {u | ∀ i j x, u i j x = u j i x} ∩
  {u | ∀ i j x, x ∉ K → u i j x = 0} ∩
  {u | tf = true → ∀ x, ∑ i, u i i x = 0}

theorem eval_continuous (i j : Fin 3) (x : Point 2) :
    Continuous (fun u : Rows => u i j x) := by
  have h : Continuous (fun u : Rows => u i j) := (continuous_apply j).comp (continuous_apply i)
  have he : Continuous (fun f : BoundedContinuousFunction (Point 2) ℝ => f x) := continuous_eval_const x
  exact he.comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Point 2) ℝ).continuous.comp h)

theorem closed (K : Set (Point 2)) (tf : Bool) : IsClosed (carrier K tf) := by
  unfold carrier
  simp only [Set.ofPred_forall]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun x => isClosed_eq (eval_continuous i j x) (eval_continuous j i x)
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (eval_continuous i j x) continuous_const
  · exact isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_eq (continuous_finsetSum _ fun i _ => eval_continuous i i x) continuous_const

theorem baire (K : Set (Point 2)) (tf : Bool) : BaireSpace ↥(carrier K tf) := by
  have : (uniformity RealTest).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have : IsCompletelyPseudoMetrizableSpace RealTest :=
    IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  have : IsCompletelyPseudoMetrizableSpace ↥(carrier K tf) :=
    (closed K tf).isCompletelyPseudoMetrizableSpace
  infer_instance

theorem read_test (hK : IsCompact K) (u : ↥(carrier K tf)) : Test K tf (read u.val) := by
  have hs : tsupport (read u.val) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    exact by_contra fun hn => hx (Matrix.ext fun i j => u.property.1.2 i j x hn)
  exact ⟨⟨hK.of_isClosed_subset (isClosed_tsupport _) hs,
    fun x => Matrix.ext fun i j => u.property.1.1 j i x,
    fun i j => (u.val i j).smooth _⟩, hs, fun ht x => u.property.2 ht x⟩

def Test.pack (h : Test K tf H) : ↥(carrier K tf) :=
  ⟨fun i j => (Mollifier.entry_compact h.smooth.1 i j).toSchwartzMap (h.smooth.2.2 i j),
    ⟨⟨fun i j x => (h.smooth.2.1 x).apply j i,
      fun i j _ hx => congrArg (fun A : Tensor => A i j)
        (image_eq_zero_of_notMem_tsupport (fun he => hx (h.support he)))⟩,
      fun ht x => h.trace ht x⟩⟩

theorem Test.read_pack (h : Test K tf H) : read h.pack.val = H := rfl

end StressTensor.Bump.Uniform
end
