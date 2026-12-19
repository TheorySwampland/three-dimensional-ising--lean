module

public import StressTensor.IsingIII.Generation.Algebra
public import StressTensor.IsingIII.Generation.Cyclic.Main
public import StressTensor.IsingIII.Generation.Lift.Polar
import StressTensor.IsingIII.StarCore.Field.Adjoint

/-! Local tensor words belong to the closed vacuum orbit of the algebra
defined using real tensor smearings. It suffices to close one real letter
at a time, so no adjoint rule on the selected labels is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Orbit

open QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open UniqueCFT.Modular (complexOrbit)
open scoped SchwartzMap LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} {J : JointField 2 H Λ} {S : JointField.TensorLabel 2 Λ}
    {B : H →L[ℂ] H} {O : Set (Point 2)}

/-- A single real component is one of the real tensor smearings. -/
private theorem single_op (J : JointField 2 H Λ) (S : JointField.TensorLabel 2 Λ)
    (i j : Fin 3) (f : RealTest) :
    tensorOp J S (Pi.single (i, j) f) =
      StarCore.letterOp J (S i j, JointField.complexify f) := by
  refine LinearPMap.ext rfl ?_
  intro x hx _
  change tensorOp J S (Pi.single (i, j) f) (⟨x, hx⟩ : J.domain) =
    (J.act (S i j) (JointField.complexify f) ⟨x, hx⟩).val
  rw [tensorOp_apply, Finset.sum_eq_single (i, j)]
  · rw [Pi.single_eq_same]
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

private theorem fixed_of_graph {T : H →ₗ.[ℂ] H}
    (hg : DoubleCone.Graph.Preserves T.closure.graph B) (x : T.domain)
    (hx : B x.val = x.val) : B (T x) = T x := by
  have hp := LinearPMap.le_graph_of_le T.le_closure (T.mem_graph x)
  have hq : (B x.val, B (T x)) ∈ T.closure.graph := hg _ hp
  rw [hx] at hq
  obtain ⟨y, hy, he⟩ := T.closure.mem_graph_iff.mp hp
  obtain ⟨z, hz, hf⟩ := T.closure.mem_graph_iff.mp hq
  have hzy : z = y := Subtype.ext (hz.trans hy.symm)
  exact hf.symm.trans ((congrArg T.closure hzy).trans he)

variable [CompleteSpace H]

private theorem fixed_real (hJ : J.IsRegular) (hB : B ∈ (algebra J S O).commutant)
    (i j : Fin 3) {f : RealTest} (hf : DoubleCone.Window.Local O f)
    (x : J.domain) (hx : B x.val = x.val) :
    B (J.act (S i j) (JointField.complexify f) x).val =
      (J.act (S i j) (JointField.complexify f) x).val := by
  let F : DoubleCone.TensorTest O := ⟨Pi.single (i, j) f, by
    intro a
    by_cases ha : a = (i, j)
    · rw [ha, Pi.single_eq_same]
      exact hf
    rw [Pi.single_eq_of_ne ha]
    exact DoubleCone.Window.Local.zero _⟩
  have he : tensorOp J S F.val = StarCore.letterOp J (S i j, JointField.complexify f) :=
    single_op J S i j f
  have hc : (tensorOp J S F.val).IsClosable := by
    rw [he]
    exact StarCore.letterOp_closable hJ _
  have hg := preserves_graph J S hB F hc
  rw [he] at hg
  exact fixed_of_graph hg x hx

/-- A commutant operator fixing a domain vector also fixes the result
of acting on it by any local complex component. -/
theorem fixed_letter (hJ : J.IsRegular) (hB : B ∈ (algebra J S O).commutant)
    (i j : Fin 3) {f : 𝓢(Point 2, ℂ)} (hc : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ O)
    (x : J.domain) (hx : B x.val = x.val) :
    B (J.act (S i j) f x).val = (J.act (S i j) f x).val := by
  have hp (L : ℂ →L[ℝ] ℝ) :
      B (J.act (S i j) (JointField.complexify (SchwartzMap.postcompCLM L f)) x).val =
        (J.act (S i j) (JointField.complexify (SchwartzMap.postcompCLM L f)) x).val := by
    have ht : tsupport ⇑(SchwartzMap.postcompCLM L f) ⊆ tsupport ⇑f :=
      tsupport_comp_subset (map_zero L) f
    exact fixed_real hJ hB i j
      ⟨hc.isCompact.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hs⟩ x hx
  have he : f = JointField.complexify (SchwartzMap.postcompCLM Complex.reCLM f) +
      Complex.I • JointField.complexify (SchwartzMap.postcompCLM Complex.imCLM f) := by
    apply SchwartzMap.ext
    intro y
    change f y = ((f y).re : ℂ) + Complex.I * ((f y).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [he]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul, hp]

theorem fixed_word (hJ : J.IsRegular) (hB : B ∈ (algebra J S O).commutant)
    (hΩ : B J.vacuum.val = J.vacuum.val) {w : Word} (hw : JointField.IsLocalWord O w) :
    B (vector J S w) = vector J S w := by
  induction w with
  | nil => exact hΩ
  | cons a w ih =>
    obtain ⟨⟨i, j⟩, f⟩ := a
    have hf := hw _ (List.mem_cons_self ..)
    have ht : JointField.IsLocalWord O w := fun b hb => hw b (List.mem_cons.mpr (.inr hb))
    rw [vector_cons]
    exact fixed_letter hJ hB i j hf.1 hf.2 _ (ih ht)

variable (S)

/-- The closed vacuum orbit contains the local words even for an arbitrary
region, before invoking the spectral condition. -/
theorem local_le (hJ : J.IsRegular) (O : Set (Point 2)) :
    localSpace J S O ≤ (complexOrbit (algebra J S O) J.vacuum.val).topologicalClosure := by
  let P := (complexOrbit (algebra J S O) J.vacuum.val).topologicalClosure.starProjection
  have hP : P ∈ (algebra J S O).commutant := Lift.projection_mem (Ω := J.vacuum.val) rfl
  have hΩ : P J.vacuum.val = J.vacuum.val := Lift.projection_vacuum (N := algebra J S O) rfl
  unfold localSpace
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨w, hw, rfl⟩
  exact Submodule.starProjection_eq_self_iff.mp (fixed_word hJ hP hΩ hw)

/-- Every pure tensor word belongs to the closed bounded vacuum orbit
of the tensor algebra of any nonempty open region. -/
theorem space_le {W : JointDistribution 2 Λ} (hJ : J.IsRegular) (hW : J.Represents W)
    (hs : JointSpectralSupport W) (ho : IsOpen O) (hn : O.Nonempty) :
    space J S ≤ (complexOrbit (algebra J S O) J.vacuum.val).topologicalClosure := by
  rw [← Cyclic.localSpace_eq S hJ hW hs ho hn]
  exact local_le S hJ O

end StressTensor.IsingIII.Generation.Orbit
end
