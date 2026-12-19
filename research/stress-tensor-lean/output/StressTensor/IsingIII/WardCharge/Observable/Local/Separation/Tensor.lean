module

public import QFTInfra.WightmanAxiom.JointField
public import QFTModel.Ising3D.Definition
public import UniqueCFT.Field.Spectrum.Minkowski
import IsingI.Cluster
import StressTensor.IsingIII.WardCharge.Surface.Boundary

/-! Local tensor density in an open subset of configuration space.
A finite family of product cutoffs removes the support one piece at a
time. This permits applying locality to a joint test with correlated
adjacent variables. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Separation

open Filter Set Metric QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped Topology SchwartzMap

variable {n : ℕ} {U : Set (Config 2 n)} {L : Test 2 n →L[ℂ] ℂ}

private def Good (U : Set (Config 2 n)) (f : Fin n → 𝓢(Point 2, ℂ)) : Prop :=
  (∀ i, HasCompactSupport ⇑(f i)) ∧
    ∀ x : Config 2 n, (∀ i, x i ∈ tsupport ⇑(f i)) → x ∈ U

private def patch (f : Fin n → 𝓢(Point 2, ℂ)) : Set (Config 2 n) :=
  interior {x | ∀ i, f i (x i) = 1}

private theorem patch_at (hu : IsOpen U) {x : Config 2 n} (hx : x ∈ U) :
    ∃ f, Good U f ∧ x ∈ patch f := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hu x hx
  choose f hc ht he using fun i : Fin n => Surface.compact_plateau
    (K := {x i}) isCompact_singleton (U := ball (x i) r) isOpen_ball
    (singleton_subset_iff.mpr (mem_ball_self hr))
  let g (i : Fin n) := JointField.complexify (f i)
  have hg (i : Fin n) : tsupport ⇑(g i) = tsupport ⇑(f i) := by
    unfold tsupport
    congr 1
    ext u
    change (f i u : ℂ) ≠ 0 ↔ f i u ≠ 0
    simp
  refine ⟨g, ⟨fun i => by rw [HasCompactSupport,hg]; exact hc i,?_⟩,?_⟩
  · intro y hy
    apply hs
    rw [mem_ball,dist_pi_lt_iff hr]
    intro i
    exact ht i (by rw [← hg]; exact hy i)
  rw [patch,mem_interior_iff_mem_nhds]
  refine eventually_all.mpr fun i => ?_
  filter_upwards [((continuous_apply i).tendsto x).eventually (he i (x i) rfl)] with y hy
  change (f i (y i) : ℂ) = 1
  rw [show f i (y i) = 1 from hy, Complex.ofReal_one]

private def cut (f : Fin n → 𝓢(Point 2, ℂ)) : Test 2 n →L[ℂ] Test 2 n :=
  SchwartzMap.smulLeftCLM ℂ (SchwartzMap.productTensor f)

private theorem cut_apply (f : Fin n → 𝓢(Point 2, ℂ)) (φ : Test 2 n) (x : Config 2 n) :
    cut f φ x = (∏ i, f i (x i)) * φ x := by
  rw [cut, SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.productTensor f).hasTemperateGrowth,
    SchwartzMap.productTensor_apply, smul_eq_mul]

private theorem cut_zero (hL : ∀ f, Good U f → L (SchwartzMap.productTensor f) = 0)
    {f : Fin n → 𝓢(Point 2, ℂ)} (hf : Good U f) (φ : Test 2 n) : L (cut f φ) = 0 := by
  let K := L.comp (cut f)
  change φ ∈ K.ker
  refine K.isClosed_ker.closure_subset_iff.mpr ?_ (IsingI.schwartzTensorDensity n φ)
  apply Submodule.span_le.mpr
  rintro ψ ⟨g,hg⟩
  let a (i : Fin n) := SchwartzMap.smulLeftCLM ℂ (f i) (JointField.complexify (g i))
  have hs (i : Fin n) : tsupport ⇑(a i) ⊆ tsupport ⇑(f i) :=
    (SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans inter_subset_right
  have ha : Good U a := ⟨fun i =>
    (hf.1 i).isCompact.of_isClosed_subset (isClosed_tsupport _) (hs i),
    fun x hx => hf.2 x (fun i => hs i (hx i))⟩
  have he : cut f ψ = SchwartzMap.productTensor a := by
    apply SchwartzMap.ext
    intro x
    rw [cut_apply,hg,Complex.ofReal_prod,SchwartzMap.productTensor_apply,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      (SchwartzMap.smulLeftCLM_apply_apply (f i).hasTemperateGrowth
        (JointField.complexify (g i)) (x i)).symm
  change L (cut f ψ) = 0
  rw [he,hL _ ha]

private theorem remove_patch {f : Fin n → 𝓢(Point 2, ℂ)} (φ : Test 2 n) :
    tsupport ⇑(φ - cut f φ) ⊆ tsupport ⇑φ \ patch f := by
  intro x hx
  constructor
  · apply closure_mono _ hx
    intro y hy hz
    exact hy (by rw [sub_apply,cut_apply,hz,mul_zero,sub_zero])
  intro hp
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [isOpen_interior.mem_nhds hp] with y hy
  have he : ∀ i, f i (y i) = 1 := interior_subset hy
  simp only [sub_apply,cut_apply,he,Finset.prod_const_one,one_mul,sub_self,Pi.zero_apply]

/-- Locality on products of compact tests inside the open set suffices
for all joint compact tests supported in that open set. -/
theorem vanish_of_products (hu : IsOpen U)
    (hL : ∀ f : Fin n → 𝓢(Point 2, ℂ), (∀ i, HasCompactSupport ⇑(f i)) →
      (∀ x : Config 2 n, (∀ i, x i ∈ tsupport ⇑(f i)) → x ∈ U) →
      L (SchwartzMap.productTensor f) = 0)
    {φ : Test 2 n} (hc : HasCompactSupport ⇑φ) (hs : tsupport ⇑φ ⊆ U) : L φ = 0 := by
  classical
  let I := {f // Good U f}
  let V : I → Set (Config 2 n) := fun i => patch i.val
  have cover : tsupport ⇑φ ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨f,hf,he⟩ := patch_at hu (hs hx)
    exact mem_iUnion.mpr ⟨⟨f,hf⟩,he⟩
  obtain ⟨s,hs'⟩ := hc.isCompact.elim_finite_subcover V (fun _ => isOpen_interior) cover
  suffices ∀ (t : Finset I) (ψ : Test 2 n), tsupport ⇑ψ ⊆ ⋃ i ∈ t, V i → L ψ = 0 from
    this s φ hs'
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro ψ hψ
    have he : ψ = 0 := by
      apply SchwartzMap.ext
      intro x
      exact image_eq_zero_of_notMem_tsupport (f := ⇑ψ) (fun hx => by simpa using hψ hx)
    rw [he,map_zero]
  | @insert i s _ ih =>
    intro ψ hψ
    have hs : tsupport ⇑(ψ - cut i.val ψ) ⊆ ⋃ j ∈ s, V j := by
      intro x hx
      obtain ⟨ha,hb⟩ := remove_patch ψ hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hψ ha)
      obtain ⟨hj',hx'⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hj' with h | h
      · subst j
        exact (hb hx').elim
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨h,hx'⟩⟩
    have hz := ih _ hs
    rwa [map_sub,cut_zero (fun f hf => hL f hf.1 hf.2) i.property,sub_zero] at hz

end StressTensor.IsingIII.WardCharge.Observable.Local.Separation
end
