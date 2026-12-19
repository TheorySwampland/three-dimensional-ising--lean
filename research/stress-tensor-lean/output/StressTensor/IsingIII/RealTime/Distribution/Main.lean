module

public import StressTensor.IsingIII.RealTime.Chain.Boundary
public import StressTensor.IsingIII.RealTime.Word.Holomorphic
public import UniqueCFT.Conformal.Tube.Boundary
public import OSReconstruction.Wightman.WightmanAxioms
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.UniformSpace.UniformApproximation
import OSReconstruction.Wightman.Reconstruction.DenseCLM
import OSReconstruction.SCV.LocallyUniformLimit

/-! Tempered distributions of mixed words on joint Schwartz tests.

The scalar kernel theorem supplies the distribution at each closed
displacement. Apply it again after arbitrary functionals on the space
of bounded continuous tube values. Uniform boundedness in the dual
then controls the supremum norm along every sequence of finite sums
of product tests. Uniform boundedness in Schwartz space gives a common
seminorm on the entire closed tube. This permits simultaneous limits
in the tests and the displacements and preserves interior holomorphy. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

section Extension

variable (P : Fin n → PointMatrix R) (z : Fin n → Tube.PointC) (hz : ∀ j, z j ∈ Tube.closed)

include hz in
theorem distribution_exists :
    ∃! W : Test 2 n →L[ℂ] ℂ, ∀ f : Fin n → 𝓢(Point 2, ℂ),
      W (SchwartzMap.productTensor f) = scalar P f z :=
  _root_.schwartz_nuclear_extension 2 n (multilinear P z hz)

def distribution : Test 2 n →L[ℂ] ℂ :=
  (distribution_exists P z hz).exists.choose

theorem distribution_product (f : Fin n → 𝓢(Point 2, ℂ)) :
    distribution P z hz (SchwartzMap.productTensor f) = scalar P f z :=
  (distribution_exists P z hz).exists.choose_spec f

theorem distribution_unique {W : Test 2 n →L[ℂ] ℂ}
    (hW : ∀ f : Fin n → 𝓢(Point 2, ℂ), W (SchwartzMap.productTensor f) = scalar P f z) :
    distribution P z hz = W :=
  (distribution_exists P z hz).unique (distribution_product P z hz) hW

def realDistribution : Test 2 n →L[ℂ] ℂ :=
  distribution P 0 (fun _ => Tube.closed_zero)

theorem realDistribution_product (f : Fin n → 𝓢(Point 2, ℂ)) :
    realDistribution P (SchwartzMap.productTensor f) = scalar P f 0 :=
  distribution_product P 0 (fun _ => Tube.closed_zero) f

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {w : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ} (h : IsMagneticCFTLimit ν w μ R Δ)
    {p : NormalizationTest} (ha : IsVanishingMesh a) (M : Unit.Model μ R p)

theorem magnetic_realDistribution (n : ℕ) :
    ⇑(realDistribution (fun _ : Fin n => Chain.magneticMatrix h ha M)) = R.W n := by
  let W : Test 2 n →L[ℂ] ℂ :=
    { toFun := R.W n
      map_add' := (R.axioms.linear n).map_add
      map_smul' := (R.axioms.linear n).map_smul
      cont := R.axioms.tempered n }
  have he : realDistribution (fun _ : Fin n => Chain.magneticMatrix h ha M) = W :=
    distribution_unique (fun _ : Fin n => Chain.magneticMatrix h ha M) 0
      (fun _ => Tube.closed_zero)
      (fun f => (Chain.magnetic_scalar_zero h ha M f).symm)
  exact congrArg (fun L : Test 2 n →L[ℂ] ℂ => ⇑L) he

theorem magnetic_realDistribution_apply (F : Test 2 n) :
    realDistribution (fun _ : Fin n => Chain.magneticMatrix h ha M) F = R.W n F :=
  congrFun (magnetic_realDistribution h ha M n) F

end Extension

section Profile

open Function (update)
open scoped BoundedContinuousFunction

abbrev Carrier (n : ℕ) := {z : Fin n → Tube.PointC // ∀ i, z i ∈ Tube.closed}

variable (P : Fin n → PointMatrix R)

def profile : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => 𝓢(Point 2, ℂ))
    (Carrier n →ᵇ ℂ) where
  toFun f := BoundedContinuousFunction.mkOfBound
    ⟨fun z => scalar P f z.1, (innerSL ℂ (GNS.vacuum R)).continuous.comp
      (continuous_tube P f 0).domRestrict⟩ (2 * size P f 0)
    (BoundedContinuousFunction.dist_le_two_norm' (f := fun z : Carrier n => scalar P f z.1)
      fun z => scalar_bound P f z.2)
  map_update_add' := by
    let d : DecidableEq (Fin n) := inferInstance
    intro inst f i g h
    have he : inst = d := Subsingleton.elim _ _
    subst inst
    exact BoundedContinuousFunction.ext fun z => (multilinear P z.1 z.2).map_update_add f i g h
  map_update_smul' := by
    let d : DecidableEq (Fin n) := inferInstance
    intro inst f i c g
    have he : inst = d := Subsingleton.elim _ _
    subst inst
    exact BoundedContinuousFunction.ext fun z => (multilinear P z.1 z.2).map_update_smul f i c g

theorem profile_apply (f : Fin n → 𝓢(Point 2, ℂ)) (z : Carrier n) :
    profile P f z = scalar P f z.1 := rfl

theorem profile_bound (f : Fin n → 𝓢(Point 2, ℂ)) : ‖profile P f‖ ≤ size P f 0 := by
  have hn : 0 ≤ size P f 0 :=
    (norm_nonneg _).trans (scalar_bound P f (z := 0) (fun _ => Tube.closed_zero))
  exact (BoundedContinuousFunction.norm_le hn).mpr fun z => scalar_bound P f z.2

theorem continuous_size (k : ℕ) : Continuous (fun f => size P f k) := by
  unfold size
  exact continuous_finsetProd _ fun (i : Fin n) _ => continuous_const.mul
    ((Oscillation.continuous_testSize (F := ℂ) (k + 3*i.val + 5)).comp (continuous_apply i))

theorem size_update_zero (f : Fin n → 𝓢(Point 2, ℂ)) (i : Fin n) (k : ℕ) :
    size P (update f i 0) k = 0 := by
  unfold size
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.update_self, map_zero, mul_zero])

theorem profile_slot (i : Fin n) (f : Fin n → 𝓢(Point 2, ℂ)) :
    Continuous (fun g => profile P (update f i g)) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Continuous (fun h => update f i (h-g)) :=
    continuous_const.update i (continuous_id.sub continuous_const)
  have hs : Tendsto (fun h => size P (update f i (h-g)) 0) (𝓝 g) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, size_update_zero] using
      ((continuous_size P 0).comp hu).tendsto g
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) hs
  rw [← (profile P).map_update_sub]
  exact profile_bound P _

/-- Weak boundedness of a sequence in a normed space implies a norm bound.
Apply uniform boundedness on the dual to the canonical evaluation maps. -/
theorem bound_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℕ → E) (h : ∀ L : E →L[ℂ] ℂ, ∃ C : ℝ, ∀ j, ‖L (a j)‖ ≤ C) :
    ∃ C : ℝ, ∀ j, ‖a j‖ ≤ C := by
  obtain ⟨C,hC⟩ := banach_steinhaus
    (g := fun j => NormedSpace.inclusionInDoubleDual ℂ E (a j)) h
  refine ⟨C, fun j => ?_⟩
  rw [← (NormedSpace.inclusionInDoubleDualLi (E := E) ℂ).norm_map (a j)]
  exact hC j

end Profile

section Bound

open scoped BoundedContinuousFunction

def productSpan (n : ℕ) : Submodule ℂ (Test 2 n) :=
  Submodule.span ℂ {F | ∃ f : Fin n → 𝓢(Point 2, ℂ), F = SchwartzMap.productTensor f}

theorem test_approximation (F : Test 2 n) :
    ∃ g : ℕ → Test 2 n, (∀ j, g j ∈ productSpan n) ∧ Tendsto g atTop (𝓝 F) := by
  have hd : Dense (productSpan n : Set (Test 2 n)) := productTensor_span_dense 2 n
  exact mem_closure_iff_seq_limit.mp (hd F)

variable (P : Fin n → PointMatrix R)

theorem profile_extension (L : (Carrier n →ᵇ ℂ) →L[ℂ] ℂ) :
    ∃ W : Test 2 n →L[ℂ] ℂ, ∀ f : Fin n → 𝓢(Point 2, ℂ),
      W (SchwartzMap.productTensor f) = L (profile P f) := by
  obtain ⟨Φ,hΦ⟩ := _root_.exists_continuousMultilinear_ofSeparatelyContinuous
    (d := 2) (L.toLinearMap.compMultilinearMap (profile P))
    (fun i f => L.continuous.comp (profile_slot P i f))
  obtain ⟨W,hW⟩ := (_root_.schwartz_nuclear_extension 2 n Φ).exists
  exact ⟨W, fun f => (hW f).trans (hΦ f)⟩

theorem profile_span {F : Test 2 n} (hF : F ∈ productSpan n) :
    ∃ G : Carrier n →ᵇ ℂ, (∀ z : Carrier n, G z = distribution P z.1 z.2 F) ∧
      ∀ (L : (Carrier n →ᵇ ℂ) →L[ℂ] ℂ) (W : Test 2 n →L[ℂ] ℂ),
      (∀ f, W (SchwartzMap.productTensor f) = L (profile P f)) → L G = W F := by
  unfold productSpan at hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f,rfl⟩ := hF
    exact ⟨profile P f, fun z => (distribution_product P z.1 z.2 f).symm,
      fun _ _ hw => (hw f).symm⟩
  | zero =>
    exact ⟨0, fun z => (map_zero (distribution P z.1 z.2)).symm,
      fun _ _ _ => by rw [map_zero, map_zero]⟩
  | add F H _ _ hF hH =>
    obtain ⟨G,hG,hL⟩ := hF
    obtain ⟨J,hJ,hK⟩ := hH
    refine ⟨G + J, fun z => ?_, fun L W hw => ?_⟩
    · change G z + J z = _
      rw [hG, hJ, map_add]
    · rw [map_add, hL L W hw, hK L W hw, map_add]
  | smul c F _ hF =>
    obtain ⟨G,hG,hL⟩ := hF
    refine ⟨c • G, fun z => ?_, fun L W hw => ?_⟩
    · change c • G z = _
      rw [hG, map_smul]
    · rw [map_smul, hL L W hw, map_smul]

theorem distribution_bounded (F : Test 2 n) :
    ∃ C : ℝ, ∀ z : Carrier n, ‖distribution P z.1 z.2 F‖ ≤ C := by
  obtain ⟨g,hg,ht⟩ := test_approximation F
  choose G hG hL using fun j => profile_span P (hg j)
  have hb : ∃ C : ℝ, ∀ j, ‖G j‖ ≤ C := by
    apply bound_of_dual G
    intro L
    obtain ⟨W,hW⟩ := profile_extension P L
    have hu : Tendsto (fun j => ‖L (G j)‖) atTop (𝓝 ‖W F‖) := by
      simp_rw [fun j => hL j L W hW]
      exact ((W.continuous.tendsto F).comp ht).norm
    obtain ⟨K,hK⟩ := hu.bddAbove_range
    exact ⟨K, fun j => hK ⟨j,rfl⟩⟩
  obtain ⟨C,hC⟩ := hb
  refine ⟨C, fun z => ?_⟩
  have hu : Tendsto (fun j => ‖G j z‖) atTop (𝓝 ‖distribution P z.1 z.2 F‖) := by
    simp_rw [fun j => hG j z]
    exact (((distribution P z.1 z.2).continuous.tendsto F).comp ht).norm
  exact le_of_tendsto hu (Eventually.of_forall fun j =>
    ((G j).norm_coe_le_norm z).trans (hC j))

theorem distribution_equicontinuous :
    UniformEquicontinuous (fun (z : Carrier n) (F : Test 2 n) => distribution P z.1 z.2 F) :=
  SchwartzMap.tempered_equicontinuous
    (T := fun z : Carrier n => (distribution P z.1 z.2).restrictScalars ℝ)
    (distribution_bounded P)

theorem distribution_bound :
    ∃ s : Finset (ℕ × ℕ), ∃ C : NNReal, C ≠ 0 ∧
      ∀ (z : Fin n → Tube.PointC) (hz : ∀ i, z i ∈ Tube.closed) (F : Test 2 n),
        ‖distribution P z hz F‖ ≤ (C • s.sup (schwartzSeminormFamily ℝ (Config 2 n) ℂ)) F := by
  obtain ⟨s,C,hC,hb⟩ := SchwartzMap.tempered_uniform_schwartz_bound
    (T := fun z : Carrier n => (distribution P z.1 z.2).restrictScalars ℝ)
    (distribution_bounded P)
  exact ⟨s, C, hC, fun z hz F => hb ⟨z,hz⟩ F⟩

end Bound

section Pairing

open QFTInfra.Foundation.Tube (forwardTube)

variable (P : Fin n → PointMatrix R)
    {ι : Type*} {l : Filter ι} {F : Test 2 n} {g : ι → Test 2 n}
    {z : Fin n → Tube.PointC} {w : ι → Fin n → Tube.PointC}

open Classical in
/-- A total representative for statements of continuity on the closed
tube and holomorphy on its interior. Only its restriction is used. -/
def pairing (F : Test 2 n) (z : Fin n → Tube.PointC) :=
  if hz : ∀ j, z j ∈ Tube.closed then distribution P z hz F else 0

theorem pairing_closed (F : Test 2 n) (hz : ∀ j, z j ∈ Tube.closed) :
    pairing P F z = distribution P z hz F := dite_eq_left hz

theorem pairing_product (f : Fin n → 𝓢(Point 2, ℂ)) (hz : ∀ j, z j ∈ Tube.closed) :
    pairing P (SchwartzMap.productTensor f) z = scalar P f z :=
  (pairing_closed P _ hz).trans (distribution_product P z hz f)

theorem pairing_uniform (hg : Tendsto g l (𝓝 F)) :
    TendstoUniformlyOn (fun i => pairing P (g i)) (pairing P F) l
      {z | ∀ j, z j ∈ Tube.closed} := by
  intro U hU
  have he := distribution_equicontinuous P
  have hp : Tendsto (fun i => (F,g i)) l (uniformity (Test 2 n)) :=
    Uniform.tendsto_nhds_right.mp hg
  filter_upwards [hp (he U hU)] with i hi
  intro z hz
  rw [pairing_closed P F hz, pairing_closed P (g i) hz]
  exact hi ⟨z,hz⟩

theorem pairing_continuous (F : Test 2 n) :
    ContinuousOn (pairing P F) {z | ∀ j, z j ∈ Tube.closed} := by
  obtain ⟨g,hg,ht⟩ := test_approximation F
  refine (pairing_uniform P ht).continuousOn (Eventually.frequently
    (Eventually.of_forall fun j => ?_))
  obtain ⟨G,hG,_⟩ := profile_span P (hg j)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact G.continuous.congr fun z => (hG z).trans (pairing_closed P _ z.2).symm

theorem pairing_joint (hz : ∀ j, z j ∈ Tube.closed)
    (hg : Tendsto g l (𝓝 F)) (hw : Tendsto w l (𝓝 z))
    (hc : ∀ᶠ i in l, ∀ j, w i j ∈ Tube.closed) :
    Tendsto (fun i => pairing P (g i) (w i)) l (𝓝 (distribution P z hz F)) := by
  rw [← pairing_closed P F hz]
  exact (pairing_uniform P hg).tendsto_comp (pairing_continuous P F z hz)
    (tendsto_nhdsWithin_iff.mpr ⟨hw,hc⟩)

theorem distribution_joint (hz : ∀ j, z j ∈ Tube.closed)
    (hg : Tendsto g l (𝓝 F)) (hw : Tendsto w l (𝓝 z)) (hc : ∀ i j, w i j ∈ Tube.closed) :
    Tendsto (fun i => distribution P (w i) (hc i) (g i)) l (𝓝 (distribution P z hz F)) :=
  (pairing_joint P hz hg hw (Eventually.of_forall hc)).congr'
    (Eventually.of_forall fun i => pairing_closed P _ (hc i))

theorem pairing_boundary (hg : Tendsto g l (𝓝 F)) (hw : Tendsto w l (𝓝 0))
    (hc : ∀ᶠ i in l, ∀ j, w i j ∈ Tube.closed) :
    Tendsto (fun i => pairing P (g i) (w i)) l (𝓝 (realDistribution P F)) :=
  pairing_joint P (fun _ => Tube.closed_zero) hg hw hc

theorem pairing_boundary_after {q : Tube.PointC} (hq : q ∈ Tube.closed) (a : Config 2 n)
    {v : ι → ComplexConfig 2 n} (hg : Tendsto g l (𝓝 F))
    (hv : Tendsto v l (𝓝[forwardTube 2 n] (fun j => Tube.realPoint (a j)))) :
    Tendsto (fun i => pairing P (g i) (Tube.after q (v i))) l
      (𝓝 (distribution P (Tube.after q (fun j => Tube.realPoint (a j)))
        (Tube.after_real_closed hq a) F)) :=
  pairing_joint P (Tube.after_real_closed hq a) hg
    (Tube.tendsto_after q (tendsto_nhdsWithin_iff.mp hv).1)
    ((tendsto_nhdsWithin_iff.mp hv).2.mono fun _ hi => after_closed hq hi)

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

theorem magnetic_distribution_boundary {ν : CriticalState} {m : ℝ → NormalizationFactor}
    {μ : FieldLaw} {Δ : ℝ} {a : ℕ → ℝ} (h : IsMagneticCFTLimit ν m μ R Δ)
    {p : NormalizationTest} (ha : IsVanishingMesh a) (M : Unit.Model μ R p)
    (hg : Tendsto g l (𝓝 F)) (hw : Tendsto w l (𝓝 0))
    (hc : ∀ᶠ i in l, ∀ j, w i j ∈ Tube.closed) :
    Tendsto (fun i => pairing (fun _ => Chain.magneticMatrix h ha M) (g i) (w i))
      l (𝓝 (R.W n F)) := by
  rw [← magnetic_realDistribution_apply h ha M F]
  exact pairing_boundary _ hg hw hc

def flatten (n : ℕ) : ComplexConfig 2 n ≃L[ℂ] (Fin n × Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z p => z p.1 p.2
      invFun := fun z i j => z (i,j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem uniform_holomorphic {U : Set (ComplexConfig 2 n)} (hU : IsOpen U)
    {G : ℕ → ComplexConfig 2 n → ℂ} {H : ComplexConfig 2 n → ℂ}
    (ht : TendstoUniformlyOn G H atTop U) (hd : ∀ j, DifferentiableOn ℂ (G j) U) :
    DifferentiableOn ℂ H U := by
  let L := flatten n
  have hu := (ht.comp L.symm).tendstoLocallyUniformlyOn
  have hv := hu.differentiableOn_finite
    (Eventually.of_forall fun j => (hd j).comp L.symm.differentiable.differentiableOn
      (Set.mapsTo_preimage _ _)) (hU.preimage L.symm.continuous)
  have hm : Set.MapsTo L U (L.symm ⁻¹' U) := by
    intro z hz
    simpa only [Set.mem_preimage, L.symm_apply_apply] using hz
  simpa only [Function.comp_def, L.symm_apply_apply] using
    hv.comp L.differentiable.differentiableOn hm

variable {U : Set (ComplexConfig 2 n)} {v : ComplexConfig 2 n → Fin n → Tube.PointC}

theorem pairing_span_diff (hm : ∀ x ∈ U, ∀ i, v x i ∈ Tube.closed)
    (hd : ∀ f, DifferentiableOn ℂ (fun x => scalar P f (v x)) U)
    (hF : F ∈ productSpan n) :
    DifferentiableOn ℂ (fun x => pairing P F (v x)) U := by
  unfold productSpan at hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f,rfl⟩ := hF
    exact (hd f).congr fun x hx => pairing_product P f (hm x hx)
  | zero =>
    refine (differentiableOn_const (0 : ℂ)).congr fun x hx => ?_
    rw [pairing_closed P _ (hm x hx), map_zero]
  | add F H _ _ hF hH =>
    refine (hF.add hH).congr fun x hx => ?_
    simp only [Pi.add_apply, pairing_closed P _ (hm x hx), map_add]
  | smul c F _ hF =>
    refine ((differentiableOn_const c).mul hF).congr fun x hx => ?_
    simp only [Pi.mul_apply, pairing_closed P _ (hm x hx), map_smul, smul_eq_mul]

theorem pairing_diff (hU : IsOpen U) (hm : ∀ x ∈ U, ∀ i, v x i ∈ Tube.closed)
    (hd : ∀ f, DifferentiableOn ℂ (fun x => scalar P f (v x)) U) (F : Test 2 n) :
    DifferentiableOn ℂ (fun x => pairing P F (v x)) U := by
  obtain ⟨g,hg,ht⟩ := test_approximation F
  exact uniform_holomorphic hU (((pairing_uniform P ht).comp v).mono (fun _ hx => hm _ hx))
    (fun j => pairing_span_diff P hm hd (hg j))

theorem pairing_holomorphic (F : Test 2 n) :
    DifferentiableOn ℂ (pairing P F) {z | ∀ j, z j ∈ Tube.region} := by
  have ho : IsOpen {z : Fin n → Tube.PointC | ∀ j, z j ∈ Tube.region} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => Tube.region_open.preimage (continuous_apply j)
  exact pairing_diff P (v := id) ho (fun _ hz j => Tube.region_closed (hz j))
    (holomorphic_scalar P) F

theorem pairing_holomorphic_after {q : Tube.PointC} (hq : q ∈ Tube.closed) (F : Test 2 n) :
    DifferentiableOn ℂ (fun v => pairing P F (Tube.after q v)) (forwardTube 2 n) :=
  pairing_diff P (v := Tube.after q) (UniqueCFT.Tube.isOpen_tube n)
    (fun _ hz => after_closed hq hz) (fun f => holomorphic_after_scalar P f hq) F

end Pairing

end StressTensor.IsingIII.RealTime.Word
end
