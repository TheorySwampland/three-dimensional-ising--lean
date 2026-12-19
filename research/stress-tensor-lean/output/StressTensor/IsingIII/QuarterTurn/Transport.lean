module

public import StressTensor.IsingIII.QuarterTurn.Main

/-! The closed operator from the physical space to the complex sphere.
Its graph uses only the two magnetic charts and the imaginary boost.
The norm estimate below is restricted to the transported real space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open scoped LinearPMap
open UniqueCFT.Modular (standard low low_tendsto)
open UniqueCFT.Modular.Bisognano (right)
open UniqueCFT.Modular.Inclusion (smooth smooth_real)
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RadialSpin.Intrinsic
open StressTensor.IsingIII.DoubleCone (Vh Vh_vacuum)
open RealTime.Schur (SymmetricGraph)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {ξ η : GNS.space R} {α : ℝ}

theorem zero_angle (hs : Standard R) (x : GNS.space R) : Graph R 0 x x := by
  refine ⟨hs, ?_⟩
  rw [Complex.ofReal_zero, zero_mul]
  exact (low_tendsto (standard hs.1 hs.2) x).congr fun n => by
    simpa only [Complex.ofReal_zero, Modular.motion_zero] using
      (smooth_real (standard hs.1 hs.2) n 0 x).symm

theorem Graph.reverse (hg : Graph R α ξ η) : Graph R (-α) η ξ := by
  apply hg.next_iff.mpr
  rw [add_neg_cancel]
  exact zero_angle hg.choose ξ

private theorem pair_mem_iff {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (T : H →ₗ.[ℂ] K) (x : H) (y : K) :
    (x, y) ∈ T.graph ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = y := by
  rw [T.mem_graph_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, h, he⟩
    change z = x at h
    subst z
    exact ⟨hz, he⟩
  · rintro ⟨hx, he⟩
    exact ⟨⟨x, hx⟩, rfl, he⟩

variable {a : ℕ → ℝ} (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {u : Sphere (Probe.law μ p)}

include h

/-- The actual partial linear operator Vₖ⁻¹ E Vₕ. -/
def toSphere : GNS.space R →ₗ.[ℂ] Sphere (Probe.law μ p) :=
  let A := imaginary (standard_right h) (Real.pi / 2)
  let U := (Vh h).toLinearEquiv.toLinearMap
  let S := A.domain.comap U
  let f := (U.comp S.subtype).codRestrict A.domain (fun x => x.property)
  ⟨S, (toPhysical h p ha).symm.toLinearEquiv.toLinearMap.comp (A.toFun.comp f)⟩

theorem toSphere_domain :
    ξ ∈ (toSphere h p ha).domain ↔ Vh h ξ ∈ (imaginary (standard_right h) (Real.pi / 2)).domain :=
  Iff.rfl

theorem toSphere_dense : Dense ((toSphere h p ha).domain : Set (GNS.space R)) :=
  (imaginary_selfAdjoint (standard_right h) (Real.pi / 2)).dense_domain.preimage
    (Vh h).toHomeomorph.isOpenMap

theorem toSphere_graph :
    (ξ, u) ∈ (toSphere h p ha).graph ↔ E R (Vh h ξ) (toPhysical h p ha u) := by
  rw [pair_mem_iff, E, graph_iff (standard_right h)]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨hx, ((toPhysical h p ha).apply_symm_apply _).symm⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, (toPhysical h p ha).symm_apply_eq.mpr he⟩

theorem toSphere_closed : (toSphere h p ha).IsClosed := by
  let A := imaginary (standard_right h) (Real.pi / 2)
  let f := fun x : GNS.space R × Sphere (Probe.law μ p) => (Vh h x.1, toPhysical h p ha x.2)
  have hf : Continuous f := ((Vh h).continuous.comp continuous_fst).prodMk
    ((toPhysical h p ha).continuous.comp continuous_snd)
  have eq : ((toSphere h p ha).graph : Set _) = f ⁻¹' (A.graph : Set _) := by
    ext ⟨x, y⟩
    exact (toSphere_graph h p ha).trans
      ((graph_iff (standard_right h)).trans (pair_mem_iff A _ _).symm)
  unfold LinearPMap.IsClosed
  rw [eq]
  have hA : IsClosed (A.graph : Set (GNS.space R × GNS.space R)) :=
    (imaginary_selfAdjoint (standard_right h) (Real.pi / 2)).isClosed
  exact hA.preimage hf

theorem toSphere_apply (x : (toSphere h p ha).domain) :
    E R (Vh h x.val) (toPhysical h p ha (toSphere h p ha x)) :=
  (toSphere_graph h p ha).mp ((toSphere h p ha).mem_graph x)

theorem toSphere_injective : Function.Injective (toSphere h p ha) := by
  intro x y he
  have hx := (toSphere_apply h p ha x).reverse
  rw [he] at hx
  exact Subtype.ext ((Vh h).injective (hx.unique (toSphere_apply h p ha y).reverse))

/-- The inverse graph is the negative-angle boost in the other chart. -/
theorem toSphere_range_iff :
    u ∈ Set.range (toSphere h p ha) ↔
      toPhysical h p ha u ∈ (imaginary (standard_right h) (-(Real.pi / 2))).domain := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ((graph_iff (standard_right h)).mp (toSphere_apply h p ha x).reverse).choose
  · intro hu
    let y := imaginary (standard_right h) (-(Real.pi / 2)) ⟨toPhysical h p ha u, hu⟩
    have he : Graph R (-(Real.pi / 2)) (toPhysical h p ha u) y :=
      (graph_iff (standard_right h)).mpr ⟨hu, rfl⟩
    have hg : ((Vh h).symm y, u) ∈ (toSphere h p ha).graph := by
      rw [toSphere_graph, LinearIsometryEquiv.apply_symm_apply]
      simpa only [neg_neg] using he.reverse
    obtain ⟨hx, hv⟩ := (pair_mem_iff _ _ _).mp hg
    exact ⟨⟨_, hx⟩, hv⟩

theorem toSphere_denseRange : DenseRange (toSphere h p ha) :=
  ((imaginary_selfAdjoint (standard_right h) (-(Real.pi / 2))).dense_domain.preimage
    (toPhysical h p ha).toHomeomorph.isOpenMap).mono
      fun _ hu => (toSphere_range_iff h p ha).mpr hu

theorem toSphere_bound (hx : Vh h ξ ∈ Modular.localSpace (right R) (GNS.vacuum R)) :
    ∃ hξ : ξ ∈ (toSphere h p ha).domain, ‖toSphere h p ha ⟨ξ, hξ⟩‖ ≤ ‖ξ‖ := by
  obtain ⟨η, he, hb⟩ := quarter_bound h hx
  have hg : (ξ, (toPhysical h p ha).symm η) ∈ (toSphere h p ha).graph := by
    rw [toSphere_graph, LinearIsometryEquiv.apply_symm_apply]
    exact he
  obtain ⟨hξ, hv⟩ := (pair_mem_iff _ _ _).mp hg
  exact ⟨hξ, by simpa only [hv, LinearIsometryEquiv.norm_map] using hb⟩

theorem affiliated_domain {G : Submodule ℂ (Double.Space (GNS.space R))}
    {M : VonNeumannAlgebra (GNS.space R)}
    (hM : Geometry.Wedge.conjugate (Vh h) M ≤ right R)
    (hg : SymmetricGraph G) (hA : SymmetricGraph.Affiliated G M)
    (hx : Double.pair (GNS.vacuum R) ξ ∈ G) :
    ∃ hξ : ξ ∈ (toSphere h p ha).domain, ‖toSphere h p ha ⟨ξ, hξ⟩‖ ≤ ‖ξ‖ := by
  have hu := (Modular.localSpace_covariant (Vh h) M (GNS.vacuum R) ξ).mp (hg.localSpace hA hx)
  rw [Vh_vacuum] at hu
  exact toSphere_bound h p ha (Modular.localSpace_mono hM _ hu)

end StressTensor.IsingIII.QuarterTurn
end
