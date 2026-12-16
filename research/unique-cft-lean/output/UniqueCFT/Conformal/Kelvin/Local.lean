module

public import UniqueCFT.Conformal.Kelvin.Window
public import UniqueCFT.Field.PlaneRemovalCylinder
public import UniqueCFT.Conformal.Radial.Space
public import UniqueCFT.Field.Coupling.RigidLaw

/-! Local field records transform even when inversion has its pole
inside the observed region. Deleting the time-zero plane leaves
the completed record unchanged and removes that single obstruction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Set QFTInfra.Foundation Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Entropy.Planar.Adapted

variable {α : Type*} {m n v : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {φ ψ : α → α}

theorem comp (h : Adapted μ n v φ) (h' : Adapted μ m n ψ)
    (hp : MeasurePreserving ψ μ μ) : Adapted μ m v (φ ∘ ψ) := by
  intro s hs
  obtain ⟨a,ha,he⟩ := h s hs
  obtain ⟨b,hb,he'⟩ := h' a ha
  refine ⟨b,hb,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae he,he'] with _ hx hy
  exact hx.trans hy

theorem of_measurable (h : Measurable[m,n] φ) : Adapted μ m n φ :=
  fun _ hs => ⟨_,h hs,Eventually.of_forall fun _ => Iff.rfl⟩

theorem local_lp (h : Adapted μ m n φ) (hp : MeasurePreserving φ μ μ)
    {x : Lp ℝ 2 μ} (hx : x ∈ lpMeas ℝ ℝ n 2 μ) :
    Lp.compMeasurePreserving φ hp x ∈ lpMeas ℝ ℝ m 2 μ := by
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  exact (h.pull hp (mem_lpMeas_iff_aestronglyMeasurable.mp hx)).congr
    (Lp.coeFn_compMeasurePreserving x hp).symm

end Entropy.Planar.Adapted

namespace Kelvin

open Entropy.Planar

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ : TemperedField → TemperedField} {U V : Set (Point 2)}

theorem remove_pole (hμ : IsSubsequentialScalingLimit ν p a μ) (U : Set (Point 2)) :
    Adapted μ.toMeasure (localField (U \ {0})) (localField U) id := by
  rw [adapted_iff]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hu => ?_
  obtain ⟨g,hg,hl⟩ := exists_plane_removal_ae hμ f hf
  have hm (j : ℕ) : AEStronglyMeasurable[localField (U \ {0})]
      (fun ω : TemperedField => ω (g j)) μ.toMeasure := by
    refine (measurable_eval (V := U \ {0}) (hg j).1 (fun x hx => ⟨hu ((hg j).2.1 hx),?_⟩)).aestronglyMeasurable
    intro hx'
    exact (hg j).2.2 _ hx (congrFun (show x = 0 from hx') 0)
  have ha := adapted_limit hm hl
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨_,ha.stronglyMeasurable_mk.measurable hs,?_⟩
  filter_upwards [ha.ae_eq_mk] with ω hω
  change ω f ∈ s ↔ ha.mk _ ω ∈ s
  rw [← hω]

theorem Reads.local_record (h : Reads μ Δ φ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (hs : ∀ x ∈ U, x ≠ 0 → inv x ∈ V) :
    Adapted μ.toMeasure (localField V) (localField U) φ :=
  (remove_pole hμ U).comp
    (h.bulk (fun h => h.2 rfl) (fun x hx => hs x hx.1 hx.2)) hp

end Kelvin
end UniqueCFT
end
