module

public import UniqueCFT.Field.Spectrum.Reflection
public import UniqueCFT.Entropy.Kosaki.GermComplex
public import UniqueCFT.Entropy.Planar.Space
public import UniqueCFT.Entropy.Transfer.GermField
import UniqueCFT.Field.Ordered.Total
import UniqueCFT.Field.Coupling.ShiftLp

/-! Identifying a separating plane record with the Wightman Hilbert
space. Reflection identifies Gram matrices, projection gives totality
on the record, and the Fourier-Laplace transform gives totality on the
Wightman side. Both sides use exactly the same ordered real tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Entropy.Kosaki Entropy.Planar
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw}
    {E : Euclidean 2} {R : WightmanFamily 2}

open Coupling (globalGerm planeLift localField localField_le localField_mono timeTranslate)
open Filter Metric

local instance plane_le :
    Fact (globalGerm ≤ (inferInstance : MeasurableSpace TemperedField)) :=
  ⟨Coupling.localGerm_le _⟩

/-- Real reflection and separation data for a plane in the given law. -/
structure Plane (μ : FieldLaw) where
  θ : TemperedField → TemperedField
  preserve : MeasurePreserving θ μ.toMeasure μ.toMeasure
  eval : ∀ ω f, θ ω f = ω (reflectTest f)
  past : Submodule ℝ (Lp ℝ 2 μ.toMeasure)
  separation : GermSeparation (lpMeas ℝ ℝ globalGerm 2 μ.toMeasure)
    (lpMeas ℝ ℝ (Coupling.localField positiveTime) 2 μ.toMeasure) past
  fixed : ∀ x ∈ lpMeas ℝ ℝ globalGerm 2 μ.toMeasure, Lp.compMeasurePreservingₗᵢ ℝ θ preserve x = x
  reverse : ∀ x ∈ lpMeas ℝ ℝ (Coupling.localField positiveTime) 2 μ.toMeasure,
    Lp.compMeasurePreservingₗᵢ ℝ θ preserve x ∈ past

variable (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- The projection of a positive-time word onto the plane. -/
def record (u : Pair.wordIndex) : Space globalGerm μ.toMeasure :=
  (lpMeas ℂ ℂ globalGerm 2 μ.toMeasure).orthogonalProjectionOnto (u.2.vector hμ)

include hμ in
theorem plane_below :
    lpMeas ℝ ℝ globalGerm 2 μ.toMeasure ≤
      lpMeas ℝ ℝ (localField positiveTime) 2 μ.toMeasure := by
  intro b hb
  obtain ⟨f,hf,hlocal⟩ := Coupling.exists_time_translate hμ b
  have hh (t : ℝ) (ht : 0 < t) :
      b ∈ lpMeas ℝ ℝ (localField (thickening t (planeLift '' Set.univ))) 2 μ.toMeasure :=
    lpMeas_mono _ ((Coupling.localGerm_le_planeGerm _).trans
      (Coupling.planeGerm_le_localField _ ht)) hb
  have hs (t : ℝ) : timeTranslate t '' thickening t (planeLift '' Set.univ) ⊆ positiveTime := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,⟨z,_,rfl⟩,he⟩ := mem_thickening_iff.mp hx
    have ha := (dist_le_pi_dist x (planeLift z) 0).trans_lt he
    have h : |x 0| < t := by simpa [planeLift, Real.dist_eq] using ha
    change 0 < timeTranslate t x 0
    rw [timeTranslate, Pi.add_apply, Pi.single_eq_same]
    linarith [(abs_lt.mp h).1]
  have hu : Tendsto (fun n => f (Coupling.germWidth n)) atTop (𝓝 b) :=
    hf.comp Coupling.germWidth_tendsto
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine (isClosed_aestronglyMeasurable (localField_le positiveTime)).mem_of_tendsto hu ?_
  exact Eventually.of_forall fun n => mem_lpMeas_iff_aestronglyMeasurable.mp
    (lpMeas_mono _ (localField_mono (hs _)) (hlocal _ _ (hh _ (Coupling.germWidth_pos n))))

theorem record_zero (u : OrderedTest 0) :
    record hμ ⟨0,u⟩ = Entropy.Planar.vacuum globalGerm μ.toMeasure := by
  have he : u.vector hμ = (Entropy.Planar.vacuum globalGerm μ.toMeasure).val := by
    apply Lp.ext
    refine (u.vector_ae hμ).trans ?_
    refine Filter.EventuallyEq.trans ?_ (vacuum_ae globalGerm μ.toMeasure).symm
    exact Filter.Eventually.of_forall fun _ => by simp [OrderedTest.eval]
  change (lpMeas ℂ ℂ globalGerm 2 μ.toMeasure).orthogonalProjectionOnto (u.vector hμ) = _
  rw [he]
  exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr
    (Entropy.Planar.vacuum globalGerm μ.toMeasure).property)

variable (D : Plane μ)

theorem total_record : Total (record hμ) := by
  apply (germ_projection_dense (complex_lpMeas_le (plane_below hμ)) (OrderedTest.total hμ)).mono
  rintro _ ⟨x,hx,rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,u,rfl⟩ := hx
    exact Submodule.subset_span ⟨⟨n,u⟩,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)

include D hE in
theorem Plane.gram : SameGram (record hμ) h.words := by
  intro u v
  exact (h.inner_word_integral hE D.eval u.2 v.2).trans
    (D.separation.reflected_integral D.preserve D.fixed D.reverse
      (u.2.vector_mem hμ) (v.2.vector_mem hμ) (u.2.vector_ae hμ) (v.2.vector_ae hμ))

def Plane.unitary : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] space R :=
  (D.gram hμ h hE).unitary (total_record hμ) h.total_words

theorem Plane.unitary_record (u : Pair.wordIndex) :
    D.unitary hμ h hE (record hμ u) = h.words u :=
  (D.gram hμ h hE).unitary_apply (total_record hμ) h.total_words u

theorem Plane.unitary_vacuum :
    D.unitary hμ h hE (Entropy.Planar.vacuum globalGerm μ.toMeasure) = vacuum R := by
  let u : OrderedTest 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rw [← record_zero hμ u, D.unitary_record]
  exact h.word_zero u

end UniqueCFT.GNS.Spectrum.Wick
end
