module

public import UniqueCFT.Conformal.Spectrum.Plane
public import UniqueCFT.Field.Spectrum.Mirror
import UniqueCFT.Field.Coupling.ShiftLp

/-! Pointwise invariance of the plane is a consequence of reflection
positivity. A germ belongs to both open half-space closures by strong
continuity of translations. Its reflection-odd part still belongs to
the future, where its reflected quadratic form cannot be negative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Entropy.Kosaki Coupling Filter Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {E : Euclidean 2} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

attribute [local instance] plane_le

include hμ in
theorem plane_below_negative :
    lpMeas ℝ ℝ globalGerm 2 μ.toMeasure ≤
      lpMeas ℝ ℝ (localField negativeTime) 2 μ.toMeasure := by
  intro b hb
  obtain ⟨f,hf,hlocal⟩ := exists_time_translate hμ b
  have hh (t : ℝ) (ht : 0 < t) :
      b ∈ lpMeas ℝ ℝ (localField (thickening t (planeLift '' Set.univ))) 2 μ.toMeasure :=
    lpMeas_mono _ ((localGerm_le_planeGerm _).trans (planeGerm_le_localField _ ht)) hb
  have hs (t : ℝ) : timeTranslate (-t) '' thickening t (planeLift '' Set.univ) ⊆ negativeTime := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,⟨z,_,rfl⟩,he⟩ := mem_thickening_iff.mp hx
    have ha := (dist_le_pi_dist x (planeLift z) 0).trans_lt he
    have h : |x 0| < t := by simpa [planeLift, Real.dist_eq] using ha
    change timeTranslate (-t) x 0 < 0
    rw [timeTranslate, Pi.add_apply, Pi.single_eq_same]
    linarith [(abs_lt.mp h).2]
  have hu : Tendsto (fun n => f (-germWidth n)) atTop (𝓝 b) :=
    hf.comp (by simpa only [neg_zero] using germWidth_tendsto.neg)
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine (isClosed_aestronglyMeasurable (localField_le negativeTime)).mem_of_tendsto hu ?_
  exact Eventually.of_forall fun n => mem_lpMeas_iff_aestronglyMeasurable.mp
    (lpMeas_mono _ (localField_mono (hs _)) (hlocal _ _ (hh _ (germWidth_pos n))))

variable (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)

include h hE in
theorem reflection_positive_real {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℝ ℝ (localField positiveTime) 2 μ.toMeasure) :
    0 ≤ ⟪reflectLp hμ x,x⟫_ℝ := by
  have hi := reflected_nonneg hμ h hE (timeMirror.preserving hμ)
    timeMirror_eval (complexVector_mem hx)
  rw [complexVector_comp, complexVector_inner, Complex.ofReal_re] at hi
  exact hi

include h hE in
theorem fixed_of_two_sides {x : Lp ℝ 2 μ.toMeasure}
    (hp : x ∈ lpMeas ℝ ℝ (localField positiveTime) 2 μ.toMeasure)
    (hn : x ∈ lpMeas ℝ ℝ (localField negativeTime) 2 μ.toMeasure) :
    reflectLp hμ x = x := by
  have hv := reflection_positive_real hμ h hE
    ((lpMeas ℝ ℝ (localField positiveTime) 2 μ.toMeasure).sub_mem (reflectLp_neg hμ hn) hp)
  rw [map_sub, reflectLp_twice, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

include h hE in
theorem fixed_on_plane {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℝ ℝ globalGerm 2 μ.toMeasure) :
    reflectLp hμ x = x :=
  fixed_of_two_sides hμ h hE (plane_below hμ hx) (plane_below_negative hμ hx)

/-- Real conditional independence of the two strict sides given the plane. -/
def Separates (μ : FieldLaw) : Prop :=
  GermSeparation (lpMeas ℝ ℝ globalGerm 2 μ.toMeasure)
    (lpMeas ℝ ℝ (localField positiveTime) 2 μ.toMeasure)
    (lpMeas ℝ ℝ (localField negativeTime) 2 μ.toMeasure)

def ofSeparation (hs : Separates μ) : Plane μ where
  θ := timeMirror.sample
  preserve := timeMirror.preserving hμ
  eval := timeMirror_eval
  past := lpMeas ℝ ℝ (localField negativeTime) 2 μ.toMeasure
  separation := hs
  fixed _ hx := fixed_on_plane hμ h hE hx
  reverse _ hx := reflectLp_pos hμ hx

include hμ in
theorem exists_unitary_of_reconstruction (hR : IsWightmanReconstruction μ R)
    (hs : Separates μ) :
    ∃ J : Entropy.Planar.Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] space R,
      J (Entropy.Planar.vacuum globalGerm μ.toMeasure) = GNS.vacuum R := by
  obtain ⟨_,E,hE,hpair,_⟩ := hR
  obtain ⟨M,hM,he,hS,hg⟩ := hE
  have hE : IsSchwingerFamilyOf μ E := ⟨M,hM,he,hS,hg⟩
  let h : Pair E R := ⟨hg,hpair⟩
  let D := ofSeparation hμ h hE hs
  exact ⟨D.unitary hμ h hE,D.unitary_vacuum hμ h hE⟩

end UniqueCFT.GNS.Spectrum.Wick
end
