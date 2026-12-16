module

public import UniqueCFT.Conformal.Domain.TraceLimit

/-! Locality of the strong trace. An arbitrary small neighborhood of
the spatial support contains all sufficiently thin positive layers.
The resulting record is linear on all compact spatial tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling
open scoped Topology

def planar (x : Place) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

theorem lift_planar (x : Place) : planeLift (planar x) = join 0 x := by
  funext i
  cases i using Fin.cases
  · rw [join_zero]
    rfl
  · rename_i i
    rw [join_succ]
    fin_cases i <;> simp [planeLift,planar]

def region (u : trials) : Set ℂ := planar '' tsupport u.val

theorem compact_region (u : trials) : IsCompact (region u) :=
  (show IsCompact (tsupport u.val) from u.property.2).image
    (show Continuous planar by unfold planar; fun_prop)

theorem short_time (t : ℝ) (x : Place) : dist (join t x) (join 0 x) ≤ |t| := by
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro i
  cases i using Fin.cases
  · simp
  · simp

namespace Profile

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν q a μ)


theorem support_germ (u : trials) (j : ℕ) :
    ∀ᶠ n in atTop, tsupport (P.test u n : Point 2 → ℝ) ⊆ germNeighborhood (region u) j := by
  filter_upwards [HeatField.scale_tendsto.eventually_le_const (germWidth_pos j)] with n hn
  intro z hz
  obtain ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩ := P.support_layer u n hz
  have ht' := P.support n ht
  refine mem_thickening_iff.mpr ⟨_, ⟨planar x, ⟨x,hx,rfl⟩, rfl⟩, ?_⟩
  rw [lift_planar]
  exact (short_time _ _).trans_lt
    ((abs_of_pos ht'.1).trans_lt (ht'.2.trans_le hn))

namespace Regular

variable {P hμ} (D : Regular P hμ)

include D in
theorem limit_local (u : trials) :
    P.limit hμ u ∈ lpMeas ℝ ℝ (localGerm (region u)) 2 μ.toMeasure := by
  rw [localGerm_eq (compact_region u).isBounded, lp_planeGerm]
  apply (Submodule.mem_iInf _).mpr
  intro j
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine (isClosed_aestronglyMeasurable (localField_le _)).mem_of_tendsto
    (D.converges u) ?_
  filter_upwards [P.support_germ u j] with n hn
  exact (Coupling.measurable_eval (P.test_compact u n) hn).aestronglyMeasurable.congr
    (vector_ae hμ _).symm

def onTrials : trials →ₗ[ℝ] lpMeas ℝ ℝ globalGerm 2 μ.toMeasure where
  toFun u := ⟨P.limit hμ u, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp (D.limit_local u)).mono
      (localGerm_le_globalGerm _))⟩
  map_add' u v := Subtype.ext (D.limit_add u v)
  map_smul' c u := Subtype.ext (D.limit_smul c u)

/-- Only the restriction to compact spatial tests is used. Extension
supplies a total linear family without introducing choices of support. -/
def allTrials : (Place → ℝ) →ₗ[ℝ] lpMeas ℝ ℝ globalGerm 2 μ.toMeasure :=
  (D.onTrials).exists_extend.choose

def reading : Reading globalGerm μ.toMeasure where
  value := LinearMap.pi fun s => (lpMeas ℝ ℝ globalGerm 2 μ.toMeasure).subtype.comp
    ((D.allTrials).comp (sectionAt s))
  measurable f s := lpMeas.aestronglyMeasurable (D.allTrials (sectionAt s f))
  same f g s r h := by
    have he : sectionAt s f = sectionAt r g := by
      funext x
      have hx := h (join s x) (join_zero s x)
      have ht := join_shift r (join s x)
      rw [join_zero,foot_join] at ht
      rw [ht] at hx
      exact hx
    exact congrArg (fun u => (D.allTrials u).val) he

theorem reading_value {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ) :
    (D.reading).value f s = P.limit hμ ⟨sectionAt s f,section_mem hf s⟩ :=
  congrArg Subtype.val (DFunLike.congr_fun D.onTrials.exists_extend.choose_spec
    (⟨sectionAt s f,section_mem hf s⟩ : trials))

def trace : Trace (D.reading) where
  profile := P
  approx f hf s := by
    let u : trials := ⟨sectionAt s f,section_mem hf s⟩
    refine ⟨P.test u, P.test_compact u, ?_, fun n => vector hμ (P.test u n),
      fun n => vector_ae _ _, ?_⟩
    · intro n x
      rw [P.test_apply, join_shift]
      rfl
    · rw [D.reading_value hf]
      exact D.converges u

end Regular
end Profile
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
